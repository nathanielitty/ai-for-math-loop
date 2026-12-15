/-
  Constructive covers and group renewal for the prefix reduction. This file builds
  on PoolCore. It does not import a solver, or assume the output is globally
  optimal. The annotations mark the obligations of each computational step.
-/
import PoolCore
set_option autoImplicit false
namespace ATSP
variable {X I : Type} {v : I → X → Nat} {c d : X → Nat} {mu n : Nat}
  {S : X → Prop} {x : X} {A B : Family X}

/-- S is a superset of the active tours. It can contain inactive tours. -/
def Keeps (c : X → Nat) (mu n : Nat) (S : X → Prop) :=
  ∀ z, Active c mu n z → S z

/-- Strictly outside the active window stays strictly worse than the
    same old optimum for every possible suffix. -/
theorem outsideLoses (ds : List (X → Nat)) (c : X → Nat) (w y : X)
    (bits : ∀ d ∈ ds, ∀ z, d z ≤ n) (gap : c w+n < c y) :
    ds.foldl nextCost c w+n < ds.foldl nextCost c y := by
  induction ds generalizing c with
  | nil => exact gap
  | cons d ds ih =>
    apply ih _ (fun e he => bits e (by simp [he]))
    have := bits d (by simp) w
    unfold nextCost
    omega

/-- Single-survivor early return, also when the suffix is empty. -/
theorem uniqueWins (best : Best c mu) (keep : Keeps c mu n S)
    (only : ∀ z, S z → z=x) (ds : List (X → Nat))
    (bits : ∀ d ∈ ds, ∀ z, d z ≤ n) :
    ∀ y, ds.foldl nextCost c x ≤ ds.foldl nextCost c y := by
  obtain ⟨⟨w,hw⟩,_⟩ := best
  have he := only w (keep w (by unfold Active; omega))
  subst w
  intro y
  by_cases hy : S y
  · rw [only _ hy]; exact Nat.le_refl _
  · have far : c x+n < c y := by
      rw [hw]
      exact Nat.lt_of_not_ge (fun h => hy (keep y h))
    have := outsideLoses ds c x y bits far
    omega


/- The deterministic two-pass construction at h=1, full projections.
   Output pools store one representative decomposition. Other pairs having
   the same totals remain covered even after duplicates are removed. -/
def PairPlan (v : I → X → Nat) (A B : Family X) :=
  (∀ r, B r → ∃ p q, A p ∧ A q ∧ r = p ++ q) ∧
  (∀ p, A p → ∃ q r, A q ∧ B r ∧ Same v r (p ++ q))

theorem pairRetains (h : PairPlan v A B) : Retain v A B := by
  intro p hp
  obtain ⟨q,r,_,hr,eq⟩ := h.2 p hp
  exact ⟨r,hr,q,eq⟩

def Singles (F : X → Prop) : Family X := fun p => ∃ x, F x ∧ p = [x]

theorem pairsFirst {F : X → Prop} (h : PairPlan v (Singles F) A) :
    FirstPass v F A ∧ ∀ r, A r → r.length = 2 := by
  have form (r : List X) (hr : A r) : ∃ x y, F x ∧ F y ∧ r = [x,y] := by
    obtain ⟨p,q,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,rfl⟩ := h.1 r hr
    exact ⟨x,y,hx,hy,rfl⟩
  constructor
  · refine FirstPass.step FirstPass.start (pairRetains h) ?_
    intro r hr z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := form r hr
    simp at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  · intro r hr
    obtain ⟨x,y,_,_,rfl⟩ := form r hr
    rfl

theorem pairsSecond (h : PairPlan v A B) (two : ∀ p, A p → p.length=2) :
    SecondPass v A B ∧ ∀ r, B r → r.length=4 := by
  constructor
  · refine SecondPass.step SecondPass.start (pairRetains h) ?_
    intro r hr
    obtain ⟨p,q,hp,hq,rfl⟩ := h.1 r hr
    refine ⟨[p,q],?_,?_⟩
    · simp [hp,hq]
    · simpa using sameRefl v (p++q)
  · intro r hr
    obtain ⟨p,q,hp,hq,rfl⟩ := h.1 r hr
    simp [two p hp, two q hq]

theorem pairedRebuild {L : Family X} {a : Nat} {per : List X → Family X}
    (first : ∀ p, L p → PairPlan v (Singles (Eligible v c d mu n a p)) (per p))
    (second : PairPlan v (fun q => ∃ p, L p ∧ per p q) B) :
    Rebuild v L c d mu n a B ∧ ∀ r, B r → r.length=4 := by
  have two : ∀ q, (∃ p, L p ∧ per p q) → q.length=2 := by
    rintro q ⟨p,hp,hq⟩
    exact (pairsFirst (first p hp)).2 q hq
  have done := pairsSecond second two
  exact ⟨⟨per,fun p hp => (pairsFirst (first p hp)).1,done.1⟩,done.2⟩

theorem fourLookup (p : List X) (four : p.length = 4) :
    Covers v p x ↔ ∃ y z w, Same v p [x,y,z,w] := by
  constructor
  · rintro ⟨t,h⟩
    have len := h.1
    match t with
    | [] | [_] | [_,_] | _::_::_::_::_ => simp [four] at len
    | [y,z,w] => exact ⟨y,z,w,h⟩
  · rintro ⟨y,z,w,h⟩
    exact ⟨[y,z,w],h⟩


/- The randomized construction, specialized to direct hitting.
   The new induction does not postulate a valid list at each step. -/
theorem joinGood {p q : List X} (hp : Admissible c mu n p) (hq : Admissible c mu n q) :
    Admissible c mu n (p++q) := by
  unfold Admissible at *
  rw [mass_append,List.length_append,Nat.add_mul]
  exact Nat.add_le_add hp hq

theorem paddedHit {S M U R : List X} (witness : Same v S ((U ++ R) ++ M))
    (old : Covers v M x) (near : Active c mu n x) (good : Admissible c mu n U)
    {w : X} (opt : c w=mu) (k : Nat) (len : U.length+1+k=4) :
    let r := (x::U) ++ List.replicate k w
    Admissible c mu n r ∧ Covers v r x ∧ r.length=4 := by
  obtain ⟨ha,hc,_⟩ := translate witness old near good
  have pad : Admissible c mu n (List.replicate k w) := by
    apply upper
    intro z hz
    have e := (List.mem_replicate.mp hz).2
    rw [e,opt]; omega
  exact ⟨joinGood ha pad,coverAppend hc _,by simp only [List.length_append,List.length_cons,List.length_replicate]; omega⟩

/-- Emitter obligations. Each output has a low-cost decomposition.
    For each productive old entry, each eligible x must occur in some
    output decomposition. It can be covered by a different batch. -/
def Hits (v : I → X → Nat) (c d : X → Nat) (mu n a : Nat) (A B : Family X) :=
  (∀ r, B r → ∃ t, Same v r t ∧ t.length=4 ∧
    Admissible (nextCost c d) (2*mu+a) n t) ∧
  (∀ p, A p → ∀ z, Eligible v c d mu n a p z → ∃ q, B q ∧ Covers v q z)

theorem groupStep {a : Nat} (ok : Invariant v c mu n A) (ld : Linear v d)
    (bits : ∀ z, d z ≤ n) (found : First v A c d mu n a x)
    (hit : Hits v c d mu n a A B) :
    Invariant v (nextCost c d) (2*mu+a) n B ∧ ∀ p, B p → p.length=4 := by
  obtain ⟨lin,h,hv⟩ := ok
  have lc := nextLinear lin ld
  have best := (firstIsOptimal lin h bits hv found).2
  refine ⟨⟨lc,best,?_,?_⟩,?_⟩
  · intro r hr
    obtain ⟨t,eq,_,good⟩ := hit.1 r hr
    unfold Admissible
    rw [lc r t eq,eq.1]
    exact good
  · intro z hz
    obtain ⟨p,hp,cv⟩ := hv.2 z (nested found.1 hz)
    exact hit.2 p hp z ((eligibleIff lin h bits (hv.1 p hp) best).mpr ⟨cv,hz⟩)
  · intro r hr
    obtain ⟨t,eq,len,_⟩ := hit.1 r hr
    exact eq.1.trans len

inductive GroupRun (v : I → X → Nat) (n : Nat) :
    (X → Nat) → Nat → Family X → List (X → Nat) → X → Prop
  | last {c d mu A x a} :
      (∀ z, d z ≤ n) → First v A c d mu n a x → GroupRun v n c mu A [d] x
  | step {c d mu A B x y a ds} :
      Linear v d → (∀ z, d z ≤ n) → First v A c d mu n a x →
      Hits v c d mu n a A B →
      GroupRun v n (nextCost c d) (2*mu+a) B ds y → GroupRun v n c mu A (d::ds) y

theorem groupOptimal {ds : List (X → Nat)}
    (run : GroupRun v n c mu A ds x) (ok : Invariant v c mu n A) :
    ∀ y, ds.foldl nextCost c x ≤ ds.foldl nextCost c y := by
  induction run with
  | last bits found =>
    obtain ⟨eq,best⟩ := firstIsOptimal ok.1 ok.2.1 bits ok.2.2 found
    intro y
    simp only [List.foldl_cons,List.foldl_nil]
    rw [eq]; exact best.2 y
  | step ld bits found hit _ ih =>
    exact ih (groupStep ok ld bits found hit).1


/-- Initialization by grouping arbitrary tours into fours, padding repeats.
    Only completeness of the initial cover is needed at zero cost. -/
theorem groupFromZero {ds : List (X → Nat)}
    (cover : ∀ z, ∃ p, A p ∧ Covers v p z)
    (run : GroupRun v n (fun _ => 0) 0 A ds x) :
    ∀ y, ds.foldl nextCost (fun _ => 0) x ≤ ds.foldl nextCost (fun _ => 0) y := by
  have zero (p : List X) : mass (fun _ => 0) p = 0 := by
    induction p with
    | nil => rfl
    | cons z zs ih => simp [ih]
  apply groupOptimal run
  refine ⟨?_,⟨⟨x,rfl⟩,fun _ => Nat.le_refl 0⟩,?_,fun z _ => cover z⟩
  · intro p q _
    rw [zero,zero]
  · intro p _
    unfold Admissible
    rw [zero]
    exact Nat.zero_le _

/-- Exact ratio test for k=2. D is nonempty, each count fits a common
    bound H = 1/rho. A single nonempty residual already passes. -/
theorem nonemptyRatio (d r H : Nat) (pos : 0<d) (small : d ≤ H) :
    d ≤ 8*H*r ↔ 0 < r := by
  constructor
  · intro h
    by_cases e : r=0
    · rw [e,Nat.mul_zero] at h; omega
    · omega
  · intro h
    have e := Nat.mul_le_mul_left (8*H) (show 1≤r from h)
    rw [Nat.mul_one] at e
    omega

/-- For k=2 take b=1+ceil(m log2(17)/2). Even b≥m suffices. -/
theorem groupCap (m b : Nat) (hb : m ≤ b) : 5^m ≤ 2^(8*b) := by
  have h : 5^m ≤ 256^m := Nat.pow_le_pow_left (by decide) _
  calc
    5^m ≤ 256^m := h
    _ = 2^(8*m) := by rw [Nat.pow_mul]
    _ ≤ 2^(8*b) := Nat.pow_le_pow_right (by decide) (by omega)

end ATSP

#print axioms ATSP.fourLookup
#print axioms ATSP.pairedRebuild
#print axioms ATSP.groupFromZero
#print axioms ATSP.paddedHit
#print axioms ATSP.groupCap
#print axioms ATSP.nonemptyRatio
#print axioms ATSP.uniqueWins


namespace ATSP
variable {X I : Type} {v : I → X → Nat} {A : Family X}
  {n : Nat} {x : X}

/-- Group renewal with signed costs expressed in a common integer unit.
    As in signedOptimal, every feasible object uses the same number of arcs.
    No assumption on the seed, proposal order or uniqueness of an optimum. -/
theorem groupSignedOptimal (coords : List I) (bs : List (I → Nat))
    (w : I → Int) (k : Int)
    (shift : ∀ i, ((bs.foldl nextCost (fun _ => 0)) i : Int) = w i + k)
    (fixed : ∀ z, mass (fun i => v i z) coords = n)
    (cover : ∀ z, ∃ p, A p ∧ Covers v p z)
    (run : GroupRun v n (fun _ => 0) 0 A (bs.map (fun b => dot v b coords)) x) :
    ∀ y, signedDot v w coords x ≤ signedDot v w coords y := by
  have h := groupFromZero cover run
  have fold := foldedDot v coords bs (fun _ => 0)
  rw [dotZero] at fold
  rw [fold] at h
  intro y
  have le := Int.ofNat_le.mpr (h y)
  have ex := shiftCost v coords w _ k shift x
  have ey := shiftCost v coords w _ k shift y
  rw [fixed] at ex ey
  omega

/-- A constructive two-pass witness. Pair neighboring entries, padding
    one leftover with itself. Used to prove existence independently of the
    greedy objective. Each pass halves the list length, rounding up. -/
def pack : List (List X) → List (List X)
  | [] => []
  | [p] => [p ++ p]
  | p::q::rest => (p ++ q)::pack rest

theorem packedLength (ps : List (List X)) :
    (pack ps).length = (ps.length+1)/2 := by
  induction ps using pack.induct with
  | case1 => simp [pack]
  | case2 => simp [pack]
  | case3 p q rest ih => simp only [pack,List.length_cons,ih]; omega

theorem packedPlan (v : I → X → Nat) (ps : List (List X)) :
    PairPlan v (fun p => p ∈ ps) (fun p => p ∈ pack ps) := by
  induction ps using pack.induct with
  | case1 => constructor <;> simp [pack]
  | case2 p =>
    constructor
    · intro r hr
      exact ⟨p,p,by simp,by simp,by simpa [pack] using hr⟩
    · intro q hq
      have eq : q=p := by simpa using hq
      subst q
      exact ⟨p,p++p,by simp,by simp [pack],sameRefl _ _⟩
  | case3 p q rest ih =>
    constructor
    · intro r hr
      rw [pack] at hr
      rcases List.mem_cons.mp hr with eq | later
      · exact ⟨p,q,by simp,by simp,eq⟩
      · obtain ⟨u,w,hu,hw,e⟩ := ih.1 r later
        exact ⟨u,w,by simp [hu],by simp [hw],e⟩
    · intro r hr
      rcases List.mem_cons.mp hr with e | later
      · subst r
        exact ⟨q,p++q,by simp,by simp [pack],sameRefl _ _⟩
      rcases List.mem_cons.mp later with e | more
      · subst r
        refine ⟨p,p++q,by simp,by simp [pack],?_⟩
        constructor
        · simp [Nat.add_comm]
        · intro i; simp [Nat.add_comm]
      · obtain ⟨u,w,hu,hw,he⟩ := ih.2 r more
        exact ⟨u,w,by simp [hu],by simp [pack,hw],he⟩
end ATSP
#print axioms ATSP.packedLength
#print axioms ATSP.packedPlan
#print axioms ATSP.groupSignedOptimal


namespace ATSP
variable {X I : Type} {v : I → X → Nat} {F : X → Prop}
  {c d : X → Nat} {mu n a : Nat} {A : Family X} {x : X}

def blocks4 (xs : List X) := pack (pack (xs.map (fun z => [z])))

/-- Concrete cover construction on a finite input list. It is suitable
    for zero-cost initialization. Here p=4 and repetition is allowed.
    Ties in pair selection have no bearing on validity. -/
theorem listCover (v : I → X → Nat) (xs : List X) :
    (blocks4 xs).length = (xs.length+3)/4 ∧
    (∀ r ∈ blocks4 xs, r.length=4 ∧ ∀ z ∈ r, z ∈ xs) ∧
    (∀ z ∈ xs, ∃ r ∈ blocks4 xs, Covers v r z) := by
  let ps := xs.map (fun z => [z])
  have e : (fun p => p ∈ ps) = Singles (fun z => z ∈ xs) := by
    funext p
    apply propext
    simp [ps,Singles,eq_comm]
  have one := packedPlan v ps
  rw [e] at one
  obtain ⟨first,two⟩ := pairsFirst one
  have second := packedPlan v (pack ps)
  have four := (pairsSecond second two).2
  refine ⟨?_,?_,?_⟩
  · unfold blocks4
    rw [packedLength,packedLength,List.length_map]
    omega
  · intro r hr
    have len := four r hr
    obtain ⟨p,q,hp,hq,eq⟩ := second.1 r hr
    refine ⟨len,?_⟩
    intro z hz
    rw [eq] at hz
    rcases List.mem_append.mp hz with h | h
    · exact (passOne first).1 p hp z h
    · exact (passOne first).1 q hq z h
  · intro z hz
    obtain ⟨p,hp,h⟩ := (passOne first).2 z hz
    exact retainedCover (pairRetains second) hp h

/-- If every eligible component is available explicitly, a valid hit
    family can always be built. This is a constructive witness for Hits,
    independent of the random proposal distribution. -/
theorem explicitHits (ok : Invariant v c mu n A)
    (bits : ∀ z, d z ≤ n) (found : First v A c d mu n a x)
    (xs : List X) (listed : ∀ z, z ∈ xs ↔ ∃ p, A p ∧ Eligible v c d mu n a p z) :
    Hits v c d mu n a A (fun r => r ∈ blocks4 xs) := by
  obtain ⟨lin,h,valid⟩ := ok
  have b := (firstIsOptimal lin h bits valid found).2
  obtain ⟨_,form,cov⟩ := listCover v xs
  constructor
  · intro r hr
    have prop := form r hr
    refine ⟨r,sameRefl _ _,prop.1,?_⟩
    apply upper
    intro z hz
    obtain ⟨p,hp,el⟩ := (listed z).mp (prop.2 z hz)
    exact ((eligibleIff lin h bits (valid.1 p hp) b).mp el).2
  · intro p hp z hz
    exact cov z ((listed z).mpr ⟨p,hp,hz⟩)
end ATSP
#print axioms ATSP.listCover
#print axioms ATSP.explicitHits

