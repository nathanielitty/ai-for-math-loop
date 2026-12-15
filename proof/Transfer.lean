import Active
set_option autoImplicit false

/- The transfer version tracks which offsets are attainable.
   Each mask is a predicate on positions, independent of machine word size.
   A path family can be empty. The minimum theorem needs a feasible witness.
-/
namespace ATSP.Transfer
variable {X I J : Type} {n k : Nat}

/-- Reproject a four-copy total, then intersect with the live labels. -/
theorem filterExact (v : I → X → Nat) (xs : List X) (x : X) :
    (x ∈ xs ∧ ∃ r ∈ blocks4 xs, ∃ y z w, Same v r [x,y,z,w]) ↔ x ∈ xs := by
  refine ⟨fun h => h.1, fun hx => ?_⟩
  obtain ⟨_,form,cover⟩ := listCover v xs
  obtain ⟨r,hr,h⟩ := cover x hx
  exact ⟨hx,r,hr,(fourLookup r (form r hr).1).mp h⟩

def Window (n : Nat) (cost : X → Nat) (mask : Nat → Prop) : Prop :=
  ∀ k, mask k ↔ k ≤ 2*n ∧ ∃ x, cost x = k

/-- OR the shifted inputs and truncate. Every surviving output has a real
    input witness, and no truncated input could have reached such an output. -/
theorem unionShift (F : J → Type) (cost : (j : J) → F j → Nat)
    (mask : J → Nat → Prop) (w : J → Nat)
    (ok : ∀ j, Window n (cost j) (mask j)) :
    Window n (fun x : Sigma F => cost x.1 x.2 + w x.1)
      (fun k => k ≤ 2*n ∧ ∃ j l, mask j l ∧ l + w j = k) := by
  intro t
  constructor
  · rintro ⟨ht,j,l,h,e⟩
    obtain ⟨_,x,hx⟩ := (ok j l).mp h
    exact ⟨ht,⟨j,x⟩,by simpa only [hx] using e⟩
  · rintro ⟨ht,⟨j,x⟩,e⟩
    change cost j x + w j = t at e
    exact ⟨ht,j,cost j x,(ok j _).mpr ⟨by omega,x,rfl⟩,e⟩

/-- B is the old minimum prefix cost. A represents the next minimum
    prefix cost, or the old tour optimum when the extension is a suffix. -/
theorem shiftIdentity {B A path extra s c : Nat} (d b : Nat)
    (prefixCost : path = B + extra) (gap : B + c = A + s) :
    (2*path + d) + (2*c + b) = 2*A + ((2*extra+d) + (2*s+b)) := by
  omega

theorem clipExact {s : Nat} (x b : Nat) (small : k ≤ 2*n) :
    x + (2*min s (n+1)+b) = k ↔ x + (2*s+b) = k := by
  omega

/-- Once a suffix has too large a gap, the next cost cannot contribute
    anywhere in the retained window. This includes the boundary k=2n. -/
theorem suffixNeeded {s x b : Nat} (eq : x + (2*s+b) = k) (small : k ≤ 2*n) :
    s ≤ n := by omega

/-- Repricing the edges after a bit. Even if the previous slack was
    saturated, the next stored slack agrees with a fresh computation. -/
theorem reprice {B A c s u v b t : Nat} (gap : B+c=A+s)
    (next : (2*B+u)+(2*c+b)=(2*A+v)+t) (bound : v ≤ n) :
    v ≤ 2*min s (n+1)+u+b ∧
    min (2*min s (n+1)+u+b-v) (n+1) = min t (n+1) := by
  omega

def Exact (n mu : Nat) (c d : X → Nat) (mask : Nat → Prop) : Prop :=
  ∀ k, mask k ↔ k ≤ 2*n ∧ ∃ x, nextCost c d x = 2*mu+k

/-- A window translated to an old lower bound. -/
theorem exactOfWindow (mu : Nat) (c d off : X → Nat) (mask : Nat → Prop)
    (eq : ∀ x, nextCost c d x = 2*mu + off x)
    (ok : Window n off mask) : Exact n mu c d mask := by
  intro i
  rw [ok i]
  simp only [eq,Nat.add_left_cancel_iff]

/-- The least occupied position exists, is at most n, and gives a
    genuinely optimal cost even among paths omitted by truncation. -/
theorem firstOptimal {c d : X → Nat} {mu : Nat} {mask : Nat → Prop}
    (best : Best c mu) (bits : ∀ x, d x ≤ n) (ok : Exact n mu c d mask) :
    ∃ a, mask a ∧ (∀ j, mask j → a ≤ j) ∧ a ≤ n ∧
      Best (nextCost c d) (2*mu+a) := by
  obtain ⟨⟨w,hw⟩,lower⟩ := best
  have bounded := bits w
  have start : mask (d w) := (ok _).mpr ⟨by omega,w,by simp [nextCost,hw]⟩
  obtain ⟨a,ha,hit,least⟩ := hasLeast mask (d w) start
  obtain ⟨_,x,hx⟩ := (ok a).mp hit
  refine ⟨a,hit,least,by omega,⟨x,hx⟩,?_⟩
  intro y
  have hy := lower y
  by_cases far : 2*mu+2*n < nextCost c d y
  · omega
  · have e : 2*mu ≤ nextCost c d y := by unfold nextCost; omega
    have good : mask (nextCost c d y - 2*mu) :=
      (ok _).mpr ⟨by omega,y,by omega⟩
    have := least _ good
    omega

/-- At a cut, j chooses a suffix and F j is the family of prefixes that
    join it. Assume the prefix masks are exact and every complete tour
    is represented by a compatible pair. A discarded suffix cannot
    change a retained bit. -/
theorem cutExact (F : J → Type) (join : (j : J) → F j → X)
    (complete : ∀ x, ∃ j y, join j y = x)
    (c d : X → Nat) (mu : Nat)
    (off : (j : J) → F j → Nat) (s b : J → Nat)
    (mask : J → Nat → Prop) (ok : ∀ j, Window n (off j) (mask j))
    (price : ∀ j y, nextCost c d (join j y) =
      2*mu + (off j y + (2*s j + b j))) :
    Exact n mu c d (fun t => t ≤ 2*n ∧
      ∃ j l, s j ≤ n ∧ mask j l ∧ l + (2*s j + b j) = t) := by
  intro t
  constructor
  · rintro ⟨ht,j,l,_,hl,eq⟩
    obtain ⟨_,y,hy⟩ := (ok j l).mp hl
    exact ⟨ht,join j y,by rw [price,hy,eq]⟩
  · rintro ⟨ht,x,hx⟩
    obtain ⟨j,y,rfl⟩ := complete x
    rw [price] at hx
    have e := Nat.add_left_cancel hx
    exact ⟨ht,j,off j y,suffixNeeded e ht,(ok j _).mpr ⟨by omega,y,rfl⟩,e⟩

/-- A sequence of exact transfer steps is enough. No assumption about
    uniqueness of a minimizer or the number of bits. -/
inductive Steps (n : Nat) : (X → Nat) → Nat → List (X → Nat) → Nat → Prop
  | stop {c mu} : Steps n c mu [] mu
  | step {c d mu mask a ds finalCost} :
      (∀ x, d x ≤ n) → Exact n mu c d mask → mask a →
      (∀ j, mask j → a ≤ j) →
      Steps n (nextCost c d) (2*mu+a) ds finalCost →
      Steps n c mu (d::ds) finalCost

theorem stepsOptimal {c : X → Nat} {mu value : Nat} {ds : List (X → Nat)}
    (steps : Steps n c mu ds value) (best : Best c mu) :
    Best (ds.foldl nextCost c) value := by
  induction steps with
  | stop => exact best
  | @step c d mu mask a ds f bits ok hit least _ ih =>
    obtain ⟨b,hb,lb,_,opt⟩ := firstOptimal best bits ok
    have eq : a = b := Nat.le_antisymm (least b hb) (lb a hit)
    subst b
    exact ih opt

/-- The cost of a recovered witness can be checked independently. -/
theorem checkedTour {v : I → X → Nat} {coords : List I} {bs : List (I → Nat)}
    (w : I → Int) (k : Int) (x : X) {value : Nat}
    (shift : ∀ i, ((bs.foldl nextCost (fun _ => 0)) i : Int) = w i + k)
    (fixed : ∀ z, mass (fun i => v i z) coords = n)
    (steps : Steps n (fun _ => 0) 0 (bs.map (fun b => dot v b coords)) value)
    (check : (bs.map (fun b => dot v b coords)).foldl nextCost (fun _ => 0) x = value) :
    ∀ y, signedDot v w coords x ≤ signedDot v w coords y := by
  have opt := stepsOptimal steps ⟨⟨x,rfl⟩,fun _ => Nat.le_refl 0⟩
  have fold := foldedDot v coords bs (fun _ => 0)
  rw [dotZero] at fold
  intro y
  have h := opt.2 y
  rw [← check,fold] at h
  have le := Int.ofNat_le.mpr h
  have ex := shiftCost v coords w _ k shift x
  have ey := shiftCost v coords w _ k shift y
  rw [fixed] at ex ey
  omega

end ATSP.Transfer

#print axioms ATSP.Transfer.filterExact
#print axioms ATSP.Transfer.unionShift
#print axioms ATSP.Transfer.shiftIdentity
#print axioms ATSP.Transfer.clipExact
#print axioms ATSP.Transfer.suffixNeeded
#print axioms ATSP.Transfer.reprice
#print axioms ATSP.Transfer.exactOfWindow
#print axioms ATSP.Transfer.firstOptimal
#print axioms ATSP.Transfer.cutExact
#print axioms ATSP.Transfer.stepsOptimal
#print axioms ATSP.Transfer.checkedTour
