/-
  Exact ATSP draft, December 2026.  Machine-checked core of the cost reduction.
  Lean 4.19.0, standard library only. Run "lean PoolCore.lean".
  X is the type of all feasible solutions, I indexes their coordinates.
  Pools are represented in this proof by a witness list. They are compared
  only by their length and their sums, so different decompositions are allowed.
  The input graph, complexity bounds, contraction, cardinality estimates,
  probability and implementation of the feasibility oracle are out of scope.
-/
import Std
set_option autoImplicit false
namespace ATSP

variable {X I : Type}
abbrev Family (X : Type) := List X → Prop

def mass (c : X → Nat) (p : List X) : Nat := (p.map c).sum

@[simp] theorem mass_nil (c : X → Nat) : mass c [] = 0 := rfl
@[simp] theorem mass_cons (c : X → Nat) (x : X) (xs : List X) :
    mass c (x :: xs) = c x + mass c xs := by simp [mass]
@[simp] theorem mass_append (c : X → Nat) (p q : List X) :
    mass c (p ++ q) = mass c p + mass c q := by
  induction p with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

def Same (v : I → X → Nat) (p q : List X) : Prop :=
  p.length = q.length ∧ ∀ i, mass (v i) p = mass (v i) q
def Covers (v : I → X → Nat) (p : List X) (x : X) : Prop :=
  ∃ t, Same v p (x :: t)
def Linear (v : I → X → Nat) (c : X → Nat) : Prop :=
  ∀ p q, Same v p q → mass c p = mass c q

def dot (v : I → X → Nat) (w : I → Nat) (coords : List I) (x : X) :=
  mass (fun i => w i * v i x) coords

theorem sumCoordinate (a : Nat) (u c : X → Nat) (p : List X) :
    mass (fun x => a * u x + c x) p = a * mass u p + mass c p := by
  induction p with
  | nil => simp
  | cons x xs ih => simp only [mass_cons, ih, Nat.mul_add]; omega

theorem linearDot (v : I → X → Nat) (w : I → Nat) (coords : List I) :
    Linear v (dot v w coords) := by
  intro p q h
  induction coords with
  | nil =>
    have zero (u : List X) : mass (dot v w []) u = 0 := by
      induction u with
      | nil => rfl
      | cons x xs ih => rw [mass_cons, ih]; rfl
    rw [zero, zero]
  | cons i is ih =>
    have d : dot v w (i::is) = (fun x => w i * v i x + dot v w is x) := by
      funext x
      simp [dot]
    rw [d, sumCoordinate, sumCoordinate, h.2 i, ih]

def Best (c : X → Nat) (mu : Nat) := (∃ x, c x = mu) ∧ ∀ x, mu ≤ c x
def Active (c : X → Nat) (mu n : Nat) (x : X) := c x ≤ mu + n
def Admissible (c : X → Nat) (mu n : Nat) (p : List X) :=
  mass c p ≤ p.length * (mu + n)
def Valid (v : I → X → Nat) (c : X → Nat) (mu n : Nat) (L : Family X) :=
  (∀ p, L p → Admissible c mu n p) ∧
  (∀ x, Active c mu n x → ∃ p, L p ∧ Covers v p x)

variable {v : I → X → Nat} {c d : X → Nat} {mu n : Nat}
  {p t : List X} {L : Family X} {x : X}

theorem lower (h : Best c mu) (p : List X) : p.length * mu ≤ mass c p := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    have := h.2 x
    simp only [List.length_cons, Nat.succ_mul, mass_cons]
    omega

theorem upper (c : X → Nat) (a : Nat) (p : List X)
    (h : ∀ x ∈ p, c x ≤ a) : mass c p ≤ p.length * a := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    have := h x (by simp)
    have h' := ih (fun z hz => h z (by simp [hz]))
    simp only [List.length_cons, Nat.succ_mul, mass_cons]
    omega

/-- Lemma 2.2 for any feasible aggregate and any alternative decomposition. -/
theorem excess {q : List X} (lin : Linear v c) (h : Best c mu)
    (decomp : Same v p (q ++ t)) :
    q.length * mu ≤ mass c q ∧
    mass c q - q.length * mu ≤ mass c p - p.length * mu := by
  have a := lower h t
  have b := lower h q
  rw [lin _ _ decomp, decomp.1, mass_append, List.length_append, Nat.add_mul]
  omega

theorem coveredBound (lin : Linear v c) (h : Best c mu)
    (adm : Admissible c mu n p) (cov : Covers v p x) :
    c x ≤ mu + p.length * n := by
  obtain ⟨q,hq⟩ := cov
  have ex := (excess (p:=p) (q:=[x]) (t:=q) lin h hq).2
  simp at ex
  unfold Admissible at adm
  rw [Nat.mul_add] at adm
  omega

def nextCost (c d : X → Nat) := fun x => 2 * c x + d x
def offset (c d : X → Nat) (mu n : Nat) (p : List X) (x : X) :=
  (nextCost c d x - 2 * mu) % ((2 * p.length + 1) * n + 1)

/-- No residue can wrap, even on an inactive alternative summand. -/
theorem exactOffset (lin : Linear v c) (h : Best c mu)
    (bits : ∀ z, d z ≤ n) (adm : Admissible c mu n p) (cov : Covers v p x) :
    2 * mu + offset c d mu n p x = nextCost c d x := by
  have a := coveredBound lin h adm cov
  have b := h.2 x
  have e := bits x
  have r : nextCost c d x - 2 * mu < (2 * p.length + 1) * n + 1 := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    unfold nextCost
    omega
  unfold offset
  rw [Nat.mod_eq_of_lt r]
  unfold nextCost
  omega


/-- The first successful a in the prescribed range, with a recovered witness. -/
def Hit (v : I → X → Nat) (L : Family X) (c d : X → Nat) (mu n a : Nat) (x : X) :=
  ∃ p, L p ∧ Covers v p x ∧ offset c d mu n p x = a

def First (v : I → X → Nat) (L : Family X) (c d : X → Nat) (mu n a : Nat) (x : X) :=
  a ≤ n ∧ Hit v L c d mu n a x ∧
  ∀ b y, Hit v L c d mu n b y → a ≤ b

theorem hasLeast (P : Nat → Prop) (n : Nat) (h : P n) :
    ∃ a, a ≤ n ∧ P a ∧ ∀ b, P b → a ≤ b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ m, m < n ∧ P m
    · obtain ⟨m, hmn, hm⟩ := smaller
      obtain ⟨a,ha,hp,hs⟩ := ih m hmn hm
      exact ⟨a,by omega,hp,hs⟩
    · exact ⟨n, Nat.le_refl _, h, fun b hb => Nat.le_of_not_gt
        (fun hbn => smaller ⟨b,hbn,hb⟩)⟩

theorem hasFirst (lin : Linear v c) (h : Best c mu) (bits : ∀ z, d z ≤ n)
    (ok : Valid v c mu n L) : ∃ a x, First v L c d mu n a x := by
  obtain ⟨y,hy⟩ := h.1
  obtain ⟨p,hp,hc⟩ := ok.2 y (by unfold Active; omega)
  have he := exactOffset lin h bits (ok.1 p hp) hc
  unfold nextCost at he
  have eq : offset c d mu n p y = d y := by omega
  obtain ⟨a,ha,⟨x,hx⟩,hh⟩ := hasLeast (fun b => ∃ z, Hit v L c d mu n b z)
    (d y) ⟨y,p,hp,hc,eq⟩
  exact ⟨a,x, Nat.le_trans ha (bits y), hx, fun b z hz => hh b ⟨z,hz⟩⟩

variable {a : Nat}

/-- The search never misses a cheaper solution outside the previous window. -/
theorem firstIsOptimal (lin : Linear v c) (h : Best c mu) (bits : ∀ z, d z ≤ n)
    (ok : Valid v c mu n L) (s : First v L c d mu n a x) :
    nextCost c d x = 2 * mu + a ∧ Best (nextCost c d) (2 * mu + a) := by
  obtain ⟨ha,⟨p,hp,hcov,heq⟩,least⟩ := s
  have ex := exactOffset lin h bits (ok.1 p hp) hcov
  rw [heq] at ex
  refine ⟨ex.symm, ⟨x, ex.symm⟩, ?_⟩
  intro y
  by_cases old : Active c mu n y
  · obtain ⟨q,hq,hcy⟩ := ok.2 y old
    have hy := exactOffset lin h bits (ok.1 q hq) hcy
    have bound := least (offset c d mu n q y) y ⟨q,hq,hcy,rfl⟩
    omega
  · unfold Active at old
    unfold nextCost
    omega

theorem nested (ha : a ≤ n) (new : Active (nextCost c d) (2 * mu + a) n x) :
    Active c mu n x := by
  unfold Active nextCost at *
  omega

/-- Eligibility, as tested from an old pool, uses only a small modulus. -/
def Eligible (v : I → X → Nat) (c d : X → Nat) (mu n a : Nat)
    (p : List X) (x : X) :=
  Covers v p x ∧ a ≤ offset c d mu n p x ∧ offset c d mu n p x ≤ a + n

theorem eligibleIff (lin : Linear v c) (h : Best c mu) (bits : ∀ z, d z ≤ n)
    (adm : Admissible c mu n p) (hnew : Best (nextCost c d) (2*mu+a)) :
    Eligible v c d mu n a p x ↔ Covers v p x ∧ Active (nextCost c d) (2*mu+a) n x := by
  unfold Eligible Active
  have b := hnew.2 x
  constructor
  · rintro ⟨cv,hl,hu⟩
    have eq := exactOffset lin h bits adm cv
    exact ⟨cv,by omega⟩
  · rintro ⟨cv,hu⟩
    have eq := exactOffset lin h bits adm cv
    exact ⟨cv,by omega,by omega⟩


/- Preservation under block projection, combination and duplicate removal. -/

theorem sameRefl (v : I → X → Nat) (p : List X) : Same v p p :=
  ⟨rfl,fun _ => rfl⟩

theorem sameTrans {q : List X} (hp : Same v p q) (ht : Same v q t) :
    Same v p t := ⟨hp.1.trans ht.1, fun i => (hp.2 i).trans (ht.2 i)⟩

theorem coverAppend (cv : Covers v p x) (q : List X) : Covers v (p ++ q) x := by
  obtain ⟨r,hr⟩ := cv
  refine ⟨r ++ q, ?_, ?_⟩
  · rw [List.length_append,hr.1,List.length_cons,List.length_cons,List.length_append]
    omega
  · intro i
    rw [mass_append,hr.2 i,mass_cons,mass_cons,mass_append,Nat.add_assoc]

theorem coversSame (ht : Same v t p) (cv : Covers v p x) : Covers v t x := by
  obtain ⟨q,hq⟩ := cv
  exact ⟨q,sameTrans ht hq⟩

/-- Each incoming *full* pool is preserved, possibly as part of another
    decomposition of an emitted pool. This also models merging duplicates. -/
def Retain (v : I → X → Nat) (A B : Family X) :=
  ∀ p, A p → ∃ r, B r ∧ ∃ t, Same v r (p ++ t)

theorem retainedCover {A B : Family X} (ret : Retain v A B)
    (hp : A p) (cv : Covers v p x) : ∃ q, B q ∧ Covers v q x := by
  obtain ⟨r,hr,t,ht⟩ := ret p hp
  exact ⟨r,hr,coversSame ht (coverAppend cv t)⟩

/-- A block is any coordinate restriction of the vector of totals.
    The cover predicate is the completion property on the image of A.
    b is the number of additional summands, normally 2h-1. -/
def Projects {J : Type} (f : J → X → Nat) (p : List X) : J → Nat :=
  fun j => mass (f j) p

def BlockCover {J : Type} (f : J → X → Nat) (A : Family X)
    (targets : (J → Nat) → Prop) (b : Nat) :=
  ∀ u, (∃ p, A p ∧ Projects f p = u) →
    ∃ us : List (J → Nat), us.length = b ∧
    (∀ w ∈ us, ∃ t, A t ∧ Projects f t = w) ∧
    targets (fun j => u j + mass (fun w => w j) us)

theorem liftProjections {J : Type} (f : J → X → Nat) (A : Family X)
    (us : List (J → Nat)) (h : ∀ w ∈ us, ∃ t, A t ∧ Projects f t = w) :
    ∃ ps : List (List X), ps.length = us.length ∧ (∀ t ∈ ps, A t) ∧
      ∀ j, mass (f j) ps.flatten = mass (fun w => w j) us := by
  induction us with
  | nil => exact ⟨[], rfl, by simp, fun _ => rfl⟩
  | cons w ws ih =>
    obtain ⟨p,hp,rfl⟩ := h w (by simp)
    obtain ⟨ps,hlen,ha,he⟩ := ih (fun z hz => h z (by simp [hz]))
    refine ⟨p::ps,by simp [hlen],List.forall_mem_cons.mpr ⟨hp,ha⟩,?_⟩
    intro j
    simp [he, Projects]

/-- The actual input p survives even if some other input has its projection.
    Only the added terms are allowed to use arbitrary representatives. -/
theorem extendBlock {J : Type} {f : J → X → Nat} {A : Family X}
    {targets : (J → Nat) → Prop} {b : Nat}
    (cover : BlockCover f A targets b) (hp : A p) :
    ∃ ps : List (List X), ps.length = b ∧ (∀ t ∈ ps, A t) ∧
      targets (Projects f (p ++ ps.flatten)) := by
  obtain ⟨us,hlen,hu,ht⟩ := cover (Projects f p) ⟨p,hp,rfl⟩
  obtain ⟨ps,hl,hps,he⟩ := liftProjections f A us hu
  refine ⟨ps,hl.trans hlen,hps,?_⟩
  have eq : Projects f (p ++ ps.flatten) =
      (fun j => Projects f p j + mass (fun w => w j) us) := by
    funext j
    simp [Projects, he]
  rw [eq]
  exact ht

/-- Totals already fixed on the path are scaled uniformly in the child. -/
theorem scaleEarlier {u : X → Nat} {z : Nat} (ps : List (List X))
    (hp : mass u p = z) (hs : ∀ q ∈ ps, mass u q = z) :
    mass u (p ++ ps.flatten) = (ps.length + 1) * z := by
  have eq : mass u ps.flatten = ps.length * z := by
    induction ps with
    | nil => simp
    | cons q qs ih =>
      have a := hs q (by simp)
      have b := ih (fun t ht => hs t (by simp [ht]))
      simp [a,b,Nat.succ_mul,Nat.add_comm]
  rw [mass_append,hp,eq,Nat.succ_mul,Nat.add_comm]

/-- First-pass nodes may forget grouping. All tuple components must remain in F. -/
inductive FirstPass (v : I → X → Nat) (F : X → Prop) : Family X → Prop
  | start : FirstPass v F (fun p => ∃ x, F x ∧ p = [x])
  | step {A B : Family X} : FirstPass v F A → Retain v A B →
      (∀ q, B q → ∀ x ∈ q, F x) → FirstPass v F B

theorem passOne {F : X → Prop} {A : Family X} (run : FirstPass v F A) :
    (∀ p, A p → ∀ x ∈ p, F x) ∧
    (∀ x, F x → ∃ p, A p ∧ Covers v p x) := by
  induction run with
  | start =>
    constructor
    · rintro p ⟨x,hx,rfl⟩ y hy
      have : y = x := by simpa using hy
      exact this.symm ▸ hx
    · intro x hx
      exact ⟨[x],⟨x,hx,rfl⟩,[],sameRefl _ _⟩
  | step _ keep allowed ih =>
    refine ⟨allowed,?_⟩
    intro x hx
    obtain ⟨p,hp,hc⟩ := ih.2 x hx
    exact retainedCover keep hp hc

/-- Second-pass children must sum full inputs from the previous level. -/
inductive SecondPass (v : I → X → Nat) (A : Family X) : Family X → Prop
  | start : SecondPass v A A
  | step {B C : Family X} : SecondPass v A B → Retain v B C →
      (∀ r, C r → ∃ ps : List (List X), (∀ p ∈ ps, B p) ∧ Same v r ps.flatten) →
      SecondPass v A C

theorem flatAdmissible (ps : List (List X))
    (h : ∀ p ∈ ps, Admissible c mu n p) : Admissible c mu n ps.flatten := by
  unfold Admissible at *
  induction ps with
  | nil => simp
  | cons q qs ih =>
    have a := h q (by simp)
    have b := ih (fun t ht => h t (by simp [ht]))
    rw [List.flatten_cons, mass_append, List.length_append, Nat.add_mul]
    exact Nat.add_le_add a b

theorem passTwo {A B : Family X} (run : SecondPass v A B)
    (lin : Linear v c) (ok : Valid v c mu n A) : Valid v c mu n B := by
  induction run with
  | start => exact ok
  | step _ ret build ih =>
    constructor
    · intro r hr
      obtain ⟨ps,hps,eq⟩ := build r hr
      unfold Admissible
      rw [lin _ _ eq,eq.1]
      exact flatAdmissible ps (fun p hp => ih.1 p (hps p hp))
    · intro x hx
      obtain ⟨p,hp,hcov⟩ := ih.2 x hx
      exact retainedCover ret hp hcov


def Initial (v : I → X → Nat) (L : Family X) :=
  ∃ A, FirstPass v (fun _ => True) A ∧ SecondPass v A L

def Rebuild (v : I → X → Nat) (L : Family X) (c d : X → Nat) (mu n a : Nat)
    (out : Family X) :=
  ∃ B : List X → Family X,
    (∀ p, L p → FirstPass v (Eligible v c d mu n a p) (B p)) ∧
    SecondPass v (fun q => ∃ p, L p ∧ B p q) out

def Invariant (v : I → X → Nat) (c : X → Nat) (mu n : Nat) (L : Family X) :=
  Linear v c ∧ Best c mu ∧ Valid v c mu n L

theorem initialOK (seed : X) (run : Initial v L) (n : Nat) :
    Invariant v (fun _ => 0) 0 n L := by
  obtain ⟨A,first,second⟩ := run
  have zero (u : List X) : mass (fun _ => 0) u = 0 := by
    induction u with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have lin : Linear v (fun _ => 0) := by
    intro p q _
    rw [zero,zero]
  refine ⟨lin, ⟨⟨seed,rfl⟩, fun _ => Nat.le_refl _⟩, passTwo second lin ?_⟩
  constructor
  · intro p _
    unfold Admissible
    rw [zero]
    exact Nat.zero_le _
  · exact fun x _ => (passOne first).2 x trivial

theorem nextLinear (lin : Linear v c) (ld : Linear v d) : Linear v (nextCost c d) := by
  intro p q eq
  unfold nextCost
  rw [sumCoordinate, sumCoordinate,lin _ _ eq,ld _ _ eq]

/-- One full deterministic update. The old pool witnesses are discarded.
    Empty eligible families can use their empty singleton list. -/
theorem transition {out : Family X} (ok : Invariant v c mu n L)
    (ld : Linear v d) (bits : ∀ z, d z ≤ n) (s : First v L c d mu n a x)
    (build : Rebuild v L c d mu n a out) :
    Invariant v (nextCost c d) (2 * mu + a) n out := by
  obtain ⟨lin,h,valid⟩ := ok
  obtain ⟨B,first,second⟩ := build
  have hnew := (firstIsOptimal lin h bits valid s).2
  have lnew := nextLinear lin ld
  refine ⟨lnew,hnew,passTwo second lnew ?_⟩
  constructor
  · rintro q ⟨p,hp,hq⟩
    apply upper
    intro y hy
    have el := (passOne (first p hp)).1 q hq y hy
    exact ((eligibleIff lin h bits (valid.1 p hp) hnew).mp el).2
  · intro y hy
    obtain ⟨p,hp,hc⟩ := valid.2 y (nested s.1 hy)
    have el := (eligibleIff lin h bits (valid.1 p hp) hnew).mpr ⟨hc,hy⟩
    obtain ⟨q,hq,cv⟩ := (passOne (first p hp)).2 y el
    exact ⟨q,⟨p,hp,hq⟩,cv⟩

/-- The last bit need not construct a fresh list. No true intermediate
    optimum, existence of a minimizer, or validity of any output list
    is assumed by this run relation. -/
inductive Run (v : I → X → Nat) (n : Nat) :
    (X → Nat) → Nat → Family X → List (X → Nat) → X → Prop
  | last {c d : X → Nat} {m a : Nat} {A : Family X} {x : X} :
      (∀ z, d z ≤ n) → First v A c d m n a x → Run v n c m A [d] x
  | more {c d : X → Nat} {m a : Nat} {A B : Family X} {x y : X} {ds : List (X → Nat)} :
      Linear v d → (∀ z, d z ≤ n) → First v A c d m n a x → Rebuild v A c d m n a B →
      Run v n (nextCost c d) (2*m+a) B ds y → Run v n c m A (d::ds) y

theorem runOptimal {ds : List (X → Nat)} (run : Run v n c mu L ds x)
    (ok : Invariant v c mu n L) :
    ∀ y, ds.foldl nextCost c x ≤ ds.foldl nextCost c y := by
  induction run with
  | last bits s =>
    obtain ⟨eq,h⟩ := firstIsOptimal ok.1 ok.2.1 bits ok.2.2 s
    intro y
    simp only [List.foldl_cons,List.foldl_nil]
    rw [eq]
    exact h.2 y
  | more ld bits s build _ ih =>
    exact ih (transition ok ld bits s build)

/-- Partial correctness for arbitrarily many cost bits and any feasible family.
    In particular x is an optimal feasible solution for the final prefix. -/
theorem optimizer {ds : List (X → Nat)} (init : Initial v L)
    (run : Run v n (fun _ => 0) 0 L ds x) :
    ∀ y, ds.foldl nextCost (fun _ => 0) x ≤ ds.foldl nextCost (fun _ => 0) y :=
  runOptimal run (initialOK x init n)


/- Connecting the abstract block hypotheses to concrete children. -/

/-- One node with projection targets. These are the possible true
    completions before dropping tuple groupings or merging equal outputs. -/
def BlockOut {J : Type} (f : J → X → Nat) (A : Family X)
    (targets : (J → Nat) → Prop) (b : Nat) : Family X :=
  fun r => ∃ p ps, A p ∧ (ps : List (List X)).length = b ∧
    (∀ q ∈ ps, A q) ∧ r = p ++ ps.flatten ∧ targets (Projects f r)

theorem blockRetains {J : Type} {f : J → X → Nat} {A : Family X}
    {targets : (J → Nat) → Prop} {b : Nat}
    (v : I → X → Nat) (h : BlockCover f A targets b) :
    Retain v A (BlockOut f A targets b) := by
  intro p hp
  obtain ⟨ps,hl,hs,ht⟩ := extendBlock h hp
  exact ⟨p ++ ps.flatten,⟨p,ps,hp,hl,hs,rfl,ht⟩,ps.flatten,sameRefl _ _⟩

theorem blockOne {J : Type} {f : J → X → Nat} {A : Family X}
    {targets : (J → Nat) → Prop} {b : Nat} {F : X → Prop}
    (run : FirstPass v F A) (h : BlockCover f A targets b) :
    FirstPass v F (BlockOut f A targets b) := by
  refine FirstPass.step run (blockRetains v h) ?_
  rintro r ⟨p,ps,hp,_,hs,rfl,_⟩ x hx
  have all := (passOne run).1
  rcases List.mem_append.mp hx with hx | hx
  · exact all p hp x hx
  · obtain ⟨t,ht,hm⟩ := List.mem_flatten.mp hx
    exact all t (hs t ht) x hm

theorem blockTwo {J : Type} {f : J → X → Nat} {A B : Family X}
    {targets : (J → Nat) → Prop} {b : Nat}
    (run : SecondPass v A B) (h : BlockCover f B targets b) :
    SecondPass v A (BlockOut f B targets b) := by
  refine SecondPass.step run (blockRetains v h) ?_
  rintro r ⟨p,ps,hp,_,hs,rfl,_⟩
  refine ⟨p :: ps,List.forall_mem_cons.mpr ⟨hp,hs⟩,?_⟩
  rw [List.flatten_cons]
  exact sameRefl _ _

/-- Allow independent node-by-node choices on a partition of the frontier. -/
theorem retainUnion {K : Type} (A B : K → Family X)
    (keep : ∀ k, Retain v (A k) (B k)) :
    Retain v (fun p => ∃ k, A k p) (fun p => ∃ k, B k p) := by
  rintro p ⟨k,hk⟩
  obtain ⟨r,hr,t,eq⟩ := keep k p hk
  exact ⟨r,⟨k,hr⟩,t,eq⟩

/-- Lemma 3.2. Let S be a group of old admissible pools. The witness
    equation includes any old pool M, even if M was never sampled.
    The empty M represents the full-group query. U is the extracted sum. -/
theorem extractedExact {S M U R : List X} {j : Nat}
    (lin : Linear v c) (h : Best c mu) (bits : ∀ z, d z ≤ n)
    (adm : Admissible c mu n S) (eq : Same v S (U ++ (M ++ R)))
    (size : U.length ≤ j) :
    let m := (2 * S.length + j) * n + 1
    let base := 2 * (U.length * mu)
    base + (mass (nextCost c d) U - base) % m = mass (nextCost c d) U := by
  have a := lower h U
  have b := (excess lin h eq).2
  have e := upper d n U (fun z _ => bits z)
  have f := Nat.mul_le_mul_right n size
  unfold Admissible at adm
  rw [Nat.mul_add] at adm
  have eq' : mass (nextCost c d) U = 2 * mass c U + mass d U :=
    sumCoordinate 2 c d U
  have bd : mass (nextCost c d) U - 2 * (U.length * mu) <
      (2 * S.length + j) * n + 1 := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  dsimp
  rw [Nat.mod_eq_of_lt bd]
  omega

theorem extractionTest {S M U R : List X} {j delta : Nat}
    (lin : Linear v c) (h : Best c mu) (bits : ∀ z, d z ≤ n)
    (adm : Admissible c mu n S) (eq : Same v S (U ++ (M ++ R)))
    (size : U.length ≤ j) :
    (mass (nextCost c d) U - 2 * (U.length * mu)) %
      ((2 * S.length + j) * n + 1) ≤ U.length * (delta + n) ↔
      Admissible (nextCost c d) (2 * mu + delta) n U := by
  have ex := extractedExact lin h bits adm eq size
  dsimp at ex
  unfold Admissible
  rw [Nat.add_assoc (2*mu), Nat.mul_add U.length (2*mu),
      Nat.mul_left_comm U.length 2 mu]
  omega

/-- Equation (3.2) with residual witness U ++ R for S - M.
    The new extracted aggregate is x :: U. -/
theorem translate {S M U R : List X} (witness : Same v S ((U ++ R) ++ M))
    (old : Covers v M x) (near : Active c mu n x) (good : Admissible c mu n U) :
    Admissible c mu n (x :: U) ∧ Covers v (x :: U) x ∧
    ∃ T, T.length + 1 = R.length + M.length ∧ Same v S ((x :: U) ++ T) := by
  obtain ⟨T,hT⟩ := old
  have hl := hT.1
  rw [List.length_cons] at hl
  refine ⟨?_,⟨U,sameRefl _ _⟩,R ++ T,?_,?_⟩
  · unfold Admissible at *
    unfold Active at near
    rw [mass_cons,List.length_cons,Nat.succ_mul]
    omega
  · rw [List.length_append]; omega
  · apply sameTrans witness
    constructor
    · simp only [List.length_append,List.length_cons]; omega
    · intro i
      rw [mass_append, mass_append, hT.2 i, mass_cons, mass_append, mass_cons, mass_append]
      omega

/-- Translation never identifies two distinct totals. -/
theorem cancelTranslation {U W : List X} (h : Same v (x::U) (x::W)) :
    Same v U W := by
  constructor
  · exact Nat.succ.inj h.1
  · intro i
    have hi := h.2 i
    rw [mass_cons, mass_cons] at hi
    exact Nat.add_left_cancel hi


/- Nonvacuity. An uncompressed renewal is always a legal witness.
   Its purpose is to check the specification. It need not run quickly. -/
theorem rawRenewal (v : I → X → Nat) (L : Family X) (c d : X → Nat) (mu n a : Nat) :
    ∃ out, Rebuild v L c d mu n a out := by
  let B : List X → Family X := fun p r => ∃ x, Eligible v c d mu n a p x ∧ r = [x]
  exact ⟨(fun q => ∃ p, L p ∧ B p q), B, fun _ _ => FirstPass.start, SecondPass.start⟩

theorem nonemptyRun (ds : List (X → Nat)) (ne : ds ≠ [])
    (cols : ∀ d ∈ ds, Linear v d ∧ ∀ z, d z ≤ n)
    (ok : Invariant v c mu n L) : ∃ x, Run v n c mu L ds x := by
  induction ds generalizing c mu L with
  | nil => contradiction
  | cons d ds ih =>
    have hd := cols d (by simp)
    obtain ⟨a,x,s⟩ := hasFirst ok.1 ok.2.1 hd.2 ok.2.2
    by_cases ht : ds = []
    · subst ds
      exact ⟨x, Run.last hd.2 s⟩
    · obtain ⟨B,b⟩ := rawRenewal v L c d mu n a
      obtain ⟨y,hy⟩ := ih ht (fun e he => cols e (by simp [he])) (transition ok hd.1 hd.2 s b)
      exact ⟨y, Run.more hd.1 hd.2 s b hy⟩

/- Relating a run of prefix updates to a single objective on the coordinates. -/
theorem nextDot (v : I → X → Nat) (coords : List I) (w b : I → Nat) :
    nextCost (dot v w coords) (dot v b coords) = dot v (nextCost w b) coords := by
  funext x
  simp only [dot,nextCost,Nat.add_mul,Nat.mul_assoc]
  exact (sumCoordinate 2 (fun i => w i * v i x) (fun i => b i * v i x) coords).symm

theorem foldedDot (v : I → X → Nat) (coords : List I) (bs : List (I → Nat)) (w : I → Nat) :
    (bs.map (fun b => dot v b coords)).foldl nextCost (dot v w coords) =
    dot v (bs.foldl nextCost w) coords := by
  induction bs generalizing w with
  | nil => rfl
  | cons b bs ih => simp only [List.map_cons,List.foldl_cons]; rw [nextDot, ih]

theorem dotZero (v : I → X → Nat) (coords : List I) :
    dot v (fun _ => 0) coords = fun _ => 0 := by
  funext x
  unfold dot
  induction coords with
  | nil => rfl
  | cons i is ih => rw [mass_cons, ih, Nat.zero_mul, Nat.add_zero]

theorem digitBound (v : I → X → Nat) (b : I → Nat) (coords : List I)
    (binary : ∀ i, b i ≤ 1) (x : X) :
    dot v b coords x ≤ mass (fun i => v i x) coords := by
  unfold dot
  induction coords with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    rw [mass_cons,mass_cons]
    have h := Nat.mul_le_mul_right (v i x) (binary i)
    rw [Nat.one_mul] at h
    exact Nat.add_le_add h ih

/-- Every legal run optimizes the linear form whose nonnegative weights
    are encoded by the supplied columns, most significant bit first. -/
theorem optimalDot (coords : List I) (bs : List (I → Nat)) (init : Initial v L)
    (run : Run v n (fun _ => 0) 0 L (bs.map (fun b => dot v b coords)) x) :
    ∀ y, dot v (bs.foldl nextCost (fun _ => 0)) coords x ≤
         dot v (bs.foldl nextCost (fun _ => 0)) coords y := by
  have eq := foldedDot v coords bs (fun _ => 0)
  rw [dotZero] at eq
  have h := optimizer init run
  rw [eq] at h
  exact h

/-- A nonempty family, a bound on the total incidences, and nonempty
    binary columns suffice for existence. A zero objective can be
    represented by one all-zero column. The existential run need not
    be compressed, and this theorem asserts no computational bound. -/
theorem existsRun (v : I → X → Nat) (seed : X) (coords : List I) (bs : List (I → Nat))
    (ne : bs ≠ []) (binary : ∀ b ∈ bs, ∀ i, b i ≤ 1)
    (weight : ∀ x, mass (fun i => v i x) coords ≤ n) :
    ∃ L x, Initial v L ∧ Run v n (fun _ => 0) 0 L (bs.map (fun b => dot v b coords)) x := by
  let L : Family X := fun p => ∃ x, True ∧ p = [x]
  have init : Initial v L := ⟨L,FirstPass.start,SecondPass.start⟩
  have nonempty : bs.map (fun b => dot v b coords) ≠ [] := by simpa using ne
  have cols : ∀ d ∈ bs.map (fun b => dot v b coords), Linear v d ∧ ∀ z, d z ≤ n := by
    intro d hd
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
    exact ⟨linearDot v b coords,fun z => Nat.le_trans (digitBound v b coords (binary b hb) z) (weight z)⟩
  obtain ⟨x,hx⟩ := nonemptyRun _ nonempty cols (initialOK seed init n)
  exact ⟨L,x,init,hx⟩


/- Relating First to the bounded search and self-reduction in section 2. -/

/-- The actual scan only asks about residues smaller than its first hit. -/
theorem boundedScan :
    First v L c d mu n a x ↔
      a ≤ n ∧ Hit v L c d mu n a x ∧
        ∀ b, b < a → ¬ ∃ y, Hit v L c d mu n b y := by
  constructor
  · rintro ⟨ha,hx,least⟩
    refine ⟨ha,hx,?_⟩
    rintro b hb ⟨y,hy⟩
    exact (Nat.not_lt_of_ge (least b y hy)) hb
  · rintro ⟨ha,hx,failed⟩
    refine ⟨ha,hx,?_⟩
    intro b y hy
    exact Nat.le_of_not_lt (fun hb => failed b hb ⟨y,hy⟩)

/-- Feasibility fixes one coordinate at a time. When setting a bit to zero is feasible the
    zero branch is taken. Otherwise the only possible bit is one.
    The leaf requires no oracle reply. -/
inductive FixBits (v : I → X → Nat) : (X → Prop) → List I → List Nat → Prop
  | done {F : X → Prop} : FixBits v F [] []
  | zero {F : X → Prop} {i : I} {is : List I} {bs : List Nat} :
      (∃ x, F x ∧ v i x = 0) →
      FixBits v (fun x => F x ∧ v i x = 0) is bs → FixBits v F (i::is) (0::bs)
  | one {F : X → Prop} {i : I} {is : List I} {bs : List Nat} :
      (¬∃ x, F x ∧ v i x = 0) →
      FixBits v (fun x => F x ∧ v i x = 1) is bs → FixBits v F (i::is) (1::bs)

theorem fixExists (v : I → X → Nat) (F : X → Prop) (coords : List I) :
    ∃ bs, FixBits v F coords bs := by
  induction coords generalizing F with
  | nil => exact ⟨[],FixBits.done⟩
  | cons i is ih =>
    by_cases test : ∃ x, F x ∧ v i x = 0
    · obtain ⟨bs,h⟩ := ih (fun x => F x ∧ v i x = 0)
      exact ⟨0::bs,FixBits.zero test h⟩
    · obtain ⟨bs,h⟩ := ih (fun x => F x ∧ v i x = 1)
      exact ⟨1::bs,FixBits.one test h⟩

theorem fixCorrect {F : X → Prop} {coords : List I} {bs : List Nat}
    (binary : ∀ i x, v i x ≤ 1) (nonempty : ∃ x, F x) (h : FixBits v F coords bs) :
    ∃ x, F x ∧ coords.map (fun i => v i x) = bs := by
  induction h with
  | done => exact ⟨nonempty.choose, nonempty.choose_spec, rfl⟩
  | zero test _ ih =>
    obtain ⟨x,⟨hx,bit⟩,he⟩ := ih test
    exact ⟨x,hx,by simp [bit,he]⟩
  | @one F i is bs test _ ih =>
    obtain ⟨z,hz⟩ := nonempty
    have ne : v i z ≠ 0 := fun eq => test ⟨z,hz,eq⟩
    have bd := binary i z
    obtain ⟨x,⟨hx,bit⟩,he⟩ := ih ⟨z,hz,by omega⟩
    exact ⟨x,hx,by simp [bit,he]⟩

theorem recoverFirst {coords : List I} {bs : List Nat} (binary : ∀ i x, v i x ≤ 1)
    (hp : L p) (hit : ∃ z, Covers v p z ∧ offset c d mu n p z = a)
    (bound : a ≤ n) (earlier : ∀ b, b < a → ¬ ∃ y, Hit v L c d mu n b y)
    (chosen : FixBits v (fun z => Covers v p z ∧ offset c d mu n p z = a) coords bs) :
    ∃ x, First v L c d mu n a x ∧ coords.map (fun i => v i x) = bs := by
  obtain ⟨x,⟨cov,eq⟩,he⟩ := fixCorrect binary hit chosen
  exact ⟨x,boundedScan.mpr ⟨bound,⟨p,hp,cov,eq⟩,earlier⟩,he⟩


/- A tighter connection to the choices made in section 4. -/

/-- At a first-pass child previous group boundaries can be dropped. The
    larger family must contain the genuine extensions and stay in F. -/
theorem loosenFirst {J : Type} {f : J → X → Nat} {A B : Family X}
    {targets : (J → Nat) → Prop} {b : Nat} {F : X → Prop}
    (run : FirstPass v F A) (h : BlockCover f A targets b)
    (extendsAll : ∀ r, BlockOut f A targets b r → B r)
    (eligible : ∀ r, B r → ∀ x ∈ r, F x) : FirstPass v F B := by
  refine FirstPass.step run ?_ eligible
  intro p hp
  obtain ⟨r,hr,t,eq⟩ := blockRetains v h p hp
  exact ⟨r,extendsAll r hr,t,eq⟩

/-- A projection representative can supply all additional terms.
    This choice gives a single legal output for every full parent input. -/
theorem chooseExtensions {J : Type} {f : J → X → Nat} {A : Family X}
    {targets : (J → Nat) → Prop} {b : Nat}
    (cover : BlockCover f A targets b) :
    ∃ send : List X → List (List X), ∀ p, A p →
        (send p).length = b ∧ (∀ q ∈ send p, A q) ∧
          targets (Projects f (p ++ (send p).flatten)) := by
  have ex : ∀ p, ∃ ps : List (List X), A p →
      ps.length = b ∧ (∀ q ∈ ps, A q) ∧ targets (Projects f (p ++ ps.flatten)) := by
    intro p
    by_cases hp : A p
    · obtain ⟨ps,h⟩ := extendBlock cover hp
      exact ⟨ps,fun _ => h⟩
    · exact ⟨[],fun h => False.elim (hp h)⟩
  exact ⟨fun p => (ex p).choose,fun p => (ex p).choose_spec⟩

def Sent (A : Family X) (send : List X → List (List X)) : Family X :=
  fun r => ∃ p, A p ∧ r = p ++ (send p).flatten

/-- The second pass uses just the chosen extension per input. -/
theorem sendOne {A B : Family X} {send : List X → List (List X)}
    (run : SecondPass v A B) (hs : ∀ p, B p → ∀ q ∈ send p, B q) :
    SecondPass v A (Sent B send) := by
  refine SecondPass.step run ?_ ?_
  · intro p hp
    exact ⟨_,⟨p,hp,rfl⟩,(send p).flatten,sameRefl _ _⟩
  · rintro r ⟨p,hp,rfl⟩
    refine ⟨p::send p,List.forall_mem_cons.mpr ⟨hp,hs p hp⟩,?_⟩
    rw [List.flatten_cons]
    exact sameRefl _ _

/-- Equal-length, equal-total outputs are interchangeable. No such rule
    is assumed when only one projection agrees. -/
theorem dedupSecond {A B C : Family X} (run : SecondPass v A B)
    (sub : ∀ p, C p → B p)
    (copies : ∀ p, B p → ∃ q, C q ∧ Same v q p) : SecondPass v A C := by
  refine SecondPass.step run ?_ ?_
  · intro p hp
    obtain ⟨q,hq,eq⟩ := copies p hp
    exact ⟨q,hq,[],by simpa using eq⟩
  · intro r hr
    refine ⟨[r],?_,?_⟩
    · simpa using sub r hr
    · simpa using sameRefl v r

theorem dedupFirst {F : X → Prop} {A B : Family X} (run : FirstPass v F A)
    (sub : ∀ p, B p → A p)
    (copies : ∀ p, A p → ∃ q, B q ∧ Same v q p) : FirstPass v F B := by
  refine FirstPass.step run ?_ (fun p hp => (passOne run).1 p (sub p hp))
  intro p hp
  obtain ⟨q,hq,eq⟩ := copies p hp
  exact ⟨q,hq,[],by simpa using eq⟩


/- Signed costs in a common integer unit, e.g. the reciprocal of the
   product of the denominators. A uniform edge shift adds a constant. -/
def signedDot (v : I → X → Nat) (w : I → Int) (coords : List I) (x : X) :=
  (coords.map (fun i => w i * (v i x : Int))).sum

theorem shiftCost (v : I → X → Nat) (coords : List I) (w : I → Int)
    (u : I → Nat) (k : Int) (shift : ∀ i, (u i : Int) = w i + k) (x : X) :
    (dot v u coords x : Int) =
        signedDot v w coords x + k * (mass (fun i => v i x) coords : Int) := by
  unfold dot signedDot
  induction coords with
  | nil => simp
  | cons i is ih =>
    simp only [mass_cons,List.map_cons,List.sum_cons,Int.natCast_add,Int.natCast_mul,
      shift,ih,Int.add_mul,Int.mul_add]
    omega

/-- Full signed objective on a fixed-cardinality family. The shift
    equality binds the actual binary input to the signed costs. -/
theorem signedOptimal (coords : List I) (bs : List (I → Nat))
    (w : I → Int) (k : Int)
    (shift : ∀ i, ((bs.foldl nextCost (fun _ => 0)) i : Int) = w i + k)
    (fixed : ∀ z, mass (fun i => v i z) coords = n)
    (init : Initial v L)
    (run : Run v n (fun _ => 0) 0 L (bs.map (fun b => dot v b coords)) x) :
    ∀ y, signedDot v w coords x ≤ signedDot v w coords y := by
  intro y
  have h := Int.ofNat_le.mpr (optimalDot coords bs init run y)
  have ex := shiftCost v coords w _ k shift x
  have ey := shiftCost v coords w _ k shift y
  rw [fixed] at ex ey
  omega


/-- Combining sparse instances. X consists of feasible original tours.
    A list of feasible subinstances has been selected. Every such instance
    supplies a local optimum as a hypothesis. At least one
    subinstance contains an original optimum. -/
theorem combineSparse {K : Type} (sub : K → X → Prop)
    (cost : X → Int) (cand : ∀ k, {z // sub k z})
    (preserved : ∃ k z, sub k z ∧ ∀ y, cost z ≤ cost y)
    (localOK : ∀ k (z : {z // sub k z}), cost (cand k).val ≤ cost z.val)
    (best : K) (pick : ∀ k, cost (cand best).val ≤ cost (cand k).val) :
    ∀ y, cost (cand best).val ≤ cost y := by
  obtain ⟨k,z,hz,good⟩ := preserved
  intro y
  exact Int.le_trans (pick k) (Int.le_trans (localOK k ⟨z,hz⟩) (good y))

end ATSP

/- Lean reports all axioms used by these results, including dependencies. -/
#print axioms ATSP.exactOffset
#print axioms ATSP.firstIsOptimal
#print axioms ATSP.eligibleIff
#print axioms ATSP.hasFirst
#print axioms ATSP.fixExists
#print axioms ATSP.recoverFirst
#print axioms ATSP.loosenFirst
#print axioms ATSP.chooseExtensions
#print axioms ATSP.sendOne
#print axioms ATSP.scaleEarlier
#print axioms ATSP.dedupFirst
#print axioms ATSP.dedupSecond
#print axioms ATSP.retainUnion
#print axioms ATSP.transition
#print axioms ATSP.optimizer
#print axioms ATSP.existsRun
#print axioms ATSP.optimalDot
#print axioms ATSP.signedOptimal
#print axioms ATSP.combineSparse
#print axioms ATSP.extractionTest
#print axioms ATSP.translate
#print axioms ATSP.cancelTranslation

