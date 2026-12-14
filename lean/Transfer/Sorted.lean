/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Completion
import Mathlib.Basic.Denumerable

/-!
# Passing to one sort

A sorted relation has a specified sort for each argument. This includes
the graphs of functions. We add a unary predicate for each sort and
write the nonemptiness, disjointness and typing axioms as actual finitary
sentences. No axiom states that every point belongs to a sort.

In a finite reduct, the unused sorts together with all points outside
the sorts form a countably infinite set. In the full language an
isomorphism must account for the cardinality of the latter set alone.
-/

open FirstOrder VaughtChallenge
namespace Transfer.Sorted

structure Signature where
  Idx : Type
  symbol : ℕ → Type
  arg : ∀ {n}, symbol n → Fin n → Idx
  ht : Idx → ℕ
  stage : ∀ {n}, symbol n → ℕ
  covers : ∀ {n} (r : symbol n) (i : Fin n), ht (arg r i) ≤ stage r

namespace Signature
variable (S : Signature)

def lang : Language.{0,0} := ⟨fun _ => Empty, fun n => { _i : S.Idx // n = 1 } ⊕ S.symbol n⟩

instance : S.lang.IsRelational := fun _ => (inferInstance : IsEmpty Empty)

theorem countable [Countable S.Idx] [∀ n, Countable (S.symbol n)] :
    Countable S.lang.Symbols := by
  change Countable ((Σ _ : ℕ, Empty) ⊕ (Σ n : ℕ, { _i : S.Idx // n = 1 } ⊕ S.symbol n))
  infer_instance

def level : S.lang.Symbols → ℕ
  | .inl ⟨_, f⟩ => nomatch f
  | .inr ⟨_, .inl i⟩ => S.ht i.val
  | .inr ⟨_, .inr r⟩ => S.stage r

abbrev Str := S.lang.Structure ℕ

def member (M : S.Str) (i : S.Idx) (x : ℕ) : Prop :=
  @Language.Structure.RelMap S.lang ℕ M 1 (.inl ⟨i,rfl⟩) (fun _ => x)

def holds (M : S.Str) {n} (r : S.symbol n) (xs : Fin n → ℕ) : Prop :=
  @Language.Structure.RelMap S.lang ℕ M n (.inr r) xs

abbrev Carrier (M : S.Str) (i : S.Idx) := { x : ℕ // S.member M i x }

structure Typed (M : S.Str) : Prop where
  present : ∀ i, ∃ x, S.member M i x
  unique : ∀ {i j x}, S.member M i x → S.member M j x → i = j
  support : ∀ {n} (r : S.symbol n) (x : Fin n → ℕ), S.holds M r x →
    ∀ j, S.member M (S.arg r j) (x j)

def tag {n} (i : S.Idx) (j : Fin n) : S.lang.BoundedFormula Empty n :=
  .rel (.inl ⟨i,rfl⟩ : S.lang.Relations 1) (fun _ => .var (.inr j))

def present (i : S.Idx) : S.lang.Sentence := (S.tag i (0 : Fin 1)).exs

def separate (i j : S.Idx) : S.lang.Sentence :=
  ((S.tag i (0 : Fin 1)).imp (S.tag j 0).not).alls

def typedArg {n} (r : S.symbol n) (j : Fin n) : S.lang.Sentence :=
  let atom : S.lang.BoundedFormula Empty n :=
    .rel (.inr r : S.lang.Relations n) (fun i => .var (.inr i))
  (atom.imp (S.tag (S.arg r j) j)).alls

def axioms : S.lang.Theory := {φ |
  (∃ i, φ = S.present i) ∨ (∃ i j, i ≠ j ∧ φ = S.separate i j) ∨
  ∃ n, ∃ r : S.symbol n, ∃ j, φ = S.typedArg r j}

theorem typed_iff (M : S.Str) : @Language.Theory.Model S.lang ℕ M S.axioms ↔ S.Typed M := by
  let : S.lang.Structure ℕ := M
  have p (i) : (S.present i).Realize ℕ ↔ ∃ x, S.member M i x := by
    rw [present,Language.Sentence.Realize,Language.BoundedFormula.realize_exs]
    exact ⟨fun ⟨v,h⟩ => ⟨v 0,h⟩,fun ⟨x,h⟩ => ⟨fun _ => x,h⟩⟩
  have d (i j) : (S.separate i j).Realize ℕ ↔
      ∀ x, S.member M i x → ¬ S.member M j x := by
    rw [separate,Language.Sentence.Realize,Language.BoundedFormula.realize_alls]
    exact ⟨fun h x => h (fun _ => x),fun h v => h (v 0)⟩
  have a {n} (r : S.symbol n) (j) : (S.typedArg r j).Realize ℕ ↔
      ∀ x, S.holds M r x → S.member M (S.arg r j) (x j) := by
    unfold typedArg
    rw [Language.Sentence.Realize,Language.BoundedFormula.realize_alls]
    rfl
  constructor
  · intro h
    refine ⟨fun i => (p i).mp (h.realize_of_mem _ (.inl ⟨i,rfl⟩)),?_,?_⟩
    · intro i j x hx hy
      by_contra ne
      exact (d i j).mp (h.realize_of_mem _ (.inr (.inl ⟨i,j,ne,rfl⟩))) x hx hy
    · intro n r x hx j
      exact (a r j).mp (h.realize_of_mem _ (.inr (.inr ⟨n,r,j,rfl⟩))) x hx
  · intro h
    constructor
    rintro φ (⟨i,rfl⟩|⟨i,j,ne,rfl⟩|⟨n,r,j,rfl⟩)
    · exact (p i).mpr (h.present i)
    · exact (d i j).mpr (fun _ hx hy => ne (h.unique hx hy))
    · exact (a r j).mpr (fun x hx => h.support r x hx j)

/-- The complement of the retained sorts, including any genuinely
untyped points. The cut can also retain every sort. -/
abbrev Outside (M : S.Str) (cut : S.Idx → Prop) :=
  { x : ℕ // ¬ ∃ i, cut i ∧ S.member M i x }

abbrev Fibres (M N : S.Str) (cut : S.Idx → Prop) :=
  ∀ i, cut i → S.Carrier M i ≃ S.Carrier N i

variable {S} {M N : S.Str} {cut : S.Idx → Prop}

private noncomputable def glue (f : S.Fibres M N cut) (g : S.Outside M cut ≃ S.Outside N cut)
    (x : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, cut i ∧ S.member M i x then
    (f h.choose h.choose_spec.1 ⟨x,h.choose_spec.2⟩).val else (g ⟨x,h⟩).val

private theorem glue_in (hM : S.Typed M) (f : S.Fibres M N cut)
    (g : S.Outside M cut ≃ S.Outside N cut) (i) (hi : cut i) (x : S.Carrier M i) :
    glue f g x.val = (f i hi x).val := by
  have h : ∃ j, cut j ∧ S.member M j x.val := ⟨i,hi,x.property⟩
  rw [glue,dite_eq_left h]
  have aux (j) (hj : cut j) (hy : S.member M j x.val) :
      (f j hj ⟨x.val,hy⟩).val = (f i hi x).val := by
    obtain rfl := hM.unique hy x.property
    rfl
  exact aux h.choose h.choose_spec.1 h.choose_spec.2

private theorem glue_out (f : S.Fibres M N cut) (g : S.Outside M cut ≃ S.Outside N cut)
    (x : S.Outside M cut) : glue f g x.val = (g x).val := by
  rw [glue,dite_eq_right x.property]

private theorem glue_inv (hM : S.Typed M) (hN : S.Typed N) (f : S.Fibres M N cut)
    (g : S.Outside M cut ≃ S.Outside N cut) (x : ℕ) :
    glue (fun i hi => (f i hi).symm) g.symm (glue f g x) = x := by
  by_cases h : ∃ i, cut i ∧ S.member M i x
  · obtain ⟨i,hi,hx⟩ := h
    rw [glue_in hM f g i hi ⟨x,hx⟩,glue_in hN _ _ i hi,(f i hi).symm_apply_apply]
  · rw [glue_out f g ⟨x,h⟩,glue_out,g.symm_apply_apply]

noncomputable def combine (hM : S.Typed M) (hN : S.Typed N) (f : S.Fibres M N cut)
    (g : S.Outside M cut ≃ S.Outside N cut) : ℕ ≃ ℕ :=
  ⟨glue f g,glue (fun i hi => (f i hi).symm) g.symm,
    glue_inv hM hN f g,glue_inv hN hM (fun i hi => (f i hi).symm) g.symm⟩

theorem combine_in (hM : S.Typed M) (hN : S.Typed N) (f : S.Fibres M N cut)
    (g : S.Outside M cut ≃ S.Outside N cut) (i) (hi : cut i) (x : S.Carrier M i) :
    combine hM hN f g x.val = (f i hi x).val := glue_in hM _ _ i hi x

theorem combine_mem (hM : S.Typed M) (hN : S.Typed N) (f : S.Fibres M N cut)
    (g : S.Outside M cut ≃ S.Outside N cut) (i) (hi : cut i) (x : ℕ) :
    S.member M i x ↔ S.member N i (combine hM hN f g x) := by
  constructor
  · intro hx
    rw [combine_in hM hN f g i hi ⟨x,hx⟩]
    exact (f i hi ⟨x,hx⟩).property
  · intro hy
    let y : S.Carrier N i := ⟨_,hy⟩
    obtain ⟨z,hz⟩ := (f i hi).surjective y
    have eq : z.val = x := (combine hM hN f g).injective
      ((combine_in hM hN f g i hi z).trans (congrArg Subtype.val hz))
    exact eq ▸ z.property


/-- The many-sorted condition only quantifies over tuples in the correct sorts. -/
def Respects (f : S.Fibres M N cut) {n} (r : S.symbol n)
    (covered : ∀ j, cut (S.arg r j)) : Prop :=
  ∀ x : ∀ j, S.Carrier M (S.arg r j),
    S.holds M r (fun j => (x j).val) ↔
    S.holds N r (fun j => (f _ (covered j) (x j)).val)

theorem combine_rel (hM : S.Typed M) (hN : S.Typed N) (f : S.Fibres M N cut)
    (g : S.Outside M cut ≃ S.Outside N cut) {n} (r : S.symbol n)
    (covered : ∀ j, cut (S.arg r j)) (h : Respects f r covered) (x : Fin n → ℕ) :
    S.holds M r x ↔ S.holds N r (combine hM hN f g ∘ x) := by
  by_cases ok : ∀ j, S.member M (S.arg r j) (x j)
  · let a : ∀ j, S.Carrier M (S.arg r j) := fun j => ⟨x j,ok j⟩
    have eq : combine hM hN f g ∘ x = fun j => (f _ (covered j) (a j)).val :=
      funext fun j => combine_in hM hN f g _ (covered j) (a j)
    rw [eq]
    exact h a
  · constructor
    · exact fun hx => (ok (hM.support r x hx)).elim
    · intro hy
      exact (ok (fun j => (combine_mem hM hN f g _ (covered j) _).mpr
        (hN.support r _ hy j))).elim

private theorem unary (i : S.Idx) (x : Fin 1 → ℕ) :
    @Language.Structure.RelMap S.lang ℕ M 1 (.inl ⟨i,rfl⟩) x ↔ S.member M i (x 0) := by
  have eq : x = fun _ => x 0 := funext fun j => congrArg x (Subsingleton.elim j 0)
  exact iff_of_eq (congrArg (@Language.Structure.RelMap S.lang ℕ M 1 (.inl ⟨i,rfl⟩)) eq)

variable (S) in
def Unbounded := ∀ k : ℕ, ∃ i, k < S.ht i

variable (S) in
def Retain (k : ℕ) (i : S.Idx) := S.ht i ≤ k

theorem infinite_outside (hu : S.Unbounded) (hM : S.Typed M) (k : ℕ) :
    Infinite (S.Outside M (S.Retain k)) := by
  let i : ℕ → S.Idx := Nat.rec (hu k).choose (fun _ j => (hu (S.ht j)).choose)
  have step : ∀ n, S.ht (i n) < S.ht (i (n+1)) := fun n => (hu (S.ht (i n))).choose_spec
  have late : ∀ n, k < S.ht (i n) := by
    intro n
    induction n with
    | zero => exact (hu k).choose_spec
    | succ n ih => exact lt_trans ih (step n)
  let a := fun n => (hM.present (i n)).choose
  have ha (n) : S.member M (i n) (a n) := (hM.present (i n)).choose_spec
  have unused (n) : ¬ ∃ j, S.Retain k j ∧ S.member M j (a n) := by
    rintro ⟨j,hj,hx⟩
    obtain rfl := hM.unique hx (ha n)
    exact (not_le_of_gt (late n)) hj
  let f : ℕ → S.Outside M (S.Retain k) := fun n => ⟨a n,unused n⟩
  apply Infinite.of_injective f
  intro n m eq
  have e : a n = a m := congrArg Subtype.val eq
  have hh : i n = i m := hM.unique (e ▸ ha n : S.member M (i n) (a m)) (ha m)
  exact (strictMono_nat_of_lt_succ (f := fun j => S.ht (i j)) step).injective
    (congrArg S.ht hh)

variable (S) in
def Prefix (M N : S.Str) (k : ℕ) : Prop :=
  ∃ f : S.Fibres M N (S.Retain k), ∀ {n} (r : S.symbol n) (hr : S.stage r ≤ k),
    Respects f r (fun j => le_trans (S.covers r j) hr)

theorem match_of_prefix (hu : S.Unbounded) (hM : S.Typed M) (hN : S.Typed N)
    (k : ℕ) (h : S.Prefix M N k) : ∃ e, Match S.level k M N e := by
  obtain ⟨f,hf⟩ := h
  have im := infinite_outside hu hM k
  have in' := infinite_outside hu hN k
  obtain ⟨g⟩ := (inferInstance : Nonempty (S.Outside M (S.Retain k) ≃
    S.Outside N (S.Retain k)))
  refine ⟨combine hM hN f g,⟨?_,?_⟩⟩
  · intro n a
    exact nomatch a
  · intro n r hr x
    rcases r with ⟨i,hi⟩|r
    · subst n
      rw [unary, unary]
      exact combine_mem hM hN f g i hr (x 0)
    · exact combine_rel hM hN f g r _ (hf r hr) x

/-- On adding arbitrary sorted axioms, a finite matching of just the
retained sorts is enough for the completeness conclusion. -/
theorem complete [Countable S.Idx] [∀ n, Countable (S.symbol n)]
    (hu : S.Unbounded) {T : S.lang.Theory} (ht : S.axioms ⊆ T)
    (hm : ∀ M N : NatModel T, ∀ k, S.Prefix M.val N.val k)
    (many : Uncountable (IsoClasses T)) (thin : ¬ HasPerfectSet T) :
    CompleteCounterexample := by
  have hc := S.countable
  have ht' (M : NatModel T) : S.Typed M.val := by
    let : S.lang.Structure ℕ := M.val
    exact (S.typed_iff M.val).mp ⟨fun φ h => M.property.realize_of_mem φ (ht h)⟩
  exact completion (level := S.level)
    (fun M N k => match_of_prefix hu (ht' M) (ht' N) k (hm M N k)) many thin


/-- Over the full signature the additional invariant is the cardinality
of the complement of the union of all the named sorts. -/
theorem iso_iff (hM : S.Typed M) (hN : S.Typed N) :
    Nonempty (@Language.Equiv S.lang ℕ ℕ M N) ↔
      Nonempty (S.Outside M (fun _ => True) ≃ S.Outside N (fun _ => True)) ∧
      ∃ f : S.Fibres M N (fun _ => True), ∀ {n} (r : S.symbol n),
        Respects f r (fun _ => trivial) := by
  constructor
  · rintro ⟨e⟩
    let d := @Language.Equiv.toEquiv S.lang ℕ ℕ M N e
    have hm (i) (x) : S.member M i x ↔ S.member N i (d x) :=
      (@Language.Equiv.map_rel' S.lang ℕ ℕ M N e 1 (.inl ⟨i,rfl⟩) (fun _ => x)).symm
    refine ⟨⟨d.subtypeEquiv ?_⟩,fun i _ => d.subtypeEquiv (hm i),?_⟩
    · intro x
      exact not_congr (exists_congr fun i => and_congr Iff.rfl (hm i x))
    · intro n r xs
      exact (@Language.Equiv.map_rel' S.lang ℕ ℕ M N e n (.inr r) (fun i => (xs i).val)).symm
  · rintro ⟨⟨g⟩,f,hf⟩
    refine ⟨@Language.Equiv.mk S.lang ℕ ℕ M N (combine hM hN f g) ?_ ?_⟩
    · intro n a
      exact nomatch a
    · intro n r x
      rcases r with ⟨i,hi⟩|r
      · subst n
        rw [unary,unary]
        exact (combine_mem hM hN f g i trivial (x 0)).symm
      · exact (combine_rel hM hN f g r _ (hf r) x).symm

/-- The possible sizes of the complement form a countable family.
A finite cardinal is represented by itself, with a separate code for infinity. -/
abbrev Size := Option ℕ

def Size.rep : Size → Type
  | none => ℕ
  | some n => Fin n

theorem size_exists (A : Type) [Countable A] : ∃ c : Size, Nonempty (A ≃ c.rep) := by
  cases finite_or_infinite A with
  | inl h =>
    let := Fintype.ofFinite A
    exact ⟨some (Fintype.card A),⟨Fintype.equivFin A⟩⟩
  | inr h => exact ⟨none,(inferInstance : Nonempty (A ≃ ℕ))⟩

variable (S) in
/-- A many-sorted structure with relation symbols of prescribed argument sorts. -/
structure Data where
  D : S.Idx → Type
  nonempty : ∀ i, Nonempty (D i)
  small : ∀ i, Countable (D i)
  rel : ∀ {n} (r : S.symbol n), (∀ j, D (S.arg r j)) → Prop

namespace Data

variable (P : S.Data) {J : Type}

abbrev Universe (J : Type) := (Σ i, P.D i) ⊕ J

theorem number [Countable S.Idx] [Countable J] (hu : S.Unbounded) :
    Nonempty (P.Universe J ≃ ℕ) := by
  have small := P.small
  let i : ℕ → S.Idx := Nat.rec (hu 0).choose (fun _ j => (hu (S.ht j)).choose)
  have step : ∀ n, S.ht (i n) < S.ht (i (n+1)) := fun n => (hu (S.ht (i n))).choose_spec
  let f : ℕ → P.Universe J := fun n => .inl ⟨i n,Classical.choice (P.nonempty _)⟩
  have inf : Infinite (P.Universe J) := by
    apply Infinite.of_injective f
    intro n m h
    exact (strictMono_nat_of_lt_succ (f := fun j => S.ht (i j)) step).injective
      (congrArg S.ht (congrArg Sigma.fst (Sum.inl.inj h)))
  unfold Universe at *
  infer_instance

variable (e : P.Universe J ≃ ℕ)

/-- Image of the i-th summand in a numbering of the disjoint union. -/
def put (i : S.Idx) (a : P.D i) : ℕ := e (.inl ⟨i,a⟩)

theorem injective (i : S.Idx) : Function.Injective (P.put e i) := by
  intro x y eq
  have h : (⟨i,x⟩ : Σ j, P.D j) = ⟨i,y⟩ := Sum.inl.inj (e.injective eq)
  cases h
  rfl

/-- The one-sorted structure from a numbering, with no relations on
extra points. A nullary relation has its original truth value. -/
@[instance_reducible]
def code : S.Str where
  funMap := fun a => nomatch a
  RelMap := fun {_n} r x =>
    match r with
    | .inl i => ∃ a : P.D i.val, ∀ j, P.put e _ a = x j
    | .inr u => ∃ xs : ∀ j, P.D (S.arg u j), P.rel u xs ∧ ∀ j, P.put e _ (xs j) = x j

theorem mem_iff (i : S.Idx) (x : ℕ) :
    S.member (P.code e) i x ↔ ∃ a : P.D i, P.put e i a = x :=
  ⟨fun ⟨a,h⟩ => ⟨a,h 0⟩,fun ⟨a,h⟩ => ⟨a,fun _ => h⟩⟩

theorem typed : S.Typed (P.code e) := by
  constructor
  · intro i
    obtain ⟨a⟩ := P.nonempty i
    exact ⟨_,(P.mem_iff e i _).mpr ⟨a,rfl⟩⟩
  · intro i j x h g
    obtain ⟨a,rfl⟩ := (P.mem_iff e i x).mp h
    obtain ⟨b,eq⟩ := (P.mem_iff e j _).mp g
    exact congrArg Sigma.fst (Sum.inl.inj (e.injective eq.symm))
  · intro n r x h j
    obtain ⟨v,_,hv⟩ := h
    exact (P.mem_iff e _ _).mpr ⟨v j,hv j⟩

theorem model : @Language.Theory.Model S.lang ℕ (P.code e) S.axioms :=
  (S.typed_iff _).mpr (P.typed e)

theorem read {n} (r : S.symbol n) (xs : ∀ j, P.D (S.arg r j)) :
    S.holds (P.code e) r (fun j => P.put e _ (xs j)) ↔ P.rel r xs := by
  constructor
  · rintro ⟨v,hv,he⟩
    have eq : v = xs := funext fun j => P.injective e _ (he j)
    exact eq ▸ hv
  · exact fun h => ⟨xs,h,fun _ => rfl⟩

/-- The points lying in no sort are precisely the extra summand. -/
theorem outside : Nonempty (J ≃ S.Outside (P.code e) (fun _ => True)) := by
  let f : J → S.Outside (P.code e) (fun _ => True) := fun x => ⟨e (.inr x), by
    rintro ⟨i,_,h⟩
    obtain ⟨a,ha⟩ := (P.mem_iff e i _).mp h
    cases e.injective ha⟩
  refine ⟨Equiv.ofBijective f ⟨fun _ _ h =>
    Sum.inr.inj (e.injective (congrArg Subtype.val h)),?_⟩⟩
  rintro ⟨x,hx⟩
  obtain ⟨⟨i,a⟩|a,rfl⟩ := e.surjective x
  · exact (hx ⟨i,trivial,(P.mem_iff e i _).mpr ⟨a,rfl⟩⟩).elim
  · exact ⟨a,rfl⟩


/-- The i-th original carrier maps bijectively onto the interpretation
of its sort predicate. -/
noncomputable def identification (i : S.Idx) : P.D i ≃ S.Carrier (P.code e) i := by
  let f : P.D i → S.Carrier (P.code e) i := fun a =>
    ⟨P.put e i a,(P.mem_iff e i _).mpr ⟨a,rfl⟩⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => P.injective e i (congrArg Subtype.val h),?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨a,rfl⟩ := (P.mem_iff e i x).mp hx
  exact ⟨a,rfl⟩

/-- The finite matching condition can be checked directly on the original
sorted structures. The extra summands may be different, even in size. -/
theorem prefix_of_sorted {J' : Type} (Q : S.Data) (e' : Q.Universe J' ≃ ℕ) (k : ℕ)
    (f : ∀ i, S.ht i ≤ k → P.D i ≃ Q.D i)
    (rel : ∀ {n} (r : S.symbol n) (hr : S.stage r ≤ k)
      (xs : ∀ j, P.D (S.arg r j)), P.rel r xs ↔
        Q.rel r (fun j => f _ (le_trans (S.covers r j) hr) (xs j))) :
    S.Prefix (P.code e) (Q.code e') k := by
  let g : S.Fibres (P.code e) (Q.code e') (S.Retain k) :=
    fun i hi => (P.identification e i).symm.trans
      ((f i hi).trans (Q.identification e' i))
  refine ⟨g,?_⟩
  intro n r hr x
  let a := fun j => (P.identification e (S.arg r j)).symm (x j)
  let b := fun j => f _ (le_trans (S.covers r j) hr) (a j)
  have left : (fun j => (x j).val) = fun j => P.put e _ (a j) := by
    funext j
    exact congrArg Subtype.val ((P.identification e _).apply_symm_apply (x j)).symm
  rw [left]
  exact (P.read e r a).trans ((rel r hr a).trans (Q.read e' r b).symm)

end Data

/-- Decoding the named subdomains of a model of the typing axioms. -/
def decode (hM : S.Typed M) : S.Data where
  D := S.Carrier M
  nonempty := fun i => by
    obtain ⟨a,ha⟩ := hM.present i
    exact ⟨⟨a,ha⟩⟩
  small := fun _ => inferInstance
  rel := fun r x => S.holds M r (fun i => (x i).val)

/-- Any typed structure can be reconstructed with exactly its original
numbering and tables, by adjoining its untyped complement. -/
theorem reconstruct (hM : S.Typed M) :
    ∃ e : (decode hM).Universe (S.Outside M (fun _ => True)) ≃ ℕ,
      (decode hM).code e = M := by
  let f : (decode hM).Universe (S.Outside M (fun _ => True)) → ℕ :=
    Sum.elim (fun p : Σ i, S.Carrier M i => p.2.val) Subtype.val
  have bij : Function.Bijective f := by
    constructor
    · rintro (⟨i,a⟩|x) (⟨j,b⟩|y) eq
      · change (a : S.Carrier M i).val = (b : S.Carrier M j).val at eq
        have e : i = j := hM.unique (x := b.val) (eq ▸ a.property) b.property
        subst j
        obtain rfl : a = b := Subtype.ext eq
        rfl
      · change (a : S.Carrier M i).val = y.val at eq
        exact (y.property ⟨i,trivial,eq ▸ a.property⟩).elim
      · change x.val = (b : S.Carrier M j).val at eq
        exact (x.property ⟨j,trivial,eq.symm ▸ b.property⟩).elim
      · obtain rfl : x = y := Subtype.ext eq
        rfl
    · intro x
      by_cases h : ∃ i, True ∧ S.member M i x
      · obtain ⟨i,_,hx⟩ := h
        exact ⟨.inl ⟨i,⟨x,hx⟩⟩,rfl⟩
      · exact ⟨.inr ⟨x,h⟩,rfl⟩
  let e := Equiv.ofBijective f bij
  refine ⟨e,?_⟩
  apply Language.Structure.ext
  · funext n a
    exact nomatch a
  · funext n r x
    apply propext
    rcases r with ⟨i,hi⟩|r
    · subst n
      rw [unary,unary,(decode hM).mem_iff]
      constructor
      · rintro ⟨a,ha⟩
        change (a : S.Carrier M i).val = x 0 at ha
        exact ha ▸ a.property
      · exact fun hx => ⟨⟨x 0,hx⟩,rfl⟩
    · change S.holds ((decode hM).code e) r x ↔ S.holds M r x
      constructor
      · rintro ⟨v,hv,he⟩
        have eq : (fun j => (v j : S.Carrier M (S.arg r j)).val) = x := funext he
        rw [← eq]
        exact hv
      · intro hx
        exact ⟨fun j => ⟨x j,hM.support r x hx j⟩,hx,fun _ => rfl⟩

end Signature
end Transfer.Sorted

#print axioms Transfer.Sorted.Signature.complete
#print axioms Transfer.Sorted.Signature.iso_iff
#print axioms Transfer.Sorted.Signature.Data.prefix_of_sorted
#print axioms Transfer.Sorted.Signature.reconstruct


