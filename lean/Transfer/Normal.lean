/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sigma

/-!
# The relational normal form

A formula in context `n` has variables in `Fin n`. Quantification binds
variable zero. Negation and countable conjunction suffice for the Boolean
operations. An assignment to zero variables allows nullary predicates.

The language extension has a separate predicate for each distinct subformula
in its context. Its axioms are specified by `Rule`, with the two clauses of
the existential rule separated. All rules except the witness requests are
universal closures of quantifier-free conditions. A request uses just two
named atoms. The underlying carrier must be nonempty.

This file uses a standalone syntax for relational infinitary formulas.
-/

namespace Transfer.Normal

universe u v
variable {R : ℕ → Type u} {A : Type v} {B : Type v} {n k : ℕ}

/-- Interpretations of a relational vocabulary, including nullary symbols. -/
abbrev Table (R : ℕ → Type u) (A : Type v) :=
  (n : ℕ) → R n → (Fin n → A) → Prop

/-- Infinitary relational formulas in a fixed finite context. -/
inductive Formula (R : ℕ → Type u) : ℕ → Type u
  | eq {n : ℕ} (i j : Fin n) : Formula R n
  | rel {n k : ℕ} (r : R k) (t : Fin k → Fin n) : Formula R n
  | neg {n : ℕ} (p : Formula R n) : Formula R n
  | conj {n : ℕ} (p : ℕ → Formula R n) : Formula R n
  | ex {n : ℕ} (p : Formula R (n+1)) : Formula R n

namespace Formula

def eval (M : Table R A) : ∀ {n}, Formula R n → (Fin n → A) → Prop
  | _, .eq i j, x => x i = x j
  | _, .rel r t, x => M _ r (x ∘ t)
  | _, .neg p, x => ¬ eval M p x
  | _, .conj p, x => ∀ i, eval M (p i) x
  | _, .ex p, x => ∃ a : A, eval M p (Fin.cons a x)

def sub : ∀ {n}, Formula R n → Set (Σ k, Formula R k)
  | n, .eq i j => {⟨n, .eq i j⟩}
  | n, .rel r t => {⟨n, .rel r t⟩}
  | n, .neg p => insert ⟨n, .neg p⟩ (sub p)
  | n, .conj p => insert ⟨n, .conj p⟩ (⋃ i, sub (p i))
  | n, .ex p => insert ⟨n, .ex p⟩ (sub p)

theorem self_mem (p : Formula R n) : (⟨n, p⟩ : Σ k, Formula R k) ∈ p.sub := by
  cases p <;> simp [sub]

theorem countable_sub (p : Formula R n) : p.sub.Countable := by
  induction p with
  | eq => exact Set.countable_singleton _
  | rel => exact Set.countable_singleton _
  | neg _ ih => exact ih.insert _
  | ex _ ih => exact ih.insert _
  | conj _ ih => exact (Set.countable_iUnion ih).insert _

theorem eval_measurable [Countable A] (p : Formula R n) (x : Fin n → A) :
    Measurable fun M : Table R A => p.eval M x := by
  induction p with
  | eq => exact measurable_const
  | rel r t =>
    exact (measurable_pi_apply (x ∘ t)).comp ((measurable_pi_apply r).comp (measurable_pi_apply _))
  | neg _ ih => exact ih x |>.not
  | conj _ ih => exact Measurable.forall fun i => ih i x
  | ex _ ih => exact Measurable.exists fun a => ih (Fin.cons a x)

end Formula

def Preserves (M : Table R A) (N : Table R B) (e : A ≃ B) : Prop :=
  ∀ n (r : R n) (x : Fin n → A), M n r x ↔ N n r (e ∘ x)

theorem Formula.eval_equiv {M : Table R A} {N : Table R B} {e : A ≃ B}
    (h : Preserves M N e) (p : Formula R n) (x : Fin n → A) :
    p.eval M x ↔ p.eval N (e ∘ x) := by
  induction p with
  | eq i j => exact e.injective.eq_iff.symm
  | rel r t => exact h _ r (x ∘ t)
  | neg _ ih => exact not_congr (ih x)
  | conj _ ih => exact forall_congr' fun i => ih i x
  | ex p ih =>
    simp only [Formula.eval]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨e a, by simpa only [Fin.comp_cons] using (ih (Fin.cons a x)).mp ha⟩
    · rintro ⟨b, hb⟩
      obtain ⟨a, rfl⟩ := e.surjective b
      exact ⟨a, (ih (Fin.cons a x)).mpr (by simpa only [Fin.comp_cons] using hb)⟩

variable (σ : Formula R 0)

/-- Inclusion of subformula sets makes the immediate subformula names available. -/
abbrev Name (n : ℕ) := { p : Formula R n // p.sub ⊆ σ.sub }

instance names_countable : Countable (Σ n, Name σ n) := by
  let f : (Σ n, Name σ n) → σ.sub :=
    fun ⟨n, p⟩ => ⟨⟨n, p.val⟩, p.property p.val.self_mem⟩
  have := σ.countable_sub.to_subtype
  apply Function.Injective.countable (f := f)
  rintro ⟨i, ⟨p, hp⟩⟩ ⟨j, ⟨q, hq⟩⟩ h
  have h' : (⟨i, p⟩ : Σ k, Formula R k) = ⟨j, q⟩ := congrArg Subtype.val h
  cases h'
  rfl

instance names_countable_at (n : ℕ) : Countable (Name σ n) :=
  Function.Injective.countable (f := (Sigma.mk n : Name σ n → Σ k, Name σ k)) (by
    intro p q h
    exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq)

/-- Right sides for the universal rules and the paired existential rules.
The only infinitary operation in the universal matrices is countable conjunction.
The `witness` constructor takes a relation symbol, not a formula. -/
inductive Rule (R N : ℕ → Type u) (n : ℕ) : Type u
  | eq (i j : Fin n)
  | rel {k : ℕ} (r : R k) (t : Fin k → Fin n)
  | neg (p : N n)
  | conj (p : ℕ → N n)
  | witness (p : N (n+1))

variable {N : ℕ → Type u}

/-- At each tuple x the witness rule includes the universal implication
`P_body(y,x) → P(x)` for every y and the finitary request
`∃ y, P(x) → P_body(y,x)`. -/
def Rule.Holds (M : Table R A) (E : Table N A) (P : N n) (x : Fin n → A) :
    Rule R N n → Prop
  | .eq i j => E n P x ↔ x i = x j
  | .rel r t => E n P x ↔ M _ r (x ∘ t)
  | .neg p => E n P x ↔ ¬ E n p x
  | .conj p => E n P x ↔ ∀ i, E n (p i) x
  | .witness p =>
      (∀ a, E _ p (Fin.cons a x) → E n P x) ∧
      ∃ a, E n P x → E _ p (Fin.cons a x)

theorem Rule.witness_iff [Nonempty A] (M : Table R A) (E : Table N A)
    (P : N n) (x : Fin n → A) (p : N (n+1)) :
    (Rule.witness p).Holds M E P x ↔ (E n P x ↔ ∃ a, E _ p (Fin.cons a x)) := by
  constructor
  · rintro ⟨h, a, ha⟩
    exact ⟨fun hP => ⟨a, ha hP⟩, fun ⟨b, hb⟩ => h b hb⟩
  · intro h
    refine ⟨fun a ha => h.mpr ⟨a, ha⟩, ?_⟩
    by_cases hP : E n P x
    · obtain ⟨a, ha⟩ := h.mp hP
      exact ⟨a, fun _ => ha⟩
    · obtain ⟨a⟩ := ‹Nonempty A›
      exact ⟨a, fun h' => (hP h').elim⟩

/-- One local rule for each named formula. All the right sides mention
only atoms. There is no recursive call in the compiler. -/
def rule : ∀ {n}, Name σ n → Rule R (Name σ) n
  | _, ⟨.eq i j, _⟩ => .eq i j
  | _, ⟨.rel r t, _⟩ => .rel r t
  | _, ⟨.neg p, h⟩ => .neg ⟨p, (Set.subset_insert _ _).trans h⟩
  | _, ⟨.conj p, h⟩ => .conj fun i =>
      ⟨p i, (Set.subset_iUnion (fun j => (p j).sub) i).trans ((Set.subset_insert _ _).trans h)⟩
  | _, ⟨.ex p, h⟩ => .witness ⟨p, (Set.subset_insert _ _).trans h⟩

def SatisfiesRules (M : Table R A) (E : Table (Name σ) A) : Prop :=
  ∀ n (P : Name σ n) x, (rule σ P).Holds M E P x

def IsExpansion (M : Table R A) (E : Table (Name σ) A) : Prop :=
  SatisfiesRules σ M E ∧ E 0 ⟨σ, Set.Subset.rfl⟩ Fin.elim0

def expand (M : Table R A) : Table (Name σ) A :=
  fun _ P x => P.val.eval M x

theorem expand_satisfies [Nonempty A] (M : Table R A) :
    SatisfiesRules σ M (expand σ M) := by
  rintro n ⟨p, h⟩ x
  cases p with
  | ex p =>
    rw [rule, Rule.witness_iff]
    rfl
  | _ => rfl

theorem rules_unique [Nonempty A] (M : Table R A) (E : Table (Name σ) A)
    (h : SatisfiesRules σ M E) : E = expand σ M := by
  funext n ⟨p, hp⟩ x
  apply propext
  change E _ ⟨p, hp⟩ x ↔ p.eval M x
  induction p with
  | eq => exact h _ ⟨_, hp⟩ x
  | rel => exact h _ ⟨_, hp⟩ x
  | neg p ih =>
    let h' : p.sub ⊆ σ.sub := (Set.subset_insert _ _).trans hp
    exact Iff.trans (h _ ⟨_, hp⟩ x) (not_congr (ih h' x))
  | conj p ih =>
    have h' (i) : (p i).sub ⊆ σ.sub :=
      (Set.subset_iUnion (fun j => (p j).sub) i).trans ((Set.subset_insert _ _).trans hp)
    exact Iff.trans (h _ ⟨_, hp⟩ x) (forall_congr' fun i => ih i (h' i) x)
  | ex p ih =>
    let h' : p.sub ⊆ σ.sub := (Set.subset_insert _ _).trans hp
    have hh := h _ ⟨.ex p, hp⟩ x
    rw [rule, Rule.witness_iff] at hh
    exact hh.trans (exists_congr fun a => ih h' (Fin.cons a x))

theorem expansion_iff [Nonempty A] (M : Table R A) (E : Table (Name σ) A) :
    IsExpansion σ M E ↔ σ.eval M Fin.elim0 ∧ E = expand σ M := by
  constructor
  · rintro ⟨h, hs⟩
    obtain rfl := rules_unique σ M E h
    exact ⟨hs, rfl⟩
  · rintro ⟨hs, rfl⟩
    exact ⟨expand_satisfies σ M, hs⟩

theorem unique_expansion [Nonempty A] (M : Table R A) :
    (∃! E, IsExpansion σ M E) ↔ σ.eval M Fin.elim0 := by
  simp only [expansion_iff]
  exact ⟨fun ⟨_, h, _⟩ => h.1, fun h => ⟨_, ⟨h, rfl⟩, fun _ h' => h'.2⟩⟩

theorem expand_measurable [Countable A] :
    Measurable (expand (A := A) σ) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun P =>
    measurable_pi_iff.mpr fun x => P.val.eval_measurable x

theorem expand_preserves {M : Table R A} {M' : Table R B} {e : A ≃ B}
    (h : Preserves M M' e) : Preserves (expand σ M) (expand σ M') e :=
  fun _ P x => P.val.eval_equiv h x

theorem lift_equiv [Nonempty A] [Nonempty B]
    {M : Table R A} {M' : Table R B} {e : A ≃ B}
    {E : Table (Name σ) A} {E' : Table (Name σ) B}
    (hE : IsExpansion σ M E) (hE' : IsExpansion σ M' E') (h : Preserves M M' e) :
    Preserves E E' e := by
  rw [rules_unique σ _ _ hE.1, rules_unique σ _ _ hE'.1]
  exact expand_preserves σ h

/-! ## The spaces of models -/

abbrev Models (A : Type v) := { M : Table R A // σ.eval M Fin.elim0 }

abbrev ExpandedModels (A : Type v) :=
  { X : Table R A × Table (Name σ) A // IsExpansion σ X.1 X.2 }

/-- On a fixed nonempty countable carrier expansion and reduct are
inverse measurable maps, with the coordinate σ-algebras. -/
def modelEquiv (A : Type v) [Nonempty A] [Countable A] :
    Models σ A ≃ᵐ ExpandedModels σ A where
  toFun M := ⟨(M.val, expand σ M.val), expand_satisfies σ M.val, M.property⟩
  invFun X := ⟨X.val.1, ((expansion_iff σ _ _).mp X.property).1⟩
  left_inv _ := rfl
  right_inv X := Subtype.ext (Prod.ext rfl (rules_unique σ _ _ X.property.1).symm)
  measurable_toFun := (measurable_subtype_coe.prodMk
    ((expand_measurable σ).comp measurable_subtype_coe)).subtype_mk
  measurable_invFun := (measurable_fst.comp measurable_subtype_coe).subtype_mk

theorem expandedModels_measurable [Nonempty A] [Countable A] :
    MeasurableSet {X : Table R A × Table (Name σ) A | IsExpansion σ X.1 X.2} := by
  simp only [expansion_iff, funext_iff, eq_iff_iff]
  apply measurableSet_setOfPred.mpr
  apply ((σ.eval_measurable Fin.elim0).comp measurable_fst).and
  apply Measurable.forall
  intro n
  apply Measurable.forall
  intro P
  apply Measurable.forall
  intro x
  exact ((measurable_pi_apply x).comp ((measurable_pi_apply P).comp
    ((measurable_pi_apply n).comp measurable_snd))).iff ((P.val.eval_measurable x).comp measurable_fst)

/-! ## Restriction to induced structures -/

/-- The universal part of a rule, evaluated on an input and one further element.
In the first four cases the last variable is unused. -/
def Rule.Universal (M : Table R A) (E : Table N A) (P : N n) (x : Fin n → A) (a : A) :
    Rule R N n → Prop
  | .eq i j => E n P x ↔ x i = x j
  | .rel r t => E n P x ↔ M _ r (x ∘ t)
  | .neg p => E n P x ↔ ¬ E n p x
  | .conj p => E n P x ↔ ∀ i, E n (p i) x
  | .witness p => E _ p (Fin.cons a x) → E n P x

/-- The quantifier-free finitary matrix for a request. Extra vacuous requests
allow the same indexing for both families of axioms. -/
def Rule.Answer (E : Table N A) (P : N n) (x : Fin n → A) (a : A) :
    Rule R N n → Prop
  | .witness p => E n P x → E _ p (Fin.cons a x)
  | _ => True

theorem Rule.split [Nonempty A] (r : Rule R N n) (M : Table R A) (E : Table N A)
    (P : N n) (x : Fin n → A) : r.Holds M E P x ↔
    (∀ a, r.Universal M E P x a) ∧ ∃ a, r.Answer E P x a := by
  cases r <;> simp [Rule.Holds, Rule.Universal, Rule.Answer]

def pull (M : Table R A) (f : B → A) : Table R B :=
  fun n r x => M n r (f ∘ x)

theorem Rule.universal_pull (r : Rule R N n) (M : Table R A) (E : Table N A)
    (P : N n) (x : Fin n → B) (a : B) (f : B ↪ A) :
    r.Universal (pull M f) (pull E f) P x a ↔ r.Universal M E P (f ∘ x) (f a) := by
  cases r with
  | eq => exact iff_congr Iff.rfl f.injective.eq_iff.symm
  | witness => simp only [Rule.Universal, pull, Fin.comp_cons]
  | _ => rfl

theorem Rule.answer_pull (r : Rule R N n) (E : Table N A)
    (P : N n) (x : Fin n → B) (a : B) (f : B → A) :
    r.Answer (pull E f) P x a ↔ r.Answer E P (f ∘ x) (f a) := by
  cases r <;> simp only [Rule.Answer, pull, Fin.comp_cons]

def UniversalPart (M : Table R A) (E : Table (Name σ) A) : Prop :=
  (∀ n (P : Name σ n) x a, (rule σ P).Universal M E P x a) ∧
  E 0 ⟨σ, Set.Subset.rfl⟩ Fin.elim0

def Requests (E : Table (Name σ) A) : Prop :=
  ∀ n (P : Name σ n) x, ∃ a, (rule σ P).Answer E P x a

theorem normal_form [Nonempty A] (M : Table R A) (E : Table (Name σ) A) :
    σ.eval M Fin.elim0 ∧ E = expand σ M ↔ UniversalPart σ M E ∧ Requests σ E := by
  rw [← expansion_iff]
  constructor
  · rintro ⟨h, hσ⟩
    exact ⟨⟨fun n P x => ((rule σ P).split M E P x |>.mp (h n P x)).1, hσ⟩,
      fun n P x => ((rule σ P).split M E P x |>.mp (h n P x)).2⟩
  · rintro ⟨⟨h, hσ⟩, g⟩
    exact ⟨fun n P x => ((rule σ P).split M E P x).mpr ⟨h n P x, g n P x⟩, hσ⟩

theorem universal_pull {M : Table R A} {E : Table (Name σ) A}
    (h : UniversalPart σ M E) (f : B ↪ A) :
    UniversalPart σ (pull M f) (pull E f) := by
  constructor
  · exact fun n P x a => ((rule σ P).universal_pull M E P x a f).mpr (h.1 n P _ _)
  · unfold pull
    rw [show (f ∘ (Fin.elim0 : Fin 0 → B)) = (Fin.elim0 : Fin 0 → A) from Subsingleton.elim _ _]
    exact h.2

/-! ## The witness requirement on label lists in Section 2 -/

abbrev Codes := (Σ n, Name σ n) ↪ ℕ

theorem codes_exist : Nonempty (Codes σ) := by
  obtain ⟨f, hf⟩ := (countable_iff_exists_injective (Σ n, Name σ n)).mp inferInstance
  exact ⟨⟨f, hf⟩⟩

/-- At height h the inputs come from L, the labels from proper predecessors.
Only the answers may use new elements of D. -/
def Supplies (E : Table (Name σ) A) (c : Codes σ) (L D : Set A) (h : ℕ) : Prop :=
  ∀ n (P : Name σ n), c ⟨n, P⟩ ≤ h →
    ∀ x : Fin n → A, (∀ j, x j ∈ L) → ∃ a ∈ D, (rule σ P).Answer E P x a

/-- The last step in constructing a new top list. The old finite label
set and an additional prescribed finite set may be included. -/
theorem finite_supply [Nonempty A] {E : Table (Name σ) A}
    (hE : Requests σ E) (c : Codes σ) (h : ℕ)
    {L F : Set A} (hL : L.Finite) (hF : F.Finite) :
    ∃ D : Set A, D.Finite ∧ D.Nonempty ∧ L ⊆ D ∧ F ⊆ D ∧ Supplies σ E c L D h := by
  classical
  have hL' : Finite L := hL.to_subtype
  let I := { i : Σ n, Name σ n // c i ≤ h }
  have : Finite I := Finite.of_injective (fun i : I =>
    (⟨c i.val, Nat.lt_succ_of_le i.property⟩ : Fin (h+1)))
    (fun _ _ he => Subtype.ext (c.injective (congrArg Fin.val he)))
  let J := Σ i : I, Fin i.val.1 → L
  have ans (j : J) : ∃ a, (rule σ j.1.val.2).Answer E j.1.val.2 (Subtype.val ∘ j.2) a :=
    hE _ _ _
  let f : J → A := fun j => Classical.choose (ans j)
  obtain ⟨d⟩ := ‹Nonempty A›
  refine ⟨insert d (L ∪ F ∪ Set.range f), ((hL.union hF).union (Set.finite_range f)).insert d,
    ⟨d, Set.mem_insert _ _⟩, ?_, ?_, ?_⟩
  · exact fun _ ha => Or.inr (Or.inl (Or.inl ha))
  · exact fun _ ha => Or.inr (Or.inl (Or.inr ha))
  · intro n P hc x hx
    let j : J := ⟨⟨⟨n, P⟩, hc⟩, fun i => ⟨x i, hx i⟩⟩
    exact ⟨f j, Or.inr (Or.inr (Set.mem_range_self j)), Classical.choose_spec (ans j)⟩

/-- A labelled ideal is locally allowed when its labels are induced from
a model of the input sentence with the canonical names. The witness model
can depend on the ideal. -/
def Allowed (M : Table R A) (E : Table (Name σ) A) (D : Set A) : Prop :=
  ∃ (B : Type v) (_ : Nonempty B) (N : Table R B) (f : D ↪ B),
    σ.eval N Fin.elim0 ∧ pull M (Subtype.val : D → A) = pull N f ∧
    pull E (Subtype.val : D → A) = pull (expand σ N) f

theorem allowed_universal {M : Table R A} {E : Table (Name σ) A}
    {D : Set A} (hD : Allowed σ M E D) :
    UniversalPart σ (pull M (Subtype.val : D → A)) (pull E (Subtype.val : D → A)) := by
  obtain ⟨B, hB, N, f, hs, hM, hE⟩ := hD
  rw [hM, hE]
  exact universal_pull σ (((normal_form σ N _).mp ⟨hs, rfl⟩).1) f

section Carrier

variable {V : Type*} [SemilatticeSup V] [Infinite V]

/-- Every finite set of labels is contained in some list. -/
theorem cover_finite {D : V → Set A} (hD : Monotone D)
    (cover : ∀ a, ∃ t, a ∈ D t) {S : Set A} (hS : S.Finite) :
    ∃ t, S ⊆ D t := by
  classical
  let owner (a : A) := Classical.choose (cover a)
  obtain ⟨t, ht⟩ := (hS.image owner).bddAbove
  exact ⟨t, fun a ha => hD (ht (Set.mem_image_of_mem owner ha)) (Classical.choose_spec (cover a))⟩

/-- Every height bound is attained above any given vertex. -/
theorem higher (finite : ∀ t : V, (Set.Iic t).Finite)
    {height : V → ℕ} (hh : StrictMono height) (t : V) (h : ℕ) :
    ∃ s, t < s ∧ h ≤ height s := by
  have increase (u : V) : ∃ v, u < v := by
    obtain ⟨w, hw⟩ := (finite u).exists_notMem
    exact ⟨u ⊔ w, lt_of_le_not_ge le_sup_left (fun he => hw (le_trans le_sup_right he))⟩
  induction h with
  | zero =>
    obtain ⟨v, hv⟩ := increase t
    exact ⟨v, hv, Nat.zero_le _⟩
  | succ h ih =>
    obtain ⟨u, htu, hu⟩ := ih
    obtain ⟨v, huv⟩ := increase u
    exact ⟨v, htu.trans huv, Nat.succ_le_of_lt (lt_of_le_of_lt hu (hh huv))⟩

/-- The first assertion of the carrier proposition, once the positions
have been identified with their images in the label limit. The copy
requirement is unnecessary in this direction. -/
theorem label_limit [Nonempty A] {M : Table R A} {E : Table (Name σ) A}
    {D : V → Set A} (hD : Monotone D) (cover : ∀ a, ∃ t, a ∈ D t)
    (finite : ∀ t : V, (Set.Iic t).Finite) {height : V → ℕ} (hh : StrictMono height)
    (c : Codes σ) (allow : ∀ t, Allowed σ M E (D t))
    (supply : ∀ s, Supplies σ E c (⋃ t < s, D t) (D s) (height s)) :
    σ.eval M Fin.elim0 ∧ E = expand σ M := by
  apply (normal_form σ M E).mpr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n P x a
    obtain ⟨t, ht⟩ := cover_finite hD cover ((Set.finite_range x).insert a)
    let y : Fin n → D t := fun i => ⟨x i, ht (Or.inr (Set.mem_range_self i))⟩
    let b : D t := ⟨a, ht (Set.mem_insert _ _)⟩
    let f : D t ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
    exact ((rule σ P).universal_pull M E P y b f).mp ((allowed_universal σ (allow t)).1 n P y b)
  · obtain ⟨t⟩ := (inferInstance : Nonempty V)
    have h := (allowed_universal σ (allow t)).2
    unfold pull at h
    rw [show (Subtype.val ∘ (Fin.elim0 : Fin 0 → D t)) = (Fin.elim0 : Fin 0 → A)
      from Subsingleton.elim _ _] at h
    exact h
  · intro n P x
    obtain ⟨t, ht⟩ := cover_finite hD cover (Set.finite_range x)
    obtain ⟨s, hts, hs⟩ := higher finite hh t (c ⟨n, P⟩)
    obtain ⟨a, _, ha⟩ := supply s n P hs x fun j =>
      Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨hts, ht (Set.mem_range_self j)⟩⟩
    exact ⟨a, ha⟩

end Carrier
/-! ## Identifying list positions and reading the limit structure -/

variable {V : Type v} [SemilatticeSup V]

/-- `Pos i` is the finite set of positions of the top list at i. -/
structure Lists (V : Type v) [SemilatticeSup V] where
  Pos : V → Type v
  finite : ∀ i, Finite (Pos i)
  inhabited : ∀ i, Nonempty (Pos i)
  send : ∀ {i j : V}, i ≤ j → Pos i ↪ Pos j
  refl : ∀ i (a : Pos i), send le_rfl a = a
  comp : ∀ {i j k : V} (f : i ≤ j) (g : j ≤ k) (a : Pos i),
    send g (send f a) = send (f.trans g) a

namespace Lists

variable (D : Lists V)

/-- Positions are equal when their images agree at a common upper vertex. -/
def identify : Setoid (Σ i, D.Pos i) where
  r x y := ∃ (k : V) (h : x.1 ≤ k) (g : y.1 ≤ k), D.send h x.2 = D.send g y.2
  iseqv := by
    constructor
    · exact fun x => ⟨x.1, le_rfl, le_rfl, rfl⟩
    · rintro x y ⟨k, h, g, he⟩
      exact ⟨k, g, h, he.symm⟩
    · rintro x y z ⟨i, h, g, he⟩ ⟨j, p, q, hf⟩
      have a := congrArg (D.send (show i ≤ i ⊔ j from le_sup_left)) he
      have b := congrArg (D.send (show j ≤ i ⊔ j from le_sup_right)) hf
      simp only [D.comp] at a b
      exact ⟨i ⊔ j, h.trans le_sup_left, q.trans le_sup_right, a.trans b⟩

abbrev Limit := Quotient D.identify

instance limit_countable [Countable V] : Countable D.Limit := by
  have h : ∀ i, Finite (D.Pos i) := D.finite
  unfold Limit
  infer_instance

/-- Each individual position list embeds in the quotient. -/
def incl (i : V) : D.Pos i ↪ D.Limit where
  toFun a := Quotient.mk D.identify ⟨i, a⟩
  inj' := by
    intro a b h
    obtain ⟨k, f, g, he⟩ := Quotient.exact h
    exact (D.send f).injective he

instance limit_nonempty [Nonempty V] : Nonempty D.Limit := by
  obtain ⟨i⟩ := ‹Nonempty V›
  obtain ⟨a⟩ := D.inhabited i
  exact ⟨D.incl i a⟩

theorem incl_send {i j : V} (h : i ≤ j) (a : D.Pos i) :
    D.incl j (D.send h a) = D.incl i a :=
  Quotient.sound (s := D.identify) (a := ⟨j, D.send h a⟩) (b := ⟨i, a⟩)
    ⟨j, le_rfl, h, D.refl j _⟩

theorem incl_eq_iff {i j k : V} (f : i ≤ k) (g : j ≤ k)
    (a : D.Pos i) (b : D.Pos j) : D.incl i a = D.incl j b ↔ D.send f a = D.send g b := by
  rw [← (D.incl k).injective.eq_iff, D.incl_send, D.incl_send]

def labels (i : V) := Set.range (D.incl i)

theorem labels_mono : Monotone D.labels := by
  rintro i j h _ ⟨a, rfl⟩
  exact ⟨D.send h a, D.incl_send h a⟩

theorem covered (a : D.Limit) : ∃ i, a ∈ D.labels i := by
  obtain ⟨⟨i, x⟩, rfl⟩ := Quotient.exists_rep a
  exact ⟨i, x, rfl⟩

/-- A compatible interpretation at every list. -/
structure Relations (R : ℕ → Type u) where
  atList : ∀ i, Table R (D.Pos i)
  restrict : ∀ {i j : V} (h : i ≤ j), pull (atList j) (D.send h) = atList i

/-- Read an atomic fact at any list containing all the arguments. -/
def read (T : D.Relations R) : Table R D.Limit := fun n r x =>
  ∃ (i : V) (y : Fin n → D.Pos i), ((D.incl i) ∘ y) = x ∧ T.atList i n r y

theorem read_incl (T : D.Relations R) (i : V) :
    pull (D.read T) (D.incl i) = T.atList i := by
  funext n r x
  apply propext
  constructor
  · rintro ⟨j, y, hxy, hy⟩
    let f : i ≤ i ⊔ j := le_sup_left
    let g : j ≤ i ⊔ j := le_sup_right
    have eq : (D.send g) ∘ y = (D.send f) ∘ x := by
      funext a
      exact (D.incl_eq_iff g f _ _).mp (congrFun hxy a)
    rw [← T.restrict f]
    rw [← T.restrict g] at hy
    unfold pull at hy ⊢
    exact eq ▸ hy
  · exact fun hx => ⟨i, x, rfl, hx⟩

/-- Labels strictly below i, expressed as positions at i. -/
def lower (i : V) : Set (D.Pos i) :=
  {x | ∃ (j : V) (h : j < i) (y : D.Pos j), D.send h.le y = x}

theorem lower_iff (i : V) (a : D.Limit) :
    a ∈ (⋃ j < i, D.labels j) ↔ ∃ b ∈ D.lower i, D.incl i b = a := by
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j, h, y, rfl⟩
    exact ⟨_, ⟨j, h, y, rfl⟩, D.incl_send h.le y⟩
  · rintro ⟨_, ⟨j, h, y, rfl⟩, rfl⟩
    exact ⟨j, h, y, (D.incl_send h.le y).symm⟩

theorem supplies_limit (E : D.Relations (Name σ)) (c : Codes σ) (i : V) (h : ℕ)
    (supply : Supplies σ (E.atList i) c (D.lower i) Set.univ h) :
    Supplies σ (D.read E) c (⋃ j < i, D.labels j) (D.labels i) h := by
  intro n P hc x hx
  have lift (a : Fin n) : ∃ b ∈ D.lower i, D.incl i b = x a :=
    (D.lower_iff i _).mp (hx a)
  let y : Fin n → D.Pos i := fun a => Classical.choose (lift a)
  have hy (a) : y a ∈ D.lower i ∧ D.incl i (y a) = x a := Classical.choose_spec (lift a)
  obtain ⟨b, _, hb⟩ := supply n P hc y fun a => (hy a).1
  rw [← D.read_incl E i] at hb
  have h' := ((rule σ P).answer_pull (D.read E) P y b (D.incl i)).mp hb
  rw [show D.incl i ∘ y = x from funext (fun a => (hy a).2)] at h'
  exact ⟨D.incl i b, Set.mem_range_self b, h'⟩

/-- Each top list, with all its original and named relations, embeds as
an induced structure in an expanded model. -/
def Occurs (M : D.Relations R) (E : D.Relations (Name σ)) (i : V) : Prop :=
  ∃ (B : Type v) (_ : Nonempty B) (N : Table R B) (f : D.Pos i ↪ B),
    σ.eval N Fin.elim0 ∧ M.atList i = pull N f ∧ E.atList i = pull (expand σ N) f

theorem allowed_limit (M : D.Relations R) (E : D.Relations (Name σ)) (i : V)
    (occurs : D.Occurs σ M E i) : Allowed σ (D.read M) (D.read E) (D.labels i) := by
  obtain ⟨B, hB, N, f, hσ, hM, hE⟩ := occurs
  let e := (Equiv.ofInjective (D.incl i) (D.incl i).injective).symm
  have he : (D.incl i) ∘ e = (Subtype.val : D.labels i → D.Limit) :=
    funext (fun x => congrArg Subtype.val (e.symm_apply_apply x))
  refine ⟨B, hB, N, e.toEmbedding.trans f, hσ, ?_, ?_⟩
  · rw [← he]
    exact congrArg (fun X => pull X e) ((D.read_incl M i).trans hM)
  · rw [← he]
    exact congrArg (fun X => pull X e) ((D.read_incl E i).trans hE)

/-- Direct limit direction of Proposition 2.3. No ambient label structure
is assumed. Only the finite lists, their maps, and the tests on each
finite principal ideal enter the hypotheses. -/
theorem read_model [Infinite V] (M : D.Relations R) (E : D.Relations (Name σ))
    (finite : ∀ t : V, (Set.Iic t).Finite) {height : V → ℕ} (hh : StrictMono height)
    (c : Codes σ) (occur : ∀ i, D.Occurs σ M E i)
    (supply : ∀ i, Supplies σ (E.atList i) c (D.lower i) Set.univ (height i)) :
    σ.eval (D.read M) Fin.elim0 ∧ D.read E = expand σ (D.read M) :=
  label_limit σ D.labels_mono D.covered finite hh c
    (fun i => D.allowed_limit σ M E i (occur i))
    (fun i => D.supplies_limit σ E c i _ (supply i))

end Lists
/-! ## Lifting a prescribed identification of the label limits

Identify the two label limits by a fixed isomorphism before forming the
charts below. Equality of lists is then equality at every position.
`Copies` uses just the instances of the finite copy test in Definition 2.1
where the requested diagram is an ideal from the other chart. The bound
`size x` can be taken to be the size of the principal ideal at x.
-/

namespace Lift

variable {W : Type v} [SemilatticeSup W]

structure Chart (V : Type v) (A : Type v) [SemilatticeSup V] where
  labels : V → List A
  finite : ∀ x : V, (Set.Iic x).Finite
  mono : ∀ {x y : V}, x ≤ y → ∀ a ∈ labels x, a ∈ labels y
  cover : ∀ a, ∃ x, a ∈ labels x

variable {X : Chart V A} {Y : Chart W A}

/-- Either the initially empty part or a principal ideal. -/
def ClosedPart (P : V → Prop) := (∀ x, ¬ P x) ∨ ∃ v, ∀ x, P x ↔ x ≤ v

/-- The two parts are initial ideals. Preservation and reflection of
order force the relation to be one-to-one and single-valued. -/
structure Match (X : Chart V A) (Y : Chart W A) (p : V → W → Prop) : Prop where
  dom : ClosedPart (fun x => ∃ y, p x y)
  cod : ClosedPart (fun y => ∃ x, p x y)
  order : ∀ {x x' y y'}, p x y → p x' y' → (x ≤ x' ↔ y ≤ y')
  labels : ∀ {x y}, p x y → X.labels x = Y.labels y

theorem Match.empty : Match X Y (fun _ _ => False) :=
  ⟨Or.inl (by simp), Or.inl (by simp), fun h => h.elim, fun h => h.elim⟩

theorem Match.flip {p : V → W → Prop} (hp : Match X Y p) :
    Match Y X (fun y x => p x y) :=
  ⟨hp.cod, hp.dom, fun h g => (hp.order h g).symm, fun h => (hp.labels h).symm⟩

/-- A chain of n strict steps starting at or above the previously
identified part. For the empty part the chain may start anywhere. -/
inductive Far (P : V → Prop) : V → ℕ → Prop
  | zero (x : V) (h : ∀ y, P y → y ≤ x) : Far P x 0
  | step {x y : V} {n : ℕ} (h : Far P x n) (hxy : x < y) : Far P y (n+1)

theorem above {P : V → Prop} (h : ClosedPart P) (x : V) :
    ∃ t, x ≤ t ∧ ∀ y, P y → y ≤ t := by
  rcases h with h | ⟨v, h⟩
  · exact ⟨x, le_rfl, fun y hy => (h y hy).elim⟩
  · exact ⟨x ⊔ v, le_sup_left, fun y hy => ((h y).mp hy).trans le_sup_right⟩

theorem far [Infinite V] (X : Chart V A) {P : V → Prop}
    (h : ClosedPart P) (x : V) (n : ℕ) : ∃ s, x < s ∧ Far P s (n+1) := by
  have increase (u : V) : ∃ v, u < v := by
    obtain ⟨w, hw⟩ := (X.finite u).exists_notMem
    exact ⟨u ⊔ w, lt_of_le_not_ge le_sup_left (fun he => hw (le_trans le_sup_right he))⟩
  induction n with
  | zero =>
    obtain ⟨u, hx, hu⟩ := above h x
    obtain ⟨v, hv⟩ := increase u
    exact ⟨v, lt_of_le_of_lt hx hv, .step (.zero u hu) hv⟩
  | succ n ih =>
    obtain ⟨s, hs, hfar⟩ := ih
    obtain ⟨v, hv⟩ := increase s
    exact ⟨v, hs.trans hv, .step hfar hv⟩

/-- The bounded copy test in the target chart for ideals of the source.
Only the labels already occurring strictly below s may be requested.
We take one extra step in the distance bound. -/
def Copies (X : Chart V A) (Y : Chart W A) (size : V → ℕ) : Prop :=
  ∀ (p : V → W → Prop), Match X Y p → ∀ v, (∀ x y, p x y → x ≤ v) →
    ∀ s, Far (fun y => ∃ x, p x y) s (2 * size v + 1) →
    (∀ a ∈ X.labels v, ∃ t < s, a ∈ Y.labels t) →
    ∃ q, Match X Y q ∧ (∀ x y, p x y → q x y) ∧
      (∀ x, (∃ y, q x y) ↔ x ≤ v) ∧ (∀ x y, q x y → y < s)

theorem Copies.extend [Infinite W] {size : V → ℕ}
    (c : Copies X Y size) {p : V → W → Prop} (hp : Match X Y p) (x : V) :
    ∃ q, Match X Y q ∧ (∀ a b, p a b → q a b) ∧ ∃ y, q x y := by
  obtain ⟨v, hx, hv⟩ := above hp.dom x
  classical
  have hf : {a | a ∈ X.labels v}.Finite := by
    simp
  obtain ⟨t, ht⟩ := cover_finite
    (D := fun w => {a | a ∈ Y.labels w})
    (fun _ _ h _ ha => Y.mono h _ ha) Y.cover hf
  obtain ⟨s, hs, hfar⟩ := far Y hp.cod t (2 * size v)
  obtain ⟨q, hq, he, hdom, _⟩ :=
    c p hp v (fun a b hab => hv a ⟨b, hab⟩) s hfar (fun a ha => ⟨t, hs, ht ha⟩)
  exact ⟨q, hq, he, (hdom x).mpr hx⟩

/-- After identifying the label structures, the resulting isomorphism
induces exactly that identification. A prescribed finite match may be
retained. -/
theorem lift [Infinite V] [Infinite W] [Countable V] [Countable W]
    {m : V → ℕ} {n : W → ℕ} (forth : Copies X Y m) (back : Copies Y X n)
    {p : V → W → Prop} (hp : Match X Y p) :
    ∃ e : V ≃ W, (∀ u v, u ≤ v ↔ e u ≤ e v) ∧ (∀ u, X.labels u = Y.labels (e u)) ∧
      ∀ u v, p u v → e u = v := by
  obtain ⟨x, hx⟩ := exists_surjective_nat V
  obtain ⟨y, hy⟩ := exists_surjective_nat W
  let State := {q : V → W → Prop // Match X Y q}
  have step (i : ℕ) (q : State) :
      ∃ r : State, (∀ a b, q.val a b → r.val a b) ∧
        (∃ b, r.val (x i) b) ∧ ∃ a, r.val a (y i) := by
    obtain ⟨r, hr, hqr, b, hb⟩ := forth.extend q.property (x i)
    obtain ⟨s, hs, hrs, a, ha⟩ := back.extend hr.flip (y i)
    exact ⟨⟨_, hs.flip⟩, fun u v h => hrs v u (hqr u v h), ⟨b, hrs b _ hb⟩, a, ha⟩
  let stage : ℕ → State := Nat.rec ⟨p, hp⟩ fun i q => (step i q).choose
  have next (i : ℕ) : (∀ a b, (stage i).val a b → (stage (i+1)).val a b) ∧
      (∃ b, (stage (i+1)).val (x i) b) ∧ ∃ a, (stage (i+1)).val a (y i) :=
    (step i (stage i)).choose_spec
  have inc {i j : ℕ} (h : i ≤ j) {a b} (hab : (stage i).val a b) : (stage j).val a b := by
    induction h with
    | refl => exact hab
    | step _ ih => exact (next _).1 _ _ ih
  let G (a : V) (b : W) := ∃ i, (stage i).val a b
  have total (a : V) : ∃ b, G a b := by
    obtain ⟨i, rfl⟩ := hx a
    obtain ⟨b, hb⟩ := (next i).2.1
    exact ⟨b, i+1, hb⟩
  have onto (b : W) : ∃ a, G a b := by
    obtain ⟨i, rfl⟩ := hy b
    obtain ⟨a, ha⟩ := (next i).2.2
    exact ⟨a, i+1, ha⟩
  have ord {a b c d} (hab : G a b) (hcd : G c d) : a ≤ c ↔ b ≤ d := by
    obtain ⟨i, hi⟩ := hab
    obtain ⟨j, hj⟩ := hcd
    exact (stage (max i j)).property.order (inc (Nat.le_max_left i j) hi)
      (inc (Nat.le_max_right i j) hj)
  let f (a : V) := (total a).choose
  have graph (a) : G a (f a) := (total a).choose_spec
  have unique {a b} (h : G a b) : f a = b :=
    le_antisymm ((ord (graph a) h).mp le_rfl) ((ord h (graph a)).mp le_rfl)
  have bij : Function.Bijective f := by
    constructor
    · intro a c h
      exact le_antisymm ((ord (graph a) (graph c)).mpr h.le)
        ((ord (graph c) (graph a)).mpr h.ge)
    · intro b
      obtain ⟨a, hab⟩ := onto b
      exact ⟨a, unique hab⟩
  refine ⟨Equiv.ofBijective f bij, fun u v => ord (graph u) (graph v), ?_,
    fun u v h => unique (a := u) (b := v) ⟨0, h⟩⟩
  intro u
  obtain ⟨i, hi⟩ := graph u
  exact (stage i).property.labels hi

/-- In particular, starting from the empty identification, a copy
requirement with the actual sizes of the finite principal ideals suffices. -/
theorem isomorphic [Infinite V] [Infinite W] [Countable V] [Countable W]
    (forth : Copies X Y (fun x => (X.finite x).toFinset.card))
    (back : Copies Y X (fun y => (Y.finite y).toFinset.card)) :
    ∃ e : V ≃ W, (∀ u v, u ≤ v ↔ e u ≤ e v) ∧ ∀ u, X.labels u = Y.labels (e u) := by
  obtain ⟨e, ho, hl, _⟩ := lift forth back Match.empty
  exact ⟨e, ho, hl⟩

end Lift
/-! ## Countable construction from the finite top-extension lemma

Number the vertices of each finite stage consecutively, preserving every
earlier number. Encode a principal ideal by recording each vertex in it,
its label list and its full predecessor set. The test on this code can
therefore include both requirements in Definition 2.1. The proof is
parametric in the test. It uses the finite top-extension property as a
hypothesis. The resulting order on the vertex set ℕ is constructed here,
rather than being given as an ambient semilattice.
-/

namespace Construction

variable {A : Type}

abbrev IdealCode (A : Type v) := Set (ℕ × List A × (ℕ → Prop))

def ideal (r : ℕ → ℕ → Prop) (l : ℕ → List A) (x : ℕ) : IdealCode A :=
  {z | r z.1 x ∧ z.2.1 = l z.1 ∧ z.2.2 = fun w => r w z.1}

def Join (r : ℕ → ℕ → Prop) (x y j : ℕ) :=
  r x j ∧ r y j ∧ ∀ k, r x k → r y k → r j k

variable {test : ℕ → IdealCode A → Prop}

/-- A nonempty finite stage with a greatest vertex. The predicate
`test x` applies only to the information internal to the ideal at x. -/
structure Piece (test : ℕ → IdealCode A → Prop) where
  size : ℕ
  r : ℕ → ℕ → Prop
  l : ℕ → List A
  mem : ∀ {x y}, r x y → x < size ∧ y < size
  refl : ∀ {x}, x < size → r x x
  trans : ∀ {x y z}, r x y → r y z → r x z
  antisymm : ∀ {x y}, r x y → r y x → x = y
  join : ∀ {x y}, x < size → y < size → ∃ j, Join r x y j
  mono : ∀ {x y}, r x y → ∀ a ∈ l x, a ∈ l y
  good : ∀ {x}, x < size → test x (ideal r l x)
  top : ℕ
  top_mem : top < size
  greatest : ∀ {x}, x < size → r x top

/-- No new predecessor can be added to an old vertex. -/
structure Extends (P Q : Piece test) : Prop where
  size : P.size ≤ Q.size
  rel : ∀ {x}, x < P.size → ∀ y, Q.r y x ↔ P.r y x
  marks : ∀ {x}, x < P.size → Q.l x = P.l x

theorem Extends.trans {P Q T : Piece test} (h : Extends P Q) (k : Extends Q T) :
    Extends P T :=
  ⟨h.size.trans k.size, fun hx y =>
    (k.rel (lt_of_lt_of_le hx h.size) y).trans (h.rel hx y),
    fun hx => (k.marks (lt_of_lt_of_le hx h.size)).trans (h.marks hx)⟩

/-- The two uses of the finite top-extension lemma, from the empty
poset and from a previous stage. -/
structure TopStep (test : ℕ → IdealCode A → Prop) : Prop where
  start : Nonempty (Piece test)
  add : ∀ (P : Piece test) (a : A), ∃ Q : Piece test,
    Extends P Q ∧ P.size < Q.size ∧ a ∈ Q.l Q.top

structure Chain (test : ℕ → IdealCode A → Prop) where
  stage : ℕ → Piece test
  next : ∀ n, Extends (stage n) (stage (n+1))
  grow : ∀ n, (stage n).size < (stage (n+1)).size
  cover : ∀ a, ∃ n, a ∈ (stage n).l (stage n).top

theorem build_chain [Countable A] [Nonempty A] (h : TopStep test) :
    Nonempty (Chain test) := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat A
  obtain ⟨P⟩ := h.start
  let S : ℕ → Piece test := Nat.rec P (fun n Q => (h.add Q (f n)).choose)
  have next (n : ℕ) : Extends (S n) (S (n+1)) ∧ (S n).size < (S (n+1)).size ∧
      f n ∈ (S (n+1)).l (S (n+1)).top := (h.add (S n) (f n)).choose_spec
  refine ⟨⟨S, fun n => (next n).1, fun n => (next n).2.1, ?_⟩⟩
  intro a
  obtain ⟨i, rfl⟩ := hf a
  exact ⟨i+1, (next i).2.2⟩

namespace Chain

variable (C : Chain test)

theorem extends_of_le {i j : ℕ} (h : i ≤ j) : Extends (C.stage i) (C.stage j) := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ _ => Iff.rfl, fun _ => rfl⟩
  | step _ ih => exact ih.trans (C.next _)

theorem present (x : ℕ) : x < (C.stage x).size := by
  induction x with
  | zero => exact Nat.zero_lt_of_lt (C.stage 0).top_mem
  | succ x ih => exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (C.grow x)

def r (x y : ℕ) := (C.stage y).r x y

def l (x : ℕ) := (C.stage x).l x

theorem stable {i x : ℕ} (h : x < (C.stage i).size) :
    (∀ y, C.r y x ↔ (C.stage i).r y x) ∧ C.l x = (C.stage i).l x := by
  rcases le_total i x with hix | hxi
  · exact ⟨(C.extends_of_le hix).rel h, (C.extends_of_le hix).marks h⟩
  · exact ⟨fun y => ((C.extends_of_le hxi).rel (C.present x) y).symm,
      ((C.extends_of_le hxi).marks (C.present x)).symm⟩

theorem trans {x y z} (h : C.r x y) (g : C.r y z) : C.r x z := by
  have hy := ((C.stage z).mem g).1
  exact (C.stage z).trans (((C.stable hy).1 x).mp h) g

theorem antisymm {x y} (h : C.r x y) (g : C.r y x) : x = y := by
  have hx := ((C.stage y).mem h).1
  exact (C.stage y).antisymm h (((C.stable hx).1 y).mp g)

theorem good (x : ℕ) : test x (ideal C.r C.l x) := by
  have e : ideal C.r C.l x = ideal (C.stage x).r (C.stage x).l x := by
    ext z
    apply and_congr_right
    intro hz
    obtain ⟨hr, hl⟩ := C.stable ((C.stage x).mem hz).1
    rw [hl, show (fun w => C.r w z.1) = (fun w => (C.stage x).r w z.1)
      from funext fun w => propext (hr w)]
  rw [e]
  exact (C.stage x).good (C.present x)

/-- Joins persist under end extension. A later candidate upper bound
need not be in the old stage. The later join lies below the old one,
so it must be old and the original minimality applies. -/
theorem join (x y : ℕ) : ∃ j, Join C.r x y j := by
  let i := max x y
  have hx := lt_of_le_of_lt (Nat.le_max_left x y) (C.present i)
  have hy := lt_of_le_of_lt (Nat.le_max_right x y) (C.present i)
  obtain ⟨j, xj, yj, hj⟩ := (C.stage i).join hx hy
  have hj' := ((C.stage i).mem xj).2
  refine ⟨j, ((C.stable hj').1 x).mpr xj, ((C.stable hj').1 y).mpr yj, ?_⟩
  intro k xk yk
  let u := max i k
  have ext := C.extends_of_le (Nat.le_max_left i k)
  have hk := lt_of_le_of_lt (Nat.le_max_right i k) (C.present u)
  obtain ⟨b, xb, yb, hb⟩ := (C.stage u).join (lt_of_lt_of_le hx ext.size)
    (lt_of_lt_of_le hy ext.size)
  have bj := hb j ((ext.rel hj' x).mpr xj) ((ext.rel hj' y).mpr yj)
  have old := ((C.stage i).mem ((ext.rel hj' b).mp bj)).1
  have jb := hj b ((ext.rel old x).mp xb) ((ext.rel old y).mp yb)
  exact ((C.stable hk).1 j).mpr ((C.stage u).trans ((ext.rel old j).mpr jb)
    (hb k (((C.stable hk).1 x).mp xk) (((C.stable hk).1 y).mp yk)))

@[instance_reducible]
noncomputable def lattice : SemilatticeSup ℕ where
  le := C.r
  lt x y := C.r x y ∧ ¬ C.r y x
  lt_iff_le_not_ge := by intros; rfl
  le_refl x := (C.stage x).refl (C.present x)
  le_trans _ _ _ := C.trans
  le_antisymm _ _ := C.antisymm
  sup x y := (C.join x y).choose
  le_sup_left x y := (C.join x y).choose_spec.1
  le_sup_right x y := (C.join x y).choose_spec.2.1
  sup_le x y z := (C.join x y).choose_spec.2.2 z

noncomputable def chart : @Lift.Chart ℕ A C.lattice := by
  refine @Lift.Chart.mk ℕ A C.lattice C.l ?_ ?_ ?_
  · intro x
    apply (Set.finite_range (fun i : Fin (C.stage x).size => i.val)).subset
    intro y hy
    exact ⟨⟨y, ((C.stage x).mem hy).1⟩, rfl⟩
  · intro x y h
    have hx := ((C.stage y).mem h).1
    rw [(C.stable hx).2]
    exact (C.stage y).mono h
  · intro a
    obtain ⟨n, ha⟩ := C.cover a
    exact ⟨(C.stage n).top, by rw [(C.stable (C.stage n).top_mem).2]; exact ha⟩

end Chain

/-- Every countable nonempty label set admitting finite top extensions
is exhausted by an infinite chart all of whose principal ideals pass
the same test. -/
theorem construct [Countable A] [Nonempty A] (h : TopStep test) :
    ∃ (s : SemilatticeSup ℕ) (X : @Lift.Chart ℕ A s),
      ∀ x, test x (ideal (@LE.le ℕ s.toPartialOrder.toPreorder.toLE) (@Lift.Chart.labels ℕ A s X) x) := by
  obtain ⟨C⟩ := build_chain h
  exact ⟨C.lattice, C.chart, C.good⟩

end Construction
end Transfer.Normal
