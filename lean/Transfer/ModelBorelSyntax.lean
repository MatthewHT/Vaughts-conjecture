/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Counting

/-!
# Measurable spaces of presentations in the challenge language

A table interprets a total function and a truth value at every coordinate.
We decode all tables, including the tables that fail a sentence. Term
evaluation and satisfaction are measurable by induction. Countability of
syntax is proved by a filtration, using only the syntax and measure-space
imports already required by the challenge.
-/

open FirstOrder FirstOrder.Language VaughtChallenge Set

namespace Transfer.ModelBorel

variable {L : Language.{0,0}}

section Syntax

variable (L) (α : Type)

private def terms : ℕ → Set (L.Term α)
  | 0 => range Term.var
  | n+1 => terms n ∪ ⋃ f : (Σ m, L.Functions m),
      range (fun a : Fin f.1 → terms n => Term.func f.2 (fun i => (a i).val))

private theorem term_count [h : Countable L.Symbols] [Countable α] :
    Countable (L.Term α) := by
  have : Countable (Σ m, L.Functions m) :=
    @Function.Injective.countable _ _ h _ Sum.inl_injective
  have hc (n) : (terms L α n).Countable := by
    induction n with
    | zero => exact countable_range _
    | succ n ih =>
      have := ih.to_subtype
      rw [terms]
      exact ih.union (countable_iUnion fun _ => countable_range _)
  have hm : Monotone (terms L α) :=
    monotone_nat_of_le_succ fun n => by rw [terms]; exact subset_union_left
  have ht (t : L.Term α) : ∃ n, t ∈ terms L α n := by
    induction t with
    | var a => exact ⟨0,a,rfl⟩
    | @func m f ts ih =>
      choose k hk using ih
      let b := Finset.univ.sup k
      have hts (i : Fin m) : ts i ∈ terms L α b :=
        hm (Finset.le_sup (f := k) (Finset.mem_univ i)) (hk i)
      refine ⟨b+1,?_⟩
      rw [terms]
      exact Or.inr (mem_iUnion.mpr ⟨⟨m,f⟩,fun i => ⟨ts i,hts i⟩,rfl⟩)
  rw [← Set.countable_univ_iff]
  exact (countable_iUnion hc).mono fun t _ => mem_iUnion.mpr (ht t)

private abbrev BF (n : ℕ) := L.BoundedFormula Empty n

private def formulas : ℕ → ∀ n, Set (BF L n)
  | 0, n =>
    {BoundedFormula.falsum} ∪
    range (fun t : L.Term (Empty ⊕ Fin n) × L.Term (Empty ⊕ Fin n) =>
      BoundedFormula.equal t.1 t.2) ∪
    ⋃ r : (Σ m, L.Relations m), range (fun a : Fin r.1 → L.Term (Empty ⊕ Fin n) =>
      BoundedFormula.rel r.2 a)
  | k+1, n =>
    formulas k n ∪
    range (fun p : formulas k n × formulas k n =>
      BoundedFormula.imp p.1.val p.2.val) ∪
    range (fun p : formulas k (n+1) => BoundedFormula.all p.val)

private theorem formulas_count [h : Countable L.Symbols] (k n : ℕ) :
    (formulas L k n).Countable := by
  induction k generalizing n with
  | zero =>
    have : Countable (Σ m, L.Relations m) :=
      @Function.Injective.countable _ _ h _ Sum.inr_injective
    have := term_count L (Empty ⊕ Fin n)
    rw [formulas]
    exact ((countable_singleton _).union (countable_range _)).union
      (countable_iUnion fun _ => countable_range _)
  | succ k ih =>
    have := (ih n).to_subtype
    have := (ih (n+1)).to_subtype
    rw [formulas]
    exact ((ih n).union (countable_range _)).union (countable_range _)

private theorem appears {n : ℕ} (φ : BF L n) : ∃ k, φ ∈ formulas L k n := by
  have hm (n : ℕ) : Monotone (fun k => formulas L k n) := by
    apply monotone_nat_of_le_succ
    intro k p hp
    rw [formulas]
    exact Or.inl (Or.inl hp)
  induction φ with
  | falsum => exact ⟨0,Or.inl (Or.inl rfl)⟩
  | equal a b => exact ⟨0,Or.inl (Or.inr ⟨(a,b),rfl⟩)⟩
  | @rel n m r xs => exact ⟨0,Or.inr (mem_iUnion.mpr ⟨⟨m,r⟩,xs,rfl⟩)⟩
  | @imp n p q ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    refine ⟨max a b + 1,?_⟩
    rw [formulas]
    exact Or.inl (Or.inr ⟨(⟨p,hm n (le_max_left a b) ha⟩,⟨q,hm n (le_max_right a b) hb⟩),rfl⟩)
  | all p ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+1,?_⟩
    rw [formulas]
    exact Or.inr ⟨⟨p,hk⟩,rfl⟩

theorem sentences_countable [Countable L.Symbols] : Countable L.Sentence := by
  rw [← Set.countable_univ_iff]
  exact (countable_iUnion fun k => formulas_count L k 0).mono
    fun p _ => mem_iUnion.mpr (appears L p)

end Syntax

/-- Interpret the two product coordinates even outside the models of a theory. -/
@[instance_reducible] def decode (x : Tables L) : L.Structure ℕ where
  funMap {n} f a := x.1 ⟨n,f,a⟩
  RelMap {n} r a := x.2 ⟨n,r,a⟩ = true

variable {T : L.Theory}

@[simp] theorem decode_tables (M : NatModel T) : decode (tables M) = M.val := by
  apply Language.Structure.ext
  · rfl
  · funext n r a
    classical
    apply propext
    change decide (@Structure.RelMap L ℕ M.val n r a) = true ↔ _
    exact decide_eq_true_iff

theorem measurable_function {n} (f : L.Functions n) (a : Fin n → ℕ) :
    Measurable (fun x : Tables L => @Structure.funMap L ℕ (decode x) n f a) :=
  (measurable_pi_apply (⟨n,f,a⟩ : Coordinates L.Functions)).comp measurable_fst

theorem measurable_relation {n} (r : L.Relations n) (a : Fin n → ℕ) :
    Measurable (fun x : Tables L => @Structure.RelMap L ℕ (decode x) n r a) :=
  ((measurable_pi_apply (⟨n,r,a⟩ : Coordinates L.Relations)).comp
    (measurable_snd : Measurable (fun x : Tables L => x.2))).eq measurable_const

/-- A varying tuple of arguments is handled by countably many fixed tuples. -/
theorem measurable_apply {Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {f : Tables L → (Fin n → ℕ) → Y} (hf : ∀ a, Measurable (fun x => f x a))
    {a : Tables L → Fin n → ℕ} (ha : ∀ i, Measurable (fun x => a x i)) :
    Measurable (fun x => f x (a x)) := by
  have h : Measurable (fun p : Tables L × (Fin n → ℕ) => f p.1 p.2) :=
    measurable_from_prod_countable_left hf
  exact h.comp (measurable_id.prodMk (Measurable.of_eval ha))

theorem measurable_term {α : Type} (t : L.Term α) (v : α → ℕ) :
    Measurable (fun x : Tables L => @Term.realize L ℕ (decode x) α v t) := by
  induction t with
  | var => exact measurable_const
  | @func n f ts ih =>
    exact measurable_apply (f := fun x => @Structure.funMap L ℕ (decode x) n f)
      (a := fun x i => @Term.realize L ℕ (decode x) α v (ts i)) (measurable_function f) ih

theorem measurable_formula {α : Type} {n : ℕ} (φ : L.BoundedFormula α n)
    (v : α → ℕ) (a : Fin n → ℕ) :
    Measurable (fun x : Tables L => @BoundedFormula.Realize L ℕ (decode x) α n φ v a) := by
  induction φ with
  | falsum => exact measurable_const
  | equal t u => exact (measurable_term t (Sum.elim v a)).eq (measurable_term u (Sum.elim v a))
  | @rel _ m r ts =>
    exact measurable_apply (f := fun x => @Structure.RelMap L ℕ (decode x) m r)
      (a := fun x i => @Term.realize L ℕ (decode x) _ (Sum.elim v a) (ts i))
      (measurable_relation r) (fun i => measurable_term _ _)
  | imp _ _ ih jh => exact (ih a).imp (jh a)
  | all _ ih => exact Measurable.forall fun z => ih (Fin.snoc a z)

theorem measurable_sentence (φ : L.Sentence) :
    Measurable (fun x : Tables L => @Sentence.Realize L ℕ (decode x) φ) :=
  by
    simp only [Sentence.Realize,Formula.Realize]
    exact measurable_formula φ _ _

/-- A table belongs to this set exactly when it satisfies every axiom of T. -/
def models (T : L.Theory) : Set (Tables L) := {x | @Theory.Model L ℕ (decode x) T}

theorem models_measurable_of_countable (hT : T.Countable) : MeasurableSet (models T) := by
  have := hT.to_subtype
  have he : models T = {x : Tables L | ∀ φ : T, @Sentence.Realize L ℕ (decode x) φ.val} := by
    ext x
    let : L.Structure ℕ := decode x
    change (ℕ ⊨ T) ↔ ∀ φ : T, ℕ ⊨ φ.val
    rw [Theory.model_iff]
    exact ⟨fun h φ => h _ φ.property,fun h φ hp => h ⟨φ,hp⟩⟩
  rw [he]
  exact (Measurable.forall fun φ : T => measurable_sentence φ.val).setOf

theorem models_measurable [Countable L.Symbols] (T : L.Theory) :
    MeasurableSet (models T) := by
  have := sentences_countable L
  exact models_measurable_of_countable (Set.to_countable _)

def asModel (x : models T) : NatModel T := ⟨decode x.val,x.property⟩

theorem table_mem (M : NatModel T) : tables M ∈ models T := by
  change @Theory.Model L ℕ (decode (tables M)) T
  rw [decode_tables]
  exact M.property

@[simp] theorem tables_asModel (x : models T) : tables (asModel x) = x.val := by
  apply Prod.ext
  · funext a
    cases a
    rfl
  · funext a
    rcases a with ⟨n,r,t⟩
    change @decide (x.val.2 ⟨n,r,t⟩ = true) (Classical.propDecidable _) = x.val.2 ⟨n,r,t⟩
    simp

noncomputable def models_equiv (T : L.Theory) : NatModel T ≃ models T where
  toFun M := ⟨tables M,table_mem M⟩
  invFun := asModel
  left_inv M := Subtype.ext (decode_tables M)
  right_inv x := Subtype.ext (tables_asModel x)

theorem range_tables (T : L.Theory) : Set.range (tables (T := T)) = models T := by
  ext x
  constructor
  · rintro ⟨M,rfl⟩
    exact table_mem M
  · intro hx
    exact ⟨asModel ⟨x,hx⟩,tables_asModel _⟩

theorem range_tables_measurable [Countable L.Symbols] (T : L.Theory) :
    MeasurableSet (Set.range (tables (T := T))) :=
  (range_tables T).symm ▸ models_measurable T

noncomputable section
/-- The measurable structure on models is induced by the challenge coordinates. -/
scoped instance modelSpace (T : L.Theory) : MeasurableSpace (NatModel T) :=
  MeasurableSpace.comap tables (inferInstance : MeasurableSpace (Tables L))

theorem tables_embedding [Countable L.Symbols] (T : L.Theory) :
    MeasurableEmbedding (tables (T := T)) :=
  MeasurableEmbedding.iff_comap_eq.mpr
    ⟨tables_injective T,rfl,range_tables_measurable T⟩

theorem restrict_embedding [Countable L.Symbols] {A : Set (NatModel T)} (ha : MeasurableSet A) :
    MeasurableEmbedding (fun x : A => tables x.val) :=
  (tables_embedding T).comp (MeasurableEmbedding.subtype_coe ha)

end
end Transfer.ModelBorel

