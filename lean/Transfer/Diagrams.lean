/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Perfect
import Transfer.Source
import Transfer.Relational
import Mathlib.Data.Fintype.Vector

/-!
# Countability of the realized finite diagrams

Let `D n x` be the diagram of the nth tuple in the presentation `x`.
In an uncountable family of diagrams, one tuple position `d` has
uncountable range. Refine the Polish topology on presentations to make
all the diagram maps continuous. At each level of a Cantor scheme,
shrink the open nodes in pairs, avoiding equality of `d` in one node
and each of the first finitely many `D n` in any other node. Every node
keeps an uncountable image under `d`. The limit is a perfect antichain
after passing back to the original topology.
-/

open Set Function TopologicalSpace Filter
open scoped Topology ENNReal

namespace Transfer
namespace Diagrams

variable {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X] {d : X → Y}

private structure Cell (d : X → Y) where
  u : Set X
  op : IsOpen u
  big : ¬ (d '' u).Countable

/-- In any cell one can avoid a prescribed countable set of values while
keeping uncountably many values in every neighborhood of the new point. -/
private theorem good_point (U : Cell d) {s : Set Y} (hs : s.Countable) :
    ∃ x ∈ U.u, d x ∉ s ∧ ∀ W ∈ 𝓝 x, ¬ (d '' W).Countable := by
  obtain ⟨b, hb, _, hbase⟩ := exists_countable_basis X
  let small := {V ∈ b | (d '' V).Countable}
  have he : (⋃ V ∈ small, d '' V).Countable :=
    (hb.mono (sep_subset _ _)).biUnion (fun _ h => h.2)
  by_contra h
  apply U.big
  apply (hs.union he).mono
  rintro _ ⟨x, hx, rfl⟩
  by_cases hx' : d x ∈ s
  · exact Or.inl hx'
  right
  by_contra h'
  apply h
  refine ⟨x, hx, hx', ?_⟩
  intro W hW hsmall
  obtain ⟨V, hV, hxV, hVW⟩ := hbase.mem_nhds_iff.mp hW
  have hVs : V ∈ small := ⟨hV, hsmall.mono (image_mono hVW)⟩
  exact h' (mem_biUnion hVs (mem_image_of_mem d hxV))

private theorem separate [TopologicalSpace Y] [T2Space Y] (hd : Continuous d)
    {e : X → Y} (he : Continuous e) (U V : Cell d) :
    ∃ A B : Cell d, A.u ⊆ U.u ∧ B.u ⊆ V.u ∧
      ∀ x ∈ A.u, ∀ y ∈ B.u, d x ≠ e y := by
  obtain ⟨y, hy, _, hyv⟩ := good_point V (countable_empty : (∅ : Set Y).Countable)
  obtain ⟨x, hx, hne, hxv⟩ := good_point U (countable_singleton (e y))
  obtain ⟨a, b, ha, hb, hxa, hyb, hab⟩ := t2_separation (show d x ≠ e y from hne)
  have hao := U.op.inter (ha.preimage hd)
  have hbo := V.op.inter (hb.preimage he)
  exact ⟨⟨_, hao, hxv _ (hao.mem_nhds ⟨hx, hxa⟩)⟩,
    ⟨_, hbo, hyv _ (hbo.mem_nhds ⟨hy, hyb⟩)⟩, inter_subset_left, inter_subset_left,
    fun _ hx _ hy h => Set.disjoint_left.mp hab (h ▸ hx.2) hy.2⟩

private theorem refine_family [TopologicalSpace Y] [T2Space Y] (hd : Continuous d)
    {ι : Type} (U : ι → Cell d) {D : ℕ → X → Y} (hD : ∀ n, Continuous (D n))
    {s : Set (ι × ι × ℕ)} (hs : s.Finite) :
    ∃ V : ι → Cell d, (∀ i, (V i).u ⊆ (U i).u) ∧
      ∀ p ∈ s, p.1 ≠ p.2.1 →
        ∀ x ∈ (V p.1).u, ∀ y ∈ (V p.2.1).u, d x ≠ D p.2.2 y := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨U, fun _ => Subset.rfl, by simp⟩
  | @insert p s hnot hs ih =>
    obtain ⟨V, hv, havoid⟩ := ih
    rcases p with ⟨i, j, n⟩
    by_cases hij : i = j
    · subst j
      refine ⟨V, hv, ?_⟩
      rintro p (rfl | h) hne
      · exact (hne rfl).elim
      · exact havoid p h hne
    obtain ⟨A, B, ha, hb, hab⟩ := separate hd (hD n) (V i) (V j)
    let W : ι → Cell d := fun k => if k = i then A else if k = j then B else V k
    have hw : ∀ k, (W k).u ⊆ (V k).u := by
      intro k
      by_cases h : k = i
      · simpa [W, h] using ha
      by_cases h' : k = j
      · simpa [W, h', Ne.symm hij] using hb
      simp [W, h, h']
    refine ⟨W, fun k => (hw k).trans (hv k), ?_⟩
    rintro p (rfl | h) hne
    · simpa [W, Ne.symm hij] using hab
    · exact fun x hx y hy => havoid p h hne x (hw _ hx) y (hw _ hy)

section Metric

variable {Z : Type*} [MetricSpace Z] [SecondCountableTopology Z]
  {d : Z → Y}

private theorem shrink (U : Cell d) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V : Cell d, closure V.u ⊆ U.u ∧ Metric.ediam V.u ≤ ε := by
  obtain ⟨x, hx, _, hbig⟩ := good_point U (countable_empty : (∅ : Set Y).Countable)
  obtain ⟨F, hxF, hF, hFU⟩ := exists_mem_nhds_isClosed_subset (U.op.mem_nhds hx)
  have hrad : 0 < ε / 2 := by rw [ENNReal.div_pos_iff]; exact ⟨ne_of_gt hε, by simp⟩
  let V := interior F ∩ Metric.eball x (ε / 2)
  have ho : IsOpen V := isOpen_interior.inter Metric.isOpen_eball
  have hxV : x ∈ V := ⟨mem_interior_iff_mem_nhds.mpr hxF, Metric.mem_eball_self hrad⟩
  refine ⟨⟨V, ho, hbig V (ho.mem_nhds hxV)⟩, ?_, ?_⟩
  · exact (closure_minimal (inter_subset_left.trans interior_subset) hF).trans hFU
  · refine (Metric.ediam_mono (show V ⊆ Metric.eball x (ε / 2) from inter_subset_right)).trans ?_
    apply Metric.ediam_eball_le.trans
    rw [mul_comm, ENNReal.div_mul_cancel] <;> simp

private abbrev Node (n : ℕ) := List.Vector Bool n

private def Next {n : ℕ} (D : ℕ → Z → Y) (ε : ℝ≥0∞)
    (U : Node n → Cell d) (V : Node (n+1) → Cell d) : Prop :=
  (∀ i, closure (V i).u ⊆ (U i.tail).u) ∧
  (∀ i, Metric.ediam (V i).u ≤ ε) ∧
  (∀ i j, i ≠ j → ∀ k ≤ n, ∀ x ∈ (V i).u, ∀ y ∈ (V j).u, d x ≠ D k y)

private theorem next_level [TopologicalSpace Y] [T2Space Y] (hd : Continuous d)
    {D : ℕ → Z → Y} (hD : ∀ n, Continuous (D n))
    {n : ℕ} (U : Node n → Cell d) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ V, Next D ε U V := by
  have hs : (univ ×ˢ univ ×ˢ Iic n : Set (Node (n+1) × Node (n+1) × ℕ)).Finite :=
    finite_univ.prod (finite_univ.prod (finite_Iic n))
  obtain ⟨W, hw, hsep⟩ := refine_family hd (fun i : Node (n+1) => U i.tail) hD hs
  choose V hv hdiam using fun i => shrink (W i) hε
  refine ⟨V, fun i => (hv i).trans (hw i), hdiam, ?_⟩
  intro i j hij k hk x hx y hy
  exact hsep (i,j,k) ⟨mem_univ _, mem_univ _, hk⟩ hij x
    (hv i (subset_closure hx)) y (hv j (subset_closure hy))

open CantorScheme

private theorem independent [CompleteSpace Z] [TopologicalSpace Y] [T2Space Y]
    (hd : Continuous d) {D : ℕ → Z → Y} (hD : ∀ n, Continuous (D n))
    (hu : ¬ (range d).Countable) :
    ∃ f : (ℕ → Bool) → Z, Continuous f ∧
      ∀ a b, a ≠ b → ∀ k, d (f a) ≠ D k (f b) := by
  obtain ⟨ε, _, hpos, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  have hex (n : ℕ) (U : Node n → Cell d) : ∃ V, Next D (ε (n+1)) U V :=
    next_level hd hD U (hpos _).1
  let root : Cell d := ⟨univ, isOpen_univ, by simpa using hu⟩
  let F : (n : ℕ) → Node n → Cell d := Nat.rec (motive := fun n => Node n → Cell d)
    (fun _ => root) (fun n U => (hex n U).choose)
  have step (n : ℕ) : Next D (ε (n+1)) (F n) (F (n+1)) := (hex n (F n)).choose_spec
  let A : List Bool → Set Z := fun l => (F l.length ⟨l,rfl⟩).u
  have anti : ClosureAntitone A := by
    intro l b
    exact (step l.length).1 ⟨b :: l, rfl⟩
  have level (n : ℕ) (i : Node n) : A i.val = (F n i).u := by
    rcases i with ⟨l, rfl⟩
    rfl
  have diam : VanishingDiam A := by
    intro a
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun _ => zero_le
    rw [eventually_atTop]
    refine ⟨1, ?_⟩
    rintro (_ | n) hn
    · exact (Nat.not_succ_le_zero _ hn).elim
    let i : Node (n+1) := ⟨PiNat.res a (n+1), PiNat.res_length _ _⟩
    change Metric.ediam (A i.val) ≤ _
    rw [level]
    exact (step n).2.1 i
  have hn : ∀ l, (A l).Nonempty := by
    intro l
    obtain ⟨x, hx, _⟩ := good_point (F l.length ⟨l, rfl⟩) (countable_empty : (∅ : Set Y).Countable)
    exact ⟨x, hx⟩
  have dom (a : ℕ → Bool) : a ∈ (inducedMap A).1 := by
    rw [anti.map_of_vanishingDiam diam hn]
    exact mem_univ _
  let f := fun a => (inducedMap A).2 ⟨a, dom a⟩
  have hmem (a : ℕ → Bool) (n : ℕ) :
      f a ∈ (F n ⟨PiNat.res a n, PiNat.res_length _ _⟩).u := by
    exact (level n ⟨PiNat.res a n, PiNat.res_length _ _⟩).subset
      (map_mem (A := A) ⟨a, dom a⟩ n)
  refine ⟨f, diam.map_continuous.comp (continuous_id.subtype_mk dom), ?_⟩
  intro a b hab k
  obtain ⟨m, hm⟩ : ∃ m, a m ≠ b m := not_forall.mp (mt funext hab)
  let n := max m k
  apply (step n).2.2 _ _ _ k (le_max_right _ _) (f a) (hmem a (n+1)) (f b) (hmem b (n+1))
  intro heq
  exact hm (PiNat.res_eq_res.mp (congrArg Subtype.val heq) (Nat.lt_succ_of_le (le_max_left _ _)))

end Metric

section Borel

variable {A B Z : Type*} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace Z] [StandardBorelSpace Z]

/-- Simultaneously make the inclusion in the ambient space and all
diagram maps continuous before building the Cantor scheme. -/
theorem borel_independent {π : Z → A} (hp : Measurable π)
    (D : ℕ → Z → B) (hm : ∀ n, Measurable (D n))
    (j : ℕ) (hu : ¬ (range (D j)).Countable) :
    ∃ f : (ℕ → Bool) → Z, Continuous (π ∘ f) ∧
      ∀ a b, a ≠ b → ∀ k, D j (f a) ≠ D k (f b) := by
  let := upgradeStandardBorel Z
  have h : Measurable (fun z => (π z, fun n => D n z)) :=
    hp.prodMk (Measurable.of_eval hm)
  obtain ⟨t, _, hc, ht⟩ := h.exists_continuous
  let := upgradeIsCompletelyMetrizable Z
  have hd : ∀ n, Continuous (D n) := fun n => (continuous_apply n).comp hc.snd
  obtain ⟨f, hf, ha⟩ := independent (hd j) hd hu
  exact ⟨f, hc.fst.comp hf, ha⟩

end Borel

end Diagrams

/-- If each realized diagram transfers across isomorphisms, thinness
implies that only countably many diagrams occur. Here `n` enumerates
the tuples of the fixed arity under consideration. -/
theorem ThinSource.countable_diagrams {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : Set X} {r : Setoid K} (h : ThinSource K r) (hk : MeasurableSet K)
    (D : ℕ → K → Y) (hm : ∀ n, Measurable (D n))
    (hr : ∀ x y : K, r.r x y → ∀ n, ∃ m, D n x = D m y) :
    (⋃ n, Set.range (D n)).Countable := by
  apply countable_iUnion
  intro j
  by_contra hu
  let : StandardBorelSpace K := hk.standardBorel
  obtain ⟨f, hf, ha⟩ := Diagrams.borel_independent
    (π := (Subtype.val : K → X)) measurable_subtype_coe D hm j hu
  have heq {a b : ℕ → Bool} (he : r.r (f a) (f b)) : a = b := by
    obtain ⟨k, hk'⟩ := hr _ _ he j
    by_contra hab
    exact ha a b hab k hk'
  have hi : Injective (Subtype.val ∘ f) := by
    intro a b hab
    have he : f a = f b := Subtype.ext hab
    apply heq
    rw [he]
  have hunc : Uncountable (ℕ → Bool) := by
    apply uncountable_iff_forall_not_surjective.mpr
    intro g hg
    obtain ⟨n, hn⟩ := hg (fun k => !(g k k))
    have h' : g n n = !(g n n) := congrFun hn n
    cases hv : g n n <;> simp [hv] at h'
  have hn : ¬ (range (Subtype.val ∘ f)).Countable := by
    intro hc
    apply Set.not_countable_univ (α := ℕ → Bool)
    apply (hc.preimage hi).mono
    exact fun x _ => ⟨x, rfl⟩
  obtain ⟨P, hp, hpne, hsub⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
    (isCompact_range hf).isClosed hn
  apply h.thin
  refine ⟨P, ?_, hpne, hp, ?_⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := hsub hx
    exact (f a).property
  · intro x y hx hy hxy
    obtain ⟨a, ha⟩ := hsub hx
    obtain ⟨b, hb⟩ := hsub hy
    have ex : f a = x := Subtype.ext ha
    have ey : f b = y := Subtype.ext hb
    subst x y
    exact congrArg f (heq hxy)

end Transfer
namespace Transfer.Relational

open Normal

/-- Coordinates of the complete relational diagram, including symbols
of arbitrary arity and repetitions among the arguments. -/
abbrev DiagramQuery (R : ℕ → Type*) (m : ℕ) :=
  Σ r : (Σ n, R n), Fin r.1 → Fin m

variable {R : ℕ → Type*} {m : ℕ}

private noncomputable def bits (M : Table R (Fin m)) : DiagramQuery R m → Bool := by
  classical
  exact fun q => decide (M q.1.1 q.1.2 q.2)

private theorem bits_measurable : Measurable (bits (R := R) (m := m)) := by
  classical
  apply Measurable.of_eval
  intro q
  exact (measurable_of_countable (fun p : Prop => decide p)).comp
    ((measurable_pi_apply q.2).comp
      ((measurable_pi_apply q.1.2).comp (measurable_pi_apply q.1.1)))

private theorem bits_injective : Function.Injective (bits (R := R) (m := m)) := by
  intro M N h
  funext n r x
  have hx := congrFun h ⟨⟨n, r⟩, x⟩
  exact propext (by simpa [bits] using congrArg (· = true) hx)

private theorem pull_measurable (x : Fin m → ℕ) :
    Measurable (fun M : Table R ℕ => pull M x) :=
  Measurable.of_eval fun n => Measurable.of_eval fun r => Measurable.of_eval fun y =>
    (measurable_pi_apply (x ∘ y)).comp ((measurable_pi_apply r).comp (measurable_pi_apply n))

variable (σ : Formula R 0)

/-- The structure induced on a tuple, in the entire expanded language. -/
def induced (x : Fin m → ℕ) (c : models σ) :
    Table R (Fin m) × Table (Name σ) (Fin m) :=
  (pull (read c.val) x, pull (expand σ (read c.val)) x)

theorem induced_measurable (x : Fin m → ℕ) : Measurable (induced σ x) :=
  ((pull_measurable x).comp (read_measurable.comp measurable_subtype_coe)).prodMk
    ((pull_measurable x).comp ((expansion_measurable σ).comp measurable_subtype_coe))

theorem induced_equiv {c d : models σ} {e : ℕ ≃ ℕ}
    (h : Preserves (read c.val) (read d.val) e) (x : Fin m → ℕ) :
    induced σ x c = induced σ (e ∘ x) d := by
  apply Prod.ext
  · funext n r y
    exact propext (h n r (x ∘ y))
  · funext n r y
    exact propext (expand_preserves σ h n r (x ∘ y))

/-- Section 1, for the relational normal form. This includes every labelled
induced structure on `Fin m`, and also pullbacks along tuples with repetitions. -/
theorem countable_induced [Countable (Σ n, R n)]
    (h : ThinSource (models σ) (iso σ)) (m : ℕ) :
    (⋃ x : Fin m → ℕ, Set.range (induced σ x)).Countable := by
  let : PolishSpace (Code R) := polish
  let : BorelSpace (Code R) := borel
  let : Countable (DiagramQuery R m) := by unfold DiagramQuery; infer_instance
  let : Countable (DiagramQuery (Name σ) m) := by unfold DiagramQuery; infer_instance
  let : PolishSpace ((DiagramQuery R m → Bool) × (DiagramQuery (Name σ) m → Bool)) := by
    constructor
  obtain ⟨a, ha⟩ := countable_iff_exists_surjective.mp (inferInstance : Countable (Fin m → ℕ))
  let b : (Table R (Fin m) × Table (Name σ) (Fin m)) →
      (DiagramQuery R m → Bool) × (DiagramQuery (Name σ) m → Bool) :=
    fun p => (bits p.1, bits p.2)
  have hb : Injective b := by
    intro p q hpq
    exact Prod.ext (bits_injective (congrArg Prod.fst hpq)) (bits_injective (congrArg Prod.snd hpq))
  have hm : Measurable b :=
    (bits_measurable.comp measurable_fst).prodMk (bits_measurable.comp measurable_snd)
  have hc := h.countable_diagrams (models_measurable σ)
    (fun n => b ∘ induced σ (a n)) (fun n => hm.comp (induced_measurable σ (a n))) (by
      rintro c d ⟨e,he⟩ n
      obtain ⟨k,hk⟩ := ha (e ∘ a n)
      exact ⟨k, by rw [hk]; exact congrArg b (induced_equiv σ he (a n))⟩)
  apply (hc.preimage hb).mono
  intro p hp
  obtain ⟨x, hx⟩ := mem_iUnion.mp hp
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := ha x
  exact mem_iUnion.mpr ⟨n,c,rfl⟩

end Transfer.Relational

