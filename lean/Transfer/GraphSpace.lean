/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.GraphTable

/-!
# Codes for graphs preserve the source problem

An arbitrary table of function values and relation bits is recoverable
from its graph. Evaluation of the graph map is continuous in each
coordinate. The inverse on its range is also continuous, since a
single true graph coordinate determines a function value. Perfect
antichains therefore pull back to perfect antichains directly.
-/

namespace Transfer.Graph
open FirstOrder Normal Relational
open scoped Classical Topology
noncomputable section

universe u v
variable {L : Language.{u,v}}

theorem read_graphs (z : Tables L) :
    read (relationalize z) = graphs L (structureOf z) := by
  funext k r x
  apply propext
  change decide (graphs L (structureOf z) k r x) = true ↔ _
  exact decide_eq_true_iff

theorem read_rel (z : Tables L) {k} (r : L.Relations k) (x : Fin k → ℕ) :
    read (relationalize z) k (.rel r) x ↔ z.2 ⟨⟨k,r⟩,x⟩ = true := by
  rw [read_graphs]
  rfl

theorem read_graph (z : Tables L) {k} (f : L.Functions k) (x : Fin (k+1) → ℕ) :
    read (relationalize z) (k+1) (.graph f) x ↔ x 0 = z.1 ⟨⟨k,f⟩,Fin.tail x⟩ := by
  rw [read_graphs]
  rfl

theorem read_cons (z : Tables L) {k} (f : L.Functions k) (x : Fin k → ℕ) (b : ℕ) :
    read (relationalize z) (k+1) (.graph f) (Fin.cons b x) ↔ b = z.1 ⟨⟨k,f⟩,x⟩ := by
  rw [read_graph,Fin.cons_zero,Fin.tail_cons]

theorem good_graph (z : Tables L) : Good (relationalize z) := by
  intro k f x
  exact ⟨_,(read_cons z f x _).mpr rfl,fun b => (read_cons z f x b).mp⟩

abbrev Domain (L : Language.{u,v}) := {c : Code (Symbol L) // Good c}

def recover (c : Domain L) : Tables L :=
  (fun q => (c.property q.1.1 q.1.2 q.2).exists.choose,
   fun q => c.val ⟨⟨q.1.1,.rel q.1.2⟩,q.2⟩)

theorem recover_iff (c : Domain L) {k} (f : L.Functions k) (x : Fin k → ℕ) (b : ℕ) :
    b = (recover c).1 ⟨⟨k,f⟩,x⟩ ↔ read c.val (k+1) (.graph f) (Fin.cons b x) := by
  have h := c.property k f x
  exact ⟨by rintro rfl; exact h.exists.choose_spec,fun hb => h.unique hb h.exists.choose_spec⟩

private theorem bit_eq {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem recover_left (z : Tables L) : recover ⟨relationalize z,good_graph z⟩ = z := by
  apply Prod.ext
  · funext q
    obtain ⟨⟨k,f⟩,x⟩ := q
    exact ((recover_iff ⟨relationalize z,good_graph z⟩ f x _).mpr ((read_cons z f x _).mpr rfl)).symm
  · funext q
    obtain ⟨⟨k,r⟩,x⟩ := q
    exact bit_eq (read_rel z r x)

theorem recover_right (c : Domain L) : relationalize (recover c) = c.val := by
  funext q
  obtain ⟨⟨n,r⟩,x⟩ := q
  apply bit_eq
  cases r with
  | rel r => exact read_rel (recover c) r x
  | graph f =>
    refine (read_graph (recover c) f x).trans ?_
    have h := recover_iff c f (Fin.tail x) (x 0)
    rw [Fin.cons_self_tail] at h
    exact h

theorem good_iff (c : Code (Symbol L)) : Good c ↔ ∃ z, relationalize z = c :=
  ⟨fun h => ⟨recover ⟨c,h⟩,recover_right _⟩,by rintro ⟨z,rfl⟩; exact good_graph z⟩

theorem relationalize_injective : Function.Injective (relationalize (L := L)) := by
  intro z w e
  have h : (⟨relationalize z,good_graph z⟩ : Domain L) = ⟨relationalize w,good_graph w⟩ :=
    Subtype.ext e
  exact (recover_left z).symm.trans ((congrArg recover h).trans (recover_left w))

theorem equiv_iff (z w : Tables L) :
    Nonempty (@Language.Equiv L ℕ ℕ (structureOf z) (structureOf w)) ↔
      ∃ e : ℕ ≃ ℕ, Preserves (read (relationalize z)) (read (relationalize w)) e := by
  constructor
  · rintro ⟨e⟩
    let g := @Language.Equiv.toEquiv L ℕ ℕ (structureOf z) (structureOf w) e
    refine ⟨g,?_⟩
    intro k r x
    cases r with
    | rel r =>
      rw [read_graphs,read_graphs]
      exact (@Language.Equiv.map_rel' L ℕ ℕ (structureOf z) (structureOf w) e _ r x).symm
    | @graph m f =>
      rw [read_graph,read_graph]
      have eq : g (z.1 ⟨⟨m,f⟩,Fin.tail x⟩) = w.1 ⟨⟨m,f⟩,Fin.tail (g ∘ x)⟩ :=
        @Language.Equiv.map_fun' L ℕ ℕ (structureOf z) (structureOf w) e m f (Fin.tail x)
      rw [← eq]
      exact g.injective.eq_iff.symm
  · rintro ⟨e,h⟩
    refine ⟨@Language.Equiv.mk L ℕ ℕ (structureOf z) (structureOf w) e ?_ ?_⟩
    · intro k f x
      let y := z.1 ⟨⟨k,f⟩,x⟩
      have hf := (h (k+1) (.graph f) (Fin.cons y x)).mp ((read_cons z f x y).mpr rfl)
      have eq : e ∘ Fin.cons y x = Fin.cons (e y) (e ∘ x) := by
        funext i
        cases i using Fin.cases <;> simp
      rw [eq,read_cons] at hf
      exact hf
    · intro k r x
      have hr := (h _ (.rel r) x).symm
      rw [read_graphs,read_graphs] at hr
      exact hr

theorem continuous_relationalize : Continuous (relationalize (L := L)) := by
  apply continuous_pi
  rintro ⟨⟨k,r⟩,x⟩
  cases r with
  | rel r =>
    have he : (fun z : Tables L => relationalize z ⟨⟨_,.rel r⟩,x⟩) =
        (fun z => z.2 ⟨⟨_,r⟩,x⟩) :=
      funext fun z => bit_eq (read_rel z r x)
    rw [he]
    exact (continuous_apply _).comp continuous_snd
  | graph f =>
    let test : ℕ → Bool := fun b => decide (x 0 = b)
    have he : (fun z : Tables L => relationalize z ⟨⟨_,.graph f⟩,x⟩) =
        (fun z => test (z.1 ⟨⟨_,f⟩,Fin.tail x⟩)) :=
      funext fun z => bit_eq ((read_graph z f x).trans decide_eq_true_iff.symm)
    rw [he]
    exact (show Continuous test from continuous_of_discreteTopology).comp
      ((continuous_apply _).comp continuous_fst)

theorem continuous_recover : Continuous (recover (L := L)) := by
  change Continuous fun c : Domain L => ((recover c).1,(recover c).2)
  apply Continuous.prodMk
  · apply continuous_pi
    rintro ⟨⟨k,f⟩,x⟩
    rw [continuous_def]
    intro s _
    apply isOpen_iff_mem_nhds.mpr
    intro c hc
    let b := (recover c).1 ⟨⟨k,f⟩,x⟩
    let q : Query (Symbol L) := ⟨⟨k+1,.graph f⟩,Fin.cons b x⟩
    have cont : Continuous (fun d : Domain L => d.val q) :=
      (continuous_apply q).comp continuous_subtype_val
    have hv : {d : Domain L | d.val q = true} ∈ 𝓝 c :=
      ((isOpen_discrete {true}).preimage cont).mem_nhds ((recover_iff c f x b).mp rfl)
    apply Filter.mem_of_superset hv
    intro d hd
    change (recover d).1 ⟨⟨k,f⟩,x⟩ ∈ s
    rw [← (recover_iff d f x b).mpr hd]
    exact hc
  · apply continuous_pi
    intro q
    exact (continuous_apply (⟨⟨q.1.1,.rel q.1.2⟩,q.2⟩ : Query (Symbol L))).comp continuous_subtype_val

theorem perfect_preimage {P : Set (Code (Symbol L))} (hp : Perfect P)
    (hg : ∀ c ∈ P, Good c) : Perfect (relationalize ⁻¹' P) := by
  refine ⟨hp.closed.preimage continuous_relationalize,preperfect_iff_nhds.mpr ?_⟩
  intro z hz U hu
  let c : Domain L := ⟨relationalize z,good_graph z⟩
  have hu' : U ∈ 𝓝 (recover c) := by rwa [show recover c = z from recover_left z]
  have h := continuous_recover.continuousAt.preimage_mem_nhds hu'
  obtain ⟨V,hv,sub⟩ := (mem_nhds_subtype {d : Code (Symbol L) | Good d} c _).mp h
  obtain ⟨d,⟨hd,hp'⟩,ne⟩ := preperfect_iff_nhds.mp hp.acc c.val hz V hv
  let w : Domain L := ⟨d,hg d hp'⟩
  refine ⟨recover w,⟨@sub w hd,?_⟩,?_⟩
  · change relationalize (recover w) ∈ P
    rw [recover_right]
    exact hp'
  · intro eq
    exact ne ((recover_right w).symm.trans (congrArg relationalize eq))

/-- The graph presentation preserves uncountably many isomorphism
classes and reflects any perfect antichain to the original space. -/
theorem thin (σ : Normal.Formula (Symbol L) 0) {K : Set (Tables L)} {r : Setoid K}
    (h : ThinSource K r)
    (hg : ∀ c ∈ Relational.models σ, Good c)
    (sat : ∀ z, relationalize z ∈ Relational.models σ ↔ z ∈ K)
    (iso : ∀ z w : K, r.r z w ↔
      Nonempty (@Language.Equiv L ℕ ℕ (structureOf z.val) (structureOf w.val))) :
    ThinSource (Relational.models σ) (Relational.iso σ) := by
  let f : K → Relational.models σ := fun z => ⟨relationalize z.val,(sat _).mpr z.property⟩
  have iff_iso (z w : K) : r.r z w ↔ (Relational.iso σ).r (f z) (f w) :=
    (iso z w).trans (equiv_iff _ _)
  constructor
  · let g : Quotient r → Quotient (Relational.iso σ) :=
      Quotient.lift (fun z => Quotient.mk (Relational.iso σ) (f z))
        (fun z w hzw => Quotient.sound ((iff_iso z w).mp hzw))
    have hi : Function.Injective g := by
      intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro z w eq
      exact Quotient.sound ((iff_iso z w).mpr (@Quotient.exact _ (Relational.iso σ) (f z) (f w) eq))
    apply not_countable_iff.mp
    intro hc
    exact (not_countable_iff.mpr h.many) hi.countable
  · rintro ⟨P,hP,⟨c,hc⟩,hp,indep⟩
    obtain ⟨z,rfl⟩ := (good_iff c).mp (hg c (hP hc))
    refine h.thin ⟨relationalize ⁻¹' P,fun x hx => (sat x).mp (hP hx),⟨z,hc⟩,
      perfect_preimage hp (fun c h => hg c (hP h)),?_⟩
    intro x y hx hy rxy
    have eq := indep (f x) (f y) hx hy ((iff_iso _ _).mp rxy)
    exact Subtype.ext (relationalize_injective (congrArg Subtype.val eq))

end
end Transfer.Graph

#print axioms Transfer.Graph.good_iff
#print axioms Transfer.Graph.equiv_iff
#print axioms Transfer.Graph.thin
