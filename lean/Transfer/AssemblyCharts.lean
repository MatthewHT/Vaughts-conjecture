/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Assembly
import Transfer.ChartIso

/-!
# From sorted models with locally admissible diagrams to a presentation

Use one numbering of subformulas. The readout is tested only on the
individual finite lists, without assuming that the resulting infinite
structure satisfies the sentence. The input model is recovered from those
tests. The realization hypothesis concerns diagrams, and the two comparison
hypotheses concern identifications of their finite lists.
-/

namespace Transfer

open VaughtChallenge Normal Normal.Lift Normal.Admission Relational Readout

universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ}

/-- Local data on the ordered set of decoded vertices, after enumerating
both vertices and labels. -/
structure LocalDiagram (c : Codes σ) (x : Code R) where
  order : SemilatticeSup ℕ
  chart : @Chart ℕ ℕ order
  E : Table (Name σ) ℕ
  valid : @Valid ℕ ℕ R σ E c order chart
  allowed : ∀ t, Allowed σ (read x) E {a | a ∈ chart.labels t}

namespace LocalDiagram
variable {x : Code R} (p : LocalDiagram c x)

theorem correct : x ∈ models σ ∧ p.E = expand σ (read x) := by
  let := p.order
  exact recovers p.E c p.valid (read x) p.allowed

def model : models σ := ⟨x,p.correct.1⟩

def diagram : Representation c p.model where
  order := p.order
  chart := p.chart
  valid := by
    change @Valid ℕ ℕ R σ (expand σ (read x)) c p.order p.chart
    rw [← p.correct.2]
    exact p.valid

end LocalDiagram

namespace Sorted.Signature

variable {S : Signature} {T : S.lang.Theory} {X : Type} [MeasurableSpace X]
    {D : Occurrences X} {B : Blocks D} {L : Labels B R} {input : X → Tables S.lang}

def missed (T : S.lang.Theory) (L : Labels B R) (input : X → Tables S.lang) :
    Set (NatModel T) := {M | ¬ ∃ u, L.original input u = tables M}

/-- The mathematical conditions on the sorted theory. The index counts
only exceptional sorted types. All other comparisons take place on the
decorated finite lists. -/
structure DiagramData (T : S.lang.Theory) (L : Labels B R)
    (input : X → Tables S.lang) (c : Codes σ) where
  typing : S.axioms ⊆ T
  embedding : MeasurableEmbedding input
  segments : ∀ M N : NatModel T, ∀ k, S.Prefix M.val N.val k
  index : missed T L input → ℕ
  classify : ∀ x y, index x = index y → S.Equivalent x.val.val y.val.val
  localData : ∀ u : L.positions.Domain, LocalDiagram c (L.code u)
  lift : ∀ (M N : NatModel T) (u v : L.positions.Domain),
    L.original input u = tables M → L.original input v = tables N →
    (localData u).diagram.Matches (localData v).diagram → S.Equivalent M.val N.val
  recover : ∀ (M N : NatModel T) (u v : L.positions.Domain),
    L.original input u = tables M → L.original input v = tables N →
    Clean M → Clean N → S.Equivalent M.val N.val →
    (localData u).diagram.Matches (localData v).diagram
  realize : ∀ a : models σ, ∀ P : Representation c a,
    ∃ (M : NatModel T) (u : L.positions.Domain),
      L.original input u = tables M ∧ Clean M ∧ (localData u).diagram.Matches P

def DiagramData.classification (d : DiagramData T L input c) :
    Classification T L input σ where
  typing := d.typing
  embedding := d.embedding
  segments := d.segments
  index x := d.index ⟨x.val,fun ⟨u,hu⟩ => x.property ⟨u,hu,(d.localData u).correct.1⟩⟩
  classify x y h := d.classify
    ⟨x.val,fun ⟨u,hu⟩ => x.property ⟨u,hu,(d.localData u).correct.1⟩⟩
    ⟨y.val,fun ⟨u,hu⟩ => y.property ⟨u,hu,(d.localData u).correct.1⟩⟩ h
  lift M N u v hu hv _ _ e := d.lift M N u v hu hv
    (((d.localData u).diagram.matches_iff (d.localData v).diagram).mpr e)
  respect M N u v hu hv cm cn _ _ e :=
    ((d.localData u).diagram.matches_iff (d.localData v).diagram).mp
      (d.recover M N u v hu hv cm cn e)
  onto a := by
    obtain ⟨P⟩ := represent c a
    obtain ⟨M,u,h,clean,hp⟩ := d.realize a P
    exact ⟨M,u,h,clean,(d.localData u).correct.1,((d.localData u).diagram.matches_iff P).mp hp⟩

theorem DiagramData.presentation [Countable S.Idx] [∀ n, Countable (S.symbol n)]
    (d : DiagramData T L input c) (hu : S.Unbounded) :
    Nonempty (Presentation (models σ) (Relational.iso σ)) :=
  d.classification.presentation hu

end Sorted.Signature

/-- The remaining existence problem for the sorted first-order theory.
The measurable domain can be taken inside its space of presentation tables. -/
def SortedConstruction (R : ℕ → Type v) (σ : Formula R 0) : Prop :=
  ∀ c : Codes σ, (∀ m, (⋃ x : Fin m → ℕ, Set.range (induced σ x)).Countable) →
    (models σ).Nonempty →
    ∃ (S : Sorted.Signature) (_ : Countable S.Idx) (_ : ∀ n, Countable (S.symbol n))
      (_ : S.Unbounded) (T : S.lang.Theory) (X : Type) (_ : MeasurableSpace X)
      (D : Occurrences X) (B : Blocks D) (L : Labels B R) (input : X → Tables S.lang),
      Nonempty (Sorted.Signature.DiagramData T L input c)

theorem of_sorted_construction (h : SortedConstruction R σ) : Construction R σ := by
  intro count nonempty
  obtain ⟨c⟩ := codes_exist σ
  obtain ⟨S,hi,hs,hu,T,X,m,D,B,L,input,⟨d⟩⟩ := h c count nonempty
  exact d.presentation hu

end Transfer

#print axioms Transfer.Sorted.Signature.DiagramData.presentation
#print axioms Transfer.of_sorted_construction
