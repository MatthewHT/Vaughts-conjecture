/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelSemantic
import Transfer.DiagramMenu
import Transfer.RowsConcrete

/-!
# Reading the concrete first-order language

The sort and symbol indices are those of `Transfer.Concrete.signature`.
At a positive level n+1, a block symbol has one argument per vertex and
its last index denotes the global code of the diagram. Only the entries
in C.K.L n are searched, so every finite stage uses the same menu as
the concrete first-order axioms.
The supplied theory need not have a model for the Borel results.

For the final assembly, a comparison of rows with the semantic expansion
reduces all remaining identifications to allowed identifications of base
paths. Exceptional rows are counted by the row theorem. Only the residual
cases among represented paths need separate codes.
-/

open FirstOrder VaughtChallenge
open Transfer.ModelBorel Transfer.Sorted.Signature
open scoped Classical

namespace Transfer.Concrete.Readout

universe v
variable {R : ℕ → Type v} {σ : Normal.Formula R 0} {c : Normal.Codes σ}

def row : RowSymbols signature where
  value := SortId.value
  point := ball
  node := SortId.node
  lt := ⟨.lt,rfl⟩
  cut n := ⟨.threshold (n-1),rfl⟩
  mark n := ⟨.mark n,rfl⟩
  proj n := ⟨.proj n,rfl⟩
  lab n := ⟨.lab n,rfl⟩
  parent n := ⟨.parent n,rfl⟩

def vertices : VertexSymbols signature where
  toRowSymbols := row
  vertex := SortId.rep
  owner n := ⟨.owner n,rfl⟩
  transport n := ⟨.edge n,rfl⟩

variable (C : DiagramTypes.Coding c)

/-- Only the entries listed at the level are used. Each entry names a
block of positive size because the entry has a root. -/
noncomputable def entry (n : ℕ) (i : Fin (C.K.L n).card) : DiagramTypes.Entry c :=
  ((C.K.L n).equivFin.symm i).val

theorem entry_iff (n : ℕ) (d : DiagramTypes.Entry c) :
    d ∈ C.K.L n ↔ ∃ i, entry C n i = d := by
  constructor
  · intro h
    exact ⟨(C.K.L n).equivFin ⟨d,h⟩,congrArg Subtype.val
      ((C.K.L n).equivFin.symm_apply_apply ⟨d,h⟩)⟩
  · rintro ⟨i,rfl⟩
    exact ((C.K.L n).equivFin.symm i).property

noncomputable def book : BlockSymbols signature σ where
  toVertexSymbols := vertices
  length n := (C.K.L n).card
  first := by
    obtain ⟨d,_,h⟩ := C.K.seed
    exact ⟨0,Finset.card_pos.mpr ⟨d,h _⟩⟩
  data n i := (entry C n i).val
  symbol n i := by
    let d := (entry C n i).val
    have pos : 0 < d.n := Nat.zero_lt_of_lt d.root.isLt
    exact ⟨.block n (d.n-1) (C.code (entry C n i)), Nat.sub_add_cancel pos⟩

/-- The menu and the Borel search use the same arity and global code.
The local index `i` only enumerates the finite search space. -/
theorem in_menu {n : ℕ} (i : Fin (C.K.L n).card) :
    ((entry C n i).val.n,C.code (entry C n i)) ∈ C.menu.list n :=
  (C.code_mem _).mpr ((entry_iff C n _).mpr ⟨i,rfl⟩)

theorem menu_iff (n k b : ℕ) :
    (k,b) ∈ C.menu.list n ↔
    ∃ i : Fin (C.K.L n).card, (entry C n i).val.n = k ∧ C.code (entry C n i) = b := by
  rw [C.mem_list]
  constructor
  · rintro ⟨d,hd,rfl,rfl⟩
    obtain ⟨i,rfl⟩ := (entry_iff C n d).mp hd
    exact ⟨i,rfl,rfl⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨_,(entry_iff C n _).mpr ⟨i,rfl⟩,rfl,rfl⟩

variable (T : L.Theory)

abbrev Input := row.Domain T

noncomputable abbrev labels := (book C).labels T

abbrev Output := (labels C T).positions.Domain

def source (z : Output C T) : Input T := z.val.val.val

/-- The tables in the readout come from the supplied first-order model. -/
theorem original (z : Output C T) :
    (labels C T).original row.input z = tables (source C T z).val := rfl

theorem source_eq {M : NatModel T} {z : Output C T}
    (h : (labels C T).original row.input z = tables M) :
    (source C T z).val = M := tables_injective T h

theorem embedding : MeasurableEmbedding (row.input (T := T)) :=
  row.input_embedding T

theorem output_embedding :
    MeasurableEmbedding ((labels C T).original row.input) :=
  (book C).original_embedding T

theorem borel_code : Measurable (labels C T).code :=
  (labels C T).code_measurable

noncomputable abbrev Exceptions := missed T (labels C T) row.input

theorem borel_exceptions : MeasurableSet (Exceptions C T) :=
  (book C).measurable_exceptions T

/-- The condition of being outside the Borel domain consists of the row
exception, a finite vertex quotient, inconsistent position tests, or a
finite position quotient. The two finiteness tests include emptiness. -/
theorem in_domain (M : NatModel T) :
    M ∉ Exceptions C T ↔ ∃ h : M ∈ row.good T,
      ∃ hv : (vertices.survivors T).large ⟨M,h⟩,
      ∃ law : (labels C T).lawful ⟨⟨M,h⟩,hv⟩,
      (labels C T).positions.large ⟨⟨⟨M,h⟩,hv⟩,law⟩ := by
  classical
  change (¬ ¬ ∃ u : Output C T, (labels C T).original row.input u = tables M) ↔ _
  rw [not_not]
  constructor
  · rintro ⟨u,hu⟩
    obtain rfl := source_eq C T hu
    exact ⟨u.val.val.val.property,u.val.val.property,u.val.property,u.property⟩
  · rintro ⟨h,hv,law,hp⟩
    exact ⟨⟨⟨⟨⟨M,h⟩,hv⟩,law⟩,hp⟩,rfl⟩



section Semantics

variable {I X Y : Type} [Preorder I] {D : Joint.Data I X}
  {A : Normal.Table R Y}

/-- On represented paths with the finite block comparisons, the
exceptional case is precisely a finite vertex or label quotient. -/
theorem accepted_iff {M : Input T} {h : vertices.Identifies M D}
    (F : (book C).Records h A) :
    M.val ∉ Exceptions C T ↔ Infinite D.system.Decoded ∧ Infinite Y :=
  F.accepted_iff

/-- The Borel enumeration of the labelled quotient agrees with the
semantic structure recovered from the continuing blocks. -/
theorem decoded (u : Output C T) {h : vertices.Identifies (source C T u) D}
    (F : (book C).Records h A) :
    ∃ e : ℕ ≃ Y, Normal.Preserves (Relational.read ((labels C T).code u)) A e :=
  F.correct u (original C T u)

end Semantics

section Coordinates
open Rows

private noncomputable def sortEquiv {Z : Type} {M : Model} {s : SortId} (f : Z → ℕ)
    (inj : Function.Injective f) (ran : ∀ i, mem M s i ↔ ∃ z, f z = i) :
    Z ≃ signature.Carrier M s :=
  Equiv.ofBijective (fun z => ⟨f z,(ran _).mpr ⟨z,rfl⟩⟩)
    ⟨fun _ _ e => inj (congrArg Subtype.val e),by
      rintro ⟨i,hi⟩
      obtain ⟨z,hz⟩ := (ran i).mp hi
      exact ⟨z,Subtype.ext hz⟩⟩

private noncomputable def scale (B : Base) : B.I ≃ {v : WithTop B.I // v < ⊤} :=
  Equiv.ofBijective (fun x => ⟨↑x,WithTop.coe_lt_top x⟩)
    ⟨fun _ _ h => WithTop.coe_injective (congrArg Subtype.val h),by
      rintro ⟨v,hv⟩
      obtain ⟨x,rfl⟩ := WithTop.ne_top_iff_exists.mp hv.ne
      exact ⟨x,rfl⟩⟩

private theorem tuple1 (a : ℕ) : (fun _ : Fin 1 => a) = ![a] := by
  ext i
  fin_cases i
  rfl

private theorem tuple2 (a b : ℕ) : pair a b = ![a,b] := by
  ext i
  fin_cases i <;> rfl

variable {T} {M : NatModel T} {B : Base} {E : Expansion B}

/-- Any coordinate interpretation supplied by the marked-row axioms
yields the needed identification of the measurable path, with no further
choice of a path or ordering of the marked balls. -/
noncomputable def ofCoordinates (C : Coordinates M.val B E.A)
    (h : C.Interprets E.tower E.marking) : row.Interprets M E.row where
  values := (scale B).symm.trans (sortEquiv C.i C.injI C.ranI)
  points n := sortEquiv (C.a n) (C.injA n) (C.ranA n)
  nodes n := sortEquiv (C.x n) (C.injX n) (C.ranX n)
  order v w := by
    obtain ⟨x,rfl⟩ := (scale B).surjective v
    obtain ⟨y,rfl⟩ := (scale B).surjective w
    rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply,tuple2]
    exact (C.order x y).trans WithTop.coe_lt_coe.symm
  threshold n v := by
    obtain ⟨x,rfl⟩ := (scale B).surjective v
    rw [Equiv.trans_apply,Equiv.symm_apply_apply,tuple1]
    exact (C.constants (n-1) (C.i x)).trans (C.injI.eq_iff.trans WithTop.coe_inj.symm)
  marks n a := by
    apply Iff.trans _ (E.marked n a).symm
    apply Iff.trans _ (h.marking n a)
    cases n with
    | zero => exact iff_of_true trivial (C.ma 0 a)
    | succ n => rw [RowSymbols.marked,tuple1]; rfl
  projection n a b := by
    rw [tuple2]
    exact h.projections n a b
  labels n a u := by
    apply Iff.trans _ (h.labels n a u)
    cases n with
    | zero => rfl
    | succ n => rw [RowSymbols.labelled,tuple2]; rfl
  parents n u v := by
    rw [tuple2]
    exact C.tree n u v

/-- The represented portion of any typed presentation with the row axioms
has an expansion whose semantic row yields exactly the computed path. -/
theorem expansion_of_theory {A : ℕ → Type} (C : Coordinates M.val B A)
    (h : RowTheory M.val) :
    ∃ E : Expansion B, Nonempty (row.Interprets M E.row) := by
  exact ⟨C.expansion h,⟨ofCoordinates (M := M) (E := C.expansion h) C (C.interpreted h)⟩⟩

end Coordinates

/-- Compare a presentation with a semantic row. The fields of
`RowSymbols.Interprets` are statements about the unary predicates and
the individual graph relations, with the actual varying sort carriers. -/
structure Interpretation (T : L.Theory) where
  family : Rows.Family (NatModel T)
  explains : ∀ M, row.Interprets M (family.M M).row
  equivalence : ∀ M N, family.iso.r M N ↔ signature.Equivalent M.val N.val

namespace Interpretation

variable {T} (A : Interpretation T)

theorem good_iff (M : NatModel T) : M ∈ row.good T ↔ (A.family.M M).Good :=
  (A.explains M).good_iff

theorem path_eq (M : Input T) (n : ℕ) :
    row.path M n = ((A.explains M.val).nodes n
      ((A.family.M M.val).path ((A.good_iff _).mp M.property) n)).val :=
  (A.explains M.val).path_eq M.property ((A.family.M M.val).reads _) n

/-- Matching the two paths over an allowed isomorphism of the base. -/
def matchPath (M N : Input T) : Prop :=
  ∃ e, A.family.allowed M.val N.val e ∧ ∀ n,
    e.labels n ((A.family.M M.val).path ((A.good_iff _).mp M.property) n) =
      (A.family.M N.val).path ((A.good_iff _).mp N.property) n

theorem match_iff (M N : Input T) :
    A.matchPath M N ↔ signature.Equivalent M.val.val N.val.val :=
  (A.family.good_iff ((A.good_iff _).mp M.property)
    ((A.good_iff _).mp N.property)).symm.trans (A.equivalence _ _)

abbrev Residual (C : DiagramTypes.Coding c) (T : L.Theory) :=
  {M : Input T // M.val ∈ Exceptions C T}

/-- A code is required only for missed models with cofinal and represented
rows. Countability in the other cases follows from row classification. -/
theorem exception_index {Y : Type*} [Countable Y] (finiteCode : Residual C T → Y)
    (finiteLift : ∀ a b, finiteCode a = finiteCode b → A.matchPath a.val b.val) :
    ∃ index : Exceptions C T → ℕ, ∀ a b, index a = index b →
      signature.Equivalent a.val.val b.val.val := by
  let idGood (a : Exceptions C T) (ha : (A.family.M a.val).Good) : Residual C T :=
    ⟨⟨a.val,(A.good_iff _).mpr ha⟩,a.property⟩
  obtain ⟨code,hcode⟩ := A.family.index_on (fun M => M ∈ Exceptions C T)
    (fun i h => finiteCode (idGood i h))
    (fun i j hi hj he => finiteLift (idGood i hi) (idGood j hj) he)
  exact ⟨code,fun a b he => (A.equivalence _ _).mp (hcode a b he)⟩

end Interpretation


open Normal Normal.Lift Normal.Admission

/-- A labelled semilattice from a path need only provide legal finite
tables on its principal ideals. Correctness of all subformula names and
truth of the infinitary sentence follow from these finite hypotheses. -/
structure FiniteData (c : Codes σ) (x : Relational.Code R) where
  order : SemilatticeSup ℕ
  chart : @Chart ℕ ℕ order
  E : Table (Name σ) ℕ
  tables : letI := order; DiagramTypes.HasTables c (Relational.read x) E chart

def FiniteData.toLocal {x : Relational.Code R} (p : FiniteData c x) : LocalDiagram c x := by
  letI := p.order
  have h : DiagramTypes.HasTables c (Relational.read x) p.E p.chart := p.tables
  exact ⟨p.order,p.chart,p.E,h.local_data.1,h.local_data.2⟩

/-- The remaining conditions use the path and the actual finite catalogue.
There are no measurable-space fields or requested choices of representatives. -/
structure Conditions (C : DiagramTypes.Coding c) (T : L.Theory) where
  typing : signature.axioms ⊆ T
  segments : ∀ M N : NatModel T, ∀ k, signature.Prefix M.val N.val k
  semantic : Interpretation T
  finiteCode : Interpretation.Residual C T → Option (Bool × DiagramTypes.Entry c)
  finiteLift : ∀ a b, finiteCode a = finiteCode b → semantic.matchPath a.val b.val
  localData : ∀ u : Output C T, FiniteData c ((labels C T).code u)
  lift : ∀ u v, DiagramTypes.repSameTables (localData u).toLocal.diagram (localData v).toLocal.diagram →
    semantic.matchPath (source C T u) (source C T v)
  recover : ∀ u v, Clean (source C T u).val → Clean (source C T v).val →
    semantic.matchPath (source C T u) (source C T v) →
    DiagramTypes.repSameTables (localData u).toLocal.diagram (localData v).toLocal.diagram
  realize : ∀ a : Relational.models σ, ∀ P : Normal.Admission.Representation c a,
    ∃ u, Clean (source C T u).val ∧ DiagramTypes.repSameTables (localData u).toLocal.diagram P

namespace Conditions

variable {C T} (H : Conditions C T)
include H

/-- The concrete model-theoretic hypotheses provide every field in the
sorted presentation theorem, including the exceptional index and Borel
embedding. -/
theorem assemble :
    Nonempty (DiagramData T (labels C T) row.input c) := by
  have := C.K.countable
  obtain ⟨index,classify⟩ := H.semantic.exception_index C H.finiteCode H.finiteLift
  refine ⟨⟨H.typing,embedding T,H.segments,index,classify,(fun u => (H.localData u).toLocal),?_,?_,?_⟩⟩
  · intro M N x y hx hy he
    obtain rfl := source_eq C T hx
    obtain rfl := source_eq C T hy
    exact (H.semantic.match_iff _ _).mp
      (H.lift _ _ ((DiagramTypes.repSameTables_iff _ _).mpr he))
  · intro M N x y hx hy cm cn he
    obtain rfl := source_eq C T hx
    obtain rfl := source_eq C T hy
    exact (DiagramTypes.repSameTables_iff _ _).mp (H.recover _ _ cm cn ((H.semantic.match_iff _ _).mpr he))
  · intro a P
    obtain ⟨u,hu,hm⟩ := H.realize a P
    exact ⟨(source C T u).val,u,rfl,hu,(DiagramTypes.repSameTables_iff _ _).mp hm⟩


theorem presentation :
    Nonempty (Presentation (Relational.models σ) (Relational.iso σ)) := by
  obtain ⟨d⟩ := H.assemble
  exact d.presentation Concrete.unbounded

end Conditions

/-- Remaining model-theoretic construction for the concrete signature
and the fixed finite catalogue. -/
def Construction (σ : Normal.Formula R 0) : Prop :=
  ∀ c : Normal.Codes σ, DiagramTypes.CountableDiagrams σ →
    (Relational.models σ).Nonempty → ∃ (C : DiagramTypes.Coding c) (T : L.Theory),
      Nonempty (Conditions C T)

theorem sorted (build : Construction σ) : SortedConstruction R σ := by
  intro c hc hn
  obtain ⟨C,T,⟨H⟩⟩ := build c hc hn
  exact ⟨signature,inferInstance,inferInstance,Concrete.unbounded,T,Input T,inferInstance,
    vertices.survivors T,(book C).blocks T,labels C T,row.input,H.assemble⟩

end Transfer.Concrete.Readout

#print axioms Transfer.ModelBorel.range_tables_measurable
#print axioms Transfer.ModelBorel.tables_embedding
#print axioms Transfer.Concrete.Readout.borel_code
#print axioms Transfer.Concrete.Readout.sorted

