/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelPath
import Transfer.AssemblyCharts
import Transfer.Joint
import Transfer.DiagramTypes

/-!
# Reading the survivor and list quotients directly from one-sorted tables

A representative index is a pair (level, element of the presentation).
The elements are tested against the sort predicate and the graph of
the owner map at the recovered node. The next graph is read at the
recovered child. A block index consists of a level, a finite symbol of
that level and an injective tuple of actual elements. Local tests on
the lists in a block are constant lookup operations on the finite
diagram associated to that symbol.
-/

open FirstOrder VaughtChallenge Set
open Transfer.ModelBorel
open scoped Classical

namespace Transfer.Sorted.Signature

open Readout

variable {S : Signature} {T : S.lang.Theory}

/-- Symbols for assigning representatives to nodes and transporting
them. The arity-three graph uses the order (child, source, target). Index n refers to representatives at level n+1. -/
structure VertexSymbols (S : Signature) extends RowSymbols S where
  vertex : ℕ → S.Idx
  owner : ℕ → S.symbol 2
  transport : ℕ → S.symbol 3

namespace VertexSymbols

variable (G : VertexSymbols S)

abbrev Input (T : S.lang.Theory) := G.toRowSymbols.Domain T

def active (M : G.Input T) (i : ℕ) : Prop :=
  let p := Nat.unpair i
  S.member M.val.val (G.vertex p.1) p.2 ∧
    S.holds M.val.val (G.owner p.1) (pair p.2 (G.path M (p.1+1)))

def edge (M : G.Input T) (i j : ℕ) : Prop :=
  let p := Nat.unpair i
  let q := Nat.unpair j
  q.1 = p.1 + 1 ∧ G.active M i ∧ G.active M j ∧
    S.holds M.val.val (G.transport p.1) (Fin.cons (G.path M (p.1+2)) (pair p.2 q.2))

@[simp] theorem active_at (M : G.Input T) (n a : ℕ) :
    G.active M (Nat.pair n a) ↔ S.member M.val.val (G.vertex n) a ∧
      S.holds M.val.val (G.owner n) (pair a (G.path M (n+1))) := by
  simp [active]

@[simp] theorem edge_at (M : G.Input T) (n a b : ℕ) :
    G.edge M (Nat.pair n a) (Nat.pair (n+1) b) ↔
      G.active M (Nat.pair n a) ∧ G.active M (Nat.pair (n+1) b) ∧
      S.holds M.val.val (G.transport n) (Fin.cons (G.path M (n+2)) (pair a b)) := by
  simp only [edge,Nat.unpair_pair,true_and]

variable [Countable S.Idx] [∀ n, Countable (S.symbol n)]

theorem active_measurable (i : ℕ) : Measurable (fun M : G.Input T => G.active M i) := by
  let p := Nat.unpair i
  exact ((member_measurable (G.vertex p.1) p.2).comp measurable_subtype_coe).and
    (G.at_path (p.1+1) (fun M u => S.holds M.val (G.owner p.1) (pair p.2 u))
      (fun _ => holds_measurable _ _))

theorem edge_measurable (i j : ℕ) : Measurable (fun M : G.Input T => G.edge M i j) := by
  let p := Nat.unpair i
  let q := Nat.unpair j
  exact Measurable.and measurable_const ((G.active_measurable i).and
    ((G.active_measurable j).and (G.at_path (p.1+2)
      (fun M u => S.holds M.val (G.transport p.1) (Fin.cons u (pair p.2 q.2)))
      (fun _ => holds_measurable _ _))))

noncomputable def edges (T : S.lang.Theory) : Edges (G.Input T) :=
  Edges.ofGraph G.active G.edge G.active_measurable G.edge_measurable

noncomputable abbrev survivors (T : S.lang.Theory) := (G.edges T).vertices

theorem moves {M : G.Input T} {i : ℕ} (he : ∃ j, G.edge M i j) :
    G.edge M i ((G.edges T).step M i) :=
  Edges.ofGraph_step G.active_measurable G.edge_measurable M i he

section Comparison

open Audit.Ideals

variable {I X : Type} [Preorder I] {D : Joint.Data I X} {M : G.Input T}

/-- Individual points of the semantic path are identified with the active
natural-number tags, and the raw graph is exactly the partial edge map. -/
structure Identifies (M : G.Input T) (D : Joint.Data I X) where
  tag : X ↪ ℕ
  range : ∀ i, G.active M i ↔ ∃ x, tag x = i
  graph : ∀ x i, G.edge M (tag x) i ↔ ∃ y, D.edge x = some y ∧ tag y = i

namespace Identifies
variable {G} (h : G.Identifies M D)

theorem step_eq {x y : X} (he : D.edge x = some y) :
    (G.edges T).step M (h.tag x) = h.tag y := by
  have raw := (h.graph x (h.tag y)).mpr ⟨y,he,rfl⟩
  obtain ⟨z,hz,ht⟩ := (h.graph x _).mp (G.moves ⟨_,raw⟩)
  have : z = y := Option.some.inj (hz.symm.trans he)
  exact ht.symm.trans (congrArg h.tag this)

theorem walk_eq (x : D.Rep) (n : ℕ) :
    walk ((G.edges T).step M) n (h.tag x.val) =
      h.tag (walk D.system.step n x).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,ih]
    exact h.step_eq (D.step_eq _)

theorem survives_iff (x : X) :
    (G.survivors T).valid M (h.tag x) ↔ D.survives x := by
  constructor
  · intro hx
    let w := fun n => walk ((G.edges T).step M) n (h.tag x)
    have he (n : ℕ) : G.edge M (w n) (w (n+1)) := G.moves (hx.2 n)
    have active (n : ℕ) : G.active M (w n) := (he n).2.1
    choose f hf using fun n => (h.range (w n)).mp (active n)
    refine ⟨f,h.tag.injective (hf 0),?_⟩
    intro n
    obtain ⟨y,hy,e⟩ := (h.graph (f n) (w (n+1))).mp (by rw [hf]; exact he n)
    rw [hy,h.tag.injective (e.trans (hf (n+1)).symm)]
  · intro hx
    let a : D.Rep := ⟨x,hx⟩
    refine ⟨(h.range _).mpr ⟨x,rfl⟩,?_⟩
    intro n
    change ∃ j, G.edge M (walk ((G.edges T).step M) n (h.tag a.val)) j
    rw [h.walk_eq]
    exact ⟨_,(h.graph _ _).mpr ⟨_,D.step_eq _,rfl⟩⟩

theorem same_iff (x y : D.Rep) :
    (G.survivors T).same M (h.tag x.val) (h.tag y.val) ↔
      D.system.cls x = D.system.cls y := by
  constructor
  · rintro ⟨m,n,e⟩
    rw [h.walk_eq,h.walk_eq] at e
    exact @Quotient.sound _ D.system.eventual x y
      ⟨m,n,Subtype.ext (h.tag.injective e)⟩
  · intro e
    obtain ⟨m,n,he⟩ := D.system.merged e
    exact ⟨m,n,by rw [h.walk_eq,h.walk_eq,he]⟩

/-- A representative on the semantic path for each term of the Borel enumeration. -/
theorem enumerate_rep (hl : (G.survivors T).large M) (n : ℕ) :
    ∃ a : D.Rep, h.tag a.val = (G.survivors T).enum ⟨M,hl⟩ n := by
  have hv := ((G.survivors T).enum_first ⟨M,hl⟩ n).1
  obtain ⟨x,hx⟩ := (h.range _).mp hv.1
  exact ⟨⟨x,(h.survives_iff x).mp (by rw [hx]; exact hv)⟩,hx⟩

noncomputable def representative (hl : (G.survivors T).large M) (n : ℕ) : D.Rep :=
  (h.enumerate_rep hl n).choose

theorem representative_tag (hl : (G.survivors T).large M) (n : ℕ) :
    h.tag (h.representative hl n).val = (G.survivors T).enum ⟨M,hl⟩ n :=
  (h.enumerate_rep hl n).choose_spec

/-- The vertex enumeration recovers the semantic quotient from the path
stabilization proof, even when several vertices merge along an edge. -/
noncomputable def vertexEquiv (hl : (G.survivors T).large M) : ℕ ≃ D.system.Decoded := by
  let P := G.survivors T
  let z : P.Domain := ⟨M,hl⟩
  apply Equiv.ofBijective (D.system.cls ∘ h.representative hl)
  constructor
  · intro i j he
    apply (strictMono_nat_of_lt_succ (P.enum_step z)).injective
    apply P.unique (P.enum_first z i) (P.enum_first z j)
    have hs := (h.same_iff _ _).mpr he
    rw [h.representative_tag,h.representative_tag] at hs
    exact hs
  · intro q
    let a := q.out
    have va := (h.survives_iff a.val).mpr a.property
    obtain ⟨i,hi,he⟩ := P.representative M ⟨_,va⟩
    obtain ⟨j,hj⟩ := P.enum_onto z hi
    refine ⟨j,Eq.trans ((h.same_iff (h.representative hl j) a).mp ?_) q.out_eq⟩
    rw [h.representative_tag]
    change P.same M (P.enum z j) (h.tag a.val)
    rw [hj]
    exact he

end Identifies
end Comparison
end VertexSymbols

open DiagramTypes

universe v
variable {R : ℕ → Type v} {σ : Normal.Formula R 0}

/-- The finite table for each level. A block is specified by one relation
symbol taking the enumerated representatives as arguments. -/
structure BlockSymbols (S : Signature) (σ : Normal.Formula R 0) extends VertexSymbols S where
  length : ℕ → ℕ
  first : ∃ n, 0 < length n
  data : ∀ n, Fin (length n) → Block σ
  symbol : ∀ n (d : Fin (length n)), S.symbol (data n d).n

namespace BlockSymbols

variable (P : BlockSymbols S σ)

/-- Consider all ordered tuples. Injectivity is checked when a block is listed. -/
abbrev Key := Σ n, Σ d : Fin (P.length n), Fin (P.data n d).n → ℕ

private theorem exists_keys : ∃ f : ℕ → P.Key, Function.Surjective f := by
  obtain ⟨n,h⟩ := P.first
  have : Nonempty P.Key := ⟨⟨n,⟨0,h⟩,fun _ => 0⟩⟩
  have : Countable P.Key := by unfold Key; infer_instance
  exact exists_surjective_nat _

noncomputable def key : ℕ → P.Key := P.exists_keys.choose

theorem keys_onto : Function.Surjective P.key := P.exists_keys.choose_spec

noncomputable def diag (b : ℕ) : Block σ := P.data (P.key b).1 (P.key b).2.1

noncomputable def occurrence (b : ℕ) (j : Fin (P.diag b).n) : ℕ :=
  Nat.pair (P.key b).1 ((P.key b).2.2 j)

def listed (M : P.Input T) (b : ℕ) : Prop :=
  Function.Injective (P.key b).2.2 ∧
    S.holds M.val.val (P.symbol (P.key b).1 (P.key b).2.1) (P.key b).2.2 ∧
    ∀ j, P.active M (P.occurrence b j)

def slot (b y k : ℕ) (a : Fin (P.diag b).m) : Prop :=
  ∃ j, P.occurrence b j = y ∧ ((P.diag b).l j)[k]? = some a

/-- Every test on a specified finite symbol is fixed independently of the
presentation. Whether the symbol is realized is checked in `listed`. -/
private def localTest {X : Type} [MeasurableSpace X] {k : ℕ}
    (p : ℕ → (Fin k → ℕ) → Prop) : Test X k :=
  ⟨fun _ b y => p b y,fun _ _ => measurable_const⟩

variable [Countable S.Idx] [∀ n, Countable (S.symbol n)]

noncomputable def blocks (T : S.lang.Theory) : Blocks (P.survivors T) where
  listed := P.listed
  mem _ b i := ∃ j, P.occurrence b j = i
  ml b := Measurable.and measurable_const
    (((holds_measurable (P.symbol (P.key b).1 (P.key b).2.1) (P.key b).2.2).comp
      measurable_subtype_coe).and (Measurable.forall fun j =>
        P.active_measurable (P.occurrence b j)))
  mm _ _ := measurable_const

/-- The first coordinate of a position is an index in the vertex
enumeration. The second coordinate is its slot in the associated list.
The atomic readout allows arbitrary repetitions and arity zero. -/
noncomputable def labels (T : S.lang.Theory) : Labels (P.blocks T) R where
  vertex i := (Nat.unpair i).1
  present i := localTest fun b y => ∃ a, P.slot b (y 0) (Nat.unpair i).2 a
  equal i j := localTest fun b y => ∃ a,
    P.slot b (y 0) (Nat.unpair i).2 a ∧ P.slot b (y 1) (Nat.unpair j).2 a
  rel n r a := localTest fun b y => ∃ w : Fin n → Fin (P.diag b).m,
    (∀ j, P.slot b (y j) (Nat.unpair (a j)).2 (w j)) ∧ (P.diag b).atoms.1 n r w

/-- All Borel fields of the identification and decoding on this concrete
input are theorems, with no assumptions about which tables realize
admissible diagrams. -/
theorem original_embedding (T : S.lang.Theory) :
    MeasurableEmbedding ((P.labels T).original P.input) :=
  (P.labels T).original_embedding P.input (P.input_embedding T)

theorem measurable_exceptions (T : S.lang.Theory) :
    MeasurableSet (missed T (P.labels T) P.input) := by
  have h := ((P.original_embedding T).measurableSet_range).compl
  exact (model_embedding T).measurable h

/-- Coverage of the semantic continuing blocks implies coverage of the
finite tuples in the Borel readout. This also covers empty tuples when
the vertex quotient is infinite. -/
theorem covers_tuple {I X : Type} [Preorder I] {D : Joint.Data I X}
    {M : P.Input T} (h : P.Identifies M D)
    (hl : (P.survivors T).large M)
    (record : ∀ b : D.Continuing, ∃ k,
      (P.blocks T).continuing M k ∧
      ∀ x : D.Rep, D.system.mem b x → (P.blocks T).mem M k (h.tag x.val))
    {n : ℕ} (a : Fin n → ℕ) :
    ∃ b y, (P.blocks T).covers M b ((P.survivors T).enum ⟨M,hl⟩ ∘ a) y := by
  let z := h.representative hl
  let s := insert (z 0) (Finset.univ.image (z ∘ a))
  obtain ⟨m,b,_,hb⟩ := D.finite_joint s (Finset.insert_nonempty _ _) 0
  obtain ⟨k,hk,hmem⟩ := record b
  let q (i : Fin n) := Audit.Ideals.walk D.system.step
    (m - D.system.level (z (a i))) (z (a i))
  refine ⟨k,(fun i => h.tag (q i).val),hk,?_⟩
  intro i
  have hz : z (a i) ∈ s := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  refine ⟨hmem (q i) ((hb _ hz).2 0),?_⟩
  have he := (h.same_iff (q i) (z (a i))).mpr (D.system.walk_cls _ _)
  unfold z at he
  rw [h.representative_tag] at he
  exact he

end BlockSymbols
end Transfer.Sorted.Signature

