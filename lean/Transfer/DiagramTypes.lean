/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ChartIso
import Transfer.Diagrams
import Transfer.Realization
import Mathlib.Data.List.NodupEquivFin

/-!
# Finite decorated diagrams and their level lists

A diagram has two finite sets, for vertices and labels. A block symbol
records its order, all ordered lists of labels, and the full induced
relational structure, including the names introduced by the normal form.
We keep all numberings of both sets. The image of a label in a larger
diagram is forced by the image of the top list.

The lists of symbols are common to all models. Only the test of which
finite ideal realizes a symbol depends on a particular representation.
-/

namespace Transfer.DiagramTypes

open Normal Normal.Admission Normal.Lift Relational

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ}

/-- Both interpretation tables on the label set, with all arities and
all tuples including tuples with repetitions. -/
abbrev Atoms (σ : Formula R 0) (m : ℕ) :=
  Table R (Fin m) × Table (Name σ) (Fin m)

def occurs (σ : Formula R 0) (m : ℕ) : Set (Atoms σ m) :=
  ⋃ x : Fin m → ℕ, Set.range (induced σ x)

abbrev CountableDiagrams (σ : Formula R 0) := ∀ m, (occurs σ m).Countable

/-- The numbers of vertices and labels can be different. The top list
has to contain every label. Its ordering is part of the data. -/
structure Data (σ : Formula R 0) (n m : ℕ) where
  root : Fin n
  r : Fin n → Fin n → Prop
  l : Fin n → List (Fin m)
  full : ∀ i, i ∈ l root
  atoms : occurs σ m

abbrev Block (σ : Formula R 0) := Σ n m, Data σ n m

namespace Block
variable (d : Block σ)
abbrev n := d.1
abbrev m := d.2.1
abbrev root : Fin d.n := d.2.2.root
abbrev r : Fin d.n → Fin d.n → Prop := d.2.2.r
abbrev l : Fin d.n → List (Fin d.m) := d.2.2.l
abbrev atoms : Atoms σ d.m := d.2.2.atoms.val
theorem full (i : Fin d.m) : i ∈ d.l d.root := d.2.2.full i
end Block

theorem Data.ext {n m} {d e : Data σ n m} (h1 : d.root = e.root)
    (h2 : d.r = e.r) (h3 : d.l = e.l) (h4 : d.atoms.val = e.atoms.val) : d = e := by
  have h := Subtype.ext h4
  cases d
  cases e
  congr

theorem countable_data (h : CountableDiagrams σ) (n m : ℕ) : Countable (Data σ n m) := by
  have := (h m).to_subtype
  let f (d : Data σ n m) := (d.root,d.r,d.l,d.atoms)
  apply Function.Injective.countable (f := f)
  intro d e he
  exact Data.ext (congrArg Prod.fst he) (congrArg (fun z => z.2.1) he)
    (congrArg (fun z => z.2.2.1) he) (congrArg (fun z => z.2.2.2.val) he)

theorem countable_blocks (h : CountableDiagrams σ) : Countable (Block σ) := by
  have := countable_data h
  unfold Block
  infer_instance

/-- A concrete placement of the finite table in an actual labelled
diagram. The universe of D can also contain vertices outside the ideal. -/
structure Presents (d : Block σ) (x : models σ) (D : Diagram ℕ) where
  vertex : Fin d.n ↪ D.U
  vertices : ∀ v, D.r v D.top ↔ ∃ i, vertex i = v
  root : vertex d.root = D.top
  order : ∀ i j, d.r i j ↔ D.r (vertex i) (vertex j)
  label : Fin d.m ↪ ℕ
  lists : ∀ i, (d.l i).map label = D.l (vertex i)
  atoms : d.atoms = induced σ label x

/-- Only finite diagrams passing the recursive admissibility tests
over an actual input model enter the enumeration. -/
def Legal (c : Codes σ) (d : Block σ) : Prop :=
  ∃ (x : models σ) (D : Diagram ℕ), Admissible (expand σ (read x.val)) c D ∧
    Nonempty (Presents d x D)

abbrev Entry (c : Codes σ) := {d : Block σ // Legal c d}

theorem countable_entries (c : Codes σ) (h : CountableDiagrams σ) : Countable (Entry c) := by
  have := countable_blocks h
  infer_instance

theorem countable_of_thin [Countable (Σ n, R n)] (c : Codes σ)
    (h : ThinSource (models σ) (Relational.iso σ)) : Countable (Entry c) :=
  countable_entries c (countable_induced σ h)

variable {d e b : Block σ} {x : models σ} {D : Diagram ℕ}

namespace Presents

variable (p : Presents d x D)

theorem active (i) : D.r (p.vertex i) D.top := (p.vertices _).mpr ⟨i,rfl⟩

theorem labels (a : ℕ) : a ∈ D.l D.top ↔ ∃ i, p.label i = a := by
  rw [← p.root, ← p.lists]
  constructor
  · intro ha
    obtain ⟨i,_,hi⟩ := List.mem_map.mp ha
    exact ⟨i,hi⟩
  · rintro ⟨i,rfl⟩
    exact List.mem_map.mpr ⟨i,d.full i,rfl⟩

include p in
theorem card : D.size = d.n := by
  classical
  have eq : D.finite.toFinset = Finset.univ.map p.vertex := by
    ext a
    rw [D.finite.mem_toFinset,Finset.mem_map]
    exact (p.vertices a).trans (by simp)
  rw [Diagram.size,eq,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem base (n : ℕ) (r : R n) (a : Fin n → Fin d.m) :
    d.atoms.1 n r a ↔ read x.val n r (p.label ∘ a) := by
  rw [p.atoms]
  rfl

theorem expanded (n : ℕ) (r : Name σ n) (a : Fin n → Fin d.m) :
    d.atoms.2 n r a ↔ expand σ (read x.val) n r (p.label ∘ a) := by
  rw [p.atoms]
  rfl

end Presents

private theorem list_lift {I : Type} (a : I → ℕ) (l : List ℕ)
    (h : ∀ z ∈ l, ∃ i, a i = z) : ∃ w : List I, w.map a = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons z zs ih =>
    obtain ⟨i,hi⟩ := h z List.mem_cons_self
    obtain ⟨w,hw⟩ := ih (fun _ hz => h _ (List.mem_cons_of_mem _ hz))
    exact ⟨i :: w, by rw [List.map_cons,hi,hw]⟩

/-- The code exists for each numbering of the vertices. Label positions
are assigned by reading the actual top list. -/
theorem number {n : ℕ} (c : Codes σ)
    (h : Admissible (expand σ (read x.val)) c D)
    (v : Fin n ↪ D.U) (hv : ∀ y, D.r y D.top ↔ ∃ i, v i = y) :
    ∃ (d : Entry c) (p : Presents d.val x D) (e : d.val.n = n),
      ∀ i, p.vertex i = v (Fin.cast e i) := by
  classical
  have law := h
  rw [Admissible] at law
  obtain ⟨root,hroot⟩ := (hv D.top).mp law.1.root
  let T := D.l D.top
  let a : Fin T.length ↪ ℕ := ⟨T.get, fun _ _ e => (law.1.lists _ law.1.root).2.get_inj_iff.mp e⟩
  have exists_list (i : Fin n) : ∃ w, List.map a w = D.l (v i) := by
    apply list_lift
    intro z hz
    have hm : z ∈ T := law.1.mono law.1.root ((hv _).mpr ⟨i,rfl⟩) z hz
    exact List.mem_iff_get.mp hm
  choose l hl using exists_list
  have full (i : Fin T.length) : i ∈ l root := by
    have ht : a i ∈ (l root).map a := by
      rw [hl,hroot]
      exact List.get_mem _ _
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp ht
    exact a.injective eq ▸ hj
  let t : occurs σ T.length := ⟨induced σ a x,Set.mem_iUnion.mpr ⟨a,x,rfl⟩⟩
  let d : Block σ := ⟨n,T.length,root,(fun i j => D.r (v i) (v j)),l,full,t⟩
  let p : Presents d x D := ⟨v,hv,hroot,fun _ _ => Iff.rfl,a,hl,rfl⟩
  exact ⟨⟨d,x,D,h,⟨p⟩⟩,p,rfl,fun _ => rfl⟩

theorem entry_exists (h : Admissible (expand σ (read x.val)) c D) :
    ∃ d : Entry c, Nonempty (Presents d.val x D) := by
  let e : D.finite.toFinset ≃ Fin D.size :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let v := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hv (a) : D.r a D.top ↔ ∃ i, v i = a := by
    constructor
    · intro ha
      let z : D.finite.toFinset := ⟨a,D.finite.mem_toFinset.mpr ha⟩
      exact ⟨e z,congrArg Subtype.val (e.symm_apply_apply z)⟩
    · rintro ⟨i,rfl⟩
      exact D.finite.mem_toFinset.mp (e.symm i).property
  obtain ⟨d,p,_⟩ := number c h v hv
  exact ⟨d,⟨p⟩⟩

/-- The finite table for a restriction. There is one map on the
vertices and one map on their labels. -/
structure Restriction (d b : Block σ) where
  vertex : Fin d.n ↪ Fin b.n
  label : Fin d.m ↪ Fin b.m
  down : ∀ u, b.r u (vertex d.root) ↔ ∃ i, vertex i = u
  order : ∀ i j, d.r i j ↔ b.r (vertex i) (vertex j)
  lists : ∀ i, (d.l i).map label = b.l (vertex i)
  atoms : d.atoms = (pull b.atoms.1 label, pull b.atoms.2 label)

def Sub (d b : Block σ) := Nonempty (Restriction d b)

theorem Legal.laws (h : Legal c b) :
    (∀ i, b.r i b.root) ∧ (∀ i j k, b.r i j → b.r j k → b.r i k) := by
  obtain ⟨_,_,had,⟨p⟩⟩ := h
  rw [Admissible] at had
  refine ⟨fun i => (p.order _ _).mpr ?_, fun i j k hij hjk => (p.order _ _).mpr ?_⟩
  · rw [p.root]
    exact p.active i
  · exact had.1.trans (p.active k) ((p.order i j).mp hij) ((p.order j k).mp hjk)

private theorem map_agree {I J : Type} {f g : I → J} {l : List I}
    (h : l.map f = l.map g) : ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨e,h'⟩ := List.cons.inj h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact e
    · exact ih h' i hi

namespace Restriction

theorem label_unique (p q : Restriction d b) (h : p.vertex = q.vertex) :
    p.label = q.label := by
  apply Function.Embedding.ext
  intro i
  have e : (d.l d.root).map p.label = (d.l d.root).map q.label := by
    rw [p.lists,q.lists,h]
  exact map_agree e i (d.full i)

def refl (h : Legal c b) : Restriction b b where
  vertex := Function.Embedding.refl _
  label := Function.Embedding.refl _
  down u := ⟨fun _ => ⟨u,rfl⟩,fun _ => h.laws.1 u⟩
  order _ _ := Iff.rfl
  lists _ := List.map_id _
  atoms := rfl

def comp (p : Restriction d e) (q : Restriction e b) (h : Legal c b) :
    Restriction d b where
  vertex := p.vertex.trans q.vertex
  label := p.label.trans q.label
  down u := by
    constructor
    · intro hu
      have hv : b.r u (q.vertex e.root) :=
        h.laws.2 _ _ _ hu ((q.down _).mpr ⟨p.vertex d.root,rfl⟩)
      obtain ⟨i,rfl⟩ := (q.down u).mp hv
      obtain ⟨j,rfl⟩ := (p.down i).mp ((q.order _ _).mpr hu)
      exact ⟨j,rfl⟩
    · rintro ⟨i,rfl⟩
      exact (q.order _ _).mp ((p.down _).mpr ⟨i,rfl⟩)
  order i j := (p.order i j).trans (q.order _ _)
  lists i := by
    change (d.l i).map (q.label ∘ p.label) = _
    rw [← List.map_map,p.lists]
    exact q.lists _
  atoms := by
    rw [p.atoms,q.atoms]
    rfl

theorem sizes (p : Restriction d b) : d.n ≤ b.n ∧ d.m ≤ b.m := by
  constructor
  · simpa using Fintype.card_le_of_injective _ p.vertex.injective
  · simpa using Fintype.card_le_of_injective _ p.label.injective

end Restriction

theorem finite_restrictions (d b : Block σ) : Finite (Restriction d b) := by
  let k (p : Restriction d b) := (p.vertex : Fin d.n → Fin b.n)
  apply Finite.of_injective k
  intro p q h
  have hv : p.vertex = q.vertex := Function.Embedding.ext (congrFun h)
  have hl := p.label_unique q hv
  cases p
  cases q
  cases hv
  cases hl
  rfl

private theorem finite_fixed (b : Block σ) (n m : ℕ) :
    {a : Data σ n m | Sub ⟨n,m,a⟩ b}.Finite := by
  let T := {a : Data σ n m // Sub ⟨n,m,a⟩ b}
  let p (a : T) : Restriction ⟨n,m,a.val⟩ b := Classical.choice a.property
  let key (a : T) : Fin n × (Fin n → Fin b.n) × (Fin m → Fin b.m) :=
    (a.val.root,(p a).vertex,(p a).label)
  apply Finite.of_injective key
  intro a d he
  have hv (i : Fin n) : (p a).vertex i = (p d).vertex i :=
    congrFun (congrArg (fun z => z.2.1) he) i
  have hl : ((p a).label : Fin m → Fin b.m) = (p d).label :=
    congrArg (fun z => z.2.2) he
  apply Subtype.ext
  refine Data.ext (congrArg Prod.fst he) ?_ ?_ ?_
  · funext i j
    exact propext (((p a).order i j).trans
      ((iff_of_eq (congrArg₂ b.r (hv i) (hv j))).trans ((p d).order i j).symm))
  · funext i
    apply List.map_injective_iff.mpr (p d).label.injective
    exact (congrArg (fun f => (a.val.l i).map f) hl.symm).trans
      (((p a).lists i).trans ((congrArg b.l (hv i)).trans ((p d).lists i).symm))
  · exact (p a).atoms.trans ((congrArg (fun f => (pull b.atoms.1 f,pull b.atoms.2 f)) hl).trans
      (p d).atoms.symm)

/-- Each block has only finitely many subblocks, even when one keeps
every numbering and the relational signature is infinite. -/
theorem finite_sub (b : Block σ) : {d | Sub d b}.Finite := by
  let U (i : Fin (b.n+1)) (j : Fin (b.m+1)) :=
    (fun a : Data σ i j => (⟨i.val,j.val,a⟩ : Block σ)) '' {a | Sub ⟨i.val,j.val,a⟩ b}
  have hf : (⋃ i, ⋃ j, U i j).Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun j => (finite_fixed b i j).image _
  apply hf.subset
  rintro ⟨n,m,a⟩ ⟨p⟩
  exact Set.mem_iUnion.mpr ⟨⟨n,Nat.lt_succ_of_le p.sizes.1⟩,Set.mem_iUnion.mpr
    ⟨⟨m,Nat.lt_succ_of_le p.sizes.2⟩,a,⟨p⟩,rfl⟩⟩

/-- Cutting a principal diagram does not change the names on the remaining part. -/
def cut (D : Diagram ℕ) (h : D.Laws) (v : D.U) (hv : D.r v D.top) : Diagram ℕ :=
  ⟨D.U,D.r,D.l,v,D.finite.subset (fun _ hx => h.trans h.root hx hv)⟩

theorem cut_admissible {E : Table (Name σ) ℕ} (had : Admissible E c D)
    (h : D.Laws) (v : D.U) (hv : D.r v D.top) : Admissible E c (cut D h v hv) := by
  have ρ : Reindex D (cut D h v hv) id v := by
    refine ⟨h,hv,rfl,fun _ _ e => e,?_,fun _ => rfl⟩
    intro y _ z
    exact ⟨fun hz => ⟨z,hz,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact hx⟩
  exact ρ.admissible had

def Presents.restrict (p : Presents b x D) (h : D.Laws) (j : Restriction d b) :
    Presents d x (cut D h _ (p.active (j.vertex d.root))) where
  vertex := j.vertex.trans p.vertex
  vertices v := by
    change D.r v (p.vertex (j.vertex d.root)) ↔ ∃ i, p.vertex (j.vertex i) = v
    constructor
    · intro hv
      obtain ⟨u,rfl⟩ := (p.vertices v).mp (h.trans h.root hv (p.active _))
      obtain ⟨i,rfl⟩ := (j.down u).mp ((p.order _ _).mpr hv)
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact (p.order _ _).mp ((j.down _).mpr ⟨i,rfl⟩)
  root := rfl
  order i k := (j.order i k).trans (p.order _ _)
  label := j.label.trans p.label
  lists i := by
    change (d.l i).map (p.label ∘ j.label) = _
    rw [← List.map_map,j.lists]
    exact p.lists _
  atoms := by rw [j.atoms,p.atoms]; rfl

theorem Legal.hereditary (h : Legal c b) (j : Sub d b) : Legal c d := by
  obtain ⟨x,D,hD,⟨p⟩⟩ := h
  obtain ⟨j⟩ := j
  have hl : D.Laws := by rw [Admissible] at hD; exact hD.1
  exact ⟨x,_,cut_admissible hD hl _ (p.active _),⟨p.restrict hl j⟩⟩

/-- The complete restriction table of a single symbol is finite.
Both the source block and the two inclusion maps are recorded. -/
theorem finite_table (b : Block σ) : Finite (Σ d, Restriction d b) := by
  let T := {d // Sub d b}
  have : Finite T := finite_sub b
  have : ∀ d : T, Finite (Restriction d.val b) := fun d => finite_restrictions d.val b
  let f (z : Σ d : T, Restriction d.val b) : Σ d, Restriction d b := ⟨z.1.val,z.2⟩
  apply Finite.of_surjective f
  rintro ⟨d,j⟩
  exact ⟨⟨⟨d,⟨j⟩⟩,j⟩,rfl⟩

/-- The names of a presentation determine all its labels, even when
the original language has automorphisms of the induced structure. -/
theorem Presents.label_unique (p q : Presents d x D) : p.label = q.label := by
  apply Function.Embedding.ext
  intro i
  apply map_agree (l := d.l d.root) _ i (d.full i)
  rw [p.lists,q.lists,p.root,q.root]

def below (D : Diagram ℕ) (u : D.U) (hu : {a | D.r a u}.Finite) : Diagram ℕ :=
  ⟨D.U,D.r,D.l,u,hu⟩

theorem Presents.factorsBelow {u : D.U} {hu : {a | D.r a u}.Finite}
    (p : Presents d x (below D u hu)) (q : Presents b x D)
    (h : ∀ a, D.r a u → D.r a D.top)
    (hl : ∀ a ∈ D.l u, a ∈ D.l D.top) :
    ∃ j : Restriction d b, (∀ i, q.vertex (j.vertex i) = p.vertex i) ∧
      (∀ a, q.label (j.label a) = p.label a) := by
  have hv (i : Fin d.n) : ∃ k, q.vertex k = p.vertex i :=
    (q.vertices _).mp (h _ (p.active i))
  have hℓ (a : Fin d.m) : ∃ k, q.label k = p.label a :=
    (q.labels _).mp (hl _ ((p.labels _).mpr ⟨a,rfl⟩))
  choose f hf using hv
  choose g hg using hℓ
  let F : Fin d.n ↪ Fin b.n := ⟨f,fun i j e => p.vertex.injective
    ((hf i).symm.trans ((congrArg q.vertex e).trans (hf j)))⟩
  let G : Fin d.m ↪ Fin b.m := ⟨g,fun i j e => p.label.injective
    ((hg i).symm.trans ((congrArg q.label e).trans (hg j)))⟩
  have eq : q.label ∘ G = p.label := funext hg
  refine ⟨⟨F,G,?_,?_,?_,?_⟩,hf,hg⟩
  · intro k
    rw [q.order]
    change D.r (q.vertex k) (q.vertex (f d.root)) ↔ ∃ i, f i = k
    rw [hf,p.root]
    constructor
    · intro hk
      obtain ⟨i,hi⟩ := (p.vertices _).mp hk
      exact ⟨i,q.vertex.injective ((hf i).trans hi)⟩
    · rintro ⟨i,rfl⟩
      rw [hf]
      exact p.active i
  · intro i j
    rw [q.order]
    change d.r i j ↔ D.r (q.vertex (f i)) (q.vertex (f j))
    rw [hf,hf]
    exact p.order _ _
  · intro i
    apply List.map_injective_iff.mpr q.label.injective
    rw [List.map_map,eq,p.lists,q.lists]
    exact congrArg D.l (hf i).symm
  · rw [p.atoms,q.atoms]
    exact congrArg (fun a => induced σ a x) eq.symm

/-- Every nonempty principal subideal of an abstract admissible symbol
is itself represented, independently of the chart used to realize it. -/
theorem Legal.principal (h : Legal c b) (i : Fin b.n) :
    ∃ (d : Entry c) (j : Restriction d.val b), j.vertex d.val.root = i := by
  obtain ⟨x,D,hD,⟨q⟩⟩ := h
  have hl : D.Laws := by rw [Admissible] at hD; exact hD.1
  obtain ⟨d,⟨p⟩⟩ := entry_exists (cut_admissible hD hl _ (q.active i))
  obtain ⟨j,hj,_⟩ := Presents.factorsBelow (D := D) (u := q.vertex i)
    (hu := (cut D hl _ (q.active i)).finite) p q
    (fun _ ha => hl.trans hl.root ha (q.active i)) (hl.mono hl.root (q.active i))
  exact ⟨d,j,q.vertex.injective ((hj _).trans p.root)⟩

section Charts

variable {V W : Type} [SemilatticeSup V] [SemilatticeSup W]
  {X : Chart V ℕ} {Y : Chart W ℕ} {u v : V}

/-- The restriction to a principal ideal within an actual chart is
computed by matching vertex and label positions. -/
theorem Presents.factors (p : Presents d x (view X u)) (q : Presents b x (view X v))
    (h : u ≤ v) :
    ∃ j : Restriction d b, (∀ i, q.vertex (j.vertex i) = p.vertex i) ∧
      (∀ a, q.label (j.label a) = p.label a) := by
  exact Presents.factorsBelow (D := view X v) (u := u) (hu := X.finite u) p q
    (fun _ ha => @le_trans V _ _ u v ha h) (X.mono h)

noncomputable def ideals (X : Chart V ℕ) : Realization.Ideals V where
  down v := (X.finite v).toFinset
  mem := by intro x y; exact (X.finite x).mem_toFinset

theorem Presents.size (p : Presents d x (view X v)) : ((ideals X).down v).card = d.n :=
  p.card

/-- A minimal principal ideal exists since each principal ideal is finite. -/
theorem singleton_of_chart [Nonempty V] (hv : Valid (expand σ (read x.val)) c X) :
    ∃ d : Entry c, d.val.n = 1 := by
  classical
  let D := ideals X
  have h : ∃ n, ∃ v, (D.down v).card = n :=
    ⟨_,Classical.arbitrary V,rfl⟩
  obtain ⟨u,hu⟩ := Nat.find_spec h
  have eq : D.down u = {u} := by
    ext w
    rw [Finset.mem_singleton]
    constructor
    · intro hw
      by_contra ne
      have hwu := D.mem.mp hw
      have lt : D.down w ⊂ D.down u := by
        refine ⟨fun _ hz => D.mem.mpr ((D.mem.mp hz).trans hwu),?_⟩
        intro hsub
        exact ne (le_antisymm hwu (D.mem.mp (hsub (D.mem.mpr le_rfl))))
      exact (Nat.not_lt_of_ge (Nat.find_min' h ⟨w,rfl⟩))
        ((Finset.card_lt_card lt).trans_eq hu)
    · rintro rfl
      exact D.mem.mpr le_rfl
  obtain ⟨d,⟨p⟩⟩ := entry_exists (hv u)
  exact ⟨d,p.size.symm.trans (by change (D.down u).card = _; rw [eq,Finset.card_singleton])⟩

end Charts

theorem singleton (c : Codes σ) (x : models σ) : ∃ d : Entry c, d.val.n = 1 := by
  obtain ⟨P⟩ := represent c x
  exact @singleton_of_chart R σ c x ℕ P.order P.chart inferInstance P.valid

/-- A common exhaustion. All numbering variants and every principal
restriction of a symbol at a level occur at that same level. -/
structure Catalogue (c : Codes σ) where
  L : ℕ → Finset (Entry c)
  seed : ∃ d : Entry c, d.val.n = 1 ∧ ∀ n, d ∈ L n
  inc : Monotone L
  exhaust : ∀ d, ∃ n, d ∈ L n
  down : ∀ {n} {d b : Entry c}, b ∈ L n → Sub d.val b.val → d ∈ L n

theorem catalogue (c : Codes σ) (h : CountableDiagrams σ) (x : models σ) :
    Nonempty (Catalogue c) := by
  classical
  obtain ⟨z,hz⟩ := singleton c x
  obtain ⟨f,hf⟩ := (countable_iff_exists_injective (Entry c)).mp (countable_entries c h)
  let start (n : ℕ) : Set (Entry c) := insert z (f ⁻¹' (↑(Finset.range (n+1)) : Set ℕ))
  have fs (n) : (start n).Finite :=
    ((Finset.range (n+1)).finite_toSet.preimage hf.injOn).insert _
  let F (n : ℕ) := ⋃ b ∈ start n, {d : Entry c | Sub d.val b.val}
  have fin (n) : (F n).Finite := (fs n).biUnion fun b _ =>
    (finite_sub b.val).preimage (f := fun d : Entry c => d.val) Subtype.val_injective.injOn
  let L (n) := (fin n).toFinset
  have mem (d : Entry c) (n) : d ∈ L n ↔ ∃ b ∈ start n, Sub d.val b.val := by
    change d ∈ (fin n).toFinset ↔ _
    rw [(fin n).mem_toFinset]
    simp only [F, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  have base {b : Entry c} {n} (hb : b ∈ start n) : b ∈ L n :=
    (mem b n).mpr ⟨b,hb,⟨Restriction.refl b.property⟩⟩
  refine ⟨⟨L,⟨z,hz,fun _ => base (Set.mem_insert _ _)⟩,?_,?_,?_⟩⟩
  · intro n m hnm d hd
    obtain ⟨b,hb,hp⟩ := (mem _ _).mp hd
    refine (mem _ _).mpr ⟨b,?_,hp⟩
    rcases hb with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp h) (Nat.succ_le_succ hnm)))
  · intro d
    exact ⟨f d,base (Or.inr (Finset.mem_range.mpr (Nat.lt_succ_self _)))⟩
  · rintro n d b hb ⟨i⟩
    obtain ⟨a,ha,⟨j⟩⟩ := (mem b n).mp hb
    exact (mem d n).mpr ⟨a,ha,⟨i.comp j a.property⟩⟩

theorem catalogue_of_thin [Countable (Σ n, R n)] (c : Codes σ)
    (h : ThinSource (models σ) (Relational.iso σ)) (x : models σ) :
    Nonempty (Catalogue c) :=
  catalogue c (countable_induced σ h) x

namespace Catalogue
variable (K : Catalogue c)

def bound (n : ℕ) := (K.L n).sup (fun d => d.val.n)
def weight (n : ℕ) := 2 ^ K.bound n + 1

theorem size {n} {d : Entry c} (hd : d ∈ K.L n) : d.val.n ≤ K.bound n :=
  Finset.le_sup (f := fun d : Entry c => d.val.n) hd

theorem large (n) : 2 ^ K.bound n < K.weight n := Nat.lt_succ_self _

variable {V : Type} [SemilatticeSup V]

/-- Eligibility is decided by a symbol, together with a placement of its
entire finite table on the designated ideal. -/
def eligible (x : models σ) (X : Chart V ℕ) (n : ℕ) (C : Finset V) : Prop :=
  C = ∅ ∨ ∃ v, C = (ideals X).down v ∧
    ∃ d ∈ K.L n, Nonempty (Presents d.val x (view X v))

variable {X : Chart V ℕ} {u v : V}

theorem eligible_iff {d : Entry c} (p : Presents d.val x (view X v)) (n : ℕ) :
    K.eligible x X n ((ideals X).down v) ↔ d ∈ K.L n := by
  constructor
  · rintro (he|⟨w,hw,b,hb,⟨q⟩⟩)
    · have h : v ∈ (ideals X).down v := (ideals X).mem.mpr le_rfl
      rw [he] at h
      exact False.elim (Finset.notMem_empty _ h)
    · have hv : v ≤ w := (ideals X).mem.mp
        (hw ▸ (show v ∈ (ideals X).down v from (ideals X).mem.mpr le_rfl))
      obtain ⟨j,_⟩ := p.factors q hv
      exact K.down hb ⟨j⟩
  · exact fun hd => Or.inr ⟨v,rfl,d,hd,⟨p⟩⟩

noncomputable def lists (X : Chart V ℕ) (hv : Valid (expand σ (read x.val)) c X) :
    Realization.Lists (ideals X).parts where
  eligible := K.eligible x X
  empty _ := Or.inl rfl
  later := by
    rintro n m C hnm (he|⟨v,hv,d,hd,p⟩)
    · exact Or.inl he
    · exact Or.inr ⟨v,hv,d,K.inc hnm hd,p⟩
  eventual := by
    intro C hc
    by_cases h : C.Nonempty
    · obtain ⟨v,rfl⟩ := ((ideals X).principal_iff h).mp hc
      obtain ⟨d,p⟩ := entry_exists (hv v)
      obtain ⟨n,hn⟩ := K.exhaust d
      exact ⟨n,Or.inr ⟨v,rfl,d,hn,p⟩⟩
    · exact ⟨0,Or.inl (Finset.not_nonempty_iff_eq_empty.mp h)⟩
  restrict := by
    intro n C D hc hsub hd
    by_cases h : D.Nonempty
    · obtain ⟨u,rfl⟩ := ((ideals X).principal_iff h).mp hd
      rcases hc with rfl | ⟨v,rfl,b,hb,⟨q⟩⟩
      · exact Or.inl (Finset.Subset.antisymm hsub (Finset.empty_subset _))
      · have huv : u ≤ v := (ideals X).mem.mp (hsub ((ideals X).mem.mpr le_rfl))
        obtain ⟨d,⟨p⟩⟩ := entry_exists (hv u)
        obtain ⟨j,_⟩ := p.factors q huv
        exact Or.inr ⟨u,rfl,d,K.down hb ⟨j⟩,⟨p⟩⟩
    · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp h)
  b := K.bound
  q := K.weight
  size := by
    rintro n C (rfl|⟨v,rfl,d,hd,⟨p⟩⟩)
    · exact Nat.zero_le _
    · exact p.size.trans_le (K.size hd)
  large := K.large

end Catalogue

/-- Every representation has its own ideal lattice, with common size
bounds and a common catalogue of symbols at each level. -/
noncomputable def repIdeals (P : Representation c x) : @Realization.Ideals ℕ P.order :=
  @ideals ℕ P.order P.chart

noncomputable def repLists (K : Catalogue c) (P : Representation c x) :
    Realization.Lists (@Realization.Ideals.parts ℕ P.order (repIdeals P)) :=
  @Catalogue.lists R σ c x K ℕ P.order P.chart P.valid

theorem path (K : Catalogue c) (P : Representation c x) :
    Nonempty (Realization.Path (repLists K P)) :=
  (repLists K P).exists_path

/-- In particular the catalogue realizes every vertex as a block with
one persistent symbol and a fixed identification of the ordered lists. -/
theorem persistent (K : Catalogue c) (P : Representation c x)
    (p : Realization.Path (repLists K P)) (a : ℕ) :
    ∃ (n : ℕ) (d : Entry c), Nonempty (Presents d.val x (@view ℕ ℕ P.order P.chart a)) ∧
      ∀ m ≥ n, p.IsBlock m ((@Realization.Ideals.down ℕ P.order (repIdeals P) a)) ∧ d ∈ K.L m ∧
        p.plus m ((@Realization.Ideals.down ℕ P.order (repIdeals P) a)) = (@Realization.Ideals.down ℕ P.order (repIdeals P) a) := by
  obtain ⟨n,h⟩ := @Realization.Ideals.eventually_down ℕ P.order (repIdeals P)
    (repLists K P) p a
  obtain ⟨d,⟨q⟩⟩ := entry_exists (P.valid a)
  exact ⟨n,d,⟨q⟩,fun m hm => ⟨h m hm,
    (@Catalogue.eligible_iff R σ c x K ℕ P.order P.chart a d q m).mp
      (p.block_eligible (h m hm)),p.plus_block (h m hm)⟩⟩

section Comparison

variable {V W : Type} [SemilatticeSup V] [SemilatticeSup W]
  {X : Chart V ℕ} {Y : Chart W ℕ} {y : models σ}

/-- The table test uses only the vertex identification, with no
hypothesis that values chosen for a label at different vertices agree. -/
def SameTables (c : Codes σ) (X : Chart V ℕ) (Y : Chart W ℕ) (x y : models σ) : Prop :=
  ∃ j : V ≃ W, ∀ v, ∃ (d : Entry c) (p : Presents d.val x (view X v))
    (q : Presents d.val y (view Y (j v))), ∀ i, j (p.vertex i) = q.vertex i

theorem SameTables.localIso (h : SameTables c X Y x y) : Nonempty (LocalIso X Y x y) := by
  classical
  obtain ⟨j,hj⟩ := h
  choose d p q hq using hj
  have ord (v w : V) : v ≤ w ↔ j v ≤ j w := by
    constructor
    · intro hv
      obtain ⟨i,rfl⟩ := ((p w).vertices v).mp hv
      rw [hq]
      exact (q w).active i
    · intro hv
      obtain ⟨i,hi⟩ := ((q w).vertices (j v)).mp hv
      have e : (p w).vertex i = v := j.injective ((hq w i).trans hi)
      exact ((p w).vertices v).mpr ⟨i,e⟩
  let f (v : V) (a : ℕ) :=
    if ha : ∃ i, (p v).label i = a then (q v).label ha.choose else 0
  have act (v : V) (i) : f v ((p v).label i) = (q v).label i := by
    have hit : ∃ k, (p v).label k = (p v).label i := ⟨i,rfl⟩
    exact (dite_eq_left hit).trans (congrArg (q v).label
      ((p v).label.injective hit.choose_spec))
  have lists (u v) (huv : u ≤ v) : (X.labels u).map (f v) = Y.labels (j u) := by
    obtain ⟨i,rfl⟩ := ((p v).vertices u).mp huv
    have e : f v ∘ (p v).label = (q v).label := funext (act v)
    have l : ((d v).val.l i).map (p v).label = X.labels ((p v).vertex i) :=
      (p v).lists i
    rw [← l,List.map_map,e,hq]
    exact (q v).lists i
  have lift (v : V) (n : ℕ) (t : Fin n → ℕ) (ht : ∀ i, t i ∈ X.labels v) :
      ∃ s, t = (p v).label ∘ s ∧ f v ∘ t = (q v).label ∘ s := by
    choose s hs using fun i => ((p v).labels (t i)).mp (ht i)
    exact ⟨s,funext fun i => (hs i).symm,funext fun i =>
      (congrArg (f v) (hs i).symm).trans (act _ _)⟩
  refine ⟨⟨j,ord,f,fun v => lists v v le_rfl,?_,?_,?_,?_⟩⟩
  · intro v a b ha hb
    obtain ⟨i,rfl⟩ := ((p v).labels a).mp ha
    obtain ⟨k,rfl⟩ := ((p v).labels b).mp hb
    rw [act,act]
    exact fun he => congrArg (p v).label ((q v).label.injective he)
  · intro u v huv
    exact map_agree ((lists u u le_rfl).trans (lists u v huv).symm)
  · intro v n r t ht
    obtain ⟨s,hs,hf⟩ := lift v n t ht
    rw [hf,hs]
    exact ((p v).base n r s).symm.trans ((q v).base n r s)
  · intro v n r t ht
    obtain ⟨s,hs,hf⟩ := lift v n t ht
    rw [hf,hs]
    exact ((p v).expanded n r s).symm.trans ((q v).expanded n r s)

theorem sameTables_iff [Infinite V] [Infinite W] [Countable V] [Countable W]
    (hx : Valid (expand σ (read x.val)) c X) (hy : Valid (expand σ (read y.val)) c Y) :
    SameTables c X Y x y ↔ (Relational.iso σ).r x y := by
  constructor
  · exact fun h => (diagram_iff hx hy).mp h.localIso
  · intro h
    obtain ⟨f,j,hf,hj,hl⟩ := lift_models h hx hy
    refine ⟨j,fun v => ?_⟩
    obtain ⟨d,⟨p⟩⟩ := entry_exists (hx v)
    let q : Presents d.val y (view Y (j v)) := {
      vertex := p.vertex.trans j.toEmbedding
      vertices := by
        intro w
        obtain ⟨u,rfl⟩ := j.surjective w
        change j u ≤ j v ↔ ∃ i, j (p.vertex i) = j u
        rw [← hj]
        exact (p.vertices u).trans (exists_congr fun i => j.injective.eq_iff.symm)
      root := congrArg j p.root
      order := fun i k => (p.order i k).trans (hj _ _)
      label := p.label.trans f.toEmbedding
      lists := by
        intro i
        change (d.val.l i).map (f ∘ p.label) = Y.labels (j (p.vertex i))
        rw [← List.map_map,p.lists]
        exact hl _
      atoms := p.atoms.trans (induced_equiv σ hf p.label) }
    exact ⟨d,p,q,fun _ => rfl⟩

end Comparison

def repSameTables (P : Representation c x) {y : models σ} (Q : Representation c y) : Prop :=
  @SameTables R σ ℕ ℕ P.order Q.order c P.chart Q.chart x y

theorem repSameTables_iff (P : Representation c x) {y : models σ} (Q : Representation c y) :
    repSameTables P Q ↔ P.Matches Q :=
  (@sameTables_iff R σ c x ℕ ℕ P.order Q.order P.chart Q.chart y
    inferInstance inferInstance inferInstance inferInstance P.valid Q.valid).trans
    (P.matches_iff Q).symm

section Locality

/-! Admissibility is determined by the finite table. The copy requests
quantify over smaller diagrams, but their top labels must already lie in
the current list. This is what makes induction on size possible. -/

private theorem extend_labels {I : Type} (f g : I ↪ ℕ) (s : Finset I) :
    ∃ e : ℕ ≃ ℕ, ∀ i ∈ s, e (f i) = g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e.trans (Equiv.swap (e (f i)) (g i)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Equiv.swap_apply_left _ _
    · have hne : j ≠ i := fun h => hi (h ▸ hj)
      have h1 : e (f j) ≠ e (f i) := fun h => hne (f.injective (e.injective h))
      have h2 : e (f j) ≠ g i := fun h => hne (g.injective ((he j hj).symm.trans h))
      exact (Equiv.swap_apply_of_ne_of_ne h1 h2).trans (he j hj)

private theorem agree_pull {S : ℕ → Type u} {M N : Table S ℕ} {m : ℕ}
    {p q : Fin m ↪ ℕ} {e : ℕ ≃ ℕ} (he : ∀ i, e (p i) = q i)
    (h : pull M p = pull N q) (n : ℕ) (r : S n) (t : Fin n → ℕ)
    (ht : ∀ i, ∃ j, p j = t i) : M n r t ↔ N n r (e ∘ t) := by
  choose f hf using ht
  have h1 : p ∘ f = t := funext hf
  have h2 : q ∘ f = e ∘ t :=
    funext fun i => (he (f i)).symm.trans (congrArg e (hf i))
  have eq : M n r (p ∘ f) = N n r (q ∘ f) :=
    congrArg (fun T : Table S (Fin m) => T n r f) h
  rw [h1,h2] at eq
  exact iff_of_eq eq

theorem admissible_local {D : Diagram ℕ} {E F : Table (Name σ) ℕ} (hD : Admissible E c D)
    (agree : ∀ n (r : Name σ n) (t : Fin n → ℕ), (∀ i, t i ∈ D.l D.top) →
      (E n r t ↔ F n r t)) : Admissible F c D := by
  rw [Admissible] at hD ⊢
  refine ⟨hD.1,?_⟩
  intro s hs
  have lower (a : ℕ) (ha : a ∈ D.lower s) : a ∈ D.l D.top := by
    obtain ⟨v,hv,_,ha⟩ := ha
    exact hD.1.mono hD.1.root hs a (hD.1.mono hs hv a ha)
  constructor
  · intro k hk n P hn t ht
    obtain ⟨a,ha,hans⟩ := (hD.2 s hs).1 k hk n P hn t ht
    refine ⟨a,ha,?_⟩
    have tt (i) := lower _ (ht i)
    let atuple : Fin (n+1) → ℕ := Fin.cons a t
    have ta : ∀ i, atuple i ∈ D.l D.top := by
      intro i
      cases i using Fin.cases with
      | zero => exact hD.1.mono hD.1.root hs _ ha
      | succ i => exact tt i
    cases eq : rule σ P with
    | witness r =>
      rw [eq] at hans
      exact fun h => (agree _ _ _ ta).mp (hans ((agree _ _ _ tt).mpr h))
    | _ => trivial
  · intro B lt hb p hp inside dist labels
    have hb' : Admissible E c B := admissible_local hb
      (fun n r t ht => (agree n r t (fun i => lower _ (labels _ (ht i)))).symm)
    exact (hD.2 s hs).2 B lt hb' p hp inside dist labels
termination_by D.size
decreasing_by exact lt

/-- A placement in a table before checking the sentence or the normal
form. All information in the hypothesis is finite at the level of
diagram symbols. -/
structure Realizes (d : Block σ) (M : Table R ℕ) (E : Table (Name σ) ℕ) (D : Diagram ℕ) where
  vertex : Fin d.n ↪ D.U
  vertices : ∀ v, D.r v D.top ↔ ∃ i, vertex i = v
  root : vertex d.root = D.top
  order : ∀ i j, d.r i j ↔ D.r (vertex i) (vertex j)
  label : Fin d.m ↪ ℕ
  lists : ∀ i, (d.l i).map label = D.l (vertex i)
  atoms : d.atoms = (pull M label, pull E label)

variable {M : Table R ℕ} {E : Table (Name σ) ℕ} {B : Diagram ℕ}

def Presents.realizes (p : Presents d x D) :
    Realizes d (read x.val) (expand σ (read x.val)) D :=
  ⟨p.vertex,p.vertices,p.root,p.order,p.label,p.lists,p.atoms⟩

namespace Realizes

variable (q : Realizes d M E D)

theorem labels (a : ℕ) : a ∈ D.l D.top ↔ ∃ i, q.label i = a := by
  rw [← q.root,← q.lists]
  exact List.mem_map.trans (exists_congr fun i => and_iff_right (d.full i))

private theorem reindex (p : Presents d x B) (hl : B.Laws)
    (closed : ∀ u v, D.r u v → D.r v D.top → D.r u D.top)
    {e : ℕ ≃ ℕ} (he : ∀ i, e (p.label i) = q.label i) :
    ∃ f, Reindex (rename B e) D f B.top := by
  classical
  let f (a : B.U) :=
    if ha : ∃ i, p.vertex i = a then q.vertex ha.choose else D.top
  have act (i) : f (p.vertex i) = q.vertex i := by
    have hit : ∃ j, p.vertex j = p.vertex i := ⟨i,rfl⟩
    exact (dite_eq_left hit).trans (congrArg q.vertex (p.vertex.injective hit.choose_spec))
  refine ⟨f,rename_laws hl e,hl.root,?_,?_,?_,?_⟩
  · exact q.root.symm.trans ((act _).symm.trans (congrArg f p.root))
  · intro a b ha hb
    obtain ⟨i,rfl⟩ := (p.vertices _).mp ha
    obtain ⟨j,rfl⟩ := (p.vertices _).mp hb
    rw [act,act]
    exact fun h => congrArg p.vertex (q.vertex.injective h)
  · intro a ha z
    obtain ⟨i,rfl⟩ := (p.vertices _).mp ha
    rw [act]
    constructor
    · intro hz
      have hz' : D.r z D.top := closed _ _ hz ((q.vertices _).mpr ⟨i,rfl⟩)
      obtain ⟨j,rfl⟩ := (q.vertices _).mp hz'
      exact ⟨p.vertex j,(p.order _ _).mp ((q.order _ _).mpr hz),(act _).symm⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨j,rfl⟩ := (p.vertices _).mp (hl.trans hl.root hb ha)
      rw [act]
      exact (q.order _ _).mp ((p.order _ _).mpr hb)
  · intro a ha
    obtain ⟨i,rfl⟩ := (p.vertices _).mp ha
    change D.l (f (p.vertex i)) = (B.l (p.vertex i)).map e
    rw [act,← p.lists,List.map_map,show e ∘ p.label = q.label from funext he,q.lists]

include q in
theorem transfer (hd : Legal c d)
    (closed : ∀ u v, D.r u v → D.r v D.top → D.r u D.top) :
    Admissible E c D ∧ Allowed σ M E {a | a ∈ D.l D.top} := by
  obtain ⟨x,B,hB,⟨p⟩⟩ := hd
  obtain ⟨e,g⟩ := extend_labels p.label q.label Finset.univ
  have he (i) := g i (Finset.mem_univ _)
  have he' (i) : e.symm (q.label i) = p.label i := (e.symm_apply_eq).mpr (he i).symm
  have tbl : (pull (read x.val) p.label,pull (expand σ (read x.val)) p.label) =
      (pull M q.label,pull E q.label) := p.atoms.symm.trans q.atoms
  have hM := congrArg Prod.fst tbl
  have hE := congrArg Prod.snd tbl
  constructor
  · have hl : B.Laws := by rw [Admissible] at hB; exact hB.1
    have adm : Admissible (pull E e) c B := admissible_local hB
      (fun n r t ht => agree_pull he hE n r t (fun i => (p.labels _).mp (ht i)))
    obtain ⟨f,hf⟩ := q.reindex p hl closed he
    exact hf.admissible (relabel (show Preserves (pull E e) E e from fun _ _ _ => Iff.rfl) adm)
  · let f : {a | a ∈ D.l D.top} ↪ ℕ := (Function.Embedding.subtype _).trans e.symm.toEmbedding
    refine ⟨ℕ,inferInstance,read x.val,f,x.property,?_,?_⟩
    · funext n r t
      exact propext (agree_pull he' hM.symm n r (Subtype.val ∘ t) (fun i =>
        (q.labels _).mp (t i).property))
    · funext n r t
      exact propext (agree_pull he' hE.symm n r (Subtype.val ∘ t) (fun i =>
        (q.labels _).mp (t i).property))

end Realizes

variable {V : Type} [SemilatticeSup V] {X : Chart V ℕ}

/-- A local criterion for a candidate decoded structure. It does not
assume either the normal form or the infinitary sentence. -/
def HasTables (c : Codes σ) (M : Table R ℕ) (E : Table (Name σ) ℕ) (X : Chart V ℕ) : Prop :=
  ∀ v, ∃ d : Entry c, Nonempty (Realizes d.val M E (view X v))

namespace HasTables

theorem local_data (h : HasTables c M E X) :
    Valid E c X ∧ ∀ v, Allowed σ M E {a | a ∈ X.labels v} := by
  have both (v : V) : Admissible E c (view X v) ∧ Allowed σ M E {a | a ∈ X.labels v} := by
    obtain ⟨d,⟨p⟩⟩ := h v
    exact p.transfer d.property (fun _ _ a b => @le_trans V _ _ _ v a b)
  exact ⟨fun v => (both v).1,fun v => (both v).2⟩

theorem correct [Infinite V] (h : HasTables c M E X) :
    σ.eval M Fin.elim0 ∧ E = expand σ M :=
  recovers E c h.local_data.1 M h.local_data.2

theorem of_valid (hv : Valid (expand σ (read x.val)) c X) :
    HasTables c (read x.val) (expand σ (read x.val)) X := by
  intro v
  obtain ⟨d,⟨p⟩⟩ := entry_exists (hv v)
  exact ⟨d,⟨p.realizes⟩⟩

end HasTables

end Locality

section Symbols

/-- One relational symbol per numbered table, of arity the number of
vertices. The number of labels is not the arity. -/
abbrev Symbol (c : Codes σ) (n : ℕ) := {d : Entry c // d.val.n = n}

def symbol (d : Entry c) : Symbol c d.val.n := ⟨d,rfl⟩

theorem countable_symbols (c : Codes σ) (h : CountableDiagrams σ) (n) :
    Countable (Symbol c n) := by
  have := countable_entries c h
  infer_instance

theorem finite_symbols (K : Catalogue c) (level n : ℕ) :
    {s : Symbol c n | s.val ∈ K.L level}.Finite :=
  (K.L level).finite_toSet.preimage (f := fun s : Symbol c n => s.val)
    Subtype.val_injective.injOn

variable {V W : Type} [SemilatticeSup V] [SemilatticeSup W]
  {X : Chart V ℕ} {Y : Chart W ℕ} {y : models σ}

/-- The symbol on a tuple is interpreted by the induced structure on
its image, including the actual list ordering at every vertex. -/
def Placed (X : Chart V ℕ) (x : models σ) (b : Block σ) (t : Fin b.n → V) : Prop :=
  ∃ v, ∃ p : Presents b x (view X v), ∀ i, p.vertex i = t i

def symbols (c : Codes σ) (X : Chart V ℕ) (x : models σ) : Table (Symbol c) V :=
  fun _ s t => Placed X x s.val.val (t ∘ Fin.cast s.property)

theorem symbol_iff (d : Entry c) (t : Fin d.val.n → V) :
    symbols c X x _ (symbol d) t ↔ Placed X x d.val t :=
  Iff.rfl

namespace Placed

variable {t : Fin b.n → V} {s : Fin d.n → V}

theorem injective (h : Placed X x b t) : Function.Injective t := by
  obtain ⟨v,p,hp⟩ := h
  exact fun i j e => p.vertex.injective ((hp i).trans (e.trans (hp j).symm))

theorem range (h : Placed X x b t) : ∀ u, u ≤ t b.root ↔ ∃ i, t i = u := by
  obtain ⟨v,p,hp⟩ := h
  intro u
  rw [← hp,p.root]
  exact (p.vertices u).trans (exists_congr fun i => iff_of_eq (congrArg (fun z : V => z = u) (hp i)))

/-- A table on a tuple forces all the indicated subtuples to realize
the corresponding smaller symbols. -/
theorem restrict (h : Placed X x b t) (hb : Legal c b) (j : Restriction d b) :
    Placed X x d (t ∘ j.vertex) := by
  obtain ⟨v,p,hp⟩ := h
  have had := (p.realizes.transfer hb (fun _ _ a z => @le_trans V _ _ _ v a z)).1
  rw [Admissible] at had
  exact ⟨p.vertex (j.vertex d.root),p.restrict had.1 j,fun i => hp _⟩

/-- The finite restriction table is exact. This also deals with two
different numberings of the very same set of vertices. -/
theorem restriction_iff (h : Placed X x b t) (hb : Legal c b)
    (sub : ∀ i, ∃ j, t j = s i) :
    Placed X x d s ↔ ∃ j : Restriction d b, s = t ∘ j.vertex := by
  constructor
  · rintro ⟨u,p,hp⟩
    obtain ⟨v,q,hq⟩ := h
    have huv : u ≤ v := by
      obtain ⟨i,hi⟩ := sub d.root
      exact (q.vertices _).mpr ⟨i,(hq i).trans (hi.trans ((hp _).symm.trans p.root))⟩
    obtain ⟨j,hj,_⟩ := p.factors q huv
    exact ⟨j,funext fun i => (hp _).symm.trans ((hj _).symm.trans (hq _))⟩
  · rintro ⟨j,rfl⟩
    exact h.restrict hb j

theorem on_numbering {u : V} (p : Presents b x (view X u)) :
    Placed X x b p.vertex :=
  ⟨u,p,fun _ => rfl⟩

end Placed

/-- Every decorated isomorphism preserves all the symbol predicates,
including those associated with different choices of numberings. -/
theorem SameTables.preserves (h : SameTables c X Y x y) :
    ∃ j : V ≃ W, Preserves (symbols c X x) (symbols c Y y) j := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j,fun n s t => ?_⟩
  let a := t ∘ Fin.cast s.property
  change Placed X x s.val.val a ↔ Placed Y y s.val.val (j ∘ a)
  constructor
  · rintro ⟨v,p,hp⟩
    obtain ⟨b,q,r,eq⟩ := hj v
    obtain ⟨k,hk,_⟩ := p.factors q le_rfl
    have e : j ∘ a = r.vertex ∘ k.vertex := funext fun i =>
      (congrArg j ((hp i).symm.trans (hk i).symm)).trans (eq _)
    rw [e]
    exact (Placed.on_numbering r).restrict b.property k
  · rintro ⟨w,p,hp⟩
    obtain ⟨v,rfl⟩ := j.surjective w
    obtain ⟨b,q,r,eq⟩ := hj v
    obtain ⟨k,hk,_⟩ := p.factors r le_rfl
    have e : a = q.vertex ∘ k.vertex := funext fun i =>
      j.injective ((hp i).symm.trans ((hk i).symm.trans (eq _).symm))
    rw [e]
    exact (Placed.on_numbering q).restrict b.property k

theorem tables_iff_symbols (hx : Valid (expand σ (read x.val)) c X) :
    SameTables c X Y x y ↔
      ∃ j : V ≃ W, Preserves (symbols c X x) (symbols c Y y) j := by
  refine ⟨SameTables.preserves,?_⟩
  rintro ⟨j,hj⟩
  refine ⟨j,fun v => ?_⟩
  obtain ⟨d,⟨p⟩⟩ := entry_exists (hx v)
  have h : Placed Y y d.val (j ∘ p.vertex) :=
    (hj _ (symbol d) p.vertex).mp (Placed.on_numbering p)
  obtain ⟨w,q,hq⟩ := h
  have hw : w = j v := q.root.symm.trans ((hq _).trans (congrArg j p.root))
  subst w
  exact ⟨d,p,q,fun i => (hq i).symm⟩

theorem symbols_iff [Infinite V] [Infinite W] [Countable V] [Countable W]
    (hx : Valid (expand σ (read x.val)) c X) (hy : Valid (expand σ (read y.val)) c Y) :
    (∃ j : V ≃ W, Preserves (symbols c X x) (symbols c Y y) j) ↔
      (Relational.iso σ).r x y :=
  (tables_iff_symbols hx).symm.trans (sameTables_iff hx hy)

/-- No choice of coordinates is preferred. Every numbering of the
same eligible principal ideal occurs in the same finite language. -/
theorem Catalogue.numbering (K : Catalogue c) (hx : Valid (expand σ (read x.val)) c X)
    {v : V} {level n : ℕ} (ok : K.eligible x X level ((ideals X).down v))
    (t : Fin n ↪ V) (ht : ∀ u, u ≤ v ↔ ∃ i, t i = u) :
    ∃ d ∈ K.L level, ∃ e : d.val.n = n,
      symbols c X x _ (symbol d) (t ∘ Fin.cast e) := by
  obtain ⟨d,p,e,hp⟩ := number c (hx v) t ht
  exact ⟨d,(K.eligible_iff p level).mp ok,e,show Placed X x d.val (t ∘ Fin.cast e)
    from ⟨v,p,hp⟩⟩

/-- For every block of the initial path there is a concrete symbol of
the correct level on precisely its elements. -/
theorem path_symbol (K : Catalogue c) (hx : Valid (expand σ (read x.val)) c X)
    (p : Realization.Path (K.lists X hx)) {n : ℕ} {C : Finset V}
    (h : p.IsBlock n C) :
    ∃ d ∈ K.L n, ∃ t, symbols c X x _ (symbol d) t ∧
      ∀ a, a ∈ C ↔ ∃ i, t i = a := by
  have ok : K.eligible x X n C := p.block_eligible h
  rcases ok with he | ⟨v,rfl,d,hd,⟨q⟩⟩
  · exact False.elim (h.1.ne_empty he)
  · exact ⟨d,hd,q.vertex,Placed.on_numbering q,fun a =>
      (ideals X).mem.trans (q.vertices a)⟩

/-- At each level a symbol may be restricted along the whole finite
restriction table, without leaving the finite language of that level. -/
theorem Catalogue.principal (K : Catalogue c) {n : ℕ} {b : Entry c} (hb : b ∈ K.L n)
    (i : Fin b.val.n) :
    ∃ d ∈ K.L n, ∃ j : Restriction d.val b.val, j.vertex d.val.root = i := by
  obtain ⟨d,j,hj⟩ := b.property.principal i
  exact ⟨d,K.down hb ⟨j⟩,j,hj⟩

namespace Catalogue

variable (K : Catalogue c)

/-- A small type of names even for input signatures in a higher universe.
Each occurrence of a symbol is indexed by its level and its position in
the finite list of symbols of the designated arity. -/
noncomputable def atLevel (level n : ℕ) : Finset (Symbol c n) :=
  (finite_symbols K level n).toFinset

theorem mem_atLevel {n level : ℕ} (s : Symbol c n) :
    s ∈ K.atLevel level n ↔ s.val ∈ K.L level :=
  (finite_symbols K level n).mem_toFinset

noncomputable abbrev names (n : ℕ) : Type :=
  Σ level : ℕ, Fin (K.atLevel level n).card

instance names_countable (n : ℕ) : Countable (K.names n) := by
  unfold names
  infer_instance

noncomputable def indices (level n : ℕ) :
    Fin (K.atLevel level n).card ≃ (K.atLevel level n) :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

noncomputable def decode {n : ℕ} (z : K.names n) : Symbol c n :=
  (K.indices z.1 n z.2).val

theorem decode_mem {n : ℕ} (z : K.names n) : (K.decode z).val ∈ K.L z.1 :=
  (K.mem_atLevel _).mp (K.indices z.1 n z.2).property

theorem arity {n : ℕ} (z : K.names n) : n ≤ K.bound z.1 :=
  (K.decode z).property.symm.trans_le (K.size (K.decode_mem z))

theorem named_at {n level : ℕ} (s : Symbol c n) (h : s.val ∈ K.L level) :
    ∃ z : K.names n, z.1 = level ∧ K.decode z = s := by
  let w : K.atLevel level n := ⟨s,(K.mem_atLevel s).mpr h⟩
  exact ⟨⟨level,(K.indices level n).symm w⟩,rfl,
    congrArg Subtype.val ((K.indices level n).apply_symm_apply w)⟩

theorem decode_surjective (n : ℕ) : Function.Surjective (@decode R σ c K n) := by
  intro s
  obtain ⟨level,h⟩ := K.exhaust s.val
  obtain ⟨z,_,hz⟩ := K.named_at s h
  exact ⟨z,hz⟩

noncomputable def named (X : Chart V ℕ) (x : models σ) : Table K.names V :=
  fun n z => symbols c X x n (K.decode z)

theorem named_preserves (j : V ≃ W) :
    Preserves (K.named X x) (K.named Y y) j ↔
      Preserves (symbols c X x) (symbols c Y y) j := by
  constructor
  · intro h n s t
    obtain ⟨z,rfl⟩ := K.decode_surjective n s
    exact h n z t
  · exact fun h n z t => h n (K.decode z) t

theorem named_iff [Infinite V] [Infinite W] [Countable V] [Countable W]
    (hx : Valid (expand σ (read x.val)) c X) (hy : Valid (expand σ (read y.val)) c Y) :
    (∃ j : V ≃ W, Preserves (K.named X x) (K.named Y y) j) ↔
      (Relational.iso σ).r x y :=
  (exists_congr fun j => K.named_preserves j).trans (symbols_iff hx hy)

end Catalogue

end Symbols

end Transfer.DiagramTypes

#print axioms Transfer.DiagramTypes.Catalogue.named_iff
#print axioms Transfer.DiagramTypes.Catalogue.numbering
#print axioms Transfer.DiagramTypes.path_symbol
#print axioms Transfer.DiagramTypes.symbols_iff
#print axioms Transfer.DiagramTypes.Placed.restriction_iff

#print axioms Transfer.DiagramTypes.HasTables.correct

#print axioms Transfer.DiagramTypes.catalogue_of_thin
#print axioms Transfer.DiagramTypes.Legal.hereditary
#print axioms Transfer.DiagramTypes.path
#print axioms Transfer.DiagramTypes.persistent
#print axioms Transfer.DiagramTypes.repSameTables_iff
