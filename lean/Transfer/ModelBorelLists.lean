/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.DiagramTypes

/-!
# Lists of labels from coherent principal diagrams

Choose one numbered diagram for each principal ideal of the vertex
quotient. Compatibility means that the inclusion of any two ideals
is one of the finite restrictions. Its vertex map determines its label
map. This yields a genuine directed system of finite sets of positions.
The two atomic tables, for the original language and for the auxiliary
names, agree under the inclusions. The label quotient thus records all
the finite diagrams simultaneously.
-/

namespace Transfer.DiagramTypes

open Normal Normal.Admission Normal.Lift Function
open scoped Classical
noncomputable section

universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ}

/-- A numbering of the principal ideals by legal entries. -/
structure Principal (c : Codes σ) (V : Type) [SemilatticeSup V] where
  d : V → Entry c
  vertex : ∀ v, Fin (d v).val.n ↪ V
  vertices : ∀ v u, u ≤ v ↔ ∃ i, vertex v i = u
  root : ∀ v, vertex v (d v).val.root = v
  order : ∀ v i j, (d v).val.r i j ↔ vertex v i ≤ vertex v j
  restrict : ∀ {v w}, v ≤ w → ∃ f : Restriction (d v).val (d w).val,
    ∀ i, vertex w (f.vertex i) = vertex v i

namespace Principal

variable {V : Type} [SemilatticeSup V] (P : Principal c V)

include P in
theorem finite (v : V) : (Set.Iic v).Finite :=
  (Set.finite_range (P.vertex v)).subset fun u hu => (P.vertices v u).mp hu

theorem nonempty (v : V) : Nonempty (Fin (P.d v).val.m) := by
  obtain ⟨x,B,hB,⟨p⟩⟩ := (P.d v).property
  rw [Admissible] at hB
  have h := (hB.1.lists B.top hB.1.root).1
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨i,_⟩ := (p.labels a).mp ha
  exact ⟨i⟩

def part {v w : V} (h : v ≤ w) := (P.restrict h).choose

theorem part_vertex {v w : V} (h : v ≤ w) (i) :
    P.vertex w ((P.part h).vertex i) = P.vertex v i :=
  (P.restrict h).choose_spec i

theorem part_unique {v w : V} (h : v ≤ w) (f : Restriction (P.d v).val (P.d w).val)
    (hf : ∀ i, P.vertex w (f.vertex i) = P.vertex v i) :
    f.label = (P.part h).label := by
  apply Restriction.label_unique
  exact Embedding.ext fun i => (P.vertex w).injective ((hf i).trans (P.part_vertex h i).symm)

/-- Identity and composition on label positions are forced by uniqueness
of restrictions along the given inclusions of vertices. -/
def system : Lists V where
  Pos v := Fin (P.d v).val.m
  finite _ := inferInstance
  inhabited := P.nonempty
  send h := (P.part h).label
  refl v a := by
    have e := P.part_unique (le_refl v) (.refl (P.d v).property) (fun _ => rfl)
    exact (congrArg (fun f => f a) e).symm
  comp {v w z} h g a := by
    let f := (P.part h).comp (P.part g) (P.d z).property
    have hf (i) : P.vertex z (f.vertex i) = P.vertex v i :=
      (P.part_vertex g _).trans (P.part_vertex h _)
    exact congrArg (fun j => j a) (P.part_unique (h.trans g) f hf)

def baseRelations : P.system.Relations R where
  atList v := (P.d v).val.atoms.1
  restrict h := (congrArg Prod.fst (P.part h).atoms).symm

def nameRelations : P.system.Relations (Name σ) where
  atList v := (P.d v).val.atoms.2
  restrict h := (congrArg Prod.snd (P.part h).atoms).symm

abbrev Y := P.system.Limit

def M := P.system.read P.baseRelations
def E := P.system.read P.nameRelations

abbrev put (v : V) : Fin (P.d v).val.m ↪ P.Y := P.system.incl v

theorem atoms (v : V) : (P.d v).val.atoms = (pull P.M (P.put v),pull P.E (P.put v)) :=
  Prod.ext (P.system.read_incl P.baseRelations v).symm (P.system.read_incl P.nameRelations v).symm

def names (v : V) : List P.Y := ((P.d v).val.l (P.d v).val.root).map (P.put v)

theorem in_names (v : V) (y : P.Y) :
    y ∈ P.names v ↔ ∃ a, P.put v a = y :=
  List.mem_map.trans (exists_congr fun i => and_iff_right ((P.d v).val.full i))

theorem covered (y : P.Y) : ∃ v, y ∈ P.names v := by
  obtain ⟨v,hv⟩ := P.system.covered y
  exact ⟨v,(P.in_names v y).mpr hv⟩

theorem mono {u v} (h : u ≤ v) (y : P.Y) (hy : y ∈ P.names u) : y ∈ P.names v :=
  (P.in_names v y).mpr (P.system.labels_mono h ((P.in_names u y).mp hy))

theorem lists (v : V) (i : Fin (P.d v).val.n) :
    ((P.d v).val.l i).map (P.put v) = P.names (P.vertex v i) := by
  let u := P.vertex v i
  have h : u ≤ v := (P.vertices v u).mpr ⟨i,rfl⟩
  have e : (P.part h).vertex (P.d u).val.root = i :=
    (P.vertex v).injective ((P.part_vertex h _).trans (P.root u))
  have eq := (P.part h).lists (P.d u).val.root
  rw [e] at eq
  rw [← eq,List.map_map]
  have comp : P.put v ∘ (P.part h).label = P.put u := funext fun a => P.system.incl_send h a
  rw [comp]
  rfl

/-- Use the vertex enumeration from the first quotient. -/
@[instance_reducible] def lattice (a : ℕ ≃ V) : SemilatticeSup ℕ where
  le x y := a x ≤ a y
  lt x y := a x < a y
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h k := a.injective (le_antisymm h k)
  sup x y := a.symm (a x ⊔ a y)
  le_sup_left _ _ := by rw [a.apply_symm_apply]; exact le_sup_left
  le_sup_right _ _ := by rw [a.apply_symm_apply]; exact le_sup_right
  sup_le _ _ _ h k := by rw [a.apply_symm_apply]; exact sup_le h k

def chart (a : ℕ ≃ V) (e : ℕ ≃ P.Y) : @Chart ℕ ℕ (lattice a) := by
  refine @Chart.mk ℕ ℕ (lattice a) (fun v => (P.names (a v)).map e.symm) ?_ ?_ ?_
  · intro v
    exact (P.finite (a v)).preimage (f := a) a.injective.injOn
  · intro u v h y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact List.mem_map.mpr ⟨z,P.mono h z hz,rfl⟩
  · intro y
    obtain ⟨v,hv⟩ := P.covered (e y)
    exact ⟨a.symm v,List.mem_map.mpr ⟨e y,by rw [a.apply_symm_apply]; exact hv,e.symm_apply_apply _⟩⟩

theorem hasTables (a : ℕ ≃ V) (e : ℕ ≃ P.Y) {M : Table R ℕ} (he : Preserves M P.M e) :
    letI := lattice a
    HasTables c M (pull P.E e) (P.chart a e) := by
  let _ := lattice a
  intro v
  let d := (P.d (a v)).val
  let r : Fin d.n ↪ ℕ := (P.vertex (a v)).trans a.symm.toEmbedding
  let s : Fin d.m ↪ ℕ := (P.put (a v)).trans e.symm.toEmbedding
  refine ⟨P.d (a v),⟨⟨r,?_,?_,?_,s,?_,?_⟩⟩⟩
  · intro u
    change a u ≤ a v ↔ ∃ i, a.symm (P.vertex (a v) i) = u
    rw [P.vertices]
    exact exists_congr fun i => (a.symm_apply_eq).symm
  · change a.symm (P.vertex (a v) _) = v
    rw [P.root,a.symm_apply_apply]
  · intro i j
    change _ ↔ a (a.symm (P.vertex (a v) i)) ≤ a (a.symm (P.vertex (a v) j))
    rw [a.apply_symm_apply,a.apply_symm_apply]
    exact P.order _ _ _
  · intro i
    change _ = (P.names (a (a.symm (P.vertex (a v) i)))).map e.symm
    rw [a.apply_symm_apply,← P.lists,List.map_map]
    rfl
  · refine (P.atoms (a v)).trans ?_
    apply Prod.ext
    · change pull P.M (P.put (a v)) = pull M s
      funext n r x
      exact propext (by simpa only [pull,s,comp_def,Embedding.trans_apply,Equiv.toEmbedding_apply,
        Equiv.apply_symm_apply] using (he n r (s ∘ x)).symm)
    · change pull P.E (P.put (a v)) = pull (pull P.E e) s
      funext n r x
      simp only [pull,s,comp_def,Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]

end Principal
end
end Transfer.DiagramTypes

#print axioms Transfer.DiagramTypes.Principal.hasTables
