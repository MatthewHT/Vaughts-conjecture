/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorel
import Transfer.ModelBorelBlocks

/-!
# Comparing the Borel code with the principal diagrams of a path

For each presentation the comparisons below use only its unary sorts
and its owner, edge and block graph predicates. The block hypothesis
for a numbered tuple says that its finite table restricts from the
chosen numbering of a continuing block. The argument transports this
restriction to the vertex quotient, takes the limit of the label sets,
and recovers both tables of each enumerated principal ideal.
-/

namespace Transfer.Concrete.Readout

open VaughtChallenge DiagramTypes Normal Sorted.Signature
open Transfer.ModelBorel
open scoped Classical
noncomputable section

universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ}
    {C : Coding c} {T : L.Theory} {M : Input T}
    {I X : Type} [Preorder I] {D : Joint.Data I X}

/-- The arity and the *global* number of an entry determine its symbol. -/
def tableAt (C : Coding c) (M : Input T) (n : ℕ) (d : Entry c)
    (t : Fin d.val.n → ℕ) : Prop :=
  signature.holds M.val.val
    ⟨.block n (d.val.n-1) (C.code d),Nat.sub_add_cancel (Fin.pos d.val.root)⟩ t

/-- Two directions of the local block test. The first checks only one
numbering per continuing block. The second handles an arbitrary numbering
on a tuple of surviving representatives. -/
structure BlockTest (C : Coding c) (M : Input T) (h : vertices.Identifies M D)
    (F : D.Decorated c) : Prop where
  written : ∀ b : D.Continuing, ∃ n t, F.d b ∈ C.K.L n ∧ tableAt C M n (F.d b) t ∧
    ∀ i, h.tag (F.row b i).val = Nat.pair n (t i)
  read : ∀ n (d : Entry c) (t : Fin d.val.n → ℕ), d ∈ C.K.L n →
    tableAt C M n d t → Function.Injective t →
    ∀ x : Fin d.val.n → D.Rep, (∀ i, h.tag (x i).val = Nat.pair n (t i)) →
    ∃ b : D.Continuing, ∃ f : Restriction d.val (F.d b).val,
      ∀ i, F.row b (f.vertex i) = x i

namespace BlockTest

variable {h : vertices.Identifies M D} {F : D.Decorated c} (B : BlockTest C M h F)

/-- A literal tuple in the presentation has a key in the Borel search.
Only the local search index, never the global symbol, changes with the level. -/
private theorem found {n : ℕ} {d : Entry c} (hd : d ∈ C.K.L n)
    {t : Fin d.val.n → ℕ} (ht : tableAt C M n d t)
    (x : Fin d.val.n ↪ D.Rep)
    (hx : ∀ i, h.tag (x i).val = Nat.pair n (t i)) :
    ∃ k, ((book C).blocks T).continuing M k ∧
      ∀ i, ((book C).blocks T).mem M k (h.tag (x i).val) := by
  obtain ⟨j,rfl⟩ := (entry_iff C n d).mp hd
  let P := book C
  let q : P.Key := ⟨n,j,t⟩
  obtain ⟨k,hk⟩ := P.keys_onto q
  have mem (z : ℕ) : (P.blocks T).mem M k z ↔ ∃ i, Nat.pair n (t i) = z := by
    change (∃ i, Nat.pair (P.key k).1 ((P.key k).2.2 i) = z) ↔ _
    rw [hk]
    rfl
  have valid (z) (hz : (P.blocks T).mem M k z) : (P.survivors T).valid M z := by
    obtain ⟨i,rfl⟩ := (mem _).mp hz
    rw [← hx]
    exact (h.survives_iff _).mpr (x i).property
  have listed : P.listed M k := by
    refine ⟨?_,?_,fun i => (valid _ ⟨i,rfl⟩).1⟩
    · rw [hk]
      intro i j e
      exact x.injective (Subtype.ext (h.tag.injective
        ((hx i).trans ((congrArg (Nat.pair n) e).trans (hx j).symm))))
    · rw [hk]
      exact ht
  exact ⟨k,⟨listed,valid⟩,fun i => (mem _).mpr ⟨i,(hx i).symm⟩⟩

include B in
theorem record (b : D.Continuing) :
    ∃ k, ((book C).blocks T).continuing M k ∧
      ∀ x : D.Rep, D.system.mem b x → ((book C).blocks T).mem M k (h.tag x.val) := by
  obtain ⟨n,t,hd,ht,he⟩ := B.written b
  obtain ⟨k,hk,hmem⟩ := found hd ht (F.row b) he
  refine ⟨k,hk,?_⟩
  intro x hx
  obtain ⟨i,rfl⟩ := (F.mem b x).mp hx
  exact hmem i

include B in
theorem into_limit (k : ℕ) (hk : ((book C).blocks T).continuing M k) :
    ∃ v : D.system.Decoded, ∃ f : Restriction ((book C).diag k) (F.d (F.block v)).val,
      ∀ i (x : D.Rep), (book C).occurrence k i = h.tag x.val →
      F.verts v (f.vertex i) = D.system.cls x := by
  let P := book C
  let q := P.key k
  let d := entry C q.1 q.2.1
  have hd : d ∈ C.K.L q.1 := (entry_iff C q.1 d).mpr ⟨_,rfl⟩
  have ht : tableAt C M q.1 d q.2.2 := hk.1.2.1
  have vv (i : Fin d.val.n) : (P.survivors T).valid M (P.occurrence k i) :=
    hk.2 _ ⟨i,rfl⟩
  choose x hx using fun i => h.valid_tag (vv i)
  obtain ⟨b,f,hf⟩ := B.read _ d q.2.2 hd ht hk.1.1 x hx
  let v := D.system.cls (D.system.top b)
  have cmp : F.Maps b (F.block v) :=
    F.compare _ _ (by rw [F.block_spec]; exact (D.orderedBlocks F.orders).reflQ _)
  obtain ⟨g,hg⟩ := cmp
  refine ⟨v,f.comp g (F.d (F.block v)).property,?_⟩
  intro i y hy
  have e : x i = y := Subtype.ext (h.tag.injective ((hx i).trans hy))
  exact (hg (f.vertex i)).trans (congrArg D.system.cls ((hf i).trans e))

/-- The finite restrictions from a block to its limit ideal induce
the label map used by the Borel list tests. -/
def records : (book C).Records h (@Principal.M R σ c _ F.lattice F.principal) := by
  let _ : SemilatticeSup D.system.Decoded := F.lattice
  have result (k : ℕ) (hk : ((book C).blocks T).continuing M k) :
      ∃ v : D.system.Decoded, ∃ f : Restriction ((book C).diag k) (F.principal.d v).val,
        ∀ i (x : D.Rep), (book C).occurrence k i = h.tag x.val →
          F.principal.vertex v (f.vertex i) = D.system.cls x :=
    B.into_limit k hk
  choose v f hf using result
  refine ⟨B.record,F.principal.names,F.principal.covered,
    (fun k hk => (f k hk).label.trans (F.principal.put (v k hk))),?_,?_⟩
  · intro k hk i x he
    change _ = F.principal.names _
    rw [← hf k hk i x he,← F.principal.lists,← (f k hk).lists,List.map_map]
    rfl
  · intro k hk n r w
    have e := congrArg Prod.fst (f k hk).atoms
    change ((book C).diag k).atoms.1 = pull _ _ at e
    rw [e,F.principal.atoms]
    rfl

end BlockTest

/-- The mathematical data read from a represented path. The order and
finite decorated tables are required only on actual finite blocks. -/
structure Path (C : Coding c) (M : Input T) where
  I : Type
  X : Type
  [ord : Preorder I]
  D : Joint.Data I X
  h : vertices.Identifies M D
  F : D.Decorated c
  test : BlockTest C M h F

attribute [instance] Path.ord

namespace Path
variable (P : Path C M)

def V := P.D.system.Decoded

instance : SemilatticeSup P.V := P.F.lattice

def principal : Principal c P.V := P.F.principal

abbrev Y := P.principal.Y
abbrev table := P.principal.M

theorem accepted : M.val ∉ Exceptions C T ↔ Infinite P.V ∧ Infinite P.Y :=
  accepted_iff C T P.test.records

theorem computed (u : Output C T) (hu : source C T u = M) :
    ∃ e : ℕ ≃ P.Y, Preserves (Relational.read ((labels C T).code u)) P.table e := by
  exact P.test.records.correct u ((original C T u).trans
    (congrArg (fun x : Input T => tables x.val) hu))

theorem is_source (u : Output C T) : (source C T u).val ∉ Exceptions C T :=
  fun he => he ⟨u,original C T u⟩

theorem enumerations (u : Output C T) (hu : source C T u = M) :
    Nonempty (ℕ ≃ P.V) ∧
    ∃ e : ℕ ≃ P.Y, Preserves (Relational.read ((labels C T).code u)) P.table e := by
  subst M
  exact ⟨⟨P.h.vertexEquiv u.val.val.property⟩,P.computed u rfl⟩

/-- Construct the local data in the assembly theorem from a path.
Validity of the charts follows from the admissibility of individual
entries, without a satisfaction assumption on the readout. -/
def localData (u : Output C T) (hu : source C T u = M) :
    FiniteData c ((labels C T).code u) := by
  let a := (P.enumerations u hu).1.some
  let e := (P.enumerations u hu).2.choose
  exact ⟨Principal.lattice a,P.principal.chart a e,pull P.principal.E e,
    P.principal.hasTables a e (P.enumerations u hu).2.choose_spec⟩

end Path
end
end Transfer.Concrete.Readout

#print axioms Transfer.Concrete.Readout.Path.localData
