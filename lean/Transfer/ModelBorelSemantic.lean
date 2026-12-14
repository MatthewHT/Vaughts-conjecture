/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelVertex

/-!
# Comparing the two Borel quotient enumerations with path semantics

The first quotient is infinite precisely when the path has infinitely
many eventual vertex classes. For an infinite vertex quotient, a collection
of finite label identifications, one per continuing block, is enough to
read the second quotient and all its relations. The identifications are
individual finite maps and need not be chosen invariantly or measurably.
-/

open FirstOrder VaughtChallenge Function
open Transfer.ModelBorel
open scoped Classical

namespace Transfer.Sorted.Signature

open Readout

variable {S : Signature} [Countable S.Idx] [∀ n, Countable (S.symbol n)]
    {T : S.lang.Theory} {I X : Type} [Preorder I] {D : Joint.Data I X}

namespace VertexSymbols.Identifies

variable {G : VertexSymbols S} {M : G.Input T} (h : G.Identifies M D)
include h

theorem valid_tag {i : ℕ} (hi : (G.survivors T).valid M i) :
    ∃ a : D.Rep, h.tag a.val = i := by
  obtain ⟨x,e⟩ := (h.range _).mp hi.1
  exact ⟨⟨x,(h.survives_iff x).mp (by rw [e]; exact hi)⟩,e⟩

/-- This includes the case with no surviving vertices at all. -/
theorem large_iff : (G.survivors T).large M ↔ Infinite D.system.Decoded := by
  constructor
  · exact fun hl => Infinite.of_injective _ (h.vertexEquiv hl).injective
  · intro hi
    rw [Readout.large_iff]
    let B := G.survivors T
    let rep (i : {i // B.valid M i}) : D.Rep := (h.valid_tag i.property).choose
    have tag (i : {i // B.valid M i}) : h.tag (rep i).val = i.val :=
      (h.valid_tag i.property).choose_spec
    let value (q : Quotient (B.relation M)) := D.system.cls (rep q.out)
    have onto : Surjective value := by
      intro v
      let i : {i // B.valid M i} :=
        ⟨_,(h.survives_iff v.out.val).mpr v.out.property⟩
      let q := Quotient.mk (B.relation M) i
      refine ⟨q,Eq.trans ((h.same_iff (rep q.out) v.out).mp ?_) v.out_eq⟩
      rw [tag]
      exact @Quotient.exact _ (B.relation M) q.out i q.out_eq
    exact ⟨fun hf => hi.not_finite (Finite.of_surjective value onto)⟩

end VertexSymbols.Identifies

universe v
variable {R : ℕ → Type v} {σ : Normal.Formula R 0}

namespace BlockSymbols

variable {P : BlockSymbols S σ} {M : P.Input T} {Y : Type}

/-- Data on the finite lists of the continuing blocks. Every assertion
about an individual block refers to the finite lists and the local
atomic table. Lists in the limit are indexed by the vertex quotient.
No assertion here concerns the results of a countable search. -/
structure Records (P : BlockSymbols S σ) {M : P.Input T} (h : P.Identifies M D)
    (A : Normal.Table R Y) where
  record : ∀ b : D.Continuing, ∃ k,
    (P.blocks T).continuing M k ∧
    ∀ x : D.Rep, D.system.mem b x → (P.blocks T).mem M k (h.tag x.val)
  names : D.system.Decoded → List Y
  full : ∀ y, ∃ v, y ∈ names v
  label : ∀ b, (P.blocks T).continuing M b → Fin (P.diag b).m ↪ Y
  lists : ∀ b hb j (x : D.Rep), P.occurrence b j = h.tag x.val →
    ((P.diag b).l j).map (label b hb) = names (D.system.cls x)
  atoms : ∀ b hb n (r : R n) w, (P.diag b).atoms.1 n r w ↔ A n r (label b hb ∘ w)

namespace Records
variable {h : P.Identifies M D} {A : Normal.Table R Y}
    (F : P.Records h A) (hl : (P.survivors T).large M)

noncomputable def select (i : ℕ) : Option Y :=
  (F.names (h.vertexEquiv hl (Nat.unpair i).1))[(Nat.unpair i).2]?

theorem select_onto (y : Y) : ∃ i, F.select hl i = some y := by
  obtain ⟨v,hv⟩ := F.full y
  obtain ⟨n,hn⟩ := (h.vertexEquiv hl).surjective v
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hv
  exact ⟨Nat.pair n k,by simpa only [select,Nat.unpair_pair,hn] using hk⟩

/-- The meaning of a position at a particular representative of a
covering block. The two implications also identify out-of-bounds slots. -/
theorem slot_iff (i : ℕ) {b : ℕ} (hb : (P.blocks T).continuing M b)
    {z : ℕ} (hz : (P.blocks T).mem M b z)
    (hs : (P.survivors T).same M z ((P.survivors T).enum ⟨M,hl⟩ (Nat.unpair i).1))
    (y : Y) :
    F.select hl i = some y ↔ ∃ a, P.slot b z (Nat.unpair i).2 a ∧ F.label b hb a = y := by
  obtain ⟨x,hx⟩ := h.valid_tag (hb.2 _ hz)
  have he : D.system.cls x = h.vertexEquiv hl (Nat.unpair i).1 := by
    apply (h.same_iff x (h.representative hl (Nat.unpair i).1)).mp
    rw [hx,h.representative_tag]
    exact hs
  have atEntry (j : Fin (P.diag b).n) (hj : P.occurrence b j = z) :
      F.select hl i = (((P.diag b).l j)[(Nat.unpair i).2]?).map (F.label b hb) := by
    unfold select
    rw [← he,← F.lists b hb j x (hj.trans hx.symm),List.getElem?_map]
  constructor
  · intro e
    obtain ⟨j,hj⟩ := hz
    rw [atEntry _ hj] at e
    obtain ⟨a,ha,hy⟩ := Option.map_eq_some_iff.mp e
    exact ⟨a,⟨j,hj,ha⟩,hy⟩
  · rintro ⟨a,⟨j,hj,ha⟩,rfl⟩
    rw [atEntry _ hj,ha]
    rfl

theorem valid_iff (i : ℕ) :
    (P.labels T).valid ⟨M,hl⟩ i ↔ ∃ y, F.select hl i = some y := by
  apply (P.blocks T).read_iff _ _ _ _ (P.covers_tuple h hl F.record _)
  intro b z hz
  change (∃ a, P.slot b (z 0) (Nat.unpair i).2 a) ↔ _
  have e := F.slot_iff hl i hz.1 (hz.2 0).1 (hz.2 0).2
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,(e _).mpr ⟨a,ha,rfl⟩⟩
  · rintro ⟨y,hy⟩
    obtain ⟨a,ha,_⟩ := (e y).mp hy
    exact ⟨a,ha⟩

noncomputable def value (i : {i // (P.labels T).valid ⟨M,hl⟩ i}) : Y :=
  ((F.valid_iff hl i.val).mp i.property).choose

theorem value_spec (i : {i // (P.labels T).valid ⟨M,hl⟩ i}) :
    F.select hl i.val = some (F.value hl i) :=
  ((F.valid_iff hl i.val).mp i.property).choose_spec

theorem value_onto : Surjective (F.value hl) := by
  intro y
  obtain ⟨i,hi⟩ := F.select_onto hl y
  let a := (⟨i,(F.valid_iff hl i).mpr ⟨y,hi⟩⟩ : {i // (P.labels T).valid ⟨M,hl⟩ i})
  exact ⟨a,Option.some.inj ((F.value_spec hl a).symm.trans hi)⟩

theorem equal_iff (i j : {i // (P.labels T).valid ⟨M,hl⟩ i}) :
    (P.labels T).same ⟨M,hl⟩ i.val j.val ↔ F.value hl i = F.value hl j := by
  apply (P.blocks T).read_iff _ _ _ _ (P.covers_tuple h hl F.record _)
  intro b z hz
  change (∃ a, P.slot b (z 0) (Nat.unpair i.val).2 a ∧
    P.slot b (z 1) (Nat.unpair j.val).2 a) ↔ _
  have l := F.slot_iff hl i.val hz.1 (hz.2 0).1 (hz.2 0).2
  have r := F.slot_iff hl j.val hz.1 (hz.2 1).1 (hz.2 1).2
  constructor
  · rintro ⟨a,ha,ha'⟩
    have e := (l _).mpr ⟨a,ha,rfl⟩
    have e' := (r _).mpr ⟨a,ha',rfl⟩
    exact Option.some.inj (((F.value_spec hl i).symm.trans e).trans
      (e'.symm.trans (F.value_spec hl j)))
  · intro he
    obtain ⟨a,ha,ea⟩ := (l _).mp (F.value_spec hl i)
    obtain ⟨c,hc,ec⟩ := (r _).mp (F.value_spec hl j)
    have e : a = c := (F.label b hz.1).injective (ea.trans (he.trans ec.symm))
    exact ⟨a,ha,e.symm ▸ hc⟩

include F in
theorem lawful : (P.labels T).lawful ⟨M,hl⟩ :=
  (P.labels T).lawful_of_values (F.value hl) (F.equal_iff hl)

noncomputable def base : (P.labels T).Base := ⟨⟨M,hl⟩,F.lawful hl⟩

theorem atom_iff (n : ℕ) (r : R n)
    (a : Fin n → {i // (P.labels T).valid ⟨M,hl⟩ i}) :
    (P.labels T).atom (F.base hl) n r (Subtype.val ∘ a) ↔ A n r (F.value hl ∘ a) := by
  apply (P.blocks T).read_iff _ _ _ _ (P.covers_tuple h hl F.record _)
  intro b z hz
  change (∃ w : Fin n → Fin (P.diag b).m,
    (∀ j, P.slot b (z j) (Nat.unpair (a j).val).2 (w j)) ∧
    (P.diag b).atoms.1 n r w) ↔ _
  have slot (j : Fin n) := F.slot_iff hl (a j).val hz.1 (hz.2 j).1 (hz.2 j).2
  constructor
  · rintro ⟨w,hw,ht⟩
    have e : F.value hl ∘ a = F.label b hz.1 ∘ w := by
      funext j
      exact Option.some.inj ((F.value_spec hl (a j)).symm.trans
        ((slot j _).mpr ⟨w j,hw j,rfl⟩))
    rw [e]
    exact (F.atoms b hz.1 n r w).mp ht
  · intro ht
    choose w hw he using fun j => (slot j _).mp (F.value_spec hl (a j))
    refine ⟨w,hw,(F.atoms b hz.1 n r w).mpr ?_⟩
    have e : F.label b hz.1 ∘ w = F.value hl ∘ a := funext he
    rwa [e]

/-- The finite-position exception is exactly finiteness of the structure
represented by the lists. -/
theorem large_iff : (P.labels T).positions.large (F.base hl) ↔ Infinite Y := by
  let L := P.labels T
  let B := L.positions
  let w := F.base hl
  constructor
  · intro hy
    obtain ⟨e,_⟩ := L.realizes ⟨w,hy⟩ A (F.value hl) (F.value_onto hl)
      (F.equal_iff hl) (F.atom_iff hl)
    exact Infinite.of_injective _ e.injective
  · intro hy
    rw [Readout.large_iff]
    let f (q : Quotient (B.relation w)) := F.value hl q.out
    have onto : Surjective f := by
      intro y
      obtain ⟨i,rfl⟩ := F.value_onto hl y
      let q := Quotient.mk (B.relation w) i
      exact ⟨q,(F.equal_iff hl q.out i).mp
        (@Quotient.exact _ (B.relation w) q.out i q.out_eq)⟩
    exact ⟨fun hf => hy.not_finite (Finite.of_surjective f onto)⟩

include F hl in
/-- The actual code on the concrete models is isomorphic to the
intended list structure. -/
theorem output [Infinite Y] :
    ∃ u : (P.labels T).positions.Domain, (P.labels T).original P.input u = tables M.val ∧
      ∃ e : ℕ ≃ Y, Normal.Preserves (Relational.read ((P.labels T).code u)) A e := by
  let u : (P.labels T).positions.Domain := ⟨F.base hl,(F.large_iff hl).mpr inferInstance⟩
  exact ⟨u,rfl,(P.labels T).realizes u A (F.value hl) (F.value_onto hl)
    (F.equal_iff hl) (F.atom_iff hl)⟩

include F in
/-- For a represented path with the local identifications, exclusion from
the domain is accounted for exactly by the two finiteness tests. -/
theorem accepted_iff :
    M.val ∉ missed T (P.labels T) P.input ↔ Infinite D.system.Decoded ∧ Infinite Y := by
  change (¬ ¬ ∃ u, (P.labels T).original P.input u = tables M.val) ↔ _
  rw [not_not]
  constructor
  · rintro ⟨⟨⟨⟨N,hv⟩,law⟩,hp⟩,he⟩
    have e : N = M := (P.input_embedding T).injective he
    subst N
    exact ⟨h.large_iff.mp hv,(F.large_iff hv).mp hp⟩
  · rintro ⟨hv,hy⟩
    obtain ⟨u,hout,_⟩ := F.output (h.large_iff.mpr hv)
    exact ⟨u,hout⟩

include F in
theorem correct (u : (P.labels T).positions.Domain)
    (hu : (P.labels T).original P.input u = tables M.val) :
    ∃ e : ℕ ≃ Y, Normal.Preserves (Relational.read ((P.labels T).code u)) A e := by
  have hin : M.val ∉ missed T (P.labels T) P.input := fun hf => hf ⟨u,hu⟩
  obtain ⟨hv,hy⟩ := F.accepted_iff.mp hin
  obtain ⟨w,hw,he⟩ := F.output (h.large_iff.mpr hv)
  have e : w = u := (P.original_embedding T).injective (hw.trans hu.symm)
  exact e ▸ he

end Records
end BlockSymbols
end Transfer.Sorted.Signature

#print axioms Transfer.Sorted.Signature.BlockSymbols.Records.correct
