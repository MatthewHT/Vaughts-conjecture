/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelFinite

/-!
# Isomorphism of quotients with countably many vertices

The label limit need not be infinite. Use an injection into the natural
numbers and a retraction. Only the finite lists are renamed. The charts
used in the back-and-forth still have the original label set, so coverage
does not assert the existence of labels outside the image of the injection.
-/

namespace Transfer.DiagramTypes.Principal

open Normal Normal.Admission Normal.Lift Function
open scoped Classical
noncomputable section

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ}
  {V W A : Type} [SemilatticeSup V] [SemilatticeSup W]

def original (P : Principal c V) : Chart V P.Y :=
  ⟨P.names,P.finite,P.mono,P.covered⟩

private def numbered (X : Chart V A) (i : A ↪ ℕ) (v : V) : Diagram ℕ :=
  ⟨V,(· ≤ ·),fun w => (X.labels w).map i,v,X.finite v⟩

private theorem enumeration (A : Type) [Nonempty A] [Countable A] :
    ∃ (i : A ↪ ℕ) (g : ℕ → A), LeftInverse g i := by
  obtain ⟨i,hi⟩ := (countable_iff_exists_injective A).mp inferInstance
  exact ⟨⟨i,hi⟩,invFun i,leftInverse_invFun hi⟩

private theorem encoded (P : Principal c V) (e : P.Y ≃ A)
    {M : Table R A} {E : Table (Name σ) A} (hm : Preserves P.M M e) (he : Preserves P.E E e)
    {i : A ↪ ℕ} {g : ℕ → A} (hg : LeftInverse g i) (v : V) :
    Admissible (pull E g) c (numbered (renameChart P.original e) i v) := by
  let b := P.d v
  let f : Fin b.val.m ↪ ℕ := ((P.put v).trans e.toEmbedding).trans i
  have ge (z) : g (i z) = z := hg z
  have table : b.val.atoms = (pull (pull M g) f,pull (pull E g) f) := by
    refine (P.atoms v).trans ?_
    apply Prod.ext
    · change pull P.M (P.put v) = pull (pull M g) f
      funext n r t
      exact propext (by simpa only [pull,f,comp_def,Embedding.trans_apply,
        Equiv.toEmbedding_apply,ge] using (hm n r (P.put v ∘ t)))
    · change pull P.E (P.put v) = pull (pull E g) f
      funext n r t
      exact propext (by simpa only [pull,f,comp_def,Embedding.trans_apply,
        Equiv.toEmbedding_apply,ge] using (he n r (P.put v ∘ t)))
  have h : Realizes b.val (pull M g) (pull E g) (numbered (renameChart P.original e) i v) := by
    refine ⟨P.vertex v,P.vertices v,P.root v,P.order v,f,?_,table⟩
    intro j
    change ((P.d v).val.l j).map f = ((P.names (P.vertex v j)).map e).map i
    rw [← P.lists,List.map_map,List.map_map]
    rfl
  exact (h.transfer b.property (fun _ _ a b => @le_trans V _ _ _ v a b)).1

/-- Copy requests written in the common numerical alphabet can be
used verbatim on the original labels. -/
private theorem copies_of_numbered {X : Chart V A} {Y : Chart W A}
    {E : Table (Name σ) ℕ} {i : A ↪ ℕ}
    (hx : ∀ v, Admissible E c (numbered X i v)) (hy : ∀ w, Admissible E c (numbered Y i w)) :
    Copies X Y (fun v => (X.finite v).toFinset.card) := by
  intro p hp v dom s far labels
  have iden : Identify (numbered X i v) (numbered Y i s) p := by
    refine ⟨?_,?_,hp.order,fun h => congrArg (List.map i) (hp.labels h)⟩
    · rcases hp.dom with h | ⟨u,hu⟩
      · exact Or.inl h
      · exact Or.inr ⟨u,(hu u).mpr le_rfl,hu⟩
    · rcases hp.cod with h | ⟨w,hw⟩
      · exact Or.inl h
      · exact Or.inr ⟨w,(hw w).mpr le_rfl,hw⟩
  have inside (x y) (hxy : p x y) : x ≤ v ∧ y ≤ s ∧ y ≠ s :=
    ⟨dom x y hxy,(below_of_far far y ⟨x,hxy⟩).le,(below_of_far far y ⟨x,hxy⟩).ne⟩
  have dist : Distance (· ≤ ·) (fun y => ∃ x, p x y) s (numbered X i v).size :=
    ⟨_,span_of_far far,Or.inl (Nat.le_succ _)⟩
  have lab (a) (ha : a ∈ (X.labels v).map i) : a ∈ (numbered Y i s).lower s := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,ht,hm⟩ := labels z hz
    exact ⟨t,ht.le,ht.ne,List.mem_map.mpr ⟨z,hm,rfl⟩⟩
  obtain ⟨q,hq,ext,hd,hb⟩ :=
    copy_of_admissible E c (hx v) (hy s) (s := s) le_rfl iden inside dist lab
  refine ⟨q,⟨Or.inr ⟨v,hd⟩,?_,hq.order,fun h =>
    List.map_injective_iff.mpr i.injective (hq.labels h)⟩,ext,hd,
    fun x y hxy => lt_of_le_of_ne (hb x y hxy).1 (hb x y hxy).2⟩
  rcases hq.cod with h | ⟨u,_,hu⟩
  · exact Or.inl h
  · exact Or.inr ⟨u,hu⟩

private theorem requests_of_numbered [Infinite V] (X : Chart V A)
    {E : Table (Name σ) A} {i : A ↪ ℕ} {g : ℕ → A} (hg : LeftInverse g i)
    (hx : ∀ v, Admissible (pull E g) c (numbered X i v)) : Requests σ E := by
  intro n r t
  obtain ⟨v,hv⟩ := cover_finite (D := fun w => {a | a ∈ X.labels w})
    (fun _ _ h _ ha => X.mono h _ ha) X.cover (Set.finite_range t)
  obtain ⟨s,hs,far⟩ := Lift.far X (P := fun _ => False)
    (Or.inl (fun _ => id)) v (c ⟨n,r⟩)
  have had := hx s
  rw [Admissible] at had
  have inputs (j) : i (t j) ∈ (numbered X i s).lower s :=
    ⟨v,hs.le,hs.ne,List.mem_map.mpr ⟨_,hv (Set.mem_range_self j),rfl⟩⟩
  obtain ⟨a,_,ha⟩ := (had.2 s le_rfl).1 _ (span_of_far (V := V) far) n r
    (Nat.le_succ _) (i ∘ t) inputs
  have ans := ((rule σ r).answer_pull E r (i ∘ t) a g).mp ha
  rw [show g ∘ i ∘ t = t from funext fun j => hg (t j)] at ans
  exact ⟨g a,ans⟩

variable (P : Principal c V) (Q : Principal c W)

private theorem local_universal (v : V) :
    UniversalPart σ (pull P.M (P.put v)) (pull P.E (P.put v)) := by
  obtain ⟨x,D,_,⟨p⟩⟩ := (P.d v).property
  have h := universal_pull σ
    (((normal_form σ (Relational.read x.val) _).mp ⟨x.property,rfl⟩).1) p.label
  have e := (P.atoms v).symm.trans p.atoms
  have e1 : pull P.M (P.put v) = pull (Relational.read x.val) p.label := congrArg Prod.fst e
  have e2 : pull P.E (P.put v) = pull (expand σ (Relational.read x.val)) p.label :=
    congrArg Prod.snd e
  rw [e1,e2]
  exact h

/-- The reconstructed label model satisfies the sentence also when the
label limit is finite but the vertex diagram is infinite. -/
theorem correct [Infinite V] [Countable V] :
    σ.eval P.M Fin.elim0 ∧ P.E = expand σ P.M := by
  obtain ⟨i,g,hg⟩ := enumeration P.Y
  have adm := P.encoded (Equiv.refl P.Y) (M := P.M) (E := P.E)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) hg
  apply (normal_form σ P.M P.E).mpr
  refine ⟨⟨?_,?_⟩,requests_of_numbered _ hg adm⟩
  · intro n r t a
    obtain ⟨v,hv⟩ := cover_finite P.system.labels_mono P.system.covered
      ((Set.finite_range t).insert a)
    obtain ⟨b,hb⟩ := hv (Set.mem_insert _ _)
    choose s hs using fun j => hv (Or.inr (Set.mem_range_self j))
    have h := ((rule σ r).universal_pull P.M P.E r s b (P.put v)).mp
      ((P.local_universal v).1 n r s b)
    exact Eq.mp (congrArg₂ (fun y z => (rule σ r).Universal P.M P.E r y z)
      (show P.put v ∘ s = t from funext hs) (show P.put v b = a from hb)) h
  · obtain ⟨v⟩ := (inferInstance : Nonempty V)
    have h := (P.local_universal v).2
    unfold pull at h
    rw [show P.put v ∘ (Fin.elim0 : Fin 0 → Fin (P.d v).val.m) =
      (Fin.elim0 : Fin 0 → P.Y) from Subsingleton.elim _ _] at h
    exact h

variable {P Q}

theorem iso_of_labels [Infinite V] [Infinite W] [Countable V] [Countable W]
    {e : P.Y ≃ Q.Y} (hm : Preserves P.M Q.M e) : Nonempty (P.Iso Q) := by
  have he : Preserves P.E Q.E e := by
    rw [P.correct.2,Q.correct.2]
    exact expand_preserves σ hm
  obtain ⟨i,g,hg⟩ := enumeration Q.Y
  have p := P.encoded e hm he hg
  have q := Q.encoded (Equiv.refl Q.Y) (M := Q.M) (E := Q.E)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) hg
  obtain ⟨j,hj,hl⟩ := Lift.isomorphic (copies_of_numbered p q) (copies_of_numbered q p)
  refine ⟨⟨j,e,hj,fun v => ?_,hm,he⟩⟩
  exact (hl v).trans (List.map_id _)

private def emptyEquiv (U T : Type) [IsEmpty U] [IsEmpty T] : U ≃ T :=
  ⟨isEmptyElim,isEmptyElim,fun u => isEmptyElim u,fun t => isEmptyElim t⟩

theorem related_iso [Countable V] [Countable W] (h : P.Related Q) : Nonempty (P.Iso Q) := by
  rcases h with ⟨v,w⟩ | h | ⟨_,_,e,he⟩
  · have : IsEmpty P.Y := ⟨fun y => isEmptyElim (P.covered y).choose⟩
    have : IsEmpty Q.Y := ⟨fun y => isEmptyElim (Q.covered y).choose⟩
    refine ⟨⟨emptyEquiv V W,emptyEquiv P.Y Q.Y,fun u => isEmptyElim u,
      fun u => isEmptyElim u,?_,?_⟩⟩
    · intro n r t
      exact ⟨fun h => isEmptyElim h.choose,fun h => isEmptyElim h.choose⟩
    · intro n r t
      exact ⟨fun h => isEmptyElim h.choose,fun h => isEmptyElim h.choose⟩
  · exact h
  · exact iso_of_labels he

end
end Transfer.DiagramTypes.Principal

#print axioms Transfer.DiagramTypes.Principal.correct
#print axioms Transfer.DiagramTypes.Principal.related_iso
