/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.PathMatch
import Transfer.PathExtend

/-!
# Restricting a path isomorphism to closed selections

To verify closure in the target one must pull back tuples which are
not in the given selection. This uses surjectivity of the full map.
-/

namespace Transfer.Concrete.Spine.TransportIso

open Finset PathLifting
open scoped Classical
noncomputable section

variable {K : Menu} {M N : Model} {P : Spine K M} {Q : Spine K N}
  {l r : ℕ → ℕ} {m n k u v : ℕ} (I : TransportIso P Q l r)

def image (A : P.U → Prop) (y : Q.U) := ∃ x, A x ∧ I.map x = y

theorem over_path {x : P.U} (hx : P.time x = n) :
    owner M n x.val (P.path (n+1)) ↔ owner N n (I.map x).val (Q.path (n+1)) := by
  have e := congrArg Facts.onPath (I.data n 1 (fun _ => x) (fun _ => hx))
  exact ⟨fun h => (e.mp (fun _ => h)) 0,fun h => (e.mpr (fun _ => h)) 0⟩

theorem over_node {x z : P.U} (hx : P.time x = n) (hz : P.time z = n) :
    owner M n x.val z.val ↔ owner N n (I.map x).val (I.map z).val := by
  have e := congrArg Facts.owns (I.data n 2 ![x,z] (by
    intro i; fin_cases i
    · exact hx
    · exact hz))
  exact Iff.of_eq e

theorem pre_owner (hv : mem N (.node (n+1)) v) :
    ∃ u, ∀ x : P.U, P.time x = n →
      (owner M n x.val u ↔ owner N n (I.map x).val v) := by
  by_cases h : v = Q.path (n+1)
  · subst v
    exact ⟨_,fun _ ht => I.over_path ht⟩
  obtain ⟨z,rfl,tz,_⟩ := Q.ofNode hv h
  obtain ⟨a,rfl⟩ := I.onto z
  exact ⟨a.val,fun _ ht => I.over_node ht ((I.time _).symm.trans tz)⟩

theorem pre_tuple {y : Fin k → ℕ} (hy : Items N n v y) :
    ∃ x : Fin k → P.U, (∀ i, P.time (x i) = n) ∧ Subtype.val ∘ I.map ∘ x = y := by
  have hit (i : Fin k) : ∃ x, P.time x = n ∧ (I.map x).val = y i := by
    obtain ⟨z,hz,tz,_⟩ := Q.ofRep (Q.own (hy.1 i)).1
    obtain ⟨a,rfl⟩ := I.onto z
    exact ⟨a,(I.time _).symm.trans tz,hz⟩
  choose x hx ex using hit
  exact ⟨x,hx,funext ex⟩

theorem tuple (own : ∀ x : P.U, P.time x = n →
      (owner M n x.val u ↔ owner N n (I.map x).val v))
    {x : Fin k → P.U} (tx : ∀ i, P.time (x i) = n) :
    Items M n u (Subtype.val ∘ x) ↔ Items N n v (Subtype.val ∘ I.map ∘ x) := by
  constructor
  · intro h
    exact ⟨fun i => (own _ (tx i)).mp (h.1 i),fun i j he =>
      h.2 i j (congrArg Subtype.val (I.inj _ _ (Subtype.ext he)))⟩
  · intro h
    exact ⟨fun i => (own _ (tx i)).mpr (h.1 i),fun i j he =>
      h.2 i j (congrArg (fun a => (I.map a).val) (Subtype.ext he))⟩

theorem strong (own : ∀ x : P.U, P.time x = n →
      (owner M n x.val u ↔ owner N n (I.map x).val v))
    {x : Fin k → P.U} (tx : ∀ i, P.time (x i) = n)
    (sx : Strong M n (K.N n) u (Subtype.val ∘ x)) :
    Strong N n (K.N n) v (Subtype.val ∘ I.map ∘ x) := by
  refine ⟨(I.tuple own tx).mp sx.1,?_⟩
  intro j y hy sub lt
  obtain ⟨z,tz,rfl⟩ := I.pre_tuple hy
  have incl : inside (Subtype.val ∘ x) (Subtype.val ∘ z) := by
    intro i
    obtain ⟨a,eq⟩ := sub i
    exact ⟨a,congrArg Subtype.val (I.inj _ _ (Subtype.ext eq))⟩
  obtain ⟨a,b,ha,hb,cmp⟩ := sx.2 j _ ((I.tuple own tz).mpr hy) incl lt
  have eqx : val M n (Subtype.val ∘ x) = val N n (Subtype.val ∘ I.map ∘ x) :=
    congrArg Facts.counts (I.data _ _ x tx)
  have eqz : val M n (Subtype.val ∘ z) = val N n (Subtype.val ∘ I.map ∘ z) :=
    congrArg Facts.counts (I.data _ _ z tz)
  rw [eqx] at ha
  rw [eqz] at hb
  exact ⟨a,b,ha,hb,cmp⟩

theorem closed {A : P.U → Prop} (h : P.Closed n A) : Q.Closed n (I.image A) := by
  refine ⟨h.1.image I.map,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (I.time _).trans (h.2.1 x hx)
  · rintro _ ⟨x,hx,rfl⟩ v hv
    by_cases path : v = Q.path (n+1)
    · exact Or.inl path
    obtain ⟨z,rfl,tz,_⟩ := Q.ofNode (Q.own hv).2 path
    obtain ⟨a,rfl⟩ := I.onto z
    have ha := (I.over_node (h.2.1 x hx) ((I.time _).symm.trans tz)).mpr hv
    obtain ⟨b,hb,eq⟩ := (h.2.2.1 x hx _ ha).resolve_left (P.off a _)
    obtain rfl := Subtype.ext eq
    exact Or.inr ⟨_,⟨_,hb,rfl⟩,rfl⟩
  · intro v k y hy within full
    cases k with
    | zero =>
      refine ⟨hy,?_⟩
      intro m _ _ _ hm
      have lt := m.isLt
      simp at lt
      omega
    | succ k =>
      obtain ⟨u,own⟩ := I.pre_owner (Q.own (hy.1 0)).2
      obtain ⟨x,tx,rfl⟩ := I.pre_tuple hy
      apply I.strong own tx
      apply h.2.2.2 u _ ((I.tuple own tx).mpr hy)
      · intro i
        obtain ⟨_,⟨z,hz,rfl⟩,eq⟩ := within i
        exact ⟨z,hz,congrArg Subtype.val (I.inj _ _ (Subtype.ext eq))⟩
      · rintro _ ⟨z,hz,rfl⟩ hzu
        obtain ⟨i,eq⟩ := full _ ⟨I.map z,⟨z,hz,rfl⟩,rfl⟩
          ((own z (h.2.1 z hz)).mp hzu)
        exact ⟨i,congrArg Subtype.val (I.inj _ _ (Subtype.ext eq))⟩

variable {F : ℕ → P.U → Prop}

theorem cut (h : P.Cut m F) : Q.Cut m (fun i => I.image (F i)) := by
  refine ⟨fun n hn => I.closed (h.1 n hn),?_⟩
  intro n hn
  constructor
  · rintro _ ⟨z,hz,rfl⟩ y e
    have ht := (h.1 _ hn).2.1 z hz
    rw [← I.parent z (by omega)] at e
    obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp e
    exact ⟨x,(h.2 n hn).1 z hz x hx,eq⟩
  · rintro c hc _ ⟨x,hx,rfl⟩ y e
    rcases hc with rfl | ⟨_,⟨z,hz,rfl⟩,child,rfl⟩
    · rw [← I.path] at e
      obtain ⟨b,hb,eq⟩ := Option.map_eq_some_iff.mp e
      exact ⟨b,(h.2 n hn).2 none (Or.inl rfl) x hx _ hb,eq⟩
    · have ch := (I.child z).mpr child
      have ht := (h.1 _ hn).2.1 z hz
      have hu := (h.1 _ hn.le).2.1 x hx
      rw [← I.side z x ch (by omega)] at e
      obtain ⟨b,hb,eq⟩ := Option.map_eq_some_iff.mp e
      exact ⟨b,(h.2 n hn).2 (some z) (Or.inr ⟨z,hz,ch,rfl⟩) x hx _ hb,eq⟩

def pairs (F : ℕ → P.U → Prop) : Pairs P Q := fun n x y => F n x ∧ I.map x = y

theorem source (F : ℕ → P.U → Prop) : src (I.pairs F) = F := by
  funext n x
  exact propext ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩

theorem link {x : Option P.U} {y : Option Q.U}
    (h : x.map I.map = y) (incl : ∀ a, x = some a → F n a) :
    Rel (I.pairs F n) x y := by
  subst y
  cases x with
  | none => exact trivial
  | some a => exact ⟨incl _ rfl,rfl⟩

theorem compatible (h : P.Cut m F) : Compatible m (I.pairs F) l r := by
  refine ⟨by rw [I.source]; exact h,I.cut h,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ _ _ _ _ a b => a.2.symm.trans b.2
  · exact fun _ _ _ _ _ a b => I.inj _ _ (a.2.trans b.2.symm)
  · rintro n _ x _ ⟨_,rfl⟩
    exact I.child x
  · intro n hn k x y xy
    have ey : I.map ∘ x = y := funext fun i => (xy i).2
    rw [← ey]
    exact I.data _ _ _ (fun i => (h.1 n hn).2.1 _ (xy i).1)
  · rintro n hn z _ ⟨hz,rfl⟩
    have ht := (h.1 _ hn).2.1 z hz
    exact I.link (I.parent z (by omega)) ((h.2 n hn).1 z hz)
  · rintro n hn x _ ⟨hx,rfl⟩
    exact I.link (I.path x) ((h.2 n hn).2 none (Or.inl rfl) x hx)
  · rintro n hn z _ ⟨hz,rfl⟩ child x _ ⟨hx,rfl⟩
    have ht := (h.1 _ hn).2.1 z hz
    have hu := (h.1 _ hn.le).2.1 x hx
    exact I.link (I.side z x child (by omega))
      ((h.2 n hn).2 (some z) (Or.inr ⟨z,hz,child,rfl⟩) x hx)

end
end Transfer.Concrete.Spine.TransportIso

#print axioms Transfer.Concrete.Spine.TransportIso.compatible

