/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ExtensionTheory
import Transfer.Generic
import Transfer.Skeleton

/-!
# Extending finite matches over a fixed map of value orders

The window w can be a finite initial segment of the levels or all
levels. Only the constants in that window are required to be fixed.
Both extensions use the same order map throughout the construction.
-/
namespace Transfer.Concrete
open FO
noncomputable section
open scoped Classical

variable {K : Menu} {M N : Model} {w : ℕ → Prop}

def Visible (M : Model) (w : ℕ → Prop) (z : ℕ) :=
  (∃ n, w n ∧ mem M (.node n) z) ∨ ∃ n, w (n+1) ∧ mem M (.rep n) z

abbrev Ground (M : Model) (w : ℕ → Prop) := {z // Visible M w z}

def Within (D : Description) (w : ℕ → Prop) := ∀ n, n ≤ D.h → w n

/-- A finite selection can include extra order parameters. -/
def Covered (K : Menu) (M : Model) (w : ℕ → Prop) : Prop :=
  ∀ (V A : Finset ℕ), (∀ t ∈ V, mem M .value t) → (∀ a ∈ A, Visible M w a) →
    ∃ D : Description, Within D w ∧ ∃ t x, D.Copy K M t x ∧
      (∀ s ∈ V, ∃ j, t j = s) ∧ ∀ a ∈ A, ∃ i, x i = a

structure Scale (M N : Model) (w : ℕ → Prop) where
  f : ℕ → ℕ
  g : ℕ → ℕ
  dom : ∀ {a}, mem M .value a → mem N .value (f a)
  ran : ∀ {b}, mem N .value b → mem M .value (g b)
  left : ∀ {a}, mem M .value a → g (f a) = a
  right : ∀ {b}, mem N .value b → f (g b) = b
  order : ∀ {a b}, mem M .value a → mem M .value b → (lt M a b ↔ lt N (f a) (f b))
  cuts : ∀ {n a b}, w (n+1) → threshold M n a → threshold N n b → f a = b

namespace Scale
variable (e : Scale M N w)

def symm (ty : signature.Typed M) : Scale N M w where
  f := e.g
  g := e.f
  dom := e.ran
  ran := e.dom
  left := e.right
  right := e.left
  order := by
    intro a b ha hb
    simpa only [e.right ha,e.right hb] using (e.order (e.ran ha) (e.ran hb)).symm
  cuts := by
    intro n a b hw ha hb
    rw [← e.cuts hw hb ha]
    exact e.left (ty.support (n := 1) ⟨.threshold n,rfl⟩ ![b] hb 0)

theorem move {D : Description} {t} (sk : Skeleton N) (wd : Within D w)
    (h : D.Parameters M t) : D.Parameters N (e.f ∘ t) := by
  refine ⟨?_,fun i => e.dom (h.2.1 i),?_,?_⟩
  · intro i j a
    apply h.1
    exact (e.left (h.2.1 i)).symm.trans ((congrArg e.g a).trans (e.left (h.2.1 j)))
  · intro i j
    exact (e.order (h.2.1 i) (h.2.1 j)).symm.trans (h.2.2.1 i j)
  · intro n
    obtain ⟨s,hs⟩ := (sk.2.2 n.val).1.1
    rw [Function.comp_apply,e.cuts (wd _ n.isLt) (h.2.2.2 n) hs]
    exact hs

end Scale

theorem Description.visible {D : Description} {t x} (ty : signature.Typed M)
    (wd : Within D w) (h : D.Copy K M t x) (i) : Visible M w (x i) := by
  rcases i with j | r
  · exact Or.inl ⟨_,wd _ (h.1.2.1 j),h.2.2.1.2.1 j⟩
  · have eq := Nat.sub_add_cancel (h.1.2.2.2 r)
    refine Or.inr ⟨D.level (D.over r)-1,wd _ (eq.le.trans (h.1.2.1 _)),?_⟩
    exact ty.support (n := 2) ⟨.owner (D.level (D.over r)-1),rfl⟩
      ![x (.inr r), x (.inl (D.over r))] (h.2.2.1.2.2.2 r) 0

structure Match (K : Menu) (e : Scale M N w) where
  D : Description
  wd : Within D w
  t : Fin D.p → ℕ
  x : D.Slots → ℕ
  y : D.Slots → ℕ
  l : D.Copy K M t x
  r : D.Copy K N (e.f ∘ t) y

namespace Match
variable {e : Scale M N w} (T : Match K e)

def Pair (a : Ground M w) (b : Ground N w) : Prop :=
  ∃ i, T.x i = a.val ∧ T.y i = b.val

def Extends (U : Match K e) := ∀ ⦃a b⦄, T.Pair a b → U.Pair a b

def Hit : Ground M w ⊕ Ground N w → Prop
  | .inl a => ∃ b, T.Pair a b
  | .inr b => ∃ a, T.Pair a b

def swap (ty : signature.Typed M) : Match K (e.symm ty) where
  D := T.D
  wd := T.wd
  t := e.f ∘ T.t
  x := T.y
  y := T.x
  l := T.r
  r := by
    have ht : (e.symm ty).f ∘ (e.f ∘ T.t) = T.t := funext fun i => e.left (T.l.2.1.2.1 i)
    rw [ht]
    exact T.l

theorem flip (ty : signature.Typed M) {a b} (h : T.Pair a b) : (T.swap ty).Pair b a := by
  obtain ⟨i,hi,hj⟩ := h
  exact ⟨i,hj,hi⟩

theorem single {a b c} (h : T.Pair a b) (k : T.Pair a c) : b = c := by
  obtain ⟨i,hi,gi⟩ := h
  obtain ⟨j,hj,gj⟩ := k
  have eq := T.l.2.2.1.1 (hi.trans hj.symm)
  exact Subtype.ext (gi.symm.trans ((congrArg T.y eq).trans gj))

theorem forth (hm : sat M K.theory) (hn : sat N K.theory)
    (cover : Covered K M w) (z : Ground M w) :
    ∃ U, T.Extends U ∧ U.Hit (.inl z) := by
  obtain ⟨tm,lm,_⟩ := (K.models_iff M).mp hm
  obtain ⟨tn,ln,ex⟩ := (K.models_iff N).mp hn
  let V := Finset.univ.image T.t
  let A := insert z.val (Finset.univ.image T.x)
  have hv : ∀ t ∈ V, mem M .value t := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact T.l.2.1.2.1 i
  have ha : ∀ a ∈ A, Visible M w a := by
    intro a h
    rcases Finset.mem_insert.mp h with rfl | hx
    · exact z.property
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Description.visible tm T.wd T.l i
  obtain ⟨Q,wd,t,x,q,v,a⟩ := cover V A hv ha
  choose f hf using fun i => v (T.t i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  choose g hg using fun i => a (T.x i)
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have et : t ∘ f = T.t := funext hf
  have eq : x ∘ g = T.x := funext hg
  let J : Request := ⟨T.D,Q,f,g⟩
  have possible : J.Possible K := by
    refine ⟨M,t,x,tm,lm,q,?_⟩
    change T.D.Copy K M (t ∘ f) (x ∘ g)
    rw [et,eq]
    exact T.l
  have small : J.P.Copy K N ((e.f ∘ t) ∘ J.params) T.y := by
    change T.D.Copy K N (e.f ∘ (t ∘ f)) T.y
    rw [et]
    exact T.r
  obtain ⟨y,r,hy⟩ := ex ⟨J,possible⟩ _ (e.move ln.1 wd q.2.1) _ small
  refine ⟨⟨Q,wd,t,x,y,q,r⟩,?_,?_⟩
  · rintro _ _ ⟨i,hi,hj⟩
    exact ⟨g i,(hg i).trans hi,(hy i).trans hj⟩
  · obtain ⟨i,hi⟩ := a _ (Finset.mem_insert_self _ _)
    exact ⟨⟨y i,Description.visible tn wd r i⟩,i,hi,rfl⟩

theorem move (hm : sat M K.theory) (hn : sat N K.theory)
    (cm : Covered K M w) (cn : Covered K N w) (task : Option (Ground M w ⊕ Ground N w)) :
    ∃ U, T.Extends U ∧ ∀ j, task = some j → U.Hit j := by
  cases task with
  | none => exact ⟨T,fun _ _ h => h,fun _ h => nomatch h⟩
  | some r =>
    have h : ∃ U, T.Extends U ∧ U.Hit r := by
      cases r with
      | inl z => exact T.forth hm hn cm z
      | inr z =>
        have tm := ((K.models_iff M).mp hm).1
        have tn := ((K.models_iff N).mp hn).1
        obtain ⟨U,hu,a,ha⟩ := (T.swap tm).forth hn hm cn z
        exact ⟨U.swap tn,fun _ _ h => U.flip tn (hu (T.flip tm h)),a,U.flip tn ha⟩
    obtain ⟨U,hu,hr⟩ := h
    exact ⟨U,hu,fun _ e => (Option.some.inj e) ▸ hr⟩

/-- A bijection that agrees locally with closed copies in every arity. -/
def Coherent (K : Menu) (e : Scale M N w) (f : Ground M w ≃ Ground N w) : Prop :=
  ∀ {ι : Type} [Finite ι] (a : ι → Ground M w),
    ∃ U : Match K e, ∀ i, U.Pair (a i) (f (a i))

theorem limit (hm : sat M K.theory) (hn : sat N K.theory)
    (cm : Covered K M w) (cn : Covered K N w) :
    ∃ f : Ground M w ≃ Ground N w, (∀ a b, T.Pair a b → f a = b) ∧ Coherent K e f := by
  obtain ⟨s,hs⟩ := Generic.Catalogue.schedule (Ground M w ⊕ Ground N w)
  let step (i : ℕ) (U : Match K e) := U.move hm hn cm cn (s i)
  let F : ℕ → Match K e := Nat.rec T fun i U => (step i U).choose
  have inc (i j : ℕ) (h : i ≤ j) : (F i).Extends (F j) := by
    induction h with
    | refl => exact fun _ _ h => h
    | @step j _ ih => exact fun _ _ h => (step j (F j)).choose_spec.1 (ih h)
  have hits (j) : ∃ k, (F k).Hit j := by
    obtain ⟨i,_,hi⟩ := hs j 0
    exact ⟨i+1,(step i (F i)).choose_spec.2 j hi⟩
  have left (a : Ground M w) : ∃ b, ∃ i, (F i).Pair a b := by
    obtain ⟨i,b,h⟩ := hits (.inl a)
    exact ⟨b,i,h⟩
  have right (b : Ground N w) : ∃ a, ∃ i, (F i).Pair a b := by
    obtain ⟨i,a,h⟩ := hits (.inr b)
    exact ⟨a,i,h⟩
  choose fwd i hi using left
  choose rev j hj using right
  have forward (k a b) (h : (F k).Pair a b) : fwd a = b :=
    (F (max (i a) k)).single (inc _ _ (Nat.le_max_left _ _) (hi a))
      (inc _ _ (Nat.le_max_right _ _) h)
  have backward (k a b) (h : (F k).Pair a b) : rev b = a := by
    have tm := ((K.models_iff M).mp hm).1
    let U := F (max (j b) k)
    exact (U.swap tm).single (U.flip tm (inc _ _ (Nat.le_max_left _ _) (hj b)))
      (U.flip tm (inc _ _ (Nat.le_max_right _ _) h))
  let f : Ground M w ≃ Ground N w := ⟨fwd,rev,
    fun a => backward _ _ _ (hi a),fun b => forward _ _ _ (hj b)⟩
  refine ⟨f,forward 0,?_⟩
  intro ι h a
  let := Fintype.ofFinite ι
  refine ⟨F (Finset.univ.sup (i ∘ a)),fun t => ?_⟩
  exact inc _ _ (Finset.le_sup (f := i ∘ a) (Finset.mem_univ t)) (hi (a t))

end Match
end
end Transfer.Concrete
#print axioms Transfer.Concrete.Match.limit

