/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.PathPair
import Transfer.NodeConcreteMenu
import Transfer.NodeConcreteSpine
import Transfer.PrincipalTransport

/-!
# The canonical tuple code inside a principal diagram

An arbitrary tuple in a continuing block has no deadline. A count
exists just when the tuple has distinct coordinates and is then a
function of the size of its span. The restriction theorem implies
independence from the chosen containing diagram.
-/

namespace Transfer.Concrete.Readout
open DiagramTypes Normal Finset VaughtChallenge PathLifting
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

universe w
variable {R : ℕ → Type w} {σ : Formula R 0} {c : Codes σ}
    (C : Coding c) {V : Type} [SemilatticeSup V] {k n : ℕ}

def emptyFacts : Spine.Facts where
  counts d := d = 0
  blocks _ := False
  times _ := False
  onPath := True
  owns := False

def finiteFacts (n : ℕ) (d : Entry c) (f : Fin k → Fin d.val.n) : Spine.Facts where
  counts m := Function.Injective f ∧ C.menu.F n (C.menu.span (C.code d) (univ.image f)).card = m
  blocks b := C.menu.part (C.code d) b f
  times _ := False
  onPath := True
  owns := False

theorem finiteFacts_restrict (n : ℕ) (d e : Entry c) (p : Restriction d.val e.val)
    (f : Fin k → Fin d.val.n) :
    finiteFacts C n d f = finiteFacts C n e (p.vertex ∘ f) := by
  have hp : C.menu.part (C.code e) (C.code d) p.vertex :=
    (C.part_code e d _).mpr ⟨p,fun _ => rfl⟩
  have card : (C.menu.span (C.code e) (univ.image (p.vertex ∘ f))).card =
      (C.menu.span (C.code d) (univ.image f)).card := by
    rw [← image_image,← C.laws.part hp,card_image_of_injective _ p.vertex.injective]
  unfold finiteFacts
  rw [Spine.Facts.mk.injEq]
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · funext m
    rw [card]
    apply propext
    exact and_congr_left' ⟨p.vertex.injective.comp,
      fun h _ _ e => h (congrArg p.vertex e)⟩
  · funext b
    exact propext (C.part_cancel hp).symm

variable (P : Principal c V)

theorem finiteFacts_eq (n : ℕ) (v w : V)
    (f : Fin k → Fin (P.d v).val.n) (g : Fin k → Fin (P.d w).val.n)
    (eq : P.vertex v ∘ f = P.vertex w ∘ g) :
    finiteFacts C n (P.d v) f = finiteFacts C n (P.d w) g := by
  obtain ⟨p,hp⟩ := P.restrict (show v ≤ v ⊔ w from le_sup_left)
  obtain ⟨q,hq⟩ := P.restrict (show w ≤ v ⊔ w from le_sup_right)
  have he : p.vertex ∘ f = q.vertex ∘ g := by
    funext i
    apply (P.vertex (v ⊔ w)).injective
    exact (hp _).trans ((congrFun eq i).trans (hq _).symm)
  rw [finiteFacts_restrict C n (P.d v) (P.d (v ⊔ w)) p,
    finiteFacts_restrict C n (P.d w) (P.d (v ⊔ w)) q,he]

def canonical (n k : ℕ) (x : Fin k → V) : Spine.Facts :=
  if h : 0 < k ∧ ∃ (v : V) (f : Fin k → Fin (P.d v).val.n), P.vertex v ∘ f = x then
    finiteFacts C n (P.d h.2.choose) h.2.choose_spec.choose
  else emptyFacts

theorem canonical_eq (n : ℕ) (pos : 0 < k) (v : V) (f : Fin k → Fin (P.d v).val.n) :
    canonical C P n k (P.vertex v ∘ f) = finiteFacts C n (P.d v) f := by
  unfold canonical
  split
  next h => exact finiteFacts_eq C P n _ _ _ _ h.2.choose_spec.choose_spec
  next h => exact False.elim (h ⟨pos,v,f,rfl⟩)

theorem canonical_empty (n : ℕ) (x : Fin 0 → V) : canonical C P n 0 x = emptyFacts := by
  simp [canonical]

variable {M : Concrete.Model} (S : Spine C.menu M) {u : ℕ}

include S in
theorem counts_on_block {d : Entry c} {x : Fin d.val.n → ℕ}
    (hx : Items M n u x) (hb : block M n x (C.code d))
    (f : Fin k → Fin d.val.n) (m : ℕ) :
    val M n (x ∘ f) m ↔ (finiteFacts C n d f).counts m := by
  have b := (S.rules.2.2 n).1
  have inj (h : val M n (x ∘ f) m) : Function.Injective f := by
    cases k with
    | zero => exact fun i => Fin.elim0 i
    | succ k =>
      obtain ⟨_,_,he⟩ := b.2.1 k m _ h
      exact fun i j e => he i j (congrArg x e)
  have eq (hi : Function.Injective f) :
      val M n (x ∘ f) m ↔ C.menu.F n (C.menu.span (C.code d) (univ.image f)).card = m := by
    have it : Items M n u (x ∘ f) := ⟨fun i => hx.1 _,fun i j e => hi (hx.2 _ _ e)⟩
    let q := S.col n u
    have sp := ((b.admitted (S.tree n) hx hb).2.2 (univ.image f)).1
    have count := (q.count_slice hx _ _).mp sp
    rw [q.count _ it,← image_image,count]
  exact ⟨fun h => ⟨inj h,(eq (inj h)).mp h⟩,fun h => (eq h.1).mpr h.2⟩

include S in
theorem no_ownership {x : Fin k → ℕ} (hx : ∀ i, owner M n (x i) u) :
    ¬ Spine.Owns M n x := by
  cases k with
  | zero => exact id
  | succ k =>
    cases k with
    | zero => exact id
    | succ k =>
      cases k with
      | zero =>
        intro h
        have h' : owner M n (x 0) (x 1) := h
        exact nomatch (show SortId.rep _ = .node _ from S.ty.unique
          (S.own (hx 1)).1 (S.own h').2)
      | succ k => exact id

theorem facts_on_block {d : Entry c} {x : Fin d.val.n → ℕ}
    (hx : Items M n (S.path (n+1)) x) (hb : block M n x (C.code d))
    (f : Fin k → Fin d.val.n) (ys : Fin k → S.U)
    (e : Subtype.val ∘ ys = x ∘ f) (l : ℕ → ℕ) :
    S.facts l n k ys = finiteFacts C n d f := by
  let a := S.rules.scene S.ty
  have all (i) : owner M n (ys i).val (S.path (n+1)) := by
    change owner M n ((Subtype.val ∘ ys) i) _
    rw [e]
    exact hx.1 _
  have resolved : C.menu.Resolved M n (x ∘ f) :=
    ⟨⟨(d.val.n,C.code d),((a.blocks n).admitted (S.tree n) hx hb).1⟩,
      x,hb,fun i => ⟨f i,rfl⟩⟩
  unfold Spine.facts finiteFacts
  rw [e,Spine.Facts.mk.injEq]
  refine ⟨?_,?_,?_,propext (iff_true_intro all),?_⟩
  · funext m
    exact propext (counts_on_block C S (d := d) hx hb f m)
  · funext b
    exact propext ((a.blocks n).2.2.2 _ _ _ _ x hb f)
  · funext z
    apply propext
    apply iff_false_intro
    rintro ⟨t,ht,_⟩
    exact ((((a.times n).1 k _).1.mpr ⟨t,ht⟩).2.2 resolved)
  · exact propext (iff_false_intro (no_ownership C S (x := x ∘ f) (n := n) (u := S.path (n+1))
      (fun _ => hx.1 _)))

theorem facts_empty (n : ℕ) (ys : Fin 0 → S.U) (l : ℕ → ℕ) :
    S.facts l n 0 ys = emptyFacts := by
  unfold Spine.facts emptyFacts
  rw [Spine.Facts.mk.injEq]
  refine ⟨rfl,rfl,?_,propext (iff_true_intro (fun i => Fin.elim0 i)),rfl⟩
  funext z
  exact propext (iff_false_intro (fun ⟨_,h,_⟩ => h))

end
end Transfer.Concrete.Readout
#print axioms Transfer.Concrete.Readout.canonical_eq
#print axioms Transfer.Concrete.Readout.facts_on_block
