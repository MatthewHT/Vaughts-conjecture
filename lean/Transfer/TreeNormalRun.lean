/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeRationals
import Transfer.TreeChild
import Transfer.TreeNormalized
import Transfer.TreePresentation

/-!
# A generic union with an empty root fibre and no terminal vertices

Retain the direct presentation by a chain, including the names at stage
zero. This permits a change of coordinates in the final numbered model
without forgetting which representatives came from the prescribed path.
-/

namespace Transfer.Tree.Copy

open Concrete FO Realization Predimension.Amalgam Configuration
open scoped Classical
noncomputable section

universe u
variable {I A : Type} [LinearOrder I] {t : ℕ → I} {K : ℕ → Type u} {N : ℕ → ℕ}
  [SemilatticeSup A] [Nonempty A] {D : Ideals A} {L : Lists D.parts}
  {p : Realization.Path L} (Z : Copy (listFrame t) K (A ⊕ ℕ) p)
  {J : ℕ → Diagrams (A ⊕ ℕ) K}

theorem start_default (T : Numeric (listFrame t) N J Z.board) (inc : StrictMono t) :
    Default (Z.config T inc) Z.code :=
  ⟨fun _ _ h => Z.positive h.1,fun _ _ _ _ => rfl⟩

theorem normalized_union [Countable A] [Countable I]
    (M : Menu) (B : Registry (listFrame t) N J Z.test)
    (tables : B.Tables M) (profile : Z.Profile N J)
    (hz : Z.path = zeroPath) (hi : Z.i = oldNames A)
    (inc : StrictMono t) (cof : ∀ b, ∃ n, ¬t n ≤ b)
    (good : ∀ i R, (B.job M i).response R → Follows R Z.code) :
    ∃ (Y : Configuration (listFrame t) N J Z.test)
      (P : Branch (listFrame t) Y.board Y.d),
      Y.Generic (B.job M) ∧ P.path = zeroPath ∧ P.test = Z.test ∧
      Y.board.node [] ∧ (∀ a, ¬Y.board.point [] a) ∧
      (∀ v, Y.board.node v → ∃ i, Y.board.node (i :: v)) ∧
      (∀ n : ℕ, ∃ v : List ℕ, ∃ a, v.length = n+1 ∧ Y.board.point v a) ∧
      Default Y Z.code ∧ (∃ G, Direct G P ∧ G.stages 0 = Z.board ∧ G.path = zeroPath) ∧
      (∀ S, B.Reading M Y S → signature.Typed S → M.LocalTheory S → sat S M.theory) ∧
      ∃ g : A ≃ P.data.system.Decoded, (∀ a b, P.data.system.below (g a) (g b) ↔ a ≤ b) ∧
        ∀ m (x : Fin (m+1) → A),
          ∃ (n : ℕ) (C : P.data.Continuing) (y : Fin (m+1) → P.data.Rep),
            (∀ j, P.data.system.mem C (y j) ∧ P.time (y j).val = n ∧
              P.data.system.cls (y j) = g (x j)) ∧
            Y.board.code (P.path n) m (fun j => P.name (y j).val) = Z.code m (Z.i ∘ x) := by
  obtain ⟨T⟩ := profile.numerical
  have room := Z.room hz hi T inc
  have supply := B.supply M (B.available M tables room)
  have up (b : I) : ∃ i, b < i := by
    obtain ⟨n,h⟩ := cof b
    exact ⟨t n,lt_of_not_ge h⟩
  obtain ⟨R,hR⟩ := Run.build_normal (fun _ g => Configuration.child room g)
    (Z.start_default T inc) up supply good
  let S := Z.spine T inc
  obtain ⟨Y⟩ := R.limit S
  have init : (R.chain S).stages 0 = Z.board := congrArg Configuration.board R.starts
  have defY := hR.invariant Y
  refine ⟨Y.result,(R.coherent S).branch inc cof,Y.generic,hz,rfl,?_,?_,hR.children Y,
    ?_,defY,⟨R.chain S,(R.coherent S).direct inc cof,init,hz⟩,
    fun _ r ty loc => r.models ty loc Y.generic,Z.realization (R.coherent S) init rfl inc cof⟩
  · apply Y.initial.nodes
    apply Or.inl
    rw [hz]
    rfl
  · intro a h
    exact Nat.lt_irrefl 0 (defY.pos _ _ h)
  · intro n
    let a := Classical.arbitrary A
    exact ⟨Z.path n,Z.i a,Z.level n,Y.initial.points _ _ ⟨Z.path_mem n,a,rfl⟩⟩

end
end Transfer.Tree.Copy

namespace Transfer.DiagramTypes.Coding

open _root_.Transfer.Tree Concrete Concrete.Menu Normal Normal.Admission Normal.Lift Relational
open scoped Classical
noncomputable section

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ} (C : Coding c)
  {A : Type} [SemilatticeSup A] [Nonempty A] {X : Chart A ℕ} {x : models σ}
  {hx : Valid (expand σ (read x.val)) c X}
  (p : Realization.Path (C.K.lists X hx))

theorem normalized_union [Countable A] (B : C.registry A)
    (tables : B.Tables C.menu)
    (good : ∀ i R, (B.job C.menu i).response R → Follows R (C.startCopy p).code) :
    ∃ (Y : Configuration frame C.menu.scale (C.menu.treeDiagrams (A ⊕ ℕ)) Prod.snd)
      (P : Branch frame Y.board Y.d),
      Y.Generic (B.job C.menu) ∧ P.path = zeroPath ∧ P.test = Prod.snd ∧
      Presentable Y ∧ Default Y (C.startCopy p).code ∧
      (∃ G, Direct G P ∧ G.stages 0 = (C.startCopy p).board ∧ G.path = zeroPath) ∧
      (∀ S, B.Reading C.menu Y S → signature.Typed S → C.menu.LocalTheory S →
        FO.sat S C.menu.theory) ∧
      ∃ g : A ≃ P.data.system.Decoded, (∀ a b, P.data.system.below (g a) (g b) ↔ a ≤ b) ∧
        ∀ m (z : Fin (m+1) → A),
          ∃ (n : ℕ) (D : P.data.Continuing) (y : Fin (m+1) → P.data.Rep),
            (∀ j, P.data.system.mem D (y j) ∧ P.time (y j).val = n ∧
              P.data.system.cls (y j) = g (z j)) ∧
            Y.board.code (P.path n) m (fun j => P.name (y j).val) =
              (fun b => C.Holds X x b z,z 0 ≤ z (Fin.last m)) := by
  obtain ⟨Y,P,gen,e,w,r,n,h,a,f,dir,sat,g,ord,code⟩ :=
    (C.startCopy p).normalized_union C.menu B tables (C.zeroProfile p thresholds)
      rfl rfl thresholds_inc thresholds_cofinal good
  refine ⟨Y,P,gen,e,w,⟨r,n,h,a⟩,f,dir,sat,g,ord,fun m z => ?_⟩
  obtain ⟨i,D,y,hy,eq⟩ := code m z
  exact ⟨i,D,y,hy,eq.trans (C.zeroCode p thresholds m z)⟩

end
end Transfer.DiagramTypes.Coding

#print axioms Transfer.Tree.Copy.normalized_union
#print axioms Transfer.DiagramTypes.Coding.normalized_union
