/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.TreeRequests
import Transfer.TreeGeneric

/-!
# From placed requests to the elementary extension scheme

A registry represents a finite labelled diagram with a specified
assignment of its slots by a finite configuration on those very names.
Slots are either vertices or pairs of a vertex and a fibre name.
The reading hypothesis concerns individual finite copies only. It
contains no lifting or extension assertion.
-/

namespace Transfer.Tree
open Concrete FO Predimension.Amalgam
open scoped Classical
noncomputable section
universe u
variable {U V I : Type} {K : ℕ → Type u} [LinearOrder I]
  {F : Frame U I} {N : ℕ → ℕ} {J : ℕ → Diagrams V K} {test : K 1 → Prop}

structure Registry (F : Frame U I) (N : ℕ → ℕ) (J : ℕ → Diagrams V K) (test : K 1 → Prop) where
  order : ∀ D : Description, (Fin D.p → I) → Prop
  code : ∀ D : Description, (Fin D.p → I) → (D.Slots → Configuration.Name U V) →
    Option (Configuration F N J test)
  small : ∀ D t x R, code D t x = some R → R.Small

namespace Registry

variable (A : Registry F N J test) (L : Menu)

def good (q : Placement U V I) :=
  A.order q.req.Q q.t ∧ ∃ B, A.code q.req.P (q.t ∘ q.req.params) q.old = some B

abbrev Index := Placement.Valid L A.good

def job (q : A.Index L) : Job F N J test where
  base := q.property.2.2.choose
  small := A.small _ _ _ _ q.property.2.2.choose_spec
  response R := ∃ y, A.code q.val.req.Q q.val.t y = some R ∧
    ∀ i, y (q.val.req.slots i) = q.val.old i

theorem base (q : A.Index L) :
    A.code q.val.req.P (q.val.t ∘ q.val.req.params) q.val.old =
      some (A.job L q).base := q.property.2.2.choose_spec

/-- The finite placement problem that remains before applying AP.
Only the new names have to avoid the fixed initial tree and a finite
set. The old placements and proposed value parameters are fixed. -/
def Available (Z : Configuration F N J test) :=
  ∀ (r : Request), r.Possible L → ∀ t, A.order r.Q t → ∀ x B,
    A.code r.P (t ∘ r.params) x = some B →
    ∀ W : Set (Configuration.Name U V), W.Finite →
      ∃ y T, A.code r.Q t y = some T ∧ (∀ i, y (r.slots i) = x i) ∧ B.Sub T ∧
        ∀ w, T.uses w → Z.uses w ∨ w ∈ W → B.uses w

theorem supply {Z : Configuration F N J test} (h : A.Available L Z)
    (q : A.Index L) : (A.job L q).Supply Z := by
  intro W hw
  obtain ⟨y,T,ht,eq,sub,fr⟩ := h _ q.property.1 _ q.property.2.1 _ _ (A.base L q) W hw
  exact ⟨T,⟨y,ht,eq⟩,A.small _ _ _ _ ht,sub,fr⟩

/-- A coordinatization of a model by the tree. The two directions
compare one named finite configuration with one closed copy. -/
structure Reading (Y : Configuration F N J test) (M : Model) where
  value : ℕ → I
  slot : ℕ → Configuration.Name U V
  parameters : ∀ D : Description, ∀ t, D.Parameters M t → A.order D (value ∘ t)
  into : ∀ D : Description, ∀ t x, D.Copy L M t x →
    ∃ R, A.code D (value ∘ t) (slot ∘ x) = some R ∧ R.Sub Y
  out : ∀ D : Description, ∀ t, D.Parameters M t → ∀ y R, A.code D (value ∘ t) y = some R →
    R.Sub Y → ∃ x, D.Copy L M t x ∧ ∀ i, slot (x i) = y i
  separate : ∀ D E : Description, ∀ t s x y, D.Copy L M t x → E.Copy L M s y →
    ∀ i j, slot (x i) = slot (y j) → x i = y j

namespace Reading
variable {A L} {Y : Configuration F N J test} {M : Model}
  (B : A.Reading L Y M)

include B

theorem extension (g : Y.Generic (A.job L)) : L.Extensions M := by
  rintro ⟨r,possible⟩ t ht x hx
  change r.Q.Parameters M t at ht
  change r.P.Copy L M (t ∘ r.params) x at hx
  obtain ⟨R,hr,sub⟩ := B.into _ _ _ hx
  let q : A.Index L :=
    ⟨⟨r,B.value ∘ t,B.slot ∘ x⟩,possible,B.parameters _ _ ht,R,hr⟩
  have e : (A.job L q).base = R := Option.some.inj ((A.base L q).symm.trans hr)
  have hs : (A.job L q).base.Sub Y := by rw [e]; exact sub
  obtain ⟨T,⟨y,hy,agree⟩,st⟩ := g q hs
  obtain ⟨z,hz,eq⟩ := B.out _ _ ht y T hy st
  refine ⟨z,hz,fun i => ?_⟩
  exact B.separate _ _ _ _ _ _ hz hx _ i ((eq _).trans (agree i))

theorem models (ty : signature.Typed M) (loc : L.LocalTheory M) (g : Y.Generic (A.job L)) :
    sat M L.theory :=
  (L.models_iff M).mpr ⟨ty,loc,B.extension g⟩

end Reading

theorem construction [Countable U] [Countable V] [Countable I]
    {Z : Configuration F N J test} (P : Run.Spine Z)
    (up : ∀ i : I, ∃ k, i < k) (h : A.Available L Z) :
    ∃ Y, Z.Sub Y ∧ Y.Generic (A.job L) ∧
      ∀ M, A.Reading L Y M → signature.Typed M → L.LocalTheory M → sat M L.theory := by
  obtain ⟨Y,sub,g⟩ := Configuration.generic_extension (A.job L) P up (A.supply L h)
  exact ⟨Y,sub,g,fun _ b ty loc => b.models ty loc g⟩

end Registry
end
end Transfer.Tree

#print axioms Transfer.Tree.Registry.Reading.extension
#print axioms Transfer.Tree.Registry.construction

