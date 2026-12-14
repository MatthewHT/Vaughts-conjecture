/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelPresentation
import Transfer.PrincipalTransport

/-!
# Realization from the retained finite tables of a cofinal path

The extension theorem proves that the old occurrences exhaust the
eventual vertex classes. To identify the label structure it is enough
to check the block predicates on tuples of old representatives inside
one of the retained ideals. No hypothesis about the tables on the
quotient, the surviving label positions, or the label limit is needed.
-/

namespace Transfer.Concrete.Readout

open Normal Normal.Admission DiagramTypes Sorted.Signature
open scoped Classical

universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ}
    {C : Coding c} {T : L.Theory} {M : Input T} {x : Relational.models σ}

namespace Path

variable (P : Path C M)

/-- Semantic witnesses from the construction over the original path.
The tuple comparison concerns actual numbered predicates at a finite
level of the countable presentation. -/
def Retained (X : Representation c x) : Prop :=
  letI := X.order
  ∃ p : Realization.Path (repLists C.K X),
  ∃ E : Realization.Extension (D := repIdeals X) p P.D.system,
    ∀ n a, p.IsBlock n ((repIdeals X).down a) →
    ∀ m (d : Entry c) (z : Fin d.val.n → ℕ), tableAt C M m d z →
    ∀ t : Fin d.val.n → ℕ, (∀ i, t i ∈ (repIdeals X).down a) →
      (∀ i, P.h.tag (E.original n (t i)).val = Nat.pair m (z i)) →
        C.Holds X.chart x (C.code d) t

/-- The representative of a quotient vertex used to define the principal
diagram need not be the original one. Move the two continuing blocks to
a common later level and use the induced restriction of the tables. -/
theorem numbered {X : Representation c x} (h : P.Retained X) :
    letI := X.order
    ∃ j : P.V ≃ ℕ, ∀ v, C.Holds X.chart x (C.code (P.principal.d v))
      (j ∘ P.principal.vertex v) := by
  let _ := X.order
  obtain ⟨p,E,records⟩ := h
  let e : ℕ ≃ P.V := Equiv.ofBijective E.encode ⟨E.distinct,E.onto⟩
  refine ⟨e.symm,?_⟩
  intro v
  let a := e.symm v
  obtain ⟨n,hn⟩ := (repIdeals X).eventually_down p a
  obtain ⟨b,hb,hb'⟩ := E.retained n a (hn n (Nat.le_refl n))
  choose t ht he using fun i => (hb' _).mp (P.F.active b i)
  obtain ⟨m,z,_,hz,tags⟩ := P.test.written b
  have entry := records n a (hn n (Nat.le_refl n)) m (P.F.d b) z hz t ht
    (fun i => by rw [he]; exact tags i)
  have top : P.D.system.cls (P.D.system.top b) = v := by
    rw [hb]
    exact (E.same a n).trans (e.apply_symm_apply v)
  obtain ⟨j,hj⟩ := P.F.compare (P.F.block v) b
    (by
      have eq := (P.F.block_spec v).trans top.symm
      exact (congrArg (P.D.system.below (P.D.system.cls (P.D.system.top (P.F.block v)))) eq).mp
        ((P.D.orderedBlocks P.F.orders).reflQ _))
  have eq : t ∘ j.vertex = e.symm ∘ P.principal.vertex v := by
    funext i
    apply e.injective
    change e (t (j.vertex i)) = e (e.symm _)
    rw [e.apply_symm_apply]
    exact (E.same (t (j.vertex i)) n).symm.trans ((congrArg P.D.system.cls (he _)).trans (hj i))
  have placed := ((C.holds_code _ _).mp entry).restrict (P.F.d b).property j
  apply (C.holds_code _ _).mpr
  rw [← eq]
  exact placed

end Path

end Transfer.Concrete.Readout

#print axioms Transfer.Concrete.Readout.Path.numbered


/-!
# Realization from the numbered principal diagrams

Apply the comparison theorem for label limits to the numbered
predicates on a retained copy of the original diagram.
-/

namespace Transfer.Concrete.Readout

open Normal Normal.Admission DiagramTypes Sorted.Signature

universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ}
    {C : Coding c} {T : L.Theory} {M : Input T} {x : Relational.models σ}

theorem Path.realizes (P : Path C M) {X : Representation c x} (h : P.Retained X) :
    Infinite P.V ∧ ∃ e : P.Y ≃ ℕ, Preserves P.table (Relational.read x.val) e := by
  let _ := X.order
  obtain ⟨j,hj⟩ := P.numbered h
  have inf : Infinite P.V := Infinite.of_injective _ j.symm.injective
  exact ⟨inf,Principal.of_numbered (P := P.principal) (x := x) (Z := X.chart) (j := j) C hj⟩

def PathFamily.of_retained (path : ∀ M : Input C.menu.theory, Path C M)
    (lift : ∀ M N, (path M).principal.Iso (path N).principal → C.menu.semantic.matchPath M N)
    (realize : ∀ a : Relational.models σ, ∀ X : Representation c a,
      ∃ M : Input C.menu.theory, Clean M.val ∧ (path M).Retained X) :
    PathFamily C where
  path := path
  lift := lift
  realize a X := by
    obtain ⟨M,hm,h⟩ := realize a X
    exact ⟨M,hm,(path M).realizes h⟩

end Transfer.Concrete.Readout

#print axioms Transfer.Concrete.Readout.Path.realizes
#print axioms Transfer.Concrete.Readout.PathFamily.of_retained
