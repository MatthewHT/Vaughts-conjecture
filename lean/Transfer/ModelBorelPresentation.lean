/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.ModelBorelAssembly
import Transfer.ModelBorelMap
import Transfer.PrincipalIso
import Transfer.RowPresentationMap

/-!
# An isomorphism of clean presentations induces an isomorphism of labels

The ambient permutation carries the represented row to the represented
row and the graph of partial transport to the corresponding graph.
It therefore acts on survivor classes. A numbered continuing block in
the source is a finite restriction of a target principal diagram under
this action. The local comparison theorem for label limits applies.
-/

namespace Transfer.Concrete.Readout

open FirstOrder VaughtChallenge Sorted.Signature DiagramTypes Normal Audit.Ideals
open scoped Classical
noncomputable section

universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ}
    {C : Coding c} {T : L.Theory} {M N : Input T}

structure Permutes (M N : Input T) where
  f : ℕ ≃ ℕ
  member : ∀ i x, signature.member M.val.val i x ↔ signature.member N.val.val i (f x)
  holds : ∀ {n} (r : signature.symbol n) (a : Fin n → ℕ),
    signature.holds M.val.val r a ↔ signature.holds N.val.val r (f ∘ a)

namespace Permutes

theorem exists_of_match (A : Interpretation T) (ht : signature.axioms ⊆ T)
    (cm : Clean M.val) (cn : Clean N.val) (h : A.matchPath M N) :
    Nonempty (Permutes M N) := by
  have empty : Nonempty (↥(rest M.val) ≃ ↥(rest N.val)) := by
    rw [(clean_iff _).mp cm,(clean_iff _).mp cn]
    exact ⟨Equiv.refl _⟩
  obtain ⟨e⟩ := (iso_iff (typed ht M.val) (typed ht N.val)).mpr
    ⟨empty,(A.match_iff M N).mp h⟩
  exact ⟨⟨@Language.Equiv.toEquiv L ℕ ℕ M.val.val N.val.val e,
    fun i x => (@Language.Equiv.map_rel' L ℕ ℕ M.val.val N.val.val e 1
      (.inl ⟨i,rfl⟩) (fun _ => x)).symm,
    fun r a => (@Language.Equiv.map_rel' L ℕ ℕ M.val.val N.val.val e _
      (.inr r) a).symm⟩⟩

variable (p : Permutes M N)

def symm : Permutes N M where
  f := p.f.symm
  member i x := by simpa only [Equiv.apply_symm_apply] using (p.member i (p.f.symm x)).symm
  holds r a := by
    simpa only [Function.comp_def,Equiv.apply_symm_apply] using (p.holds r (p.f.symm ∘ a)).symm

private theorem two (x y : ℕ) : p.f ∘ pair x y = pair (p.f x) (p.f y) := by
  ext i
  fin_cases i <;> rfl

private theorem three (x y z : ℕ) :
    p.f ∘ Fin.cons x (pair y z) = Fin.cons (p.f x) (pair (p.f y) (p.f z)) := by
  ext i
  fin_cases i <;> rfl

theorem projected (n k x : ℕ) (h : row.projected M.val n k x) :
    row.projected N.val n k (p.f x) := by
  induction k generalizing n x with
  | zero =>
    rw [RowSymbols.projected] at h ⊢
    refine ⟨(p.member _ _).mp h.1,?_⟩
    cases n with
    | zero => trivial
    | succ n => exact (p.holds (row.mark n) (fun _ => x)).mp h.2
  | succ k ih =>
    rw [RowSymbols.projected] at h ⊢
    obtain ⟨hx,y,hy,hz⟩ := h
    refine ⟨(p.member _ _).mp hx,p.f y,?_,ih _ _ hz⟩
    rw [← p.two]
    exact (p.holds _ _).mp hy

theorem chosen (n u : ℕ) (h : row.chosen M.val n u) :
    row.chosen N.val n (p.f u) := by
  obtain ⟨hu,x,hx,he⟩ := h
  refine ⟨(p.member _ _).mp hu,p.f x,fun k => p.projected _ _ _ (hx k),?_⟩
  cases n with
  | zero => exact congrArg p.f he
  | succ n =>
    rw [RowSymbols.labelled,← p.two]
    exact (p.holds _ _).mp he

variable (A : Interpretation T)

include A in
theorem path (n) : p.f (row.path M n) = row.path N n := by
  let R := A.explains N.val
  have hc := p.chosen n (row.path M n) (row.path_spec M n)
  obtain ⟨l,hl⟩ := (R.nodes n).surjective ⟨_,hc.1⟩
  obtain ⟨a,ha,ea⟩ := (R.chosen_iff n l).mp (by rw [hl]; exact hc)
  let g := (A.good_iff N.val).mp N.property
  obtain ⟨b,hb,eb⟩ := (A.family.M N.val).reads g n
  have e : l = (A.family.M N.val).path g n :=
    ea.symm.trans (by rw [(A.family.M N.val).row.unique g.1 ha hb]; exact eb)
  rw [A.path_eq N n]
  exact (congrArg Subtype.val hl).symm.trans (congrArg (fun x => (R.nodes n x).val) e)

def tag (i : ℕ) := Nat.pair (Nat.unpair i).1 (p.f (Nat.unpair i).2)

@[simp] theorem tag_pair (n i) : p.tag (Nat.pair n i) = Nat.pair n (p.f i) := by
  simp [tag]

theorem tag_inv (i) : p.symm.tag (p.tag i) = i := by
  rw [← Nat.pair_unpair i,tag_pair,tag_pair]
  simp [symm]

theorem tag_back (i) : p.tag (p.symm.tag i) = i := p.symm.tag_inv i

include A in
theorem active (i) (hi : vertices.active M i) : vertices.active N (p.tag i) := by
  obtain ⟨n,x,rfl⟩ : ∃ n x, Nat.pair n x = i := ⟨_,_,Nat.pair_unpair i⟩
  have hi := (vertices.active_at M n x).mp hi
  rw [p.tag_pair]
  apply (vertices.active_at N n (p.f x)).mpr
  refine ⟨(p.member _ _).mp hi.1,?_⟩
  change signature.holds N.val.val (vertices.owner n) (pair (p.f x) (row.path N (n+1)))
  rw [← p.path A,← p.two]
  exact (p.holds _ _).mp hi.2

include A in
theorem edge (i j) (hi : vertices.edge M i j) : vertices.edge N (p.tag i) (p.tag j) := by
  obtain ⟨n,x,rfl⟩ : ∃ n x, Nat.pair n x = i := ⟨_,_,Nat.pair_unpair i⟩
  obtain ⟨m,y,rfl⟩ : ∃ m y, Nat.pair m y = j := ⟨_,_,Nat.pair_unpair j⟩
  have hm := hi.1
  change (Nat.unpair (Nat.pair m y)).1 = (Nat.unpair (Nat.pair n x)).1+1 at hm
  simp only [Nat.unpair_pair] at hm
  subst m
  refine ⟨by simp only [tag_pair,Nat.unpair_pair],p.active A _ hi.2.1,p.active A _ hi.2.2.1,?_⟩
  have h := (vertices.edge_at M n x y).mp hi
  have e := (p.holds (vertices.transport n) (Fin.cons (row.path M (n+2)) (pair x y))).mp h.2.2
  rw [p.three,p.path A] at e
  simp only [tag_pair,Nat.unpair_pair]
  exact e

variable (P : Path C M) (Q : Path C N)

def send (x : P.X) : Q.X :=
  ((Q.h.range _).mp (p.active A _ ((P.h.range _).mpr ⟨x,rfl⟩))).choose

theorem send_tag (x : P.X) : Q.h.tag (p.send A P Q x) = p.tag (P.h.tag x) :=
  ((Q.h.range _).mp (p.active A _ ((P.h.range _).mpr ⟨x,rfl⟩))).choose_spec

theorem send_edge {x y : P.X} (h : P.D.edge x = some y) :
    Q.D.edge (p.send A P Q x) = some (p.send A P Q y) := by
  have e := p.edge A _ _ ((P.h.graph _ _).mpr ⟨y,h,rfl⟩)
  rw [← p.send_tag A P Q,← p.send_tag A P Q] at e
  obtain ⟨z,hz,he⟩ := (Q.h.graph _ _).mp e
  exact hz.trans (congrArg some (Q.h.tag.injective he))

def rep (x : P.D.Rep) : Q.D.Rep := by
  refine ⟨p.send A P Q x.val,?_⟩
  obtain ⟨f,hf,hg⟩ := x.property
  exact ⟨p.send A P Q ∘ f,congrArg _ hf,fun i => p.send_edge A P Q (hg i)⟩

theorem rep_tag (x : P.D.Rep) : Q.h.tag (p.rep A P Q x).val = p.tag (P.h.tag x.val) :=
  p.send_tag A P Q _

theorem rep_surj : Function.Surjective (p.rep A P Q) := by
  intro y
  refine ⟨p.symm.rep A Q P y,Subtype.ext (Q.h.tag.injective ?_)⟩
  rw [rep_tag,rep_tag,p.tag_back]

theorem rep_walk (x : P.D.Rep) (n : ℕ) :
    p.rep A P Q (walk P.D.system.step n x) =
      walk Q.D.system.step n (p.rep A P Q x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,walk,← ih]
    exact Subtype.ext (Option.some.inj
      ((p.send_edge A P Q (P.D.step_eq _)).symm.trans (Q.D.step_eq (p.rep A P Q (walk P.D.system.step n x)))))

def verticesMap : P.V → Q.V :=
  Quotient.lift (s := P.D.system.eventual)
    (fun x => Q.D.system.cls (p.rep A P Q x)) (by
      rintro x y ⟨i,j,e⟩
      exact @Quotient.sound _ Q.D.system.eventual _ _
        ⟨i,j,by rw [← p.rep_walk,← p.rep_walk,e]⟩)

theorem vertices_onto : Function.Surjective (p.verticesMap A P Q) := by
  intro v
  obtain ⟨x,hx⟩ := p.rep_surj A P Q (Quotient.out (s := Q.D.system.eventual) v)
  exact ⟨P.D.system.cls x,(congrArg Q.D.system.cls hx).trans (Quotient.out_eq _)⟩

def localMap : P.principal.LocalMap Q.principal := by
  refine ⟨p.verticesMap A P Q,p.vertices_onto A P Q,?_⟩
  intro v
  let b := P.F.block v
  obtain ⟨n,t,hd,ht,hx⟩ := P.test.written b
  let y (i) := p.rep A P Q (P.F.row b i)
  have inj : Function.Injective t := by
    intro i j e
    exact (P.F.row b).injective (Subtype.ext (P.h.tag.injective
      ((hx i).trans ((congrArg (Nat.pair n) e).trans (hx j).symm))))
  have m : tableAt C N n (P.F.d b) (p.f ∘ t) := (p.holds _ _).mp ht
  have e (i) : Q.h.tag (y i).val = Nat.pair n (p.f (t i)) := by
    unfold y
    rw [rep_tag,hx,tag_pair]
  obtain ⟨a,f,hf⟩ := Q.test.read n (P.F.d b) (p.f ∘ t) hd m (p.f.injective.comp inj) y e
  let w := Q.D.system.cls (Q.D.system.top a)
  have cmp : Q.F.Maps a (Q.F.block w) :=
    Q.F.compare _ _ (by rw [Q.F.block_spec]; exact (Q.D.orderedBlocks Q.F.orders).reflQ _)
  obtain ⟨g,hg⟩ := cmp
  exact ⟨w,f.comp g (Q.F.d (Q.F.block w)).property,fun i =>
    (hg (f.vertex i)).trans (congrArg Q.D.system.cls (hf i))⟩

end Permutes

/-- Reflection of isomorphism on the clean domain follows from the
underlying interpretation of the sorts. -/
theorem reflect (A : Interpretation T) (ht : signature.axioms ⊆ T)
    (P : Path C M) (Q : Path C N)
    (cm : Clean M.val) (cn : Clean N.val) (h : A.matchPath M N) :
    ∃ e : P.Y ≃ Q.Y, Preserves P.table Q.table e := by
  obtain ⟨p⟩ := Permutes.exists_of_match A ht cm cn h
  exact ⟨_,(p.localMap A P Q).preserves_all⟩

end
end Transfer.Concrete.Readout

#print axioms Transfer.Concrete.Readout.reflect

/-!
# The remaining path arguments for the concrete first-order theory

For a fixed catalogue the language, axioms, diagram coding, initial
segment maps, interpretation of rows, countable exceptional index,
Borel readout and reflection of isomorphism are fixed. To use this
reduction one supplies a path in each represented model, the lifting
of isomorphisms of its decorated vertex diagram, and realization of
the source structures on clean cofinal paths.
-/

namespace Transfer.Concrete.Readout

open VaughtChallenge DiagramTypes Normal Sorted.Signature
open Transfer.ModelBorel

universe v
variable {R : ℕ → Type v} {σ : Formula R 0} {c : Codes σ}
    {C : Coding c} {T : L.Theory} {M : Input T}

instance (P : Path C M) : Countable P.V := by
  have : Countable P.X := P.h.tag.injective.countable
  change Countable (Quotient P.D.system.eventual)
  infer_instance

structure PathFamily (C : Coding c) where
  path : ∀ M : Input C.menu.theory, Path C M
  lift : ∀ M N, (path M).principal.Iso (path N).principal →
    C.menu.semantic.matchPath M N
  realize : ∀ a : Relational.models σ, Admission.Representation c a →
    ∃ M : Input C.menu.theory, Clean M.val ∧ Infinite (path M).V ∧
      ∃ e : (path M).Y ≃ ℕ, Preserves (path M).table (Relational.read a.val) e

namespace PathFamily
variable (H : PathFamily C)

noncomputable def pathTheory : PathTheory C C.menu.theory where
  typing := C.menu.typing
  segments := C.menu.all_segments
  semantic := C.menu.semantic
  path := H.path
  lift M N related := (Principal.related_iso related).elim (H.lift M N)
  reflect M N := Readout.reflect C.menu.semantic C.menu.typing (H.path M) (H.path N)
  onto a := (Admission.represent c a).elim (H.realize a)

include H in
theorem presentation :
    Nonempty (Presentation (Relational.models σ) (Relational.iso σ)) :=
  H.pathTheory.presentation

end PathFamily

def MenuConstruction (σ : Formula R 0) : Prop :=
  ∀ (c : Codes σ) (C : Coding c), (Relational.models σ).Nonempty → Nonempty (PathFamily C)

theorem of_menus (h : MenuConstruction σ) : Transfer.Construction R σ := by
  apply of_sorted_construction
  apply sorted_of_paths
  intro c C hn
  obtain ⟨H⟩ := h c C hn
  exact ⟨C.menu.theory,⟨H.pathTheory⟩⟩

end Transfer.Concrete.Readout

#print axioms Transfer.Concrete.Readout.of_menus
