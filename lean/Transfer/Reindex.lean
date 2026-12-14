/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Admissible

/-!
# Admissibility of a renamed principal ideal

A change of names is required to be injective only on the finite
diagram. All information used at a vertex is determined by its full
column of predecessors and its list. We pull a copy request back to
the old diagram, use admissibility there and push the solution forward.
-/

namespace Transfer.Normal.Admission
open Construction

universe u
variable {A : Type} {R : ℕ → Type u} {σ : Formula R 0}
  {E : Table (Name σ) A} {c : Codes σ} {B D C : Diagram A}

/-- The target is the renamed principal ideal of v. The ambient names
on either side need not belong to the finite diagram. -/
structure Reindex (B D : Diagram A) (f : B.U → D.U) (v : B.U) : Prop where
  laws : B.Laws
  inside : B.r v B.top
  top : D.top = f v
  inj : ∀ {x y}, B.r x B.top → B.r y B.top → f x = f y → x = y
  down : ∀ {y}, B.r y v → ∀ z, D.r z (f y) ↔ ∃ x, B.r x y ∧ z = f x
  marks : ∀ {x}, B.r x v → D.l (f x) = B.l x

namespace Reindex

variable {f : B.U → D.U} {v : B.U} (e : Reindex B D f v)

include e

theorem self : B.r v v := e.laws.refl _ e.inside

theorem mem {x} (hx : B.r x v) : B.r x B.top :=
  e.laws.trans e.laws.root hx e.inside

theorem sub {x y} (hy : B.r y v) (h : B.r x y) : B.r x v :=
  e.laws.trans e.inside h hy

theorem eq {x y} (hx : B.r x v) (hy : B.r y v) (h : f x = f y) : x = y :=
  e.inj (e.mem hx) (e.mem hy) h

theorem rel {x y} (hx : B.r x v) (hy : B.r y v) : D.r (f x) (f y) ↔ B.r x y := by
  rw [e.down hy]
  constructor
  · rintro ⟨z,hz,h⟩
    exact (e.eq hx (e.sub hy hz) h).symm ▸ hz
  · exact fun h => ⟨x,h,rfl⟩

theorem range (z) : D.r z D.top ↔ ∃ x, B.r x v ∧ z = f x := by
  rw [e.top]
  exact e.down e.self z

theorem targetLaws : D.Laws := by
  constructor
  · exact (e.range _).mpr ⟨v,e.self,e.top⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (e.range _).mp hz
    exact (e.rel hx hx).mpr (e.laws.refl _ (e.mem hx))
  · intro x y z hz hxy hyz
    obtain ⟨c,hc,rfl⟩ := (e.range _).mp hz
    obtain ⟨b,hb,rfl⟩ := (e.down hc _).mp hyz
    obtain ⟨a,ha,rfl⟩ := (e.down (e.sub hc hb) _).mp hxy
    exact (e.down hc _).mpr ⟨a,e.laws.trans (e.mem hc) ha hb,rfl⟩
  · intro x y hy hxy hyx
    obtain ⟨b,hb,rfl⟩ := (e.range _).mp hy
    obtain ⟨a,ha,rfl⟩ := (e.down hb _).mp hxy
    exact congrArg f (e.laws.antisymm (e.mem hb) ha ((e.rel hb (e.sub hb ha)).mp hyx))
  · intro x y hx hy
    obtain ⟨a,ha,rfl⟩ := (e.range _).mp hx
    obtain ⟨b,hb,rfl⟩ := (e.range _).mp hy
    obtain ⟨j,_,aj,bj,hj⟩ := e.laws.joins a b (e.mem ha) (e.mem hb)
    have jv := hj v e.inside ha hb
    refine ⟨f j,(e.range _).mpr ⟨j,jv,rfl⟩,(e.rel ha jv).mpr aj,(e.rel hb jv).mpr bj,?_⟩
    intro z hz xz yz
    obtain ⟨d,hd,rfl⟩ := (e.range _).mp hz
    exact (e.rel jv hd).mpr (hj d (e.mem hd) ((e.rel ha hd).mp xz) ((e.rel hb hd).mp yz))
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (e.range _).mp hz
    rw [e.marks hx]
    exact e.laws.lists _ (e.mem hx)
  · intro x y hy hxy
    obtain ⟨b,hb,rfl⟩ := (e.range _).mp hy
    obtain ⟨a,ha,rfl⟩ := (e.down hb _).mp hxy
    rw [e.marks (e.sub hb ha),e.marks hb]
    exact e.laws.mono (e.mem hb) ha

theorem lower {s} (hs : B.r s v) : D.lower (f s) = B.lower s := by
  ext a
  constructor
  · rintro ⟨z,hz,ne,ha⟩
    obtain ⟨x,hx,rfl⟩ := (e.down hs _).mp hz
    rw [e.marks (e.sub hs hx)] at ha
    exact ⟨x,hx,fun eq => ne (congrArg f eq),ha⟩
  · rintro ⟨x,hx,ne,ha⟩
    have h := e.sub hs hx
    exact ⟨f x,(e.rel h hs).mpr hx,fun eq => ne (e.eq h hs eq),by rw [e.marks h]; exact ha⟩

theorem span {s} (hs : B.r s v) {P : D.U → Prop} {Q : B.U → Prop}
    (pull : ∀ y, Q y → B.r y v ∧ P (f y)) {n}
    (h : Span D.r P (f s) n) : Span B.r Q s n := by
  generalize he : f s = z at h
  induction h generalizing s with
  | zero z hz =>
    subst z
    refine .zero s ?_
    intro y hy
    exact (e.rel (pull _ hy).1 hs).mp (hz _ (pull _ hy).2)
  | @step x y n _ hxy ne ih =>
    subst y
    obtain ⟨a,ha,rfl⟩ := (e.down hs _).mp hxy
    exact .step (ih (e.sub hs ha) rfl) ha (fun eq => ne (congrArg f eq))


def pull (f : B.U → D.U) (v : B.U) (p : C.U → D.U → Prop) (a : C.U) (b : B.U) :=
  B.r b v ∧ p a (f b)

theorem pull_identify {p : C.U → D.U → Prop} (hp : Identify C D p)
    (inside : ∀ a y, p a y → D.r y D.top) :
    Identify C B (pull (B := B) (D := D) (C := C) f v p) := by
  constructor
  · have dom : (fun a => ∃ b, B.r b v ∧ p a (f b)) = (fun a => ∃ y, p a y) := by
      funext a
      apply propext
      constructor
      · rintro ⟨b,_,h⟩
        exact ⟨_,h⟩
      · rintro ⟨y,h⟩
        obtain ⟨b,hb,rfl⟩ := (e.range _).mp (inside _ _ h)
        exact ⟨b,hb,h⟩
    unfold pull
    rw [dom]
    exact hp.dom
  · rcases hp.cod with empty | ⟨y,⟨a,ha⟩,hy⟩
    · exact Or.inl (by rintro b ⟨a,_,h⟩; exact empty _ ⟨a,h⟩)
    obtain ⟨b,hb,rfl⟩ := (e.range _).mp (inside _ _ ha)
    refine Or.inr ⟨b,⟨a,hb,ha⟩,?_⟩
    intro x
    constructor
    · rintro ⟨u,hx,h⟩
      exact (e.rel hx hb).mp ((hy _).mp ⟨u,h⟩)
    · intro hx
      have h := e.sub hb hx
      obtain ⟨u,hu⟩ := (hy _).mpr ((e.rel h hb).mpr hx)
      exact ⟨u,h,hu⟩
  · rintro a a' b b' ⟨hb,h⟩ ⟨hb',h'⟩
    exact (hp.order h h').trans (e.rel hb hb')
  · rintro a b ⟨hb,h⟩
    exact (hp.labels h).trans (e.marks hb)

theorem push_copy {s} (hs : B.r s v) {p : C.U → D.U → Prop}
    (inside : ∀ a y, p a y → D.r y D.top)
    (cp : Copy C B s (pull (B := B) (D := D) (C := C) f v p)) : Copy C D (f s) p := by
  obtain ⟨q,hq,ext,dom,below⟩ := cp
  let w (a : C.U) (y : D.U) := ∃ b, q a b ∧ y = f b
  have dom' (a : C.U) : (∃ y, w a y) ↔ ∃ b, q a b := by
    constructor
    · rintro ⟨y,b,hb,_⟩
      exact ⟨b,hb⟩
    · rintro ⟨b,hb⟩
      exact ⟨f b,b,hb,rfl⟩
  have mem {a b} (h : q a b) : B.r b v := e.sub hs (below a b h).1
  refine ⟨w,⟨?_,?_,?_,?_⟩,?_,fun a => (dom' a).trans (dom a),?_⟩
  · rw [funext (fun a => propext (dom' a))]
    exact hq.dom
  · rcases hq.cod with empty | ⟨b,⟨a,ha⟩,hb⟩
    · exact Or.inl (by rintro y ⟨u,x,qx,_⟩; exact empty _ ⟨u,qx⟩)
    refine Or.inr ⟨f b,⟨a,b,ha,rfl⟩,?_⟩
    intro y
    constructor
    · rintro ⟨u,x,qx,rfl⟩
      exact (e.rel (mem qx) (mem ha)).mpr ((hb _).mp ⟨u,qx⟩)
    · intro hy
      obtain ⟨x,hx,rfl⟩ := (e.down (mem ha) _).mp hy
      obtain ⟨u,hu⟩ := (hb _).mpr hx
      exact ⟨u,x,hu,rfl⟩
  · rintro a a' y y' ⟨b,hb,rfl⟩ ⟨b',hb',rfl⟩
    exact (hq.order hb hb').trans (e.rel (mem hb) (mem hb')).symm
  · rintro a y ⟨b,hb,rfl⟩
    exact (hq.labels hb).trans (e.marks (mem hb)).symm
  · intro a y h
    obtain ⟨b,hb,rfl⟩ := (e.range _).mp (inside _ _ h)
    exact ⟨b,ext _ _ ⟨hb,h⟩,rfl⟩
  · rintro a y ⟨b,hb,rfl⟩
    exact ⟨(e.rel (mem hb) hs).mpr (below _ _ hb).1,
      fun he => (below _ _ hb).2 (e.eq (mem hb) hs he)⟩

theorem admissible (hB : Admissible E c B) : Admissible E c D := by
  rw [Admissible]
  refine ⟨e.targetLaws,?_⟩
  intro y hy
  obtain ⟨s,hs,rfl⟩ := (e.range _).mp hy
  constructor
  · intro n chain
    have old : Span B.r (fun _ => False) s n :=
      e.span hs (fun _ h => False.elim h) chain
    rw [e.lower hs,e.marks hs]
    rw [Admissible] at hB
    exact (hB.2 s (e.mem hs)).1 n old
  · intro C _ hC p hp inside dist labels
    have inD (a y) (h : p a y) : D.r y D.top :=
      e.targetLaws.trans e.targetLaws.root (inside _ _ h).2.1 hy
    let q := pull (B := B) (D := D) (C := C) f v p
    have inB : ∀ a b, q a b → C.r a C.top ∧ B.r b s ∧ b ≠ s := by
      rintro a b ⟨hb,h⟩
      obtain ⟨ha,hbs,ne⟩ := inside _ _ h
      exact ⟨ha,(e.rel hb hs).mp hbs,fun he => ne (congrArg f he)⟩
    have far : Distance B.r (fun b => ∃ a, q a b) s C.size := by
      obtain ⟨n,chain,hn⟩ := dist
      refine ⟨n,e.span hs ?_ chain,hn.imp_right ?_⟩
      · rintro b ⟨a,hb,h⟩
        exact ⟨hb,a,h⟩
      · exact fun h => ⟨by rintro b ⟨a,_,ha⟩; exact h.1 _ ⟨a,ha⟩,h.2⟩
    rw [e.lower hs] at labels
    exact e.push_copy hs inD
      (copy_of_admissible E c hC hB (e.mem hs) (e.pull_identify hp inD) inB far labels)

end Reindex

/-- Testing the code sees the same labels and all predecessors of
each vertex of the renamed ideal, even for another presentation. -/
theorem test_of_embedding (hB : Admissible E c B) (f : B.U → ℕ)
    (r : ℕ → ℕ → Prop) (l : ℕ → List A)
    (inj : ∀ {x y}, B.r x B.top → B.r y B.top → f x = f y → x = y)
    (down : ∀ {y}, B.r y B.top → ∀ z, r z (f y) ↔ ∃ x, B.r x y ∧ z = f x)
    (marks : ∀ {x}, B.r x B.top → l (f x) = B.l x)
    {x} (hx : B.r x B.top) : test E c (f x) (Construction.ideal r l (f x)) := by
  intro r' l' eq finite
  let D : Diagram A := ⟨ℕ,r',l',f x,finite⟩
  have law : B.Laws := by
    have h := hB
    rw [Admissible] at h
    exact h.1
  have agree {y} (hy : B.r y x) : l (f y) = l' (f y) ∧
      (fun z => r z (f y)) = (fun z => r' z (f y)) := by
    have mem : (f y,l (f y),fun z => r z (f y)) ∈ ideal r l (f x) :=
      ⟨(down hx _).mpr ⟨y,hy,rfl⟩,rfl,rfl⟩
    rw [← eq] at mem
    exact mem.2
  have e : Reindex B D f x := by
    refine ⟨law,hx,rfl,inj,?_,?_⟩
    · intro y hy z
      change r' z (f y) ↔ _
      exact (iff_of_eq (congrFun (agree hy).2 z).symm).trans
        (down (law.trans law.root hy hx) z)
    · intro y hy
      exact (agree hy).1.symm.trans (marks (law.trans law.root hy hx))
  exact e.admissible hB

end Transfer.Normal.Admission

#print axioms Transfer.Normal.Admission.test_of_embedding

