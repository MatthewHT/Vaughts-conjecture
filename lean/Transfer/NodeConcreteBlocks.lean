/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.NodeConcrete
import Transfer.MenuDiagrams
import Transfer.BlockTest

/-!
# From the first-order block predicates to decorated numerical nodes

The tuple label in the tree is the complete predicate on block numbers.
This allows distinct numbers naming the same placed finite diagram. A
numbered finite set is precisely the range of a numbered tuple at its owner.
-/

namespace Transfer.Concrete
open FO Predimension Predimension.Amalgam Finset
open scoped Classical
noncomputable section

variable {M : Model} {n k m b u : ℕ} {K : Menu} {x : Fin k → ℕ}

def tags (M : Model) (n : ℕ) : TupleCode ℕ Menu.Tag :=
  fun _ x b => block M n x b

def numbered (M : Model) (n u : ℕ) (X : Finset ℕ) : Prop :=
  ∃ (k b : ℕ) (x : Fin k → ℕ), Items M n u x ∧ block M n x b ∧ X = univ.image x

theorem numbered_internal {X} (h : numbered M n u X) : Within (Owned M n u) X := by
  obtain ⟨_,_,_,hx,_,rfl⟩ := h
  exact hx.range

theorem numbered_nonempty {X} (h : numbered M n u X) : X.Nonempty := by
  obtain ⟨k,b,x,_,hb,rfl⟩ := h
  cases k with
  | zero => exact False.elim hb
  | succ k => exact ⟨_,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩

theorem numbered_of_has (hx : Items M n u x) (h : K.HasBlock M n x) :
    numbered M n u (univ.image x) := by
  obtain ⟨b,_,hb⟩ := h
  exact ⟨_,b.val.2,x,hx,hb,rfl⟩

namespace Menu.Blocks
variable (h : K.Blocks M n)
include h

theorem tag_table (hb : block M n x b) :
    ∀ m c (f : Fin (m+1) → Fin k), tags M n m (x ∘ f) c ↔ K.part b c f :=
  fun _ c f => h.2.2.2 _ b _ c x hb f

theorem admitted (t : TreeLevel M n) (hx : Items M n u x) (hb : block M n x b) :
    (k,b) ∈ K.list n ∧ Concrete.Strong M n (K.N n) u x ∧
      ∀ A, K.SpanTest M n u x b A := by
  obtain ⟨mem,w,hs,all⟩ := h.2.2.1 k b x hb
  have eq : u = w := by
    cases k with
    | zero => exact False.elim hb
    | succ k => exact items_same_owner t hx hs.1 0
  rw [eq]
  exact ⟨mem,hs,all⟩

theorem decorated (t : TreeLevel M n) (laws : K.Laws) (q : Column M n (K.N n) u) :
    Decorated (K.diagrams n ℕ) q.D (numbered M n u) (tags M n) := by
  refine ⟨fun _ hX => numbered_internal hX,fun _ hX => numbered_nonempty hX,?_,?_,?_,?_⟩
  · rintro _ ⟨k,b,x,hx,hb,rfl⟩
    exact laws.entry hx.2 (full_image x) (h.admitted t hx hb).1 (h.tag_table hb)
  · rintro _ ⟨k,b,x,hx,hb,rfl⟩ Y sub ne
    obtain ⟨A,rfl⟩ := slice_of_subset sub
    obtain ⟨mem,_,span⟩ := h.admitted t hx hb
    rw [laws.span_eq hx.2 (full_image x) mem (h.tag_table hb) A]
    have pos : 0 < A.card := card_pos.mpr (image_nonempty.mp ne)
    have mark := numbered_of_has (hx.slice (K.span b A)) ((span A).2.2 pos)
    rwa [slice_image] at mark
  · rintro _ ⟨k,b,x,hx,hb,rfl⟩ Y sub
    obtain ⟨A,rfl⟩ := slice_of_subset sub
    obtain ⟨mem,_,span⟩ := h.admitted t hx hb
    rw [laws.span_eq hx.2 (full_image x) mem (h.tag_table hb) A,
      card_image_of_injective _ (show Function.Injective x from hx.2)]
    exact (q.count_slice hx A _).mp (span A).1
  · rintro _ ⟨k,b,x,hx,hb,rfl⟩
    exact (q.strong hx).mp (h.admitted t hx hb).2.1

/-- An actual first-order model gives all the strong numerical data in
every fibre, without selecting any alternative coding of its points. -/
theorem fibres (t : TreeLevel M n) (laws : K.Laws) (u : ℕ) :
    ∃ q : Column M n (K.N n) u,
      Decorated (K.diagrams n ℕ) q.D (numbered M n u) (tags M n) := by
  obtain ⟨q⟩ := Numerical.column (h.1 u)
  exact ⟨q,h.decorated t laws q⟩

theorem has_iff (x : Fin k → ℕ) : K.HasBlock M n x ↔ ∃ b, block M n x b := by
  constructor
  · rintro ⟨b,_,e⟩
    exact ⟨_,e⟩
  · rintro ⟨b,e⟩
    exact ⟨⟨(k,b),(h.2.2.1 k b x e).1⟩,rfl,e⟩

theorem located (hb : block M n x b) : Located M n x := by
  obtain ⟨_,u,hs,_⟩ := h.2.2.1 k b x hb
  exact ⟨u,hs.1⟩

omit h in
theorem inside_iff {y : Fin m → ℕ} :
    inside x y ↔ univ.image x ⊆ univ.image y := by
  constructor
  · intro sub a ha
    obtain ⟨i,rfl⟩ := (full_image x a).mp ha
    obtain ⟨j,e⟩ := sub i
    exact (full_image _ _).mpr ⟨j,e.symm⟩
  · intro sub i
    obtain ⟨j,e⟩ := (full_image _ _).mp (sub ((full_image _ _).mpr ⟨i,rfl⟩))
    exact ⟨j,e.symm⟩

theorem resolved_iff (t : TreeLevel M n) (hx : Items M n u x) (pos : 0 < k) :
    K.Resolved M n x ↔ ∃ Y, numbered M n u Y ∧ univ.image x ⊆ Y := by
  constructor
  · rintro ⟨b,y,hy,sub⟩
    obtain ⟨w,hw⟩ := h.located hy
    obtain ⟨j,e⟩ := sub ⟨0,pos⟩
    have eq := t.2.2.2.2.1 _ u w (hx.1 ⟨0,pos⟩) (e.symm ▸ hw.1 j)
    subst w
    exact ⟨_,⟨_,_,y,hw,hy,rfl⟩,inside_iff.mp sub⟩
  · rintro ⟨_,⟨m,b,y,_,hy,rfl⟩,sub⟩
    exact ⟨⟨(m,b),(h.2.2.1 m b y hy).1⟩,y,hy,inside_iff.mpr sub⟩

theorem pending_iff (t : TreeLevel M n) (hx : Items M n u x) :
    K.Pending M n x ↔ (univ.image x).Nonempty ∧
      ¬∃ Y, numbered M n u Y ∧ univ.image x ⊆ Y := by
  have e : (univ.image x).Nonempty ↔ 0 < k := by
    rw [← card_pos,card_image_of_injective _ (show Function.Injective x from hx.2)]
    simp
  rw [e]
  exact ⟨fun p => ⟨p.1,mt (h.resolved_iff t hx p.1).mpr p.2.2⟩,
    fun p => ⟨p.1,⟨u,hx⟩,mt (h.resolved_iff t hx p.1).mp p.2⟩⟩

end Menu.Blocks
end
end Transfer.Concrete

#print axioms Transfer.Concrete.Menu.Blocks.fibres
#print axioms Transfer.Concrete.Menu.Blocks.pending_iff

/-!
# Reading the first-order schemes back from decorated fibres

The count and block relations must be false on tuples outside their
domains. For block tuples this domain condition gives a common owner
and excludes repeated positions. The remaining tests can be recovered
from the numerical nodes and their decoration alone.
-/

namespace Transfer.Concrete.Menu
open FO Predimension Predimension.Amalgam Finset
open scoped Classical
noncomputable section

/-- Restriction tables are closed under changes of coordinates and
faithfully reflect inclusion of two placed subdiagrams. -/
structure Exact (K : Menu) : Prop extends K.Laws where
  listed : ∀ {n k m b c} {f : Fin m → Fin k}, (k,b) ∈ K.list n → K.part b c f →
    (m,c) ∈ K.list n
  cancel : ∀ {k m r b c d} {f : Fin m → Fin k} {g : Fin r → Fin m}, K.part b c f →
    (K.part b d (f ∘ g) ↔ K.part c d g)
  renumber : ∀ {n k m b} {f : Fin m → Fin k}, (k,b) ∈ K.list n → Function.Bijective f →
    ∃ c, K.part b c f

variable {M : Model} {n k m b u : ℕ} {K : Menu} {x : Fin k → ℕ} {X : Finset ℕ}

namespace Shape
variable {a : ℕ} {y : Fin m → ℕ}

theorem table (p : K.Shape n X (restrictCode (tags M n) X) a y)
    (r : K.Exact) (f : Fin k → Fin m) (c : ℕ) :
    block M n (y ∘ f) c ↔ K.part a c f := by
  cases k with
  | zero =>
    exact iff_of_false (fun h => h) (fun h => Nat.lt_irrefl 0 (r.pos (r.listed p.mem h)))
  | succ l =>
    let z : Fin (l+1) → ↥X := fun i => ⟨y (f i),(p.rng _).mpr ⟨f i,rfl⟩⟩
    exact p.placed l c f z (fun _ => rfl)

theorem permutation (p : K.Shape n (univ.image x)
    (restrictCode (tags M n) (univ.image x)) a y) (hx : Function.Injective x) :
    ∃ f : Fin k → Fin m, Function.Bijective f ∧ y ∘ f = x := by
  have pre (i) := (p.rng (x i)).mp ((full_image _ _).mpr ⟨i,rfl⟩)
  choose f hf using pre
  refine ⟨f,⟨?_,?_⟩,funext hf⟩
  · intro i j h
    exact hx ((hf i).symm.trans ((congrArg y h).trans (hf j)))
  · intro j
    obtain ⟨i,eq⟩ := (full_image _ _).mp ((p.rng (y j)).mpr ⟨j,rfl⟩)
    exact ⟨i,p.inj ((hf i).trans eq)⟩

end Shape

namespace Exact

variable (r : K.Exact)
    {q : Column M n (K.N n) u}
    (h : Decorated (K.diagrams n ℕ) q.D (numbered M n u) (tags M n))
include r h

/-- Every injective listing of a numbered set bears a symbol. -/
theorem has (hx : Items M n u x) (mark : numbered M n u (univ.image x)) :
    K.HasBlock M n x := by
  obtain ⟨m,a,y,p⟩ := (h.entry _ mark).allowed
  obtain ⟨f,hf,eq⟩ := p.permutation hx.2
  obtain ⟨c,part⟩ := r.renumber p.mem hf
  have t := (p.table r f c).mpr part
  rw [eq] at t
  exact ⟨⟨(k,c),r.listed p.mem part⟩,rfl,t⟩

/-- All subtuple tests are recovered from one presentation of the full
finite set, even if the presentation uses a different symbol. -/
theorem presentation (hx : Items M n u x) (hb : block M n x b) :
    (k,b) ∈ K.list n ∧
    ∀ m c (g : Fin m → Fin k), block M n (x ∘ g) c ↔ K.part b c g := by
  have mark : numbered M n u (univ.image x) := ⟨k,b,x,hx,hb,rfl⟩
  obtain ⟨m,a,y,p⟩ := (h.entry _ mark).allowed
  obtain ⟨f,_,eq⟩ := p.permutation hx.2
  have part := (p.table r f b).mp (by rwa [eq])
  refine ⟨r.listed p.mem part,?_⟩
  intro l c g
  rw [← eq]
  exact (p.table r (f ∘ g) c).trans (r.cancel part)

/-- Numerical closure in the ambient fibre agrees with the span of
the chosen symbol on every subset, including the empty subset. -/
theorem test (hx : Items M n u x) (hb : block M n x b) (A : Finset (Fin k)) :
    K.SpanTest M n u x b A := by
  have mark : numbered M n u (univ.image x) := ⟨k,b,x,hx,hb,rfl⟩
  obtain ⟨mem,parts⟩ := r.presentation h hx hb
  have placed : ∀ l c (f : Fin (l+1) → Fin k), tags M n l (x ∘ f) c ↔ K.part b c f :=
    fun _ c f => parts _ c f
  have span := r.toLaws.span_eq hx.2 (full_image x) mem placed A
  have sub : A.image x ⊆ univ.image x := image_mono _ (subset_univ A)
  have eq := h.canonical _ mark _ sub
  rw [span,card_image_of_injective _ (show Function.Injective x from hx.2)] at eq
  refine ⟨(q.count_slice hx _ _).mpr eq,(q.closure_slice hx _ _).mpr
    ((h.closure mark sub).trans span),?_⟩
  intro pos
  have mark' := h.parts _ mark _ sub (image_nonempty.mpr (card_pos.mp pos))
  rw [span] at mark'
  apply r.has h (hx.slice _)
  rwa [slice_image]

end Exact

/-- Precisely the non-numerical domain tests and the existence of
decorated fibres are required for the full block scheme. -/
theorem blocks_iff (t : TreeLevel M n) (r : K.Exact) :
    K.Blocks M n ↔
      (∀ k d, Domain M n k d) ∧
      (∀ k b (x : Fin k → ℕ), block M n x b → Located M n x) ∧
      ∀ u, ∃ q : Column M n (K.N n) u,
        Decorated (K.diagrams n ℕ) q.D (numbered M n u) (tags M n) := by
  constructor
  · intro h
    exact ⟨h.2.1,fun _ _ _ hb => h.located hb,h.fibres t r.toLaws⟩
  · rintro ⟨domain,located,fibres⟩
    refine ⟨?_,domain,?_,?_⟩
    · intro u
      obtain ⟨q,_⟩ := fibres u
      exact Numerical.laws q.fiber
    · intro k b x hb
      obtain ⟨u,hx⟩ := located _ _ _ hb
      obtain ⟨q,hq⟩ := fibres u
      exact ⟨(r.presentation hq hx hb).1,u,
        (q.strong hx).mpr (hq.strong _ ⟨_,_,x,hx,hb,rfl⟩),r.test hq hx hb⟩
    · intro k b m c x hb f
      obtain ⟨u,hx⟩ := located _ _ _ hb
      obtain ⟨q,hq⟩ := fibres u
      exact (r.presentation hq hx hb).2 m c f

end
end Transfer.Concrete.Menu

#print axioms Transfer.Concrete.Menu.blocks_iff

