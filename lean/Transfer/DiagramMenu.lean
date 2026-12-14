/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.MenuDiagrams
import Transfer.DiagramTypes

/-!
# The menu of numbered diagrams and the block interpretation

A single number for each finite table is used at all the levels at
which it occurs. The arity is the number of vertices. A predicate on a
nonempty tuple of length k+1 consequently has index k in the signature.

The span is computed in the finite order of the diagram. Equivalently,
a position belongs to the nonempty span if it lies below every upper
bound of the indicated positions. The empty set is handled separately.
-/

namespace Transfer.DiagramTypes

open Normal Normal.Admission Normal.Lift Relational
open scoped Classical

universe u
variable {R : ℕ → Type u} {σ : Formula R 0} {c : Codes σ}

/-- A numbering of the full catalogue, independent of level. -/
structure Coding (c : Codes σ) where
  K : Catalogue c
  code : Entry c ↪ ℕ

theorem Catalogue.countable (K : Catalogue c) : Countable (Entry c) := by
  let f (a : Σ n, ↥(K.L n)) := a.2.val
  apply Function.Surjective.countable (f := f)
  intro d
  obtain ⟨n,h⟩ := K.exhaust d
  exact ⟨⟨n,d,h⟩,rfl⟩

noncomputable def Catalogue.coding (K : Catalogue c) : Coding c :=
  let h := (countable_iff_exists_injective (Entry c)).mp K.countable
  ⟨K,⟨h.choose,h.choose_spec⟩⟩

namespace Coding

variable (C : Coding c) {k m n a b : ℕ}

/-- The binary relation of a numbered arity-k symbol. -/
def rel (b : ℕ) (i j : Fin k) : Prop :=
  ∃ (d : Entry c) (e : d.val.n = k), C.code d = b ∧
    d.val.r (Fin.cast e.symm i) (Fin.cast e.symm j)

/-- The restriction table retains the two maps, including the
identification of labels determined by their positions. -/
def restrict (b a : ℕ) (f : Fin m → Fin k) : Prop :=
  ∃ (d e : Entry c) (hd : d.val.n = k) (he : e.val.n = m),
    C.code d = b ∧ C.code e = a ∧ ∃ p : Restriction e.val d.val,
    ∀ i, f (Fin.cast he i) = Fin.cast hd (p.vertex i)

noncomputable def closure (b : ℕ) (A : Finset (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun i => A.Nonempty ∧ ∀ j, (∀ z ∈ A, C.rel b z j) → C.rel b i j

noncomputable def menu : Concrete.Menu where
  list n := (C.K.L n).image (fun d => (d.val.n,C.code d))
  N n := 3 * C.K.weight n ^ C.K.bound n
  F n := Predimension.Canonical.F (C.K.bound n) (C.K.weight n)
  span := C.closure
  part := C.restrict

theorem mem_list : (k,b) ∈ C.menu.list n ↔
    ∃ d ∈ C.K.L n, d.val.n = k ∧ C.code d = b := by
  change (k,b) ∈ (C.K.L n).image (fun d => (d.val.n,C.code d)) ↔ _
  simp only [Finset.mem_image,Prod.mk.injEq]

theorem code_mem (d : Entry c) : (d.val.n,C.code d) ∈ C.menu.list n ↔ d ∈ C.K.L n := by
  rw [C.mem_list]
  constructor
  · rintro ⟨e,he,_,h⟩
    exact C.code.injective h ▸ he
  · exact fun h => ⟨d,h,rfl,rfl⟩

theorem monotone : Monotone C.menu.list := by
  intro i j hij
  exact Finset.image_mono (fun d : Entry c => (d.val.n,C.code d)) (C.K.inc hij)

theorem exhaustive (d : Entry c) : ∃ n, (d.val.n,C.code d) ∈ C.menu.list n := by
  obtain ⟨n,hn⟩ := C.K.exhaust d
  exact ⟨n,(C.code_mem _).mpr hn⟩

theorem singleton : ∃ b, ∀ n, (1,b) ∈ C.menu.list n := by
  obtain ⟨d,h,hm⟩ := C.K.seed
  exact ⟨C.code d,fun n => C.mem_list.mpr ⟨d,hm n,h,rfl⟩⟩

theorem arity (h : (k,b) ∈ C.menu.list n) : 0 < k ∧ k ≤ C.K.bound n := by
  obtain ⟨d,hd,rfl,_⟩ := C.mem_list.mp h
  exact ⟨Fin.pos d.val.root,C.K.size hd⟩

theorem rel_code (d : Entry c) (i j : Fin d.val.n) :
    C.rel (C.code d) i j ↔ d.val.r i j := by
  constructor
  · rintro ⟨e,h,he,hij⟩
    obtain rfl := C.code.injective he
    exact hij
  · exact fun h => ⟨d,rfl,rfl,h⟩

theorem part_code (d e : Entry c) (f : Fin e.val.n → Fin d.val.n) :
    C.menu.part (C.code d) (C.code e) f ↔
      ∃ p : Restriction e.val d.val, ∀ i, f i = p.vertex i := by
  constructor
  · rintro ⟨d',e',hd,he,h₁,h₂,p,hp⟩
    obtain rfl := C.code.injective h₁
    obtain rfl := C.code.injective h₂
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨d,e,rfl,rfl,rfl,rfl,p,hp⟩

theorem part_injective {f : Fin m → Fin k} (h : C.menu.part b a f) :
    Function.Injective f := by
  obtain ⟨d,e,hd,he,_,_,p,hp⟩ := h
  subst k m
  intro i j eq
  exact p.vertex.injective (((hp i).symm.trans eq).trans (hp j))

theorem part_list (h : (k,b) ∈ C.menu.list n) {f : Fin m → Fin k}
    (p : C.menu.part b a f) : (m,a) ∈ C.menu.list n := by
  obtain ⟨d,e,hd,he,rfl,rfl,j,_⟩ := p
  subst k m
  exact (C.code_mem _).mpr (C.K.down ((C.code_mem _).mp h) ⟨j⟩)

theorem part_self (h : (k,b) ∈ C.menu.list n) : C.menu.part b b (id : Fin k → Fin k) := by
  obtain ⟨d,_,rfl,rfl⟩ := C.mem_list.mp h
  exact (C.part_code d d _).mpr ⟨Restriction.refl d.property,fun _ => rfl⟩

theorem part_comp {l r : ℕ} {f : Fin m → Fin k} {g : Fin l → Fin m}
    (p : C.menu.part b a f) (q : C.menu.part a r g) : C.menu.part b r (f ∘ g) := by
  obtain ⟨d,e,hd,he,rfl,rfl,j,hj⟩ := p
  obtain ⟨e',w,_,hw,eq,rfl,i,hi⟩ := q
  obtain rfl := C.code.injective eq
  subst k m l
  apply (C.part_code _ _ _).mpr
  exact ⟨i.comp j d.property,fun z => (congrArg f (hi z)).trans (hj _)⟩

theorem mem_span {A : Finset (Fin k)} {i : Fin k} :
    i ∈ C.menu.span b A ↔ A.Nonempty ∧
      ∀ j, (∀ a ∈ A, C.rel b a j) → C.rel b i j :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem span_empty (b k : ℕ) : C.menu.span b (∅ : Finset (Fin k)) = ∅ := by
  ext
  simp only [C.mem_span,Finset.not_nonempty_empty,Finset.notMem_empty,false_and]

theorem span_ext (b : ℕ) (A : Finset (Fin k)) : A ⊆ C.menu.span b A :=
  fun i hi => C.mem_span.mpr ⟨⟨i,hi⟩,fun _ h => h i hi⟩

theorem span_mono (b : ℕ) {A B : Finset (Fin k)} (h : A ⊆ B) :
    C.menu.span b A ⊆ C.menu.span b B := by
  intro i hi
  obtain ⟨hne,ha⟩ := C.mem_span.mp hi
  exact C.mem_span.mpr ⟨hne.mono h,fun j hj => ha j (fun _ hz => hj _ (h hz))⟩

theorem span_idem (b : ℕ) (A : Finset (Fin k)) :
    C.menu.span b (C.menu.span b A) = C.menu.span b A := by
  apply Finset.Subset.antisymm _ (C.span_ext _ _)
  intro i hi
  obtain ⟨⟨a,ha⟩,h⟩ := C.mem_span.mp hi
  exact C.mem_span.mpr ⟨(C.mem_span.mp ha).1,fun j hj =>
    h j (fun z hz => (C.mem_span.mp hz).2 j hj)⟩

theorem span_intermediate {A B : Finset (Fin k)} (h : A ⊆ B) (g : B ⊆ C.menu.span b A) :
    C.menu.span b B = C.menu.span b A :=
  Finset.Subset.antisymm ((C.span_mono _ g).trans (C.span_idem b A).subset) (C.span_mono _ h)

end Coding

/-- Least upper bounds of nonempty sets exist in every listed diagram.
The proof uses only legality, so does not require a chart containing it. -/
theorem Legal.lub {d : Block σ} (h : Legal c d)
    (A : Finset (Fin d.n)) (ha : A.Nonempty) :
    ∃ j, (∀ i ∈ A, d.r i j) ∧ ∀ k, (∀ i ∈ A, d.r i k) → d.r j k := by
  obtain ⟨x,D,had,⟨p⟩⟩ := h
  rw [Admissible] at had
  induction A using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty ha)
  | @insert i A _ ih =>
    by_cases hs : A.Nonempty
    · obtain ⟨j,hj,hmin⟩ := ih hs
      obtain ⟨v,hv,hi,hjv,hvmin⟩ := had.1.joins _ _ (p.active i) (p.active j)
      obtain ⟨w,rfl⟩ := (p.vertices v).mp hv
      refine ⟨w,?_,?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact (p.order _ _).mpr hi
        · exact (p.order _ _).mpr (had.1.trans (p.active _) ((p.order _ _).mp (hj _ ht)) hjv)
      · intro k hk
        exact (p.order _ _).mpr (hvmin _ (p.active _)
          ((p.order _ _).mp (hk i (Finset.mem_insert_self _ _)))
          ((p.order _ _).mp (hmin k (fun t ht => hk t (Finset.mem_insert_of_mem ht)))))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.insert_empty]
      refine ⟨i,?_,fun k hk => hk i (Finset.mem_singleton_self _)⟩
      intro t ht
      obtain rfl := Finset.mem_singleton.mp ht
      exact (p.order _ _).mpr (had.1.refl _ (p.active _))

namespace Coding
variable (C : Coding c) {k m n a b : ℕ}

theorem span_principal (d : Entry c) (A : Finset (Fin d.val.n)) (ha : A.Nonempty) :
    ∃ j, ∀ i, i ∈ C.menu.span (C.code d) A ↔ d.val.r i j := by
  obtain ⟨j,hj,hmin⟩ := d.property.lub A ha
  refine ⟨j,fun i => ?_⟩
  simp only [C.mem_span,C.rel_code,and_iff_right ha]
  exact ⟨fun h => h j hj,fun h k hk => d.property.laws.2 _ _ _ h (hmin k hk)⟩

theorem span_part (d e : Entry c) (j : Restriction e.val d.val)
    (A : Finset (Fin e.val.n)) :
    (C.menu.span (C.code e) A).image j.vertex =
      C.menu.span (C.code d) (A.image j.vertex) := by
  by_cases ha : A.Nonempty
  · have hne : (A.image j.vertex).Nonempty := ha.image _
    obtain ⟨k,hk,hmin⟩ := d.property.lub _ hne
    have htop : d.val.r k (j.vertex e.val.root) := by
      apply hmin
      intro i hi
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hi
      exact (j.down _).mpr ⟨z,rfl⟩
    obtain ⟨l,rfl⟩ := (j.down _).mp htop
    ext i
    constructor
    · intro hi
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hi
      have hwl := (C.rel_code e _ _).mp ((C.mem_span.mp hw).2 l (fun z hz =>
        (C.rel_code e _ _).mpr ((j.order _ _).mpr (hk _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩)))))
      exact C.mem_span.mpr ⟨hne,fun i hi => (C.rel_code d _ _).mpr
        (d.property.laws.2 _ _ _ ((j.order _ _).mp hwl)
          (hmin i (fun z hz => (C.rel_code d _ _).mp (hi z hz))))⟩
    · intro hi
      have hil := (C.rel_code d _ _).mp ((C.mem_span.mp hi).2 _ (fun z hz =>
        (C.rel_code d _ _).mpr (hk z hz)))
      obtain ⟨w,rfl⟩ := (j.down _).mp (d.property.laws.2 _ _ _ hil htop)
      refine Finset.mem_image.mpr ⟨w,C.mem_span.mpr ⟨ha,?_⟩,rfl⟩
      intro r hr
      apply (C.rel_code e _ _).mpr
      apply (j.order _ _).mpr
      apply (C.rel_code d _ _).mp
      apply (C.mem_span.mp hi).2
      intro z hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      exact (C.rel_code d _ _).mpr ((j.order _ _).mp ((C.rel_code e _ _).mp (hr _ ht)))
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha,C.span_empty,Finset.image_empty,C.span_empty]

theorem laws : C.menu.Laws where
  pos h := (C.arity h).1
  refl h := C.part_self h
  empty := C.span_empty
  ext := C.span_ext
  intermediate h g := C.span_intermediate h g
  part := by
    rintro k m a b f ⟨d,e,hd,he,rfl,rfl,j,hj⟩ A
    subst k m
    have hf : f = j.vertex := funext hj
    rw [hf]
    exact C.span_part d e j A

variable {V : Type} [SemilatticeSup V] {X : Chart V ℕ} {x : models σ}

/-- Interpretation of a numerical symbol on a tuple, prior to the
restriction to the finite part of a level. -/
def Holds (X : Chart V ℕ) (x : models σ) (b : ℕ) (t : Fin k → V) : Prop :=
  ∃ (d : Entry c) (h : d.val.n = k), C.code d = b ∧ Placed X x d.val (t ∘ Fin.cast h)

theorem holds_code (d : Entry c) (t : Fin d.val.n → V) :
    C.Holds X x (C.code d) t ↔ Placed X x d.val t := by
  constructor
  · rintro ⟨e,h,eq,hp⟩
    obtain rfl := C.code.injective eq
    exact hp
  · exact fun h => ⟨d,rfl,rfl,h⟩

variable {C} {t : Fin k → V}

theorem Holds.inj (h : C.Holds X x b t) : Function.Injective t := by
  obtain ⟨d,hd,_,hp⟩ := h
  subst k
  exact hp.injective

theorem Holds.rel (h : C.Holds X x b t) (i j) :
    C.rel b i j ↔ t i ≤ t j := by
  obtain ⟨d,hd,rfl,v,p,hp⟩ := h
  subst k
  rw [C.rel_code]
  exact (p.order _ _).trans (iff_of_eq (congrArg₂ (fun a z : V => a ≤ z) (hp i) (hp j)))

theorem Holds.part (h : C.Holds X x b t) (f : Fin m → Fin k) :
    C.Holds X x a (t ∘ f) ↔ C.menu.part b a f := by
  obtain ⟨d,hd,rfl,hp⟩ := h
  subst k
  change Placed X x d.val t at hp
  constructor
  · rintro ⟨e,he,rfl,hq⟩
    subst m
    obtain ⟨j,hj⟩ := (hp.restriction_iff d.property
      (s := t ∘ f) (fun i => ⟨f i,rfl⟩)).mp hq
    exact (C.part_code _ _ _).mpr ⟨j,fun i => hp.injective (congrFun hj i)⟩
  · rintro ⟨d',e,_,he,eq,rfl,j,hj⟩
    have hd' := C.code.injective eq
    subst d'
    subst m
    have hfj : f = j.vertex := funext hj
    rw [hfj,C.holds_code]
    exact hp.restrict d.property j

/-- Computing the span in the larger chart gives exactly the same
vertices as computing it in the numbered finite block. -/
theorem Holds.span [DecidableEq V] (h : C.Holds X x b t) (A : Finset (Fin k)) :
    (C.menu.span b A).image t = (ideals X).span (A.image t) := by
  by_cases hA : A.Nonempty
  · have hB : (A.image t).Nonempty := hA.image t
    let z : V := (A.image t).sup' hB id
    have ub (i) (hi : i ∈ A) : t i ≤ z :=
      Finset.le_sup' id (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    have least (v : V) (hv : ∀ i ∈ A, t i ≤ v) : z ≤ v := by
      apply Finset.sup'_le hB id
      intro w hw
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
      exact hv _ hi
    have cover (v : V) (hv : v ≤ z) : ∃ i, t i = v := by
      obtain ⟨d,hd,_,hp⟩ := h
      subst k
      change Placed X x d.val t at hp
      exact (hp.range _).mp (hv.trans (least _ (fun i _ => (hp.range _).mpr ⟨i,rfl⟩)))
    obtain ⟨j,hj⟩ := cover z le_rfl
    ext v
    rw [Finset.mem_image,Realization.Ideals.span,dite_eq_left hB,(ideals X).mem]
    change _ ↔ v ≤ z
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ((h.rel _ _).mp ((C.mem_span.mp hi).2 j (fun w hw =>
        (h.rel _ _).mpr ((ub _ hw).trans_eq hj.symm)))).trans_eq hj
    · intro hv
      obtain ⟨i,rfl⟩ := cover v hv
      exact ⟨i,C.mem_span.mpr ⟨hA,fun l hl => (h.rel _ _).mpr
        (hv.trans (least _ (fun w hw => (h.rel _ _).mp (hl w hw))))⟩,rfl⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA,C.span_empty,Finset.image_empty,Realization.Ideals.span_empty]

section Initial

open Predimension.Amalgam

variable (C : Coding c) {hx : Valid (expand σ (read x.val)) c X}
  (p : Realization.Path (C.K.lists X hx)) {S Y : Finset V}

/-- A tuple belongs to the initial configuration exactly when it
is already inside the active ideal and realizes the named table. -/
def atPath (n : ℕ) : TupleCode V Concrete.Menu.Tag :=
  fun _ f b => (∀ i, f i ∈ p.B n) ∧ C.Holds X x b f

theorem path_presentation (h : p.IsBlock n S) :
    ∃ (k b : ℕ) (f : Fin k → V), C.Holds X x b f ∧
      (∀ v, v ∈ S ↔ ∃ i, f i = v) ∧ (k,b) ∈ C.menu.list n ∧
      ∀ m a (g : Fin (m+1) → Fin k), C.atPath p n m (f ∘ g) a ↔ C.menu.part b a g := by
  obtain ⟨d,hd,f,hf,rng⟩ := path_symbol C.K hx p h
  have holds := (C.holds_code d f).mpr ((symbol_iff d f).mp hf)
  refine ⟨d.val.n,C.code d,f,holds,rng,(C.code_mem d).mpr hd,?_⟩
  intro m a g
  exact (and_iff_right (show ∀ i, f (g i) ∈ p.B n from
    fun i => h.2.1 ((rng _).mpr ⟨g i,rfl⟩))).trans (holds.part g)

theorem path_support {f : Fin (k+1) → V} (h : C.atPath p n k f b) :
    (k+1,b) ∈ C.menu.list n ∧
      ∃ S, p.IsBlock n S ∧ ∀ v, v ∈ S ↔ ∃ i, f i = v := by
  obtain ⟨sub,d,hd,rfl,v,q,hq⟩ := h
  let S := (ideals X).down v
  have rng (w : V) : w ∈ S ↔ ∃ i, f i = w := by
    refine (ideals X).mem.trans ((q.vertices w).trans ?_)
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨Fin.cast hd i,(hq i).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨Fin.cast hd.symm i,(hq _).trans (congrArg f (Fin.ext rfl))⟩
  have hs : p.IsBlock n S := by
    refine ⟨⟨v,(ideals X).mem.mpr le_rfl⟩,?_,(ideals X).span_down _⟩
    intro w hw
    obtain ⟨i,rfl⟩ := (rng _).mp hw
    exact sub i
  exact ⟨C.mem_list.mpr ⟨d,(C.K.eligible_iff q n).mp (p.block_eligible hs),hd,rfl⟩,S,hs,rng⟩

variable [DecidableEq V]

theorem path_entry (h : p.IsBlock n S) :
    Predimension.Amalgam.Entry (C.menu.diagrams n V) S (C.atPath p n) := by
  obtain ⟨_,_,_,hf,rng,mem,placed⟩ := C.path_presentation p h
  exact C.laws.entry hf.inj rng mem placed

theorem path_span (h : p.IsBlock n S) (sub : Y ⊆ S) :
    (C.menu.diagrams n V).span S (restrictCode (C.atPath p n) S) Y =
      (ideals X).parts.cl Y := by
  obtain ⟨k,b,f,hf,rng,mem,placed⟩ := C.path_presentation p h
  let A := Finset.univ.filter (fun i => f i ∈ Y)
  have eq : Y = A.image f := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,rfl⟩ := (rng _).mp (sub hv)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,rfl⟩
    · intro hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
  exact (congrArg ((C.menu.diagrams n V).span S (restrictCode (C.atPath p n) S)) eq).trans
    ((C.laws.span_eq hf.inj rng mem placed A).trans ((hf.span A).trans
      (congrArg (ideals X).parts.cl eq.symm)))

theorem path_part (h : p.IsBlock n S) (sub : Y ⊆ S) (ne : Y.Nonempty) :
    p.IsBlock n ((C.menu.diagrams n V).span S (restrictCode (C.atPath p n) S) Y) := by
  rw [C.path_span p h sub]
  exact ⟨ne.mono ((ideals X).parts.ext _),(p.level n).cl_sub (sub.trans h.2.1),
    (ideals X).parts.idem _⟩

/-- The active ideal with its canonical numbers is an actual decorated
node in the sense of the node amalgamation theorem. -/
theorem decorated_inner (n : ℕ) :
    Decorated (B := fun v => v ∈ p.B n) (C.menu.diagrams n V)
      (p.level n).inner (p.IsBlock n) (C.atPath p n) := by
  refine ⟨fun _ h _ ha => h.2.1 ha,fun _ h => h.1,fun _ h => C.path_entry p h,
    fun _ h _ sub ne => C.path_part p h sub ne,?_,?_⟩
  · intro S hs Y hy
    rw [C.path_span p hs hy]
    let s := p.level n
    have sub : Y ⊆ s.B := hy.trans hs.2.1
    change C.menu.F n (s.core.cl (s.inside Y)).card = C.menu.F n ((ideals X).parts.cl Y).card
    rw [s.core_card,Finset.inter_eq_left.mpr sub]
  · intro S hs
    let s := p.level n
    apply s.core.strong s.core_size s.large
    change s.inside ((ideals X).parts.cl (s.forget (s.inside S))) = s.inside S
    rw [s.restrict_closed hs.2.1,hs.2.2]

/-- The numerical node on any chosen set of representatives. -/
def onDomain (B : V → Prop) {N} (D : Predimension.Node V N) :
    Predimension.Node (Subtype B) N where
  d U := D.d (up U)
  symbols U := by
    obtain ⟨T,inst,F,small,rep⟩ := D.symbols (up U)
    refine ⟨T,inst,F ∘ Subtype.val,?_,?_⟩
    · intro v hv
      exact small _ (Finset.mem_map.mpr ⟨v,hv,rfl⟩)
    · intro Y hy
      rw [rep _ (up_mono hy)]
      apply congrArg Finset.card
      ext a
      constructor
      · intro h
        obtain ⟨v,hv,ha⟩ := Finset.mem_biUnion.mp h
        obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
        exact Finset.mem_biUnion.mpr ⟨w,hw,ha⟩
      · intro h
        obtain ⟨w,hw,ha⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_biUnion.mpr ⟨w.val,Finset.mem_map.mpr ⟨w,hw,rfl⟩,ha⟩
  growth U := by
    have h := D.growth (up U)
    rw [up_card] at h
    exact h

omit [SemilatticeSup V] in
theorem onDomain_strong {B : V → Prop} [DecidablePred B] {N}
    (D : Predimension.Node V N) (hs : Within B S) (st : D.data.Strong S) :
    Strong (onDomain B D) S := by
  apply (strong_iff _ hs).mpr
  intro Y hy sub ne
  change D.d (up (S.subtype B)) - (S.subtype B).card <
    D.d (up (Y.subtype B)) - (Y.subtype B).card
  rw [hs.up_eq,hy.up_eq,hs.card,hy.card]
  exact st Y sub ne

/-- This includes the original infinite node, by taking B to be the
whole sort. Extra points of B outside the finite core receive their
own auxiliary symbols. -/
theorem decorated_on (n : ℕ) (B : V → Prop) [DecidablePred B]
    (inside : Within B (p.B n)) :
    Decorated (B := B) (C.menu.diagrams n V)
      (onDomain B (p.level n).node) (p.IsBlock n) (C.atPath p n) := by
  have all (S) (h : p.IsBlock n S) : Within B S := inside.mono h.2.1
  refine ⟨all,fun _ h => h.1,fun _ h => C.path_entry p h,
    fun _ h _ sub ne => C.path_part p h sub ne,?_,?_⟩
  · intro S hs Y hy
    rw [C.path_span p hs hy]
    change (p.level n).node.d (up (Y.subtype B)) = _
    rw [((all S hs).mono hy).up_eq]
    exact (p.asBlock hs).canonical hy
  · intro S hs
    apply onDomain_strong _ (all _ hs)
    have st := (p.level n).close_strong S
    rw [(p.level n).close_on hs.2.1,hs.2.2] at st
    exact st

omit [DecidableEq V] in
theorem path_later {f : Fin (k+1) → V} (hn : n ≤ m) (hf : C.atPath p n k f b) :
    C.atPath p m k f b :=
  ⟨fun i => p.inc hn (hf.1 i),hf.2⟩

omit [DecidableEq V] in
theorem path_eventually (f : Fin (k+1) → V) :
    ∃ n, ∀ m ≥ n, ∀ b, C.atPath p m k f b ↔ C.Holds X x b f := by
  obtain ⟨n,hn⟩ := p.covers (Finset.univ.image f)
  exact ⟨n,fun _ hm _ => ⟨fun h => h.2, fun h =>
    ⟨fun i => p.inc hm (hn (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)),h⟩⟩⟩

omit [DecidableEq V] in
theorem persistent_iff (f : Fin (k+1) → V) :
    (∃ n, ∀ m ≥ n, C.atPath p m k f b) ↔ C.Holds X x b f := by
  constructor
  · rintro ⟨n,h⟩
    exact (h n le_rfl).2
  · intro h
    obtain ⟨n,hn⟩ := C.path_eventually p f
    exact ⟨n,fun m hm => (hn m hm b).mpr h⟩

end Initial

section Compare

variable (C) {W : Type} [SemilatticeSup W] {Y : Chart W ℕ} {y : models σ}

/-- Passing to natural-number predicates does not change the
isomorphisms of the decorated structure. -/
theorem preserves_iff (j : V ≃ W) :
    Preserves (symbols c X x) (symbols c Y y) j ↔
      ∀ k b (t : Fin k → V), C.Holds X x b t ↔ C.Holds Y y b (j ∘ t) := by
  constructor
  · intro h k b t
    constructor
    · rintro ⟨d,e,eq,hp⟩
      exact ⟨d,e,eq,(h _ (symbol d) (t ∘ Fin.cast e)).mp hp⟩
    · rintro ⟨d,e,eq,hp⟩
      exact ⟨d,e,eq,(h _ (symbol d) (t ∘ Fin.cast e)).mpr hp⟩
  · intro h k s t
    have e := h _ (C.code s.val) (t ∘ Fin.cast s.property)
    rw [C.holds_code,C.holds_code] at e
    exact e

theorem numbers_iff [Infinite V] [Infinite W] [Countable V] [Countable W]
    (hx : Valid (expand σ (read x.val)) c X) (hy : Valid (expand σ (read y.val)) c Y) :
    (∃ j : V ≃ W, ∀ k b (t : Fin k → V),
      C.Holds X x b t ↔ C.Holds Y y b (j ∘ t)) ↔ (Relational.iso σ).r x y :=
  (exists_congr fun j => (C.preserves_iff j).symm).trans (symbols_iff hx hy)

end Compare

end Coding

end Transfer.DiagramTypes

#print axioms Transfer.DiagramTypes.Coding.decorated_on
#print axioms Transfer.DiagramTypes.Coding.path_support
#print axioms Transfer.DiagramTypes.Coding.numbers_iff
#print axioms Transfer.DiagramTypes.Coding.laws
#print axioms Transfer.DiagramTypes.Coding.Holds.part
#print axioms Transfer.DiagramTypes.Coding.Holds.span
#print axioms Transfer.DiagramTypes.Coding.decorated_inner
