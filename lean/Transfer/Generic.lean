/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Mathlib.Basic.Countable.Basic

/-!
# The countable extension construction, Section 4

Fix the value order and name its elements in the indices of the relation
symbols. Thus the different assignments of a finite list of order
parameters are different diagrams. All points, including those added
later, are taken from one countable set of names. A stage may leave some
names unused. For example one can reserve a new row of ℕ × ℕ at each step.

A closed copy is a copy of its entire induced diagram with no finite
witness to failure of closure. Missing forward images and violations of
strength are both tests of this form. The class of admissible stages and
the amalgamation step are inputs. We construct the increasing chain,
prove preservation and reflection of closure in its direct union, and
meet every extension requirement. The argument applies to countable
initial stages, and to a catalogue restricted to finite prefixes.
-/

namespace Transfer.Generic

universe u v w

abbrev Table (L : ℕ → Type u) (A : Type w) :=
  (k : ℕ) → L k → (Fin k → A) → Prop

structure World (L : ℕ → Type u) (A : Type w) where
  dom : A → Prop
  rel : Table L A

variable {L : ℕ → Type u} {A : Type w} {m n : ℕ}

namespace World

def onTuple (M : World L A) (x : Fin n → A) : Table L (Fin n) :=
  fun k r t => M.rel k r (x ∘ t)

def Here (M : World L A) (x : Fin n → A) : Prop := ∀ i, M.dom (x i)

structure Induced (M N : World L A) : Prop where
  dom : ∀ a, M.dom a → N.dom a
  agree : ∀ {n} (x : Fin n → A), M.Here x → M.onTuple x = N.onTuple x

variable {M N U : World L A}

theorem Induced.here (h : M.Induced N) {x : Fin n → A} (hx : M.Here x) :
    N.Here x := fun i => h.dom _ (hx i)

theorem Induced.atom (h : M.Induced N) (x : Fin n → A) (hx : M.Here x) (r : L n) :
    M.rel n r x = N.rel n r x :=
  congrFun (congrFun (congrFun (h.agree x hx) n) r) id

theorem Induced.trans (h : M.Induced N) (k : N.Induced U) : M.Induced U :=
  ⟨fun a ha => k.dom a (h.dom a ha),
    fun x hx => (h.agree x hx).trans (k.agree x (h.here hx))⟩

def union (F : ℕ → World L A) : World L A where
  dom a := ∃ j, (F j).dom a
  rel k r x := ∃ j, (F j).Here x ∧ (F j).rel k r x

variable {F : ℕ → World L A}

theorem into_union (inc : ∀ i j, i ≤ j → (F i).Induced (F j)) (i : ℕ) :
    (F i).Induced (union F) := by
  refine ⟨fun _ ha => ⟨i,ha⟩, ?_⟩
  intro n x hx
  funext k r t
  have here : (F i).Here (x ∘ t) := fun a => hx (t a)
  apply propext
  constructor
  · exact fun h => ⟨i,here,h⟩
  · rintro ⟨j,hj,h⟩
    exact Eq.mp (((inc j (max i j) (Nat.le_max_right _ _)).atom _ hj r).trans
      ((inc i (max i j) (Nat.le_max_left _ _)).atom _ here r).symm) h

private theorem tuple_bound (f : Fin n → ℕ) : ∃ j, ∀ a, f a ≤ j := by
  induction n with
  | zero => exact ⟨0, fun a => a.elim0⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := ih (fun a => f a.succ)
    refine ⟨max (f 0) j, ?_⟩
    intro a
    cases a using Fin.cases with
    | zero => exact Nat.le_max_left _ _
    | succ b => exact Nat.le_trans (hj b) (Nat.le_max_right _ _)

theorem eventually_here (inc : ∀ i j, i ≤ j → (F i).Induced (F j))
    {x : Fin n → A} (hx : (union F).Here x) :
    ∃ b, ∀ j, b ≤ j → (F j).Here x := by
  change ∀ i, ∃ k, (F k).dom (x i) at hx
  choose k hk using hx
  obtain ⟨b,hb⟩ := tuple_bound k
  exact ⟨b,fun j h i => (inc (k i) j (Nat.le_trans (hb i) h)).dom _ (hk i)⟩

end World

/-- The patterns and the finite witnesses to failure of closure. A witness
may involve extra points. The last argument locates the old points in it. -/
structure Catalogue (L : ℕ → Type u) where
  Shape : Type v
  size : Shape → ℕ
  diagram : ∀ p, Table L (Fin (size p))
  bad : ∀ p (m : ℕ), Table L (Fin m) → (Fin (size p) → Fin m) → Prop
  allowed : ∀ m, Table L (Fin m) → Prop

namespace Catalogue

variable (D : Catalogue.{u,v} L)

structure Closed (M : World L A) (p : D.Shape) (x : Fin (D.size p) → A) : Prop where
  here : M.Here x
  inj : Function.Injective x
  diagram : M.onTuple x = D.diagram p
  noBad : ∀ {m} (y : Fin m → A) (i : Fin (D.size p) → Fin m),
    M.Here y → Function.Injective y → y ∘ i = x → ¬ D.bad p m (M.onTuple y) i

def finiteWorld (q : D.Shape) : World L (Fin (D.size q)) :=
  ⟨fun _ => True, D.diagram q⟩

def Inclusion (p q : D.Shape) (i : Fin (D.size p) → Fin (D.size q)) : Prop :=
  D.Closed (D.finiteWorld q) p i

def Legal (M : World L A) : Prop :=
  ∀ {m} (x : Fin m → A), M.Here x → Function.Injective x → D.allowed m (M.onTuple x)

/-- Every finite selection of points has a finite closed enlargement. -/
def Cover (M : World L A) : Prop :=
  ∀ {m} (x : Fin m → A), M.Here x →
    ∃ (p : D.Shape) (y : Fin (D.size p) → A), D.Closed M p y ∧ ∀ i, ∃ j, y j = x i

structure Strong (M N : World L A) : Prop where
  sub : M.Induced N
  keep : ∀ {p x}, D.Closed M p x → D.Closed N p x

variable {D} {M N U : World L A} {p q : D.Shape}

theorem Strong.refl (D : Catalogue L) (M : World L A) : D.Strong M M :=
  ⟨⟨fun _ h => h,fun _ _ => rfl⟩,fun h => h⟩

theorem Strong.trans (h : D.Strong M N) (k : D.Strong N U) : D.Strong M U :=
  ⟨h.sub.trans k.sub,fun hx => k.keep (h.keep hx)⟩

/-- A closed copy in a union is already closed in every induced stage containing it. -/
theorem Closed.restrict {x : Fin (D.size p) → A} (h : D.Closed N p x)
    (sub : M.Induced N) (hx : M.Here x) : D.Closed M p x where
  here := hx
  inj := h.inj
  diagram := (sub.agree x hx).trans h.diagram
  noBad y i hy e eq := by
    rw [sub.agree y hy]
    exact h.noBad y i (sub.here hy) e eq

/-- An inclusion of copies in the ambient structure induces a genuine
closed inclusion of the two finite diagrams. -/
theorem Closed.inclusion {x : Fin (D.size p) → A} {y : Fin (D.size q) → A}
    (hx : D.Closed M p x) (hy : D.Closed M q y)
    (i : Fin (D.size p) → Fin (D.size q)) (eq : y ∘ i = x) : D.Inclusion p q i := by
  have matchD {k : ℕ} (t : Fin k → Fin (D.size q)) :
      (D.finiteWorld q).onTuple t = M.onTuple (y ∘ t) := by
    funext n r s
    exact congrFun (congrFun (congrFun hy.diagram.symm n) r) (t ∘ s)
  refine ⟨fun _ => trivial,?_,?_,?_⟩
  · intro a b h
    apply hx.inj
    rw [← eq]
    exact congrArg y h
  · rw [matchD,eq,hx.diagram]
  · intro k t j _ ht he
    rw [matchD]
    exact hx.noBad _ j (fun a => hy.here (t a)) (hy.inj.comp ht)
      (by rw [Function.comp_assoc,he,eq])

variable {F : ℕ → World L A}

theorem union_strong (inc : ∀ i j, i ≤ j → D.Strong (F i) (F j)) (i : ℕ) :
    D.Strong (F i) (World.union F) := by
  have sub := fun i j h => (inc i j h).sub
  have into := World.into_union sub
  refine ⟨into i, ?_⟩
  intro p x hx
  refine ⟨(into i).here hx.here, hx.inj,
    ((into i).agree x hx.here).symm.trans hx.diagram, ?_⟩
  intro m y t hy e eq
  obtain ⟨b,hb⟩ := World.eventually_here sub hy
  have h := (inc i (max i b) (Nat.le_max_left _ _)).keep hx
  have h' := hb (max i b) (Nat.le_max_right _ _)
  rw [← (into _).agree y h']
  exact h.noBad _ t h' e eq

theorem union_legal (inc : ∀ i j, i ≤ j → D.Strong (F i) (F j))
    (ok : ∀ i, D.Legal (F i)) : D.Legal (World.union F) := by
  intro m x hx e
  obtain ⟨b,hb⟩ := World.eventually_here (fun i j h => (inc i j h).sub) hx
  rw [← (union_strong inc b).sub.agree x (hb b (Nat.le_refl _))]
  exact ok b _ (hb b (Nat.le_refl _)) e

theorem union_cover (inc : ∀ i j, i ≤ j → D.Strong (F i) (F j))
    (ok : ∀ i, D.Cover (F i)) : D.Cover (World.union F) := by
  intro m x hx
  obtain ⟨b,hb⟩ := World.eventually_here (fun i j h => (inc i j h).sub) hx
  obtain ⟨p,y,hp,hy⟩ := ok b _ (hb b (Nat.le_refl _))
  exact ⟨p,y,(union_strong inc b).keep hp,hy⟩

variable (D)

/-- All requests are enumerated, including ones that have no copy yet. -/
abbrev Job (A : Type w) :=
  Σ p q : D.Shape, (Fin (D.size p) → Fin (D.size q)) × (Fin (D.size p) → A)

def Meets (M N : World L A) (j : D.Job A) : Prop :=
  D.Inclusion j.1 j.2.1 j.2.2.1 → D.Closed M j.1 j.2.2.2 →
    ∃ y, D.Closed N j.2.1 y ∧ y ∘ j.2.2.1 = j.2.2.2

def Extension (M : World L A) : Prop :=
  ∀ (p q : D.Shape) (i : Fin (D.size p) → Fin (D.size q)) (x : Fin (D.size p) → A),
    D.Inclusion p q i → D.Closed M p x → ∃ y, D.Closed M q y ∧ y ∘ i = x

/-- The amalgamation input for one finite extension over one stage.
The stage predicate can impose finiteness, or reserve fresh names for
future extensions of a countable starting configuration. -/
def Amalgamates (stage : World L A → Prop) : Prop :=
  ∀ M, stage M → ∀ p q i x, D.Inclusion p q i → D.Closed M p x →
    ∃ N, stage N ∧ D.Strong M N ∧ ∃ y, D.Closed N q y ∧ y ∘ i = x

variable {D}

theorem union_extension (inc : ∀ i j, i ≤ j → D.Strong (F i) (F j))
    (met : ∀ j : D.Job A, ∀ b : ℕ, ∃ k, b ≤ k ∧ D.Meets (F k) (F (k+1)) j) :
    D.Extension (World.union F) := by
  intro p q i x hi hx
  obtain ⟨b,hb⟩ := World.eventually_here (fun i j h => (inc i j h).sub) hx.here
  obtain ⟨k,hk,step⟩ := met ⟨p,q,i,x⟩ b
  obtain ⟨y,hy,eq⟩ := step hi (hx.restrict (union_strong inc k).sub (hb k hk))
  exact ⟨y,(union_strong inc _).keep hy,eq⟩

theorem schedule (J : Type*) [Countable J] :
    ∃ f : ℕ → Option J, ∀ j b, ∃ k, b ≤ k ∧ f k = some j := by
  obtain ⟨f,hf⟩ := exists_surjective_nat (Option J)
  refine ⟨fun k => f k.unpair.1, ?_⟩
  intro j b
  obtain ⟨i,hi⟩ := hf (some j)
  exact ⟨Nat.pair i b,Nat.right_le_pair _ _,by simpa only [Nat.unpair_pair] using hi⟩

theorem countable_extension [Countable A] [Countable D.Shape]
    {stage : World L A → Prop} (start : stage M) (ap : D.Amalgamates stage)
    (ok : ∀ N, stage N → D.Legal N ∧ D.Cover N) :
    ∃ N, Countable {a // N.dom a} ∧ D.Strong M N ∧
      D.Legal N ∧ D.Cover N ∧ D.Extension N := by
  let fin (n : ℕ) : Finite (Fin n) := ⟨Equiv.refl _⟩
  obtain ⟨f,hf⟩ := schedule (D.Job A)
  let State := {N // stage N}
  have step (k : ℕ) (s : State) : ∃ t : State, D.Strong s.val t.val ∧
      ∀ j, f k = some j → D.Meets s.val t.val j := by
    cases h : f k with
    | none => exact ⟨s,Strong.refl _ _,fun _ e => nomatch e⟩
    | some j =>
      have one : ∃ t : State, D.Strong s.val t.val ∧ D.Meets s.val t.val j := by
        by_cases need : D.Inclusion j.1 j.2.1 j.2.2.1 ∧ D.Closed s.val j.1 j.2.2.2
        · obtain ⟨N,hn,hs,hy⟩ := ap _ s.property _ _ _ _ need.1 need.2
          exact ⟨⟨N,hn⟩,hs,fun _ _ => hy⟩
        · exact ⟨s,Strong.refl _ _,fun hi hx => (need ⟨hi,hx⟩).elim⟩
      obtain ⟨t,ht,hm⟩ := one
      exact ⟨t,ht,fun j' e => (Option.some.inj e) ▸ hm⟩
  let Z : ℕ → State := Nat.rec ⟨M,start⟩ fun k s => (step k s).choose
  let F := fun k => (Z k).val
  have inc (i j : ℕ) (h : i ≤ j) : D.Strong (F i) (F j) := by
    induction h with
    | refl => exact Strong.refl _ _
    | @step k _ ih => exact ih.trans (step k (Z k)).choose_spec.1
  refine ⟨World.union F, inferInstance, union_strong inc 0,
    union_legal inc (fun i => (ok _ (Z i).property).1),
    union_cover inc (fun i => (ok _ (Z i).property).2),union_extension inc ?_⟩
  intro j b
  obtain ⟨k,hk,eq⟩ := hf j b
  exact ⟨k,hk,(step k (Z k)).choose_spec.2 j eq⟩

/-! ## Starting with amalgamation just on finite diagrams -/

variable (D)

/-- A finite stage with a named enumeration of its whole domain. -/
structure Lists (M : World L A) (p : D.Shape) (x : Fin (D.size p) → A) : Prop where
  inj : Function.Injective x
  dom : ∀ a, M.dom a ↔ ∃ i, x i = a
  diagram : M.onTuple x = D.diagram p

def FiniteStage (M : World L A) : Prop := ∃ p x, D.Lists M p x

/-- The finite hypotheses involve only the given configurations and their
closed inclusions. The amalgam is allowed to identify additional points. -/
structure FiniteAP : Prop where
  legal : ∀ p, D.Legal (D.finiteWorld p)
  refl : ∀ p, D.Inclusion p p id
  trans : ∀ {p q t i j}, D.Inclusion p q i → D.Inclusion q t j → D.Inclusion p t (j ∘ i)
  join : ∀ {p q r i j}, D.Inclusion p q i → D.Inclusion p r j →
    ∃ t f g, D.Inclusion q t f ∧ D.Inclusion r t g ∧ f ∘ i = g ∘ j

def renamed (p : D.Shape) (x : Fin (D.size p) → A) : World L A where
  dom a := ∃ i, x i = a
  rel k r t := ∃ f, x ∘ f = t ∧ D.diagram p k r f

variable {D} {x : Fin (D.size p) → A} {y : Fin (D.size q) → A}

theorem lists_renamed (hx : Function.Injective x) : D.Lists (D.renamed p x) p x := by
  refine ⟨hx,fun _ => Iff.rfl,?_⟩
  funext k r t
  apply propext
  constructor
  · rintro ⟨f,hf,ht⟩
    have h : f = t := funext fun a => hx (congrFun hf a)
    exact h ▸ ht
  · exact fun ht => ⟨t,rfl,ht⟩

theorem Lists.factor (h : D.Lists M p x) {t : Fin n → A} (ht : M.Here t) :
    ∃ i, x ∘ i = t := by
  choose i hi using fun j => (h.dom (t j)).mp (ht j)
  exact ⟨i,funext hi⟩

theorem Lists.onTuple (h : D.Lists M p x) (i : Fin n → Fin (D.size p)) :
    M.onTuple (x ∘ i) = (D.finiteWorld p).onTuple i := by
  funext k r t
  exact congrFun (congrFun (congrFun h.diagram k) r) (i ∘ t)

theorem Lists.push (h : D.Lists M p x) {i} (hi : D.Inclusion q p i) :
    D.Closed M q (x ∘ i) := by
  refine ⟨fun j => (h.dom _).mpr ⟨i j,rfl⟩, h.inj.comp hi.inj,
    (h.onTuple i).trans hi.diagram, ?_⟩
  intro k t f ht e eq
  obtain ⟨g,rfl⟩ := h.factor ht
  rw [h.onTuple g]
  apply hi.noBad g f (fun _ => trivial)
  · exact fun _ _ he => e (congrArg x he)
  · exact funext fun a => h.inj (congrFun eq a)

theorem Lists.closed (h : D.Lists M p x) (ap : D.FiniteAP) : D.Closed M p x :=
  h.push (ap.refl p)

theorem Lists.sound (h : D.Lists M p x) (ap : D.FiniteAP) : D.Legal M ∧ D.Cover M := by
  constructor
  · intro k t ht e
    obtain ⟨i,rfl⟩ := h.factor ht
    rw [h.onTuple i]
    exact ap.legal p i (fun _ => trivial) (fun _ _ he => e (congrArg x he))
  · intro k t ht
    exact ⟨p,x,h.closed ap,fun i => (h.dom _).mp (ht i)⟩

theorem Lists.strong (h : D.Lists M p x) (k : D.Lists N q y) (ap : D.FiniteAP)
    {i} (hi : D.Inclusion p q i) (eq : y ∘ i = x) : D.Strong M N := by
  subst x
  have copy := k.push hi
  constructor
  · constructor
    · intro a ha
      obtain ⟨j,rfl⟩ := (h.dom _).mp ha
      exact copy.here j
    · intro n t ht
      obtain ⟨j,rfl⟩ := h.factor ht
      funext l r s
      exact congrFun (congrFun (congrFun
        (h.diagram.trans copy.diagram.symm) l) r) (j ∘ s)
  · intro r t ht
    obtain ⟨j,rfl⟩ := h.factor ht.here
    exact k.push (ap.trans (ht.inclusion (h.closed ap) j rfl) hi)

/-- Give the points of an amalgam fresh names while fixing every old name,
including those outside the base of the extension request. -/
private theorem rename_over {x : Fin m → ℕ} {i : Fin m → Fin n}
    (hx : Function.Injective x) (hi : Function.Injective i) :
    ∃ y : Fin n → ℕ, Function.Injective y ∧ y ∘ i = x := by
  classical
  obtain ⟨b,hb⟩ := World.tuple_bound x
  let y (a : Fin n) := if h : ∃ j, i j = a then x h.choose else b + 1 + a.val
  have old (j : Fin m) : y (i j) = x j := by
    have h : ∃ k, i k = i j := ⟨j,rfl⟩
    exact (dite_eq_left h).trans (congrArg x (hi h.choose_spec))
  have fresh (a) (h : ¬ ∃ j, i j = a) : y a = b + 1 + a.val := dite_eq_right h
  refine ⟨y,?_,funext old⟩
  intro a c e
  by_cases ha : ∃ j, i j = a
  · obtain ⟨j,rfl⟩ := ha
    rw [old j] at e
    by_cases hc : ∃ k, i k = c
    · obtain ⟨k,rfl⟩ := hc
      rw [old k] at e
      exact congrArg i (hx e)
    · rw [fresh c hc] at e
      have := hb j
      omega
  · rw [fresh a ha] at e
    by_cases hc : ∃ k, i k = c
    · obtain ⟨k,rfl⟩ := hc
      rw [old k] at e
      have := hb k
      omega
    · rw [fresh c hc] at e
      exact Fin.ext (Nat.add_left_cancel e)

theorem FiniteAP.amalgamates (ap : D.FiniteAP) :
    D.Amalgamates (A := ℕ) D.FiniteStage := by
  rintro M ⟨r,z,hz⟩ p q i x hi hx
  obtain ⟨j,rfl⟩ := hz.factor hx.here
  obtain ⟨t,f,g,hf,hg,he⟩ := ap.join hi (hx.inclusion (hz.closed ap) j rfl)
  obtain ⟨w,hw,ew⟩ := rename_over hz.inj hg.inj
  have ht : D.Lists (D.renamed t w) t w := lists_renamed hw
  refine ⟨D.renamed t w,⟨t,w,ht⟩,hz.strong ht ap hg ew,w ∘ f,ht.push hf,?_⟩
  rw [Function.comp_assoc,he,← Function.comp_assoc,ew]

/-- A model with all the extension axioms over the fixed order follows
already from countability and amalgamation of the finite configurations.
It may be required to contain any prescribed initial finite diagram. -/
theorem FiniteAP.exists_model (ap : D.FiniteAP) [Countable D.Shape] (p : D.Shape) :
    ∃ M : World L ℕ, Countable {a // M.dom a} ∧ D.Legal M ∧ D.Cover M ∧
      D.Extension M ∧ ∃ x, D.Closed M p x := by
  let x : Fin (D.size p) → ℕ := Fin.val
  have h : D.Lists (D.renamed p x) p x := lists_renamed (fun _ _ he => Fin.ext he)
  have start : D.FiniteStage (D.renamed p x) := ⟨p,x,h⟩
  obtain ⟨M,hc,hs,hl,hf,he⟩ := countable_extension start ap.amalgamates
    (by rintro _ ⟨_,_,k⟩; exact k.sound ap)
  exact ⟨M,hc,hl,hf,he,x,hs.keep (h.closed ap)⟩

/-! ## Back-and-forth over an initial pair of closed copies -/

abbrev Carrier (M : World L A) := {a // M.dom a}

structure Match (D : Catalogue L) (M N : World L A) where
  shape : D.Shape
  left : Fin (D.size shape) → A
  right : Fin (D.size shape) → A
  l : D.Closed M shape left
  r : D.Closed N shape right

namespace Match

variable (T : D.Match M N)

def Pair (a : Carrier M) (b : Carrier N) : Prop :=
  ∃ i, T.left i = a.val ∧ T.right i = b.val

def Extends (S : D.Match M N) : Prop :=
  ∀ ⦃a b⦄, T.Pair a b → S.Pair a b

def Hit : Carrier M ⊕ Carrier N → Prop
  | .inl a => ∃ b, T.Pair a b
  | .inr b => ∃ a, T.Pair a b

theorem single {a : Carrier M} {b c : Carrier N} (h : T.Pair a b) (k : T.Pair a c) :
    b = c := by
  obtain ⟨i,hi,ei⟩ := h
  obtain ⟨j,hj,ej⟩ := k
  have e := T.l.inj (hi.trans hj.symm)
  exact Subtype.ext (ei.symm.trans ((congrArg T.right e).trans ej))

def swap : D.Match N M := ⟨T.shape,T.right,T.left,T.r,T.l⟩

theorem flip {a : Carrier M} {b : Carrier N} (h : T.Pair a b) : T.swap.Pair b a := by
  obtain ⟨i,hi,ei⟩ := h
  exact ⟨i,ei,hi⟩

theorem forth (mc : D.Cover M) (ne : D.Extension N) (a : Carrier M) :
    ∃ S, T.Extends S ∧ S.Hit (.inl a) := by
  let t : Fin (D.size T.shape + 1) → A := Fin.cons a.val T.left
  have here : M.Here t := by
    intro j
    cases j using Fin.cases with
    | zero => exact a.property
    | succ i => simpa only [t,Fin.cons_succ] using T.l.here i
  obtain ⟨q,z,hz,h⟩ := mc t here
  obtain ⟨k,hk⟩ := h 0
  have factor : ∀ i, ∃ j, z j = T.left i := fun i => by
    simpa only [t, Fin.cons_succ] using h i.succ
  choose i hi using factor
  obtain ⟨w,hw,ew⟩ := ne _ _ _ _ (T.l.inclusion hz i (funext hi)) T.r
  refine ⟨⟨q,z,w,hz,hw⟩, ?_, ⟨w k, hw.here k⟩, k, hk, rfl⟩
  rintro u v ⟨j,hu,hv⟩
  exact ⟨i j,(hi j).trans hu,(congrFun ew j).trans hv⟩

theorem move (mc : D.Cover M) (me : D.Extension M) (nc : D.Cover N) (ne : D.Extension N)
    (task : Option (Carrier M ⊕ Carrier N)) :
    ∃ S, T.Extends S ∧ ∀ j, task = some j → S.Hit j := by
  cases task with
  | none => exact ⟨T,fun _ _ h => h,fun _ e => nomatch e⟩
  | some j =>
    have step : ∃ S, T.Extends S ∧ S.Hit j := by
      cases j with
      | inl a => exact T.forth mc ne a
      | inr b =>
        obtain ⟨U,hu,a,ha⟩ := T.swap.forth nc me b
        exact ⟨U.swap, fun _ _ h => U.flip (hu (T.flip h)),a,U.flip ha⟩
    obtain ⟨S,h,g⟩ := step
    exact ⟨S,h,fun _ e => (Option.some.inj e) ▸ g⟩

theorem agree {k : ℕ} (r : L k) {a : Fin k → Carrier M} {b : Fin k → Carrier N}
    (h : ∀ i, T.Pair (a i) (b i)) :
    M.rel k r (Subtype.val ∘ a) = N.rel k r (Subtype.val ∘ b) := by
  choose t ht using h
  have hl : Subtype.val ∘ a = T.left ∘ t := funext fun i => (ht i).1.symm
  have hr : Subtype.val ∘ b = T.right ∘ t := funext fun i => (ht i).2.symm
  rw [hl,hr]
  exact congrFun (congrFun (congrFun (T.l.diagram.trans T.r.diagram.symm) k) r) t

/-- Uniqueness over any initial matching pair of closed copies. Taking
the initial shape to be an empty-labelled path gives path conjugacy. -/
theorem isomorphism [Countable A] (mc : D.Cover M) (me : D.Extension M)
    (nc : D.Cover N) (ne : D.Extension N) :
    ∃ e : Carrier M ≃ Carrier N, (∀ a b, T.Pair a b → e a = b) ∧
      ∀ k (r : L k) (a : Fin k → Carrier M),
        M.rel k r (Subtype.val ∘ a) ↔ N.rel k r (Subtype.val ∘ e ∘ a) := by
  obtain ⟨f,hf⟩ := schedule (Carrier M ⊕ Carrier N)
  let step (i : ℕ) (S : D.Match M N) := S.move mc me nc ne (f i)
  let F : ℕ → D.Match M N := Nat.rec T fun i S => (step i S).choose
  have inc (i j : ℕ) (h : i ≤ j) : (F i).Extends (F j) := by
    induction h with
    | refl => exact fun _ _ h => h
    | @step j _ ih => exact fun _ _ he => (step j (F j)).choose_spec.1 (ih he)
  have hits (j) : ∃ k, (F k).Hit j := by
    obtain ⟨k,_,hk⟩ := hf j 0
    exact ⟨k+1,(step k (F k)).choose_spec.2 j hk⟩
  have left (a : Carrier M) : ∃ b, ∃ i, (F i).Pair a b := by
    obtain ⟨i,b,h⟩ := hits (.inl a)
    exact ⟨b,i,h⟩
  have right (b : Carrier N) : ∃ a, ∃ i, (F i).Pair a b := by
    obtain ⟨i,a,h⟩ := hits (.inr b)
    exact ⟨a,i,h⟩
  choose fwd k hk using left
  choose rev l hl using right
  have forward (i a b) (h : (F i).Pair a b) : fwd a = b :=
    (F (max (k a) i)).single (inc _ _ (Nat.le_max_left _ _) (hk a))
      (inc _ _ (Nat.le_max_right _ _) h)
  have backward (i a b) (h : (F i).Pair a b) : rev b = a := by
    let U := F (max (l b) i)
    exact U.swap.single (U.flip (inc _ _ (Nat.le_max_left _ _) (hl b)))
      (U.flip (inc _ _ (Nat.le_max_right _ _) h))
  let e : Carrier M ≃ Carrier N := ⟨fwd,rev,
    fun a => backward _ _ _ (hk a), fun b => forward _ _ _ (hl b)⟩
  refine ⟨e,forward 0,?_⟩
  intro m r a
  obtain ⟨s,hs⟩ := World.tuple_bound (k ∘ a)
  exact Iff.of_eq ((F s).agree r (a := a) (b := e ∘ a) fun i =>
    inc _ _ (hs i) (hk (a i)))

end Match

/-! ## Restriction to a prefix of the language

Keep just the shapes in the prefix. A closed copy in the prefix has to
be closed in the full structure. Conversely the copies of these shapes
have to lie in the prefix. No extension property for the reduct is assumed.
-/

def restrict (D : Catalogue L) (keep : D.Shape → Prop) : Catalogue L where
  Shape := {p // keep p}
  size p := D.size p.val
  diagram p := D.diagram p.val
  bad p := D.bad p.val
  allowed := D.allowed

theorem closed_restrict {keep : D.Shape → Prop} {r : (D.restrict keep).Shape}
    {z : Fin ((D.restrict keep).size r) → A} :
    (D.restrict keep).Closed M r z ↔ D.Closed M r.val z := by
  constructor <;> intro h <;> exact ⟨h.here,h.inj,h.diagram,h.noBad⟩

theorem Extension.prefix {keep : D.Shape → Prop} (h : D.Extension M)
    (sub : N.Induced M)
    (up : ∀ p x, keep p → D.Closed N p x → D.Closed M p x)
    (down : ∀ p x, keep p → D.Closed M p x → N.Here x) :
    (D.restrict keep).Extension N := by
  intro p q i x hi hx
  have incl : D.Inclusion p.val q.val i :=
    ⟨hi.here,hi.inj,hi.diagram,hi.noBad⟩
  obtain ⟨y,hy,eq⟩ := h _ _ _ _ incl (up _ x p.property (closed_restrict.mp hx))
  exact ⟨y,closed_restrict.mpr (hy.restrict sub (down _ y q.property hy)),eq⟩

end Catalogue
end Transfer.Generic

#print axioms Transfer.Generic.Catalogue.countable_extension
#print axioms Transfer.Generic.Catalogue.FiniteAP.exists_model
#print axioms Transfer.Generic.Catalogue.Match.isomorphism
#print axioms Transfer.Generic.Catalogue.Extension.prefix
