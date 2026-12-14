/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.RowPresentation
import Transfer.Assembly

/-!
# Isomorphisms and finite reducts of numbered expansions

The statement applies to any two encodings by sorted carriers, allowing
different numberings or different unused parts. The only data about the
representative relations needed are the corresponding base maps.
-/

namespace Transfer.Rows

open Concrete Recovery

variable {B D : Base} {m : ℕ}

def Base.Iso.restrict (e : B.Iso D) (m : ℕ) : Prefix B D m where
  order := e.order
  constants i _ := e.constants i
  labels n _ := e.labels n
  comm n _ := e.comm n

namespace Representatives

/-- Preservation of just the relations involving representatives, with
all indices restricted to the chosen prefix. -/
structure Initial (R : Representatives B) (S : Representatives D)
    (e : Prefix B D m) (f : ∀ n, n+1 ≤ m → R.R n ≃ S.R n) : Prop where
  owner : ∀ n h a, e.labels (n+1) h (R.owner n a) = S.owner n (f n h a)
  count : ∀ n h k d v, R.count n k d v ↔ S.count n k d (f n h ∘ v)
  block : ∀ n h k b v, R.block n k b v ↔ S.block n k b (f n h ∘ v)
  deadline : ∀ n h k v t, R.deadline n k v t ↔ S.deadline n k (f n h ∘ v) (e.order t)
  edge : ∀ n (h : n+2 ≤ m) u a b, R.edge n u a b ↔
    S.edge n (e.labels (n+2) h u) (f n (Nat.le_of_succ_le h) a) (f (n+1) h b)

/-- An order and tree isomorphism extends to the representatives. -/
def Lifts (R : Representatives B) (S : Representatives D) (e : B.Iso D) : Prop :=
  ∃ f : ∀ n, R.R n ≃ S.R n, ∀ m, R.Initial S (e.restrict m) (fun n _ => f n)

end Representatives

def Expansion.Over.restrict {P : Expansion B} {Q : Expansion D}
    {e : B.Iso D} {g : ∀ i, P.A i ≃ Q.A i} (w : P.Over Q e g) (m : ℕ) :
    P.Initial Q (e.restrict m) where
  f n _ := g n
  metric n _ := w.metric n
  labels n _ := w.labels n
  balls n _ := w.balls n
  links n _ := w.links n

namespace Presentation

variable {P : Presentation B} {Q : Presentation D}
  {M N : Model}

/-- Identifications with the carriers of a possibly already existing
typed model. We will only use them at the indicated sorts. -/
structure Encoding (P : Presentation B) (M : Model) where
  atSort : ∀ s : SortId, P.carrier s ≃ signature.Carrier M s
  graph : ∀ (s : Symbol) (v : P.Tuple s), atom M s (fun j => (atSort (s.sorts j) (v j)).val) ↔ P.table s v

noncomputable def encoding (P : Presentation B) {J : Type} (e : P.Numbering J) :
    P.Encoding (P.model e) where
  atSort := P.data.identification e
  graph := P.graph e

variable {e : Prefix B D m} (f : ∀ n, n+1 ≤ m → P.reps.R n ≃ Q.reps.R n)
  (L : P.row.Initial Q.row e)

def atLevel : ∀ s : SortId, s.height ≤ m → P.carrier s ≃ Q.carrier s
  | .value, _ => e.order.toEquiv
  | .node n, h => e.labels n h
  | .rep n, h => f n h
  | .row n, h => L.f (n+1) h

theorem points (n) (hn : n ≤ m) (hb : (ball n).height ≤ m) (a : P.row.A n) :
    atLevel f L (ball n) hb (P.point n a) = Q.point n (L.f n hn a) := by
  cases n with
  | zero => exact (D.single _).symm
  | succ n => rfl

theorem natural {a b : SortId} (eq : a = b)
    (ha : a.height ≤ m) (hb : b.height ≤ m) (x : P.carrier a) :
    Q.retype eq (atLevel f L a ha x) = atLevel f L b hb (P.retype eq x) := by
  cases eq
  rfl

def onTuple (s : Symbol) (h : s.level ≤ m) (z : P.Tuple s) : Q.Tuple s :=
  fun j => atLevel f L _ ((s.covers j).trans h) (z j)

theorem preserves (hf : P.reps.Initial Q.reps e f) (s : Symbol) (h : s.level ≤ m) (z : P.Tuple s) :
    P.table s z ↔ Q.table s (onTuple f L s h z) := by
  cases s with
  | lt =>
    have eq (a b : B.I) : a < b ↔ e.order a < e.order b := e.order.lt_iff_lt.symm
    exact eq (z (0 : Fin 2)) (z (1 : Fin 2))
  | threshold n =>
    change z (0 : Fin 1) = B.t n ↔ e.order (z (0 : Fin 1)) = D.t n
    rw [← e.constants n h]
    exact e.order.injective.eq_iff.symm
  | parent n =>
    change n+1 ≤ m at h
    change B.parent n (z (0 : Fin 2)) = z (1 : Fin 2) ↔
      D.parent n (e.labels (n+1) h (z (0 : Fin 2))) =
        e.labels n (Nat.le_of_succ_le h) (z (1 : Fin 2))
    erw [← e.comm n h]
    exact (e.labels n (Nat.le_of_succ_le h)).injective.eq_iff.symm
  | owner n =>
    change n+1 ≤ m at h
    change P.reps.owner n (z (0 : Fin 2)) = z (1 : Fin 2) ↔
      Q.reps.owner n (f n h (z (0 : Fin 2))) = e.labels (n+1) h (z (1 : Fin 2))
    erw [← hf.owner n h]
    exact (e.labels (n+1) h).injective.eq_iff.symm
  | count n k d => exact hf.count n h k d z
  | block n k b => exact hf.block n h k b z
  | edge n => exact hf.edge n h (z (0 : Fin 3)) (z (1 : Fin 3)) (z (2 : Fin 3))
  | deadline n k =>
    let v := onTuple f L (.deadline n k) h z
    have av : Q.args v = f n h ∘ (P.args z) := by
      funext j
      exact natural f L (arg_rep n k j) (((Symbol.deadline n k).covers j.castSucc).trans h)
        h (z j.castSucc)
    have tv : Q.time v = e.order (P.time z) :=
      natural f L (arg_last n k) (((Symbol.deadline n k).covers (Fin.last (k+1))).trans h)
        (Nat.zero_le _) (z (Fin.last (k+1)))
    change P.reps.deadline n k (P.args z) (P.time z) ↔ Q.reps.deadline n k (Q.args v) (Q.time v)
    rw [av,tv]
    exact hf.deadline n h k _ _
  | proj n =>
    change n+1 ≤ m at h
    have hb : (ball n).height ≤ m := ((Symbol.proj n).covers (1 : Fin 2)).trans h
    let a := z (0 : Fin 2)
    let b := z (1 : Fin 2)
    have link : atLevel f L (ball n) hb (P.point n (P.row.tower.p n a)) =
        Q.point n (Q.row.tower.p n (L.f (n+1) h a)) :=
      (points f L n (Nat.le_of_succ_le h) hb _).trans (congrArg (Q.point n) (L.links n h a))
    change P.point n (P.row.tower.p n a) = b ↔
      Q.point n (Q.row.tower.p n (L.f (n+1) h a)) = atLevel f L (ball n) hb b
    rw [← link]
    exact (atLevel f L (ball n) hb).injective.eq_iff.symm
  | lab n =>
    change n+1 ≤ m at h
    change P.row.tower.lab (n+1) (z (0 : Fin 2)) = z (1 : Fin 2) ↔
      Q.row.tower.lab (n+1) (L.f (n+1) h (z (0 : Fin 2))) =
        e.labels (n+1) h (z (1 : Fin 2))
    erw [← L.labels (n+1) h]
    exact (e.labels (n+1) h).injective.eq_iff.symm
  | sim n =>
    change n+1 ≤ m at h
    let t : B.I := z (2 : Fin 3)
    let a : P.row.A (n+1) := z (0 : Fin 3)
    let b : P.row.A (n+1) := z (1 : Fin 3)
    change (P.row.tower.U (n+1)).v a b = ↑t ↔
      (Q.row.tower.U (n+1)).v (L.f (n+1) h a) (L.f (n+1) h b) = e.order.withTopCongr (↑t)
    rw [← L.metric]
    exact e.order.withTopCongr.injective.eq_iff.symm
  | mark n => exact L.balls (n+1) h (z (0 : Fin 1))

namespace Encoding

variable (p : P.Encoding M) (q : Q.Encoding N) {cut : signature.Idx → Prop}

def fibres (g : ∀ i : SortId, cut i → P.carrier i ≃ Q.carrier i) :
    signature.Fibres M N cut :=
  fun i h => (p.atSort i).symm.trans ((g i h).trans (q.atSort i))

theorem symbol (g : ∀ i : SortId, cut i → P.carrier i ≃ Q.carrier i)
    (s : Symbol) (ok : ∀ j, cut (s.sorts j))
    (rel : ∀ v, P.table s v ↔ Q.table s (fun j => g _ (ok j) (v j))) :
    Sorted.Signature.Respects (p.fibres q g) ⟨s,rfl⟩ ok := by
  intro x
  let v : P.Tuple s := fun j => (p.atSort _).symm (x j)
  have h : (fun j => (x j).val) = fun j => (p.atSort _ (v j)).val :=
    funext fun j => congrArg Subtype.val ((p.atSort _).apply_symm_apply (x j)).symm
  rw [h]
  exact (p.graph s v).trans ((rel v).trans (q.graph s _).symm)

theorem finite (p : P.Encoding M) (q : Q.Encoding N)
    (w : P.reps.Initial Q.reps e f) (l : P.row.Initial Q.row e) :
    signature.Prefix M N m := by
  refine ⟨p.fibres q (atLevel f l),?_⟩
  rintro _ ⟨s,rfl⟩ h
  exact p.symbol q (atLevel f l) s (fun j => (s.covers j).trans h)
    (preserves f l w s h)

/-- Given just a finite base map aligning two last marked labels, the
isomorphism theorem for the marked balls supplies the remaining maps. -/
theorem of_centers (p : P.Encoding M) (q : Q.Encoding N)
    (w : P.reps.Initial Q.reps e f)
    (a : P.row.A m) (b : Q.row.A m) (ha : P.row.marking.C m a) (hb : Q.row.marking.C m b)
    (lab : e.labels m le_rfl (P.row.tower.lab m a) = Q.row.tower.lab m b) :
    signature.Prefix M N m := by
  obtain ⟨l,_⟩ := P.row.finite_lift Q.row e a b ha hb lab
  exact finite f p q w l

theorem of_homogeneous (p : P.Encoding M) (q : Q.Encoding N) (m : ℕ)
    (base : ∀ o : B.I ≃o D.I, (∀ i, i < m → o (B.t i) = D.t i) →
      ∀ x : B.X m, ∀ y : D.X m, ∃ e : Prefix B D m, ∃ f,
        P.reps.Initial Q.reps e f ∧ e.order = o ∧ e.labels m le_rfl x = y) :
    signature.Prefix M N m := by
  let allowed (e : Prefix B D m) := ∃ f, P.reps.Initial Q.reps e f
  have hom (o : B.I ≃o D.I) (c : ∀ i, i < m → o (B.t i) = D.t i) (x : B.X m) (y : D.X m) :
      ∃ e, allowed e ∧ e.order = o ∧ e.labels m le_rfl x = y := by
    obtain ⟨e,g,h,b,t⟩ := base o c x y
    exact ⟨e,⟨g,h⟩,b,t⟩
  obtain ⟨e,⟨g,h⟩,⟨l⟩⟩ := P.row.finite Q.row m allowed hom
  exact finite g p q h l

/-- Sorting the points removes the unused summand from the comparison. -/
theorem equivalent (p : P.Encoding M) (q : Q.Encoding N) {e : B.Iso D}
    (hw : P.reps.Lifts Q.reps e) (hl : P.row.Lifts Q.row e) :
    signature.Equivalent M N := by
  obtain ⟨g,hg⟩ := hw
  obtain ⟨a,ha⟩ := hl
  let F := fun (i : SortId) (_ : True) =>
    atLevel (fun n _ => g n) (ha.restrict i.height) i le_rfl
  refine ⟨p.fibres q (cut := fun _ => True) F,?_⟩
  rintro _ ⟨s,rfl⟩
  refine p.symbol q F s (fun _ => trivial) ?_
  intro z
  have congruence (i : SortId) (h : i.height ≤ s.level) :
      F i trivial = atLevel (fun n _ => g n) (ha.restrict s.level) i h := by
    cases i <;> rfl
  have eq : (fun j => F (s.sorts j) trivial (z j)) =
      onTuple (fun n _ => g n) (ha.restrict s.level) s le_rfl z := by
    funext j
    exact congrArg (fun d => d (z j)) (congruence _ (s.covers j))
  rw [eq]
  exact preserves _ _ (hg s.level) s le_rfl z

/-- Over cofinal represented paths it suffices to give a base map carrying
the recovered labels to their counterparts. -/
theorem of_path (p : P.Encoding M) (q : Q.Encoding N)
    (hp : P.row.Good) (hq : Q.row.Good) (e : B.Iso D)
    (base : P.reps.Lifts Q.reps e)
    (paths : ∀ n, e.labels n (P.row.path hp n) = Q.row.path hq n) :
    signature.Equivalent M N :=
  p.equivalent q base ((P.row.lifts_good_iff Q.row e hp hq).mpr paths)

end Encoding
end Presentation
end Transfer.Rows

#print axioms Transfer.Rows.Presentation.Encoding.of_path
#print axioms Transfer.Rows.Presentation.Encoding.of_homogeneous

