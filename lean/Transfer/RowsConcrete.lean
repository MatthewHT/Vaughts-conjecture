/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Rows
import Transfer.OrderTheory
import Mathlib.Data.Fintype.Card

/-!
# Semantics of the relations for the marked row

The finite similarity relation has no value on the diagonal. We use a
top element internally. At level zero the point sort is the root sort.
All statements allow arbitrary bijective numberings of the carriers.
-/
namespace Transfer.Rows

open Recovery Concrete Audit.Balls

variable {B : Base} {M : Model} {A : ℕ → Type}

/-- Coordinates on the sorts of a typed presentation. Only the
order and tree are already interpreted. -/
structure Coordinates (M : Model) (B : Base) (A : ℕ → Type) where
  typed : signature.Typed M
  i : B.I → ℕ
  x : ∀ n, B.X n → ℕ
  a : ∀ n, A n → ℕ
  injI : Function.Injective i
  injX : ∀ n, Function.Injective (x n)
  injA : ∀ n, Function.Injective (a n)
  ranI : ∀ z, mem M .value z ↔ ∃ t, i t = z
  ranX : ∀ n z, mem M (.node n) z ↔ ∃ t, x n t = z
  ranA : ∀ n z, mem M (ball n) z ↔ ∃ t, a n t = z
  order : ∀ t s, lt M (i t) (i s) ↔ t < s
  constants : ∀ n z, threshold M n z ↔ z = i (B.t n)
  tree : ∀ n u v, parent M n (x (n+1) u) (x n v) ↔ B.parent n u = v

namespace Coordinates
variable (C : Coordinates M B A)

theorem mi (t) : mem M .value (C.i t) := (C.ranI _).mpr ⟨t,rfl⟩
theorem mx (n u) : mem M (.node n) (C.x n u) := (C.ranX n _).mpr ⟨u,rfl⟩
theorem ma (n u) : mem M (ball n) (C.a n u) := (C.ranA n _).mpr ⟨u,rfl⟩

theorem root (r : A 0) (u : B.X 0) : C.a 0 r = C.x 0 u := by
  obtain ⟨v,e⟩ := (C.ranX 0 _).mp (C.ma 0 r)
  rw [← e,(B.single v).symm,B.single u]

include C in
theorem trivial (r s : A 0) : r = s :=
  C.injA 0 ((C.root r B.root).trans (C.root s B.root).symm)

theorem projection {n a b} (h : proj M n a b) :
    (∃ y, C.a (n+1) y = a) ∧ ∃ x, C.a n x = b :=
  ⟨(C.ranA _ _).mp (C.typed.support (n := 2) ⟨.proj n,rfl⟩ ![a,b] h 0),
    (C.ranA _ _).mp (C.typed.support (n := 2) ⟨.proj n,rfl⟩ ![a,b] h 1)⟩

theorem label {n a u} (h : lab M n a u) : ∃ x, C.x (n+1) x = u :=
  (C.ranX _ _).mp (C.typed.support (n := 2) ⟨.lab n,rfl⟩ ![a,u] h 1)

theorem value {n a b t} (h : sim M n a b t) : ∃ s, C.i s = t :=
  (C.ranI _).mp (C.typed.support (n := 3) ⟨.sim n,rfl⟩ ![a,b,t] h 2)

def Graph (n : ℕ) (v : A (n+1) → A (n+1) → WithTop B.I) :=
  ∀ a b t, sim M n (C.a (n+1) a) (C.a (n+1) b) (C.i t) ↔ v a b = ↑t

theorem balls {n} {v : A (n+1) → A (n+1) → WithTop B.I}
    (g : C.Graph n v) (diag : ∀ a, v a a = ⊤) (off : ∀ {a b}, a ≠ b → v a b < ⊤)
    (a b t) :
    (closed M n (C.a (n+1) a) (C.a (n+1) b) (C.i t) ↔ ↑t ≤ v a b) ∧
    (opened M n (C.a (n+1) a) (C.a (n+1) b) (C.i t) ↔ ↑t < v a b) := by
  constructor
  · constructor
    · rintro (e|⟨s,hs,l⟩)
      · rw [C.injA _ e,diag]; exact le_top
      · obtain ⟨r,rfl⟩ := C.value hs
        rw [(g _ _ _).mp hs]
        exact WithTop.coe_le_coe.mpr (not_lt.mp (mt (C.order _ _).mpr l))
    · intro h
      by_cases e : a = b
      · exact Or.inl (congrArg _ e)
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (off e).ne
      rw [← hs] at h
      exact Or.inr ⟨_,(g _ _ s).mpr hs.symm,
        mt (C.order _ _).mp (not_lt.mpr (WithTop.coe_le_coe.mp h))⟩
  · constructor
    · rintro (e|⟨s,hs,l⟩)
      · rw [C.injA _ e,diag]; exact WithTop.coe_lt_top _
      · obtain ⟨r,rfl⟩ := C.value hs
        rw [(g _ _ _).mp hs]
        exact WithTop.coe_lt_coe.mpr ((C.order _ _).mp l)
    · intro h
      by_cases e : a = b
      · exact Or.inl (congrArg _ e)
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp (off e).ne
      rw [← hs] at h
      exact Or.inr ⟨_,(g _ _ s).mpr hs.symm,(C.order _ _).mpr (WithTop.coe_lt_coe.mp h)⟩

theorem metric (n : ℕ) (h : Ultrametric M n) :
    ∃ U : Ultra (A (n+1)) (⊤ : WithTop B.I), C.Graph n U.v := by
  classical
  obtain ⟨tot,sym,uniq,via⟩ := h
  have find (a b : A (n+1)) (ne : a ≠ b) :
      ∃ t, sim M n (C.a (n+1) a) (C.a (n+1) b) (C.i t) := by
    obtain ⟨t,ht⟩ := tot _ _ (C.ma _ a) (C.ma _ b) (fun e => ne (C.injA _ e))
    obtain ⟨s,rfl⟩ := C.value ht
    exact ⟨s,ht⟩
  let v (a b : A (n+1)) : WithTop B.I := if e : a = b then ⊤ else ↑(find a b e).choose
  have diag (a) : v a a = ⊤ := dite_eq_left rfl
  have off {a b} (e : a ≠ b) : v a b < ⊤ := by
    rw [show v a b = ↑(find a b e).choose from dite_eq_right e]
    exact WithTop.coe_lt_top _
  have graph : C.Graph n v := by
    intro a b t
    by_cases e : a = b
    · subst b
      rw [diag]
      exact iff_of_false (fun s => (sym _ _ _ s).1 rfl) (WithTop.coe_lt_top t).ne'
    rw [show v a b = ↑(find a b e).choose from dite_eq_right e,WithTop.coe_eq_coe]
    exact ⟨fun h => C.injI (uniq _ _ _ _ (find _ _ e).choose_spec h),
      fun he => he ▸ (find _ _ e).choose_spec⟩
  have same (a b) : v a b = v b a := by
    by_cases e : a = b
    · rw [e]
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp (off e).ne
    exact ht.symm.trans ((graph _ _ t).mp (sym _ _ _ ((graph _ _ t).mpr ht.symm)).2).symm
  refine ⟨⟨v,same,diag,off,?_⟩,graph⟩
  intro a b c s ab bc
  by_cases h : s = ⊤
  · have e : a = b := by
      by_contra ne
      rw [h] at ab
      exact (off ne).not_ge ab
    rw [e]
    exact bc
  obtain ⟨t,rfl⟩ := WithTop.ne_top_iff_exists.mp h
  exact (C.balls graph diag off _ _ _).1.mp (via _ _ _ _ (C.mi t)
    ((C.balls graph diag off _ _ _).1.mpr ab) ((C.balls graph diag off _ _ _).1.mpr bc))

/-- Distinct finite approximants with pairwise disjoint open balls
permit avoidance of a list of previously chosen centers. -/
private theorem avoid {D : Type} {I : Type} [LinearOrder I] (U : Ultra D (⊤ : WithTop I))
    (H : D → Prop) (s : WithTop I)
    (many : ∀ k : ℕ, ∃ a : Fin k → D, (∀ i, H (a i)) ∧
      ∀ i j, i ≠ j → ¬s < U.v (a i) (a j)) (xs : List D) :
    ∃ b, H b ∧ ∀ z ∈ xs, U.v b z ≤ s := by
  classical
  obtain ⟨a,ha,pair⟩ := many (xs.length+1)
  by_contra fail
  have hit (i) : ∃ j : Fin xs.length, s < U.v (a i) (xs.get j) := by
    by_contra h
    apply fail
    refine ⟨a i,ha i,?_⟩
    intro z hz
    obtain ⟨j,rfl⟩ := List.get_of_mem hz
    exact not_lt.mp fun l => h ⟨j,l⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have h := hf i
    rw [e] at h
    apply pair i j ne
    exact U.strictVia h (by rw [U.sym]; exact hf j)
  have impossible := Fintype.card_le_of_injective f inj
  simp at impossible

/-- A semantic expansion has exactly the specified graphs on points,
including the cone of all finite values below the formal value ∞. -/
structure Interprets (S : Tower B.parent A (⊤ : WithTop B.I)) (F : Marking S B.prec) : Prop where
  projections : ∀ n a b, proj M n (C.a (n+1) a) (C.a n b) ↔ S.p n a = b
  labels : ∀ n a u, Concrete.labels M n (C.a n a) (C.x n u) ↔ S.lab n a = u
  metric : ∀ n, C.Graph n (S.U (n+1)).v
  marking : ∀ n a, marked M n (C.a n a) ↔ F.C n a

theorem maps (h : RowTheory M) :
    ∃ (p : ∀ n, A (n+1) → A n) (l : ∀ n, A n → B.X n),
      (∀ n a b, proj M n (C.a (n+1) a) (C.a n b) ↔ p n a = b) ∧
      (∀ n a u, labels M n (C.a n a) (C.x n u) ↔ l n a = u) := by
  have hp (n) (a : A (n+1)) : ∃ b, proj M n (C.a (n+1) a) (C.a n b) := by
    obtain ⟨b,hb⟩ := (h n).1.1 _ (C.ma _ a)
    obtain ⟨x,rfl⟩ := (C.projection hb).2
    exact ⟨x,hb⟩
  choose p ps using hp
  have hl (n) (a : A (n+1)) : ∃ b, lab M n (C.a (n+1) a) (C.x (n+1) b) := by
    obtain ⟨b,hb⟩ := (h n).1.2.2.2.1 _ (C.ma _ a)
    obtain ⟨x,rfl⟩ := C.label hb
    exact ⟨x,hb⟩
  choose l ls using hl
  let L : ∀ n, A n → B.X n
    | 0 => fun _ => B.root
    | n+1 => l n
  refine ⟨p,L,?_,?_⟩
  · exact fun n a b => ⟨fun hb => C.injA n ((h n).1.2.1 _ _ _ (ps n a) hb),
      fun e => e ▸ ps n a⟩
  · rintro (_|n) a u
    · exact iff_of_true (C.root a u) (B.single u)
    · exact ⟨fun hu => C.injX _ ((h n).1.2.2.2.2.1 _ _ _ (ls n a) hu),
        fun e => e ▸ ls n a⟩

theorem lower (U : ∀ n, Ultra (A n) (⊤ : WithTop B.I))
    (g : ∀ n, C.Graph n (U (n+1)).v) (n) (a b : A n) (t) :
    down M n (C.a n a) (C.a n b) (C.i t) ↔ ↑t ≤ (U n).v a b := by
  cases n with
  | zero =>
    rw [C.trivial a b,(U 0).diag]
    exact iff_of_true rfl le_top
  | succ n => exact (C.balls (g n) (U _).diag (U _).off a b t).1

theorem read_tower (h : RowTheory M) :
    ∃ S : Tower B.parent A (⊤ : WithTop B.I),
      (∀ n a b, proj M n (C.a (n+1) a) (C.a n b) ↔ S.p n a = b) ∧
      (∀ n a u, labels M n (C.a n a) (C.x n u) ↔ S.lab n a = u) ∧
      ∀ n, C.Graph n (S.U (n+1)).v := by
  obtain ⟨p,l,hp,hl⟩ := C.maps h
  obtain ⟨r,hr⟩ := C.typed.present (.node 0)
  obtain ⟨root,_⟩ := (C.ranA 0 r).mp hr
  choose V g using fun n => C.metric n (h n).2.1
  let U : ∀ n, Ultra (A n) (⊤ : WithTop B.I)
    | 0 => ⟨fun _ _ => ⊤,fun _ _ => rfl,fun _ => rfl,
        fun {a b} e => absurd (C.trivial a b) e,fun _ _ => le_top⟩
    | n+1 => V n
  have hg : ∀ n, C.Graph n (U (n+1)).v := g
  have pr (n) (a : A (n+1)) := (hp n a _).mpr rfl
  have la (n) (a : A n) := (hl n a _).mpr rfl
  have eq (n) (a b : A (n+1)) (t) := C.balls (hg n) (U _).diag (U _).off a b t
  refine ⟨⟨U,p,l,root,fun a => C.trivial a root,fun x => (B.single _).symm.trans (B.single x),
    ?_,?_,?_,?_,?_⟩,hp,hl,hg⟩
  · exact fun n a => (C.tree n _ _).mp ((h n).1.2.2.2.2.2 _ _ _ _
      (pr n a) (la (n+1) a) (la n _))
  · intro n d
    obtain ⟨a,ha⟩ := (h n).1.2.2.1 _ (C.ma n d)
    obtain ⟨x,rfl⟩ := (C.projection ha).1
    exact ⟨x,(hp _ _ _).mp ha⟩
  · intro n a b
    by_cases e : a = b
    · subst b
      rw [(U n).diag]
      exact le_top
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp ((U _).off e).ne
    rw [← ht]
    exact (C.lower U hg n _ _ _).mp ((h n).2.2.1.1 _ _ _ _ _ (pr n a) (pr n b)
      (C.mi t) ((eq n a b t).1.mpr ht.le))
  · intro n
    constructor
    · intro s a y hs le
      obtain ⟨t,rfl⟩ := WithTop.ne_top_iff_exists.mp hs.ne
      rw [(U n).sym] at le
      obtain ⟨b,hb,cl⟩ := (h n).2.2.1.2 _ _ _ _ (pr n a) (C.ma n y) (C.mi t)
        ((C.lower U hg n _ _ _).mpr le)
      obtain ⟨z,rfl⟩ := (C.projection hb).1
      exact ⟨z,(hp _ _ _).mp hb,by rw [(U (n+1)).sym]; exact (eq _ _ _ _).1.mp cl⟩
    · intro s hs a xs _
      obtain ⟨t,rfl⟩ := WithTop.ne_top_iff_exists.mp hs.ne
      let H := fun b => p n b = p n a ∧ ↑t ≤ (U (n+1)).v b a
      have many (k : ℕ) : ∃ b : Fin k → A (n+1), (∀ i, H (b i)) ∧
          ∀ i j, i ≠ j → ¬ ↑t < (U (n+1)).v (b i) (b j) := by
        obtain ⟨f,hf,sep⟩ := (h n).2.2.2.2.2 k _ _ _ (pr n a) (C.mi t)
        choose b hb using fun i => (C.projection (hf i).1).1
        refine ⟨b,fun i => ⟨(hp n _ _).mp (by rw [hb i]; exact (hf i).1),?_⟩,?_⟩
        · rw [(U (n+1)).sym]
          exact (eq _ _ _ _).1.mp (by rw [hb i]; exact (hf i).2)
        · intro i j ne lt
          apply sep _ _ ne
          rw [← hb i,← hb j]
          exact (eq n _ _ t).2.mpr lt
      obtain ⟨b,⟨p',v⟩,rest⟩ := avoid (U _) H ↑t many xs
      exact ⟨b,p',v,rest⟩
  · intro n d x parent s hs a ha
    subst d
    obtain ⟨t,rfl⟩ := WithTop.ne_top_iff_exists.mp hs.ne
    obtain ⟨b,hb,op,lab⟩ := (h n).2.2.2.1 _ _ _ _ _ (pr n a) (la n _)
      ((C.tree n _ _).mpr parent) (C.mi t)
    obtain ⟨z,rfl⟩ := (C.projection hb).1
    exact ⟨z,(hp _ _ _).mp hb,by rw [(U (n+1)).sym]; exact (eq _ _ _ _).2.mp op,
      (hl (n+1) _ _).mp lab⟩

theorem read (h : RowTheory M) :
    ∃ (S : Tower B.parent A (⊤ : WithTop B.I)) (F : Marking S B.prec), C.Interprets S F := by
  obtain ⟨S,hp,hl,g⟩ := C.read_tower h
  let markAt := fun n a => marked M n (C.a n a)
  refine ⟨S,⟨markAt,?_,?_⟩,hp,hl,g,fun _ _ => Iff.rfl⟩
  · rintro (_|n)
    · refine ⟨S.root,fun b => iff_of_true (C.ma 0 b) ?_⟩
      rw [S.trivial b,(S.U 0).diag]
      exact le_top
    · obtain ⟨a,t,ha,ht,all⟩ := (h n).2.2.2.2.1.1
      obtain ⟨c,rfl⟩ := (C.ranA (n+1) _).mp ha
      rw [(C.constants n t).mp ht] at all
      refine ⟨c,fun b => ?_⟩
      rw [(S.U _).sym]
      exact (all _ (C.ma (n+1) b)).trans
        (C.balls (g n) (S.U _).diag (S.U _).off c b (B.t n)).1
  · exact fun n a ha => (h n).2.2.2.2.1.2 _ _ ha ((hp n a _).mpr rfl)


/-- The finite avoidance clause gives each separate first-order
instance of the infinite splitting scheme. -/
private theorem separate {D E : Type} {I : Type} [LinearOrder I]
    {U : Ultra D (⊤ : WithTop I)} {W : Ultra E (⊤ : WithTop I)} {p : D → E}
    (F : Fibers U W p) (s : WithTop I) (hs : s < ⊤) (a : D) (k : ℕ) :
    ∃ f : Fin k → D, (∀ j, p (f j) = p a ∧ s ≤ U.v (f j) a) ∧
      ∀ j l, j ≠ l → ¬ s < U.v (f j) (f l) := by
  induction k with
  | zero => exact ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
  | succ k ih =>
    obtain ⟨f,hf,dist⟩ := ih
    obtain ⟨b,hb,hv,avoid⟩ := F.split hs a (List.ofFn f) (by
      intro z hz
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
      exact hf j)
    let g : Fin (k+1) → D := Fin.cons b f
    have sep (i : Fin k) : ¬ s < U.v b (f i) :=
      not_lt.mpr (avoid _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    refine ⟨g,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact ⟨hb,hv⟩
      | succ j => exact hf j
    · intro j l
      cases j using Fin.cases <;> cases l using Fin.cases
      · exact fun h => (h rfl).elim
      · exact fun _ => sep _
      · intro _
        rw [U.sym]
        exact sep _
      · exact fun ne => dist _ _ (fun e => ne (congrArg Fin.succ e))

variable {C} {S : Tower B.parent A (⊤ : WithTop B.I)} {F : Marking S B.prec}

namespace Interprets
variable (h : C.Interprets S F)

include h

theorem p_eq {n b} {a : A (n+1)} (e : proj M n (C.a (n+1) a) b) :
    b = C.a n (S.p n a) := by
  obtain ⟨d,rfl⟩ := (C.projection e).2
  rw [(h.projections n a d).mp e]

theorem l_eq {n u} {a : A n} (e : Concrete.labels M n (C.a n a) u) :
    u = C.x n (S.lab n a) := by
  cases n with
  | zero => exact (show C.a 0 a = u from e).symm.trans (C.root a _)
  | succ n =>
    obtain ⟨v,rfl⟩ := C.label (n := n) e
    rw [(h.labels (n+1) a v).mp e]

theorem pr (n) (a : A (n+1)) : proj M n (C.a (n+1) a) (C.a n (S.p n a)) :=
  (h.projections n a _).mpr rfl

theorem la (n) (a : A n) : Concrete.labels M n (C.a n a) (C.x n (S.lab n a)) :=
  (h.labels n a _).mpr rfl

theorem row_maps (n) : RowMaps M n := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨x,rfl⟩ := (C.ranA (n+1) _).mp ha
    exact ⟨_,h.pr n x⟩
  · intro a b c hb hc
    obtain ⟨x,rfl⟩ := (C.projection hb).1
    exact (h.p_eq hb).trans (h.p_eq hc).symm
  · intro b hb
    obtain ⟨y,rfl⟩ := (C.ranA n _).mp hb
    obtain ⟨x,hx⟩ := S.onto n y
    exact ⟨_,(h.projections n x y).mpr hx⟩
  · intro a ha
    obtain ⟨x,rfl⟩ := (C.ranA (n+1) _).mp ha
    exact ⟨_,h.la (n+1) x⟩
  · intro a u v hu hv
    obtain ⟨x,rfl⟩ := (C.ranA (n+1) a).mp
      (C.typed.support (n := 2) ⟨.lab n,rfl⟩ ![a,u] hu 0)
    exact (h.l_eq (n := n+1) (a := x) hu).trans (h.l_eq (n := n+1) (a := x) hv).symm
  · intro a b u v hp hu hv
    obtain ⟨x,rfl⟩ := (C.projection hp).1
    rw [h.p_eq hp] at hv
    rw [h.l_eq (n := n+1) (a := x) hu,h.l_eq hv]
    exact (C.tree n _ _).mpr (S.commute n x)

omit h in
private theorem arguments {n a b t} (simab : sim M n a b t) (C : Coordinates M B A) :
    (∃ x, C.a (n+1) x = a) ∧ (∃ y, C.a (n+1) y = b) ∧ (∃ u, C.i u = t) :=
  ⟨(C.ranA _ _).mp (C.typed.support (n := 3) ⟨.sim n,rfl⟩ ![a,b,t] simab 0),
    (C.ranA _ _).mp (C.typed.support (n := 3) ⟨.sim n,rfl⟩ ![a,b,t] simab 1),C.value simab⟩

theorem closed_iff (n) (a b : A (n+1)) (u : B.I) :
    closed M n (C.a (n+1) a) (C.a (n+1) b) (C.i u) ↔
      ↑u ≤ (S.U (n+1)).v a b :=
  (C.balls (h.metric n) (S.U _).diag (S.U _).off a b u).1

theorem opened_iff (n) (a b : A (n+1)) (u : B.I) :
    opened M n (C.a (n+1) a) (C.a (n+1) b) (C.i u) ↔
      ↑u < (S.U (n+1)).v a b :=
  (C.balls (h.metric n) (S.U _).diag (S.U _).off a b u).2

theorem ultra (n) : Ultrametric M n := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b ha hb ne
    obtain ⟨x,rfl⟩ := (C.ranA (n+1) _).mp ha
    obtain ⟨y,rfl⟩ := (C.ranA (n+1) _).mp hb
    have diff : x ≠ y := mt (congrArg _) ne
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp ((S.U (n+1)).off diff).ne
    exact ⟨_,(h.metric n x y t).mpr ht.symm⟩
  · intro a b t ht
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨s,rfl⟩⟩ := arguments ht C
    have e := (h.metric n x y s).mp ht
    constructor
    · intro eq
      rw [C.injA _ eq,(S.U _).diag] at e
      exact (WithTop.coe_lt_top _).ne' e
    · exact (h.metric n y x s).mpr (((S.U _).sym y x).trans e)
  · intro a b t s ht hs
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,⟨u,rfl⟩⟩ := arguments ht C
    obtain ⟨v,rfl⟩ := C.value hs
    exact congrArg C.i (WithTop.coe_eq_coe.mp
      (((h.metric n x y u).mp ht).symm.trans ((h.metric n x y v).mp hs)))
  · intro a b c t ht hab hbc
    by_cases ab : a = b
    · rwa [ab]
    by_cases bc : b = c
    · rwa [← bc]
    obtain ⟨s,hs,_⟩ := Or.resolve_left hab ab
    obtain ⟨r,hr,_⟩ := Or.resolve_left hbc bc
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩,_⟩ := arguments hs C
    obtain ⟨z,rfl⟩ := (arguments hr C).2.1
    obtain ⟨u,rfl⟩ := (C.ranI t).mp ht
    exact (h.closed_iff n x z u).mpr ((S.U _).via
      ((h.closed_iff n x y u).mp hab) ((h.closed_iff n y z u).mp hbc))

theorem projection (n) : Projection M n := by
  constructor
  · intro a b x y t hx hy ht cl
    obtain ⟨a,rfl⟩ := (C.projection hx).1
    obtain ⟨b,rfl⟩ := (C.projection hy).1
    obtain ⟨t,rfl⟩ := (C.ranI _).mp ht
    rw [h.p_eq hx,h.p_eq hy]
    exact (C.lower S.U h.metric n _ _ _).mpr
      (((h.closed_iff n a b t).mp cl).trans (S.proj n a b))
  · intro a x y t hx hy ht cl
    obtain ⟨a,rfl⟩ := (C.projection hx).1
    obtain ⟨b,rfl⟩ := (C.ranA n _).mp hy
    obtain ⟨t,rfl⟩ := (C.ranI _).mp ht
    rw [h.p_eq hx] at cl
    have eq := (C.lower S.U h.metric n _ _ _).mp cl
    rw [(S.U n).sym] at eq
    obtain ⟨z,hz,v⟩ := (S.fibers n).lift (WithTop.coe_lt_top t) eq
    rw [(S.U (n+1)).sym] at v
    exact ⟨_,(h.projections n z b).mpr hz,(h.closed_iff n _ _ _).mpr v⟩

theorem many (n k) : ManyBalls M n k := by
  intro a x t hx ht
  obtain ⟨a,rfl⟩ := (C.projection hx).1
  obtain ⟨t,rfl⟩ := (C.ranI _).mp ht
  rw [h.p_eq hx]
  obtain ⟨f,hf,pairs⟩ := separate (S.fibers n) ↑t (WithTop.coe_lt_top _) a k
  refine ⟨fun j => C.a (n+1) (f j),fun j =>
    ⟨(h.projections n _ _).mpr (hf j).1,(h.closed_iff n _ _ _).mpr ?_⟩,?_⟩
  · rw [(S.U _).sym]
    exact (hf j).2
  · exact fun j l ne => mt (h.opened_iff n _ _ _).mp (pairs j l ne)

theorem all_labels (n) : AllLabels M n := by
  intro a x u v t hx hv par ht
  obtain ⟨a,rfl⟩ := (C.projection hx).1
  obtain ⟨t,rfl⟩ := (C.ranI _).mp ht
  obtain ⟨u,rfl⟩ := (C.ranX (n+1) u).mp
    (C.typed.support (n := 2) ⟨.parent n,rfl⟩ ![u,v] par 0)
  rw [h.p_eq hx] at hv
  rw [h.l_eq hv] at par
  obtain ⟨b,hb,op,hl⟩ := S.dense n _ u ((C.tree n _ _).mp par)
    (WithTop.coe_lt_top t) a rfl
  rw [h.p_eq hx]
  rw [(S.U _).sym] at op
  exact ⟨_,(h.projections n _ _).mpr hb,(h.opened_iff n _ _ _).mpr op,
    (h.labels (n+1) _ _).mpr hl⟩

theorem one_ball (n) : OneBall M n := by
  constructor
  · obtain ⟨x,hx⟩ := F.ball (n+1)
    refine ⟨_,_,C.ma _ x,(C.constants n _).mpr rfl,?_⟩
    intro b hb
    obtain ⟨y,rfl⟩ := (C.ranA (n+1) _).mp hb
    exact (h.marking (n+1) y).trans ((hx y).trans
      ((by rw [(S.U _).sym] : B.prec (n+1) ≤ (S.U (n+1)).v y x ↔
        B.prec (n+1) ≤ (S.U (n+1)).v x y).trans (h.closed_iff n x y (B.t n)).symm))
  · intro a x ha hp
    obtain ⟨a,rfl⟩ := (C.projection hp).1
    rw [h.p_eq hp]
    exact (h.marking n _).mpr (F.projects n a ((h.marking (n+1) a).mp ha))

theorem valid : RowTheory M :=
  fun n => ⟨h.row_maps n,h.ultra n,h.projection n,h.all_labels n,h.one_ball n,h.many n⟩

end Interprets

theorem row_iff (C : Coordinates M B A) : RowTheory M ↔
    ∃ (S : Tower B.parent A (⊤ : WithTop B.I)) (F : Marking S B.prec), C.Interprets S F :=
  ⟨C.read,fun ⟨_,_,h⟩ => h.valid⟩

/-- The semantic countable row read directly on the input carriers.
The particular centers used for proofs do not affect its predicates. -/
noncomputable def expansion (C : Coordinates M B A) (h : RowTheory M) : Expansion B where
  A := A
  small n := (C.injA n).countable
  tower := (C.read h).choose
  marking := (C.read h).choose_spec.choose

theorem interpreted (C : Coordinates M B A) (h : RowTheory M) :
    C.Interprets (C.expansion h).tower (C.expansion h).marking :=
  (C.read h).choose_spec.choose_spec

end Coordinates
end Transfer.Rows

#print axioms Transfer.Rows.Coordinates.row_iff



namespace Transfer.Rows
open Recovery Concrete

variable {B D : Base} {M N : Model} {P : Expansion B} {Q : Expansion D}
  {C : Coordinates M B P.A} {E : Coordinates N D Q.A}

/-- Preservation of precisely the four relation symbols introduced
at the positive row level n+1. The similarity symbol sees only finite
values. The two adjacent point sorts and the label sort can all change. -/
structure PreservesAt {A Z : ℕ → Type} (C : Coordinates M B A) (E : Coordinates N D Z)
    (n : ℕ) (o : B.I ≃o D.I) (l : B.X (n+1) ≃ D.X (n+1))
    (d : A n ≃ Z n) (u : A (n+1) ≃ Z (n+1)) : Prop where
  proj : ∀ a b, Concrete.proj M n (C.a (n+1) a) (C.a n b) ↔
    Concrete.proj N n (E.a (n+1) (u a)) (E.a n (d b))
  lab : ∀ a x, Concrete.lab M n (C.a (n+1) a) (C.x (n+1) x) ↔
    Concrete.lab N n (E.a (n+1) (u a)) (E.x (n+1) (l x))
  sim : ∀ a b t, Concrete.sim M n (C.a (n+1) a) (C.a (n+1) b) (C.i t) ↔
    Concrete.sim N n (E.a (n+1) (u a)) (E.a (n+1) (u b)) (E.i (o t))
  mark : ∀ a, Concrete.mark M n (C.a (n+1) a) ↔ Concrete.mark N n (E.a (n+1) (u a))

theorem preserves_iff (h : C.Interprets P.tower P.marking) (k : E.Interprets Q.tower Q.marking)
    (n : ℕ) (o : B.I ≃o D.I) (l : B.X (n+1) ≃ D.X (n+1))
    (d : P.A n ≃ Q.A n) (u : P.A (n+1) ≃ Q.A (n+1)) :
    PreservesAt C E n o l d u ↔
      (∀ a, d (P.tower.p n a) = Q.tower.p n (u a)) ∧
      (∀ a, l (P.tower.lab (n+1) a) = Q.tower.lab (n+1) (u a)) ∧
      (∀ a b, o.withTopCongr ((P.tower.U (n+1)).v a b) =
        (Q.tower.U (n+1)).v (u a) (u b)) ∧
      (∀ a, P.marking.C (n+1) a ↔ Q.marking.C (n+1) (u a)) := by
  constructor
  · intro eq
    refine ⟨fun a => ((k.projections n _ _).mp ((eq.proj a _).mp (h.pr n a))).symm,
      fun a => ((k.labels (n+1) _ _).mp ((eq.lab a _).mp (h.la (n+1) a))).symm,?_,
      fun a => (h.marking (n+1) a).symm.trans ((eq.mark a).trans (k.marking (n+1) (u a)))⟩
    intro a b
    by_cases e : a = b
    · subst b
      rw [(P.tower.U _).diag,(Q.tower.U _).diag]
      rfl
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp ((P.tower.U _).off e).ne
    have eg := (k.metric n _ _ _).mp ((eq.sim a b t).mp ((h.metric n a b t).mpr ht.symm))
    rw [← ht,eg]
    rfl
  · rintro ⟨p,l',g,m⟩
    constructor
    · intro a b
      rw [h.projections,k.projections,← p]
      exact d.injective.eq_iff.symm
    · intro a x
      change Concrete.labels M (n+1) (C.a (n+1) a) (C.x (n+1) x) ↔
        Concrete.labels N (n+1) (E.a (n+1) (u a)) (E.x (n+1) (l x))
      rw [h.labels,k.labels,← l']
      exact l.injective.eq_iff.symm
    · intro a b t
      rw [h.metric,k.metric,← g]
      change _ ↔ _ = o.withTopCongr (↑t)
      exact o.withTopCongr.injective.eq_iff.symm
    · exact fun a => (h.marking (n+1) a).trans ((m a).trans (k.marking (n+1) (u a)).symm)

/-- An isomorphism on the added sorts is exactly preservation of the
relations, without any hidden condition on choices of centers. -/
theorem over_iff (h : C.Interprets P.tower P.marking) (k : E.Interprets Q.tower Q.marking)
    (e : B.Iso D) (f : ∀ n, P.A n ≃ Q.A n) :
    P.Over Q e f ↔ ∀ n, PreservesAt C E n e.order (e.labels (n+1)) (f n) (f (n+1)) := by
  constructor
  · exact fun w n => (preserves_iff h k n _ _ _ _).mpr
      ⟨w.links n,w.labels (n+1),w.metric (n+1),w.balls (n+1)⟩
  · intro w
    have eq (n) := (preserves_iff h k n _ _ _ _).mp (w n)
    refine ⟨?_,?_,?_,fun n => (eq n).1⟩
    · rintro (_|n) a b
      · rw [P.tower.trivial a,P.tower.trivial b,(P.tower.U _).diag,(Q.tower.U _).diag]
        rfl
      · exact (eq n).2.2.1 a b
    · rintro (_|n) a
      · exact (D.single _).symm.trans (D.single _)
      · exact (eq n).2.1 a
    · rintro (_|n) a
      · exact iff_of_true (root_marked P.marking B.finite _) (root_marked Q.marking D.finite _)
      · exact (eq n).2.2.2 a

theorem Expansion.Initial.preserves {r : ℕ} {e : Prefix B D r} (w : P.Initial Q e)
    (h : C.Interprets P.tower P.marking) (k : E.Interprets Q.tower Q.marking)
    (n : ℕ) (hn : n+1 ≤ r) :
    PreservesAt C E n e.order (e.labels (n+1) hn) (w.f n (Nat.le_of_succ_le hn))
      (w.f (n+1) hn) :=
  (preserves_iff h k n _ _ _ _).mpr
    ⟨w.links n hn,w.labels (n+1) hn,w.metric (n+1) hn,w.balls (n+1) hn⟩

#print axioms over_iff
#print axioms Expansion.Initial.preserves

end Transfer.Rows

