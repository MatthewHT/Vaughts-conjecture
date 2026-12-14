/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Data.Nat.Find

/-!
# Countable orders with the designated constants, Section 4

The constants start at index zero. The type of the final segment above
all constants is the only invariant. To handle finite reducts with the
same argument we allow a nondecreasing sequence, repeating the final
constant forever. Repetitions give empty pieces in the partition.
-/

namespace Transfer.Orders

variable {A B : Type*} [LinearOrder A] [LinearOrder B]

def Tail (s : ℕ → A) (x : A) : Prop := ∀ i, s i < x

def First (s : ℕ → A) (x : A) : Prop := Tail s x ∧ ∀ y, Tail s y → x ≤ y

/-- Empty final segment, final segment with a least element, or nonempty
final segment without a least element. -/
noncomputable def kind (s : ℕ → A) : Fin 3 := by
  classical
  exact if ∃ x, First s x then 1 else if ∃ x, Tail s x then 2 else 0

theorem kind_zero (s : ℕ → A) : kind s = 0 ↔ ¬ ∃ x, Tail s x := by
  classical
  by_cases h : ∃ x, First s x
  · have k : ∃ x, Tail s x := ⟨h.choose,h.choose_spec.1⟩
    simp [kind,h,k]
  · by_cases k : ∃ x, Tail s x <;> simp [kind,h,k]

theorem kind_one (s : ℕ → A) : kind s = 1 ↔ ∃ x, First s x := by
  classical
  by_cases h : ∃ x, First s x <;> by_cases k : ∃ x, Tail s x <;> simp [kind,h,k]

theorem kind_two (s : ℕ → A) :
    kind s = 2 ↔ (∃ x, Tail s x) ∧ ¬ ∃ x, First s x := by
  classical
  by_cases h : ∃ x, First s x <;> by_cases k : ∃ x, Tail s x <;> simp [kind,h,k]

theorem kind_invariant {s : ℕ → A} {t : ℕ → B} (e : A ≃o B) (he : ∀ i, e (s i) = t i) :
    kind s = kind t := by
  classical
  have tail (x : A) : Tail s x ↔ Tail t (e x) := by
    unfold Tail
    exact forall_congr' fun i => by rw [← he i,e.lt_iff_lt]
  have ht : (∃ x, Tail s x) ↔ ∃ y, Tail t y := by
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨e x,(tail x).mp hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨x,(tail x).mpr hy⟩
  have hf : (∃ x, First s x) ↔ ∃ y, First t y := by
    constructor
    · rintro ⟨x,hx,h⟩
      refine ⟨e x,(tail x).mp hx,?_⟩
      intro y hy
      obtain ⟨z,rfl⟩ := e.surjective y
      exact e.monotone (h z ((tail z).mpr hy))
    · rintro ⟨y,hy,h⟩
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨x,(tail x).mpr hy,fun z hz => e.le_iff_le.mp (h _ ((tail z).mp hz))⟩
  simp only [kind,hf,ht]

private inductive Part
  | cut (n : ℕ) (marked : Bool)
  | first
  | rest

private def InPart (s : ℕ → A) : Part → A → Prop
  | .cut n b, x => (∀ i, i < n → s i < x) ∧ (if b then x = s n else x < s n)
  | .first, x => First s x
  | .rest, x => ∃ y, Tail s y ∧ y < x

private theorem partition (s : ℕ → A) (x : A) : ∃ p, InPart s p x := by
  classical
  by_cases h : ∃ n, x ≤ s n
  · let n := Nat.find h
    have low : ∀ i, i < n → s i < x := fun i hi => lt_of_not_ge (Nat.find_min h hi)
    rcases (Nat.find_spec h).eq_or_lt with he | hl
    · exact ⟨.cut n true,low,he⟩
    · exact ⟨.cut n false,low,hl⟩
  · have hx : Tail s x := fun i => lt_of_not_ge fun hi => h ⟨i,hi⟩
    by_cases k : ∃ y, Tail s y ∧ y < x
    · exact ⟨.rest,k⟩
    · exact ⟨.first,hx,fun y hy => le_of_not_gt fun h' => k ⟨y,hy,h'⟩⟩

private def Before : Part → Part → Prop
  | .cut n b, .cut m c => n < m ∨ (n = m ∧ b = false ∧ c = true)
  | .cut _ _, .first | .cut _ _, .rest | .first, .rest => True
  | _, _ => False

private theorem tri (p q : Part) : Before p q ∨ p = q ∨ Before q p := by
  cases p with
  | cut n b =>
    cases q with
    | cut m c => cases b <;> cases c <;> simp [Before] <;> omega
    | first | rest => exact Or.inl trivial
  | first => cases q <;> simp [Before]
  | rest => cases q <;> simp [Before]

private theorem below {s : ℕ → A} {n : ℕ} {b : Bool} {x : A}
    (h : InPart s (.cut n b) x) : x ≤ s n := by
  cases b
  · exact le_of_lt h.2
  · exact le_of_eq h.2

private theorem ordered {s : ℕ → A} {p q : Part} {x y : A} (h : Before p q)
    (hx : InPart s p x) (hy : InPart s q y) : x < y := by
  cases p with
  | cut n b =>
    cases q with
    | cut m c =>
      rcases h with h | ⟨rfl,rfl,rfl⟩
      · exact lt_of_le_of_lt (below hx) (hy.1 n h)
      · have e : y = s n := hy.2
        exact e.symm ▸ (show x < s n from hx.2)
    | first => exact lt_of_le_of_lt (below hx) (hy.1 n)
    | rest =>
      obtain ⟨z,hz,hzy⟩ := hy
      exact lt_of_le_of_lt (below hx) ((hz n).trans hzy)
  | first =>
    cases q with
    | cut | first => exact False.elim h
    | rest =>
      obtain ⟨z,hz,hzy⟩ := hy
      exact lt_of_le_of_lt (hx.2 z hz) hzy
  | rest => cases q <;> exact False.elim h

private theorem unique_part {s : ℕ → A} {x : A} {p q : Part}
    (hx : InPart s p x) (hy : InPart s q x) : p = q := by
  rcases tri p q with h | h | h
  · exact (lt_irrefl x (ordered h hx hy)).elim
  · exact h
  · exact (lt_irrefl x (ordered h hy hx)).elim

private theorem assemble {s : ℕ → A} {t : ℕ → B}
    (pieces : ∀ p, Nonempty (Subtype (InPart s p) ≃o Subtype (InPart t p))) :
    ∃ e : A ≃o B, ∀ p x, InPart s p x → InPart t p (e x) := by
  classical
  let iso := fun p => (pieces p).some
  choose tag htag using partition s
  let f := fun x => (iso (tag x) ⟨x,htag x⟩).val
  have eval (p x) (h : InPart s p x) : f x = (iso p ⟨x,h⟩).val := by
    have he : p = tag x := unique_part h (htag x)
    subst p
    rfl
  have maps (p x) (h : InPart s p x) : InPart t p (f x) := by
    rw [eval p x h]
    exact (iso p ⟨x,h⟩).property
  have mono : StrictMono f := by
    intro x y h
    rcases tri (tag x) (tag y) with k | k | k
    · exact ordered k (maps _ x (htag x)) (maps _ y (htag y))
    · have hy : InPart s (tag x) y := k.symm ▸ htag y
      rw [eval _ y hy]
      exact (iso (tag x)).strictMono
        (show (⟨x,htag x⟩ : Subtype (InPart s (tag x))) < ⟨y,hy⟩ from h)
    · exact (not_lt_of_ge h.le (ordered k (htag y) (htag x))).elim
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨p,hp⟩ := partition t y
    obtain ⟨x,hx⟩ := (iso p).surjective ⟨y,hp⟩
    exact ⟨x.val,(eval p x.val x.property).trans (congrArg Subtype.val hx)⟩
  choose g hg using onto
  exact ⟨StrictMono.orderIsoOfRightInverse f mono g hg,maps⟩

private theorem small_iso {P : A → Prop} {Q : B → Prop}
    (h : (∃ x, P x) ↔ ∃ y, Q y)
    (hp : ∀ x y : Subtype P, x = y) (hq : ∀ x y : Subtype Q, x = y) :
    Nonempty (Subtype P ≃o Subtype Q) := by
  let f (x : Subtype P) : Subtype Q :=
    ⟨(h.mp ⟨x.val,x.property⟩).choose,(h.mp ⟨x.val,x.property⟩).choose_spec⟩
  let g (y : Subtype Q) : Subtype P :=
    ⟨(h.mpr ⟨y.val,y.property⟩).choose,(h.mpr ⟨y.val,y.property⟩).choose_spec⟩
  exact ⟨⟨⟨f,g,fun _ => hp _ _,fun _ => hq _ _⟩,
    fun {_ _} => iff_of_true (le_of_eq (hq _ _)) (le_of_eq (hp _ _))⟩⟩

private structure Interval (P : A → Prop) : Prop where
  lo : ∀ x, P x → ∃ y, P y ∧ y < x
  hi : ∀ x, P x → ∃ y, P y ∧ x < y
  mid : ∀ x y, P x → P y → x < y → ∃ z, P z ∧ x < z ∧ z < y

private theorem interval_orders {P : A → Prop} (h : Interval P) :
    NoMinOrder (Subtype P) ∧ NoMaxOrder (Subtype P) ∧ DenselyOrdered (Subtype P) := by
  refine ⟨⟨?_⟩,⟨?_⟩,⟨?_⟩⟩
  · intro x
    obtain ⟨y,hy,k⟩ := h.lo _ x.property
    exact ⟨⟨y,hy⟩,k⟩
  · intro x
    obtain ⟨y,hy,k⟩ := h.hi _ x.property
    exact ⟨⟨y,hy⟩,k⟩
  · intro x y he
    obtain ⟨z,hz,k,l⟩ := h.mid _ _ x.property y.property he
    exact ⟨⟨z,hz⟩,k,l⟩

private theorem interval_iso [Countable A] [Countable B] {P : A → Prop} {Q : B → Prop}
    (h : (∃ x, P x) ↔ ∃ y, Q y) (hp : Interval P) (hq : Interval Q) :
    Nonempty (Subtype P ≃o Subtype Q) := by
  by_cases hx : ∃ x, P x
  · have hy := h.mp hx
    have : Nonempty (Subtype P) := ⟨⟨hx.choose,hx.choose_spec⟩⟩
    have : Nonempty (Subtype Q) := ⟨⟨hy.choose,hy.choose_spec⟩⟩
    obtain ⟨_,_,_⟩ := interval_orders hp
    obtain ⟨_,_,_⟩ := interval_orders hq
    exact Order.iso_of_countable_dense _ _
  · exact small_iso h (fun x _ => (hx ⟨x.val,x.property⟩).elim)
      (fun y _ => (hx (h.mpr ⟨y.val,y.property⟩)).elim)

private theorem gap_interval [DenselyOrdered A] [NoMinOrder A] {s : ℕ → A}
    (hs : Monotone s) (n : ℕ) : Interval (InPart s (.cut n false)) := by
  constructor
  · intro x hx
    have top : x < s n := hx.2
    cases n with
    | zero =>
      obtain ⟨y,hy⟩ := exists_lt x
      exact ⟨y,⟨fun i hi => (Nat.not_lt_zero i hi).elim,hy.trans top⟩,hy⟩
    | succ n =>
      obtain ⟨y,h1,h2⟩ := exists_between (hx.1 n (Nat.lt_succ_self _))
      exact ⟨y,⟨fun i hi => lt_of_le_of_lt (hs (Nat.le_of_lt_succ hi)) h1,
        h2.trans top⟩,h2⟩
  · intro x hx
    obtain ⟨y,h1,h2⟩ := exists_between (show x < s n from hx.2)
    exact ⟨y,⟨fun i hi => (hx.1 i hi).trans h1,h2⟩,h1⟩
  · intro x y hx hy h
    obtain ⟨z,h1,h2⟩ := exists_between h
    exact ⟨z,⟨fun i hi => (hx.1 i hi).trans h1,h2.trans hy.2⟩,h1,h2⟩

private theorem rest_interval [DenselyOrdered A] [NoMaxOrder A] (s : ℕ → A) :
    Interval (InPart s .rest) := by
  constructor
  · rintro x ⟨a,ha,h⟩
    obtain ⟨y,h1,h2⟩ := exists_between h
    exact ⟨y,⟨a,ha,h1⟩,h2⟩
  · rintro x ⟨a,ha,h⟩
    obtain ⟨y,h1⟩ := exists_gt x
    exact ⟨y,⟨a,ha,h.trans h1⟩,h1⟩
  · rintro x y ⟨a,ha,h⟩ _ hxy
    obtain ⟨z,h1,h2⟩ := exists_between hxy
    exact ⟨z,⟨a,ha,h.trans h1⟩,h1,h2⟩

private theorem rest_nonempty [NoMaxOrder A] (s : ℕ → A) :
    (∃ x, InPart s .rest x) ↔ ∃ x, Tail s x := by
  constructor
  · rintro ⟨_,x,hx,_⟩
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,h⟩ := exists_gt x
    exact ⟨y,x,hx,h⟩

private theorem cut_nonempty [NoMinOrder A] [DenselyOrdered A] {s : ℕ → A} (hs : Monotone s)
    (n : ℕ) (b : Bool) : (∃ x, InPart s (.cut n b) x) ↔ ∀ j, j < n → s j < s n := by
  constructor
  · rintro ⟨x,hx⟩ j hj
    exact lt_of_lt_of_le (hx.1 j hj) (below hx)
  · intro h
    cases b with
    | true => exact ⟨s n,h,rfl⟩
    | false =>
      cases n with
      | zero =>
        obtain ⟨x,hx⟩ := exists_lt (s 0)
        exact ⟨x,fun i hi => (Nat.not_lt_zero i hi).elim,hx⟩
      | succ n =>
        obtain ⟨x,h1,h2⟩ := exists_between (h n (Nat.lt_succ_self _))
        exact ⟨x,fun i hi => lt_of_le_of_lt (hs (Nat.le_of_lt_succ hi)) h1,h2⟩

private theorem mark_unique (s : ℕ → A) (n : ℕ)
    (x y : Subtype (InPart s (.cut n true))) : x = y :=
  Subtype.ext ((show x.val = s n from x.property.2).trans
    (show y.val = s n from y.property.2).symm)

private theorem first_unique (s : ℕ → A) (x y : Subtype (InPart s .first)) : x = y :=
  Subtype.ext (le_antisymm (x.property.2 _ y.property.1) (y.property.2 _ x.property.1))

variable [Countable A] [Countable B]
  [DenselyOrdered A] [DenselyOrdered B]
  [NoMinOrder A] [NoMinOrder B] [NoMaxOrder A] [NoMaxOrder B]
  {s : ℕ → A} {t : ℕ → B}

/-- Gluing countable dense orders along the constants. Two nondecreasing
sequences must have the same repetitions, and the final segments must
have the same one of the three kinds. -/
theorem iso_monotone (hs : Monotone s) (ht : Monotone t)
    (same : ∀ i j, s i < s j ↔ t i < t j) (hk : kind s = kind t) :
    ∃ e : A ≃o B, ∀ i, e (s i) = t i := by
  classical
  have pieces (p : Part) : Nonempty (Subtype (InPart s p) ≃o Subtype (InPart t p)) := by
    cases p with
    | cut n b =>
      have h : (∃ x, InPart s (.cut n b) x) ↔ ∃ y, InPart t (.cut n b) y := by
        rw [cut_nonempty hs,cut_nonempty ht]
        exact forall_congr' fun i => forall_congr' fun _ => same i n
      cases b with
      | false => exact interval_iso h (gap_interval hs n) (gap_interval ht n)
      | true => exact small_iso h (mark_unique s n) (mark_unique t n)
    | first =>
      have h : (∃ x, First s x) ↔ ∃ y, First t y := by
        rw [← kind_one,← kind_one,hk]
      exact small_iso h (first_unique s) (first_unique t)
    | rest =>
      have h : (∃ x, InPart s .rest x) ↔ ∃ y, InPart t .rest y := by
        rw [rest_nonempty,rest_nonempty,← not_iff_not,← kind_zero,← kind_zero,hk]
      exact interval_iso h (rest_interval s) (rest_interval t)
  obtain ⟨e,he⟩ := assemble pieces
  refine ⟨e,?_⟩
  intro i
  have h : ∃ j, s j = s i := ⟨i,rfl⟩
  let k := Nat.find h
  have hki : k ≤ i := Nat.find_min' h rfl
  have eq : s k = s i := Nat.find_spec h
  have marked : InPart s (.cut k true) (s i) :=
    ⟨fun j hj => lt_of_le_of_ne (hs (Nat.le_trans hj.le hki)) (Nat.find_min h hj),eq.symm⟩
  have eq' : t k = t i := le_antisymm (ht hki)
    (le_of_not_gt fun h' => (ne_of_lt ((same k i).mpr h')) eq)
  exact (show e (s i) = t k from (he _ _ marked).2).trans eq'

/-- The three-valued invariant classifies the full order with constants. -/
theorem classify (hs : StrictMono s) (ht : StrictMono t) :
    (∃ e : A ≃o B, ∀ i, e (s i) = t i) ↔ kind s = kind t := by
  constructor
  · rintro ⟨e,he⟩
    exact kind_invariant e he
  · exact iso_monotone hs.monotone ht.monotone
      (fun _ _ => hs.lt_iff_lt.trans ht.lt_iff_lt.symm)

omit [Countable A] [NoMinOrder A] in
private theorem truncated_kind (hs : Monotone s) (n : ℕ) :
    kind (fun i => s (min i n)) = 2 := by
  have tail (x) : Tail (fun i => s (min i n)) x ↔ s n < x := by
    constructor
    · intro h
      simpa using h n
    · intro h i
      exact lt_of_le_of_lt (hs (min_le_right i n)) h
  rw [kind_two]
  constructor
  · obtain ⟨x,h⟩ := exists_gt (s n)
    exact ⟨x,(tail x).mpr h⟩
  · rintro ⟨x,hx,h⟩
    obtain ⟨y,h1,h2⟩ := exists_between ((tail x).mp hx)
    exact (not_lt_of_ge (h y ((tail y).mpr h1))) h2

/-- Any two orders become isomorphic if just the first k constants are
retained, independently of the kind of the full sequences. -/
theorem finite_iso (hs : StrictMono s) (ht : StrictMono t) (k : ℕ) :
    ∃ e : A ≃o B, ∀ i, i < k → e (s i) = t i := by
  let n := k - 1
  have h : Monotone (fun i : ℕ => min i n) := by
    intro i j hij
    change min i n ≤ min j n
    omega
  obtain ⟨e,he⟩ := iso_monotone (s := fun i => s (min i n)) (t := fun i => t (min i n))
    (hs.monotone.comp h) (ht.monotone.comp h)
    (fun _ _ => hs.lt_iff_lt.trans ht.lt_iff_lt.symm)
    ((truncated_kind hs.monotone n).trans (truncated_kind ht.monotone n).symm)
  refine ⟨e,fun i hi => ?_⟩
  have le : i ≤ n := by dsimp [n]; omega
  simpa only [min_eq_left le] using he i

/-! ## Realizing each possibility on a fixed nonempty order -/

section Realizations

omit [Countable A] [NoMinOrder A] [NoMaxOrder A] [DenselyOrdered A] in
theorem cofinal_iff (hs : StrictMono s) :
    (∀ x, ∃ i, x < s i) ↔ kind s = 0 := by
  rw [kind_zero]
  constructor
  · rintro h ⟨x,hx⟩
    obtain ⟨i,hi⟩ := h x
    exact (not_lt_of_ge hi.le) (hx i)
  · intro h x
    by_contra k
    exact h ⟨x,fun i => lt_of_lt_of_le (hs (Nat.lt_succ_self i))
      (le_of_not_gt fun hi => k ⟨i+1,hi⟩)⟩

omit [NoMinOrder A] [NoMaxOrder A] [DenselyOrdered A] in
private theorem increasing_in (P : A → Prop) (start : ∃ x, P x)
    (step : ∀ x, P x → ∃ y, P y ∧ x < y) :
    ∃ s : ℕ → A, StrictMono s ∧ (∀ i, P (s i)) ∧ ∀ x, P x → ∃ i, x < s i := by
  have : Nonempty (Subtype P) := ⟨⟨start.choose,start.choose_spec⟩⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat (Subtype P)
  have go (n : ℕ) (x : Subtype P) : ∃ y : Subtype P, x < y ∧ f n < y := by
    let z := max x (f n)
    obtain ⟨y,hy,k⟩ := step z.val z.property
    have h : z < (⟨y,hy⟩ : Subtype P) := k
    exact ⟨⟨y,hy⟩,lt_of_le_of_lt (le_max_left _ _) h,lt_of_le_of_lt (le_max_right _ _) h⟩
  let g : ℕ → Subtype P := Nat.rec (f 0) fun n x => (go n x).choose
  refine ⟨fun n => (g n).val,strictMono_nat_of_lt_succ ?_,fun n => (g n).property,?_⟩
  · exact fun n => (go n (g n)).choose_spec.1
  · intro x hx
    obtain ⟨i,hi⟩ := hf ⟨x,hx⟩
    have h : f i < g (i+1) := (go i (g i)).choose_spec.2
    rw [hi] at h
    exact ⟨i+1,h⟩

omit [NoMinOrder A] [DenselyOrdered A] in
theorem exists_cofinal (a : A) : ∃ s : ℕ → A, StrictMono s ∧ kind s = 0 := by
  obtain ⟨s,hs,_,cof⟩ := increasing_in (fun _ : A => True) ⟨a,trivial⟩ (by
    intro x _
    obtain ⟨y,hy⟩ := exists_gt x
    exact ⟨y,trivial,hy⟩)
  exact ⟨s,hs,(cofinal_iff hs).mp (fun x => cof x trivial)⟩

omit [NoMaxOrder A] in
theorem exists_first (a : A) :
    ∃ s : ℕ → A, StrictMono s ∧ First s a ∧ kind s = 1 := by
  obtain ⟨s,hs,hbelow,cof⟩ := increasing_in (fun x => x < a) (exists_lt a) (by
    intro x hx
    obtain ⟨y,h1,h2⟩ := exists_between hx
    exact ⟨y,h2,h1⟩)
  have h : First s a := by
    refine ⟨hbelow,fun x hx => le_of_not_gt ?_⟩
    intro k
    obtain ⟨i,hi⟩ := cof x k
    exact (not_lt_of_ge hi.le) (hx i)
  exact ⟨s,hs,h,(kind_one s).mpr ⟨a,h⟩⟩

omit [NoMinOrder A] in
/-- Use nested intervals whose interiors successively omit all points of
the countable order. The left endpoints are the constants. The right
endpoints are coinitial in their common upper segment. -/
theorem exists_no_first (a : A) : ∃ s : ℕ → A, StrictMono s ∧ kind s = 2 := by
  have : Nonempty A := ⟨a⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat A
  let J := {p : A × A // p.1 < p.2}
  have go (n : ℕ) (p : J) : ∃ q : J, p.val.1 < q.val.1 ∧ q.val.2 < p.val.2 ∧
      (f n ≤ q.val.1 ∨ q.val.2 ≤ f n) := by
    obtain ⟨z,h1,h2⟩ := exists_between p.property
    rcases le_total (f n) z with le | le
    · obtain ⟨y,hy,k⟩ := exists_between h2
      exact ⟨⟨(z,y),hy⟩,h1,k,Or.inl le⟩
    · obtain ⟨x,k,hx⟩ := exists_between h1
      exact ⟨⟨(x,z),hx⟩,k,h2,Or.inr le⟩
  obtain ⟨b,hb⟩ := exists_gt a
  let g : ℕ → J := Nat.rec ⟨(a,b),hb⟩ fun n p => (go n p).choose
  let l := fun n => (g n).val.1
  let r := fun n => (g n).val.2
  have hl : StrictMono l := strictMono_nat_of_lt_succ fun n => (go n (g n)).choose_spec.1
  have hr : StrictAnti r := strictAnti_nat_of_succ_lt fun n => (go n (g n)).choose_spec.2.1
  have above (i : ℕ) : Tail l (r i) := by
    intro j
    have h : l (max i j) < r (max i j) := (g (max i j)).property
    exact lt_of_le_of_lt (hl.monotone (le_max_right _ _))
      (lt_of_lt_of_le h (hr.antitone (le_max_left _ _)))
  refine ⟨l,hl,(kind_two l).mpr ⟨⟨r 0,above 0⟩,?_⟩⟩
  rintro ⟨x,hx,least⟩
  obtain ⟨i,rfl⟩ := hf x
  have h : f i ≤ l (i+1) ∨ r (i+1) ≤ f i := (go i (g i)).choose_spec.2.2
  have k := h.resolve_left (not_le_of_gt (hx (i+1)))
  have hlt : r (i+2) < r (i+1) := hr (show i+1 < i+2 by omega)
  exact (not_lt_of_ge (least _ (above (i+2)))) (lt_of_lt_of_le hlt k)

end Realizations

/-- On a fixed order, identify sequences by automorphisms of that order. -/
def iso (A : Type*) [LinearOrder A] : Setoid {s : ℕ → A // StrictMono s} where
  r s t := ∃ e : A ≃o A, ∀ i, e (s.val i) = t.val i
  iseqv := by
    constructor
    · exact fun _ => ⟨OrderIso.refl _, fun _ => rfl⟩
    · rintro s t ⟨e,h⟩
      exact ⟨e.symm,fun i => by rw [← h i,e.symm_apply_apply]⟩
    · rintro s t u ⟨e,h⟩ ⟨g,k⟩
      exact ⟨e.trans g,fun i => (congrArg g (h i)).trans (k i)⟩

noncomputable def classKind : Quotient (iso A) → Fin 3 :=
  Quotient.lift (fun s => kind s.val) (by
    rintro s t ⟨e,h⟩
    exact kind_invariant e h)

/-- Exactly three isomorphism classes on any fixed countable nonempty
dense linear order without endpoints. -/
theorem three_classes (a : A) : Function.Bijective (classKind (A := A)) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ s =>
      induction y using Quotient.inductionOn with
      | _ t =>
        intro h
        exact Quotient.sound ((classify s.property t.property).mpr h)
  · intro i
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl
    · obtain ⟨s,hs,k⟩ := exists_cofinal a
      exact ⟨Quotient.mk (iso A) ⟨s,hs⟩,k⟩
    · obtain ⟨s,hs,_,k⟩ := exists_first a
      exact ⟨Quotient.mk (iso A) ⟨s,hs⟩,k⟩
    · obtain ⟨s,hs,k⟩ := exists_no_first a
      exact ⟨Quotient.mk (iso A) ⟨s,hs⟩,k⟩

end Transfer.Orders

#print axioms Transfer.Orders.classify
#print axioms Transfer.Orders.finite_iso
#print axioms Transfer.Orders.exists_cofinal
#print axioms Transfer.Orders.exists_first
#print axioms Transfer.Orders.exists_no_first
#print axioms Transfer.Orders.three_classes
