/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Counting
import Transfer.Enumeration
import Transfer.Relational
import Transfer.Recovery
import Transfer.Ideals

/-!
# Borel readout of a path and its two quotients

All data vary over a measurable space of presentations. A marked ball is
given by its membership predicate. No measurability of a choice of centers
is required. The first quotient uses natural numbers tagging representatives
by level. The second uses natural numbers tagging list positions. A block
is read by a countable search over its index and a tuple of representatives.

The hypotheses on the input are coordinatewise measurability. To identify
the output with a particular structure one must also check the agreement
of the local diagrams and coverage of the positions. These are separated
from the Borel arguments.
-/

open Set Function
open scoped Classical

namespace Transfer.Readout

universe u v
variable {X : Type u} [MeasurableSpace X]

section Path

open Recovery

variable {V : Type} [LE V] [LT V] {inf : V} {N A : ℕ → Type}

/-- On each presentation, use the actual row from the ball construction.
Only incidences, graph coordinates, and comparisons need to be measurable. -/
structure Rows (X : Type u) [MeasurableSpace X] (N A : ℕ → Type) (inf : V) where
  parent : X → ∀ n, N (n+1) → N n
  tower : ∀ x, Tower (parent x) A inf
  prec : X → ℕ → V
  row : ∀ x, Row (tower x) (prec x)
  mbound : ∀ v n, Measurable (fun x => v < prec x n)
  mball : ∀ n a, Measurable (fun x => (row x).C n 0 a)
  mproj : ∀ n a b, Measurable (fun x => (tower x).p n a = b)
  mlab : ∀ n a l, Measurable (fun x => (tower x).lab n a = l)

namespace Rows

variable (F : Rows X N A inf) [∀ n, Countable (A n)]

theorem projected (n k : ℕ) (a : A n) : Measurable (fun x => (F.row x).C n k a) := by
  induction k generalizing n with
  | zero => exact F.mball n a
  | succ k ih =>
    simp only [Row.step]
    exact Measurable.exists fun b => (F.mproj _ b a).and (ih _ b)

theorem represented (n : ℕ) (a : A n) : Measurable (fun x => (F.row x).Rep n a) :=
  Measurable.forall fun k => F.projected n k a

def good (x : X) := Cofinal inf (F.prec x) ∧ ∀ n, (F.row x).Realized n

theorem good_measurable [Countable V] : MeasurableSet {x | F.good x} := by
  apply Measurable.setOf
  apply Measurable.and
  · exact Measurable.forall fun v => (measurable_const (a := v < inf)).imp
      (Measurable.exists fun n => F.mbound v n)
  · exact Measurable.forall fun n => Measurable.exists fun a => F.represented n a

abbrev Domain := {x : X // F.good x}

theorem inclusion [Countable V] :
    MeasurableEmbedding (Subtype.val : F.Domain → X) :=
  MeasurableEmbedding.subtype_coe F.good_measurable

noncomputable def winner (x : F.Domain) (n : ℕ) : A n := (x.property.2 n).choose

noncomputable def path (x : F.Domain) (n : ℕ) : N n :=
  (F.tower x).lab n (F.winner x n)

omit [∀ n, Countable (A n)] in
theorem reads (x : F.Domain) : (F.row x).Reads (F.path x) :=
  fun n => ⟨_, (x.property.2 n).choose_spec, rfl⟩

variable [Std.IsLinearOrder V] [Std.LawfulOrderLT V]

omit [∀ n, Countable (A n)] in
theorem is_path (x : F.Domain) : Path (F.parent x) (F.path x) := by
  intro n
  unfold path
  rw [(F.tower x).commute]
  exact congrArg ((F.tower x).lab n) ((F.row x).unique x.property.1
    ((F.row x).projects (x.property.2 (n+1)).choose_spec) (x.property.2 n).choose_spec)

omit [∀ n, Countable (A n)] in
theorem path_iff (x : F.Domain) (n : ℕ) (l : N n) :
    F.path x n = l ↔ ∃ a, (F.row x).Rep n a ∧ (F.tower x).lab n a = l := by
  constructor
  · exact fun h => ⟨_, (x.property.2 n).choose_spec, h⟩
  · rintro ⟨a, ha, rfl⟩
    exact congrArg ((F.tower x).lab n)
      ((F.row x).unique x.property.1 (x.property.2 n).choose_spec ha)

theorem path_graph (n : ℕ) (l : N n) : Measurable (fun x : F.Domain => F.path x n = l) := by
  simp only [F.path_iff]
  exact (Measurable.exists fun a => (F.represented n a).and (F.mlab n a l)).comp
    measurable_subtype_coe

theorem path_measurable [∀ n, Countable (N n)] [∀ n, MeasurableSpace (N n)] :
    Measurable F.path := by
  apply Measurable.of_eval
  intro n
  exact measurable_to_countable' fun l => (F.path_graph n l).setOf

/-- Restrict a predicate on a node to the unique recovered path. -/
theorem along [∀ n, Countable (N n)] (n : ℕ) (p : X → N n → Prop)
    (hp : ∀ l, Measurable (fun x => p x l)) :
    Measurable (fun x : F.Domain => p x (F.path x n)) := by
  have he : (fun x : F.Domain => p x (F.path x n)) =
      (fun x : F.Domain => ∃ l, F.path x n = l ∧ p x l) := by
    funext x
    simp
  rw [he]
  exact Measurable.exists fun l => (F.path_graph n l).and ((hp l).comp measurable_subtype_coe)

end Rows
end Path

/-- All level tags are included in the natural-number index. A successor
outside the domain of the edge map has an arbitrary value, filtered out
by the test that each step is enabled. -/
structure Edges (X : Type u) [MeasurableSpace X] where
  active : X → ℕ → Prop
  enabled : X → ℕ → Prop
  step : X → ℕ → ℕ
  ma : ∀ i, Measurable (fun x => active x i)
  me : ∀ i, Measurable (fun x => enabled x i)
  ms : ∀ i, Measurable (fun x => step x i)

namespace Edges
open Audit.Ideals

/-- Construct a total successor from a Borel graph. The auxiliary value
zero is selected off the domain. -/
noncomputable def ofGraph (active : X → ℕ → Prop) (edge : X → ℕ → ℕ → Prop)
    (ma : ∀ i, Measurable (fun x => active x i))
    (mg : ∀ i j, Measurable (fun x => edge x i j)) : Edges X := by
  let p := fun (x : X) (i j : ℕ) => edge x i j ∨ (¬ ∃ k, edge x i k) ∧ j = 0
  have h (i : ℕ) (x : X) : ∃ j, p x i j := by
    by_cases hx : ∃ k, edge x i k
    · exact ⟨_, Or.inl hx.choose_spec⟩
    · exact ⟨0, Or.inr ⟨hx,rfl⟩⟩
  exact ⟨active, (fun x i => ∃ k, edge x i k), (fun x i => Nat.find (h i x)), ma,
    (fun i => Measurable.exists (mg i)), (fun i => measurable_find (h i) fun j =>
      ((mg i j).or ((Measurable.exists (mg i)).not.and measurable_const)).setOf)⟩

theorem ofGraph_step {active : X → ℕ → Prop} {edge : X → ℕ → ℕ → Prop}
    (ma : ∀ i, Measurable (fun x => active x i))
    (mg : ∀ i j, Measurable (fun x => edge x i j)) (x : X) (i : ℕ)
    (h : ∃ k, edge x i k) : edge x i ((ofGraph active edge ma mg).step x i) := by
  unfold ofGraph
  dsimp only
  have hx : ∃ j, edge x i j ∨ (¬ ∃ k, edge x i k) ∧ j = 0 := ⟨_, Or.inl h.choose_spec⟩
  exact Or.resolve_right (Nat.find_spec hx) (fun hn => hn.1 h)

variable (F : Edges X)

theorem walk_measurable (n i : ℕ) : Measurable (fun x => walk (F.step x) n i) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hm : Measurable (fun p : X × ℕ => F.step p.1 p.2) :=
      measurable_from_prod_countable_left F.ms
    exact hm.comp (measurable_id.prodMk ih)

def survives (x : X) (i : ℕ) :=
  F.active x i ∧ ∀ n, F.enabled x (walk (F.step x) n i)

def same (x : X) (i j : ℕ) :=
  ∃ m n, walk (F.step x) m i = walk (F.step x) n j

theorem survives_measurable (i : ℕ) : Measurable (fun x => F.survives x i) := by
  have hm : Measurable (fun p : X × ℕ => F.enabled p.1 p.2) :=
    measurable_from_prod_countable_left F.me
  exact (F.ma i).and (Measurable.forall fun n =>
    hm.comp (measurable_id.prodMk (F.walk_measurable n i)))

theorem same_measurable (i j : ℕ) : Measurable (fun x => F.same x i j) := by
  exact Measurable.exists fun m => Measurable.exists fun n =>
    (F.walk_measurable m i).eq (F.walk_measurable n j)

/-- Eventual equality with possibly different starting levels. -/
def vertices : Occurrences X where
  valid := F.survives
  same := F.same
  mv i := (F.survives_measurable i).setOf
  ms i j := (F.same_measurable i j).setOf
  eqv x := by
    constructor
    · exact fun i => ⟨0,0,rfl⟩
    · rintro i j ⟨m,n,h⟩
      exact ⟨n,m,h.symm⟩
    · rintro i j k ⟨m,n,h⟩ ⟨a,b,g⟩
      refine ⟨a+m,n+b,?_⟩
      rw [walk_add, walk_add, h, walk_comm (F.step x) a n, g]

end Edges

namespace Rows

variable {V : Type} [LE V] [LT V] {inf : V} {N A : ℕ → Type}
  (F : Rows X N A inf) [∀ n, Countable (A n)] [∀ n, Countable (N n)]
  [Std.IsLinearOrder V] [Std.LawfulOrderLT V]

/-- At a vertex with tagged level k, the partial edge is selected by
the path's child at k+1. On the graph of a partial function,
`Edges.ofGraph_step` identifies the totalized successor wherever defined. -/
noncomputable def branch (level : ℕ → ℕ)
    (mem : X → ∀ n, N n → ℕ → Prop)
    (edge : X → ∀ n, N (n+1) → ℕ → ℕ → Prop)
    (mm : ∀ n l i, Measurable (fun x => mem x n l i))
    (me : ∀ n l i j, Measurable (fun x => edge x n l i j)) :
    Edges F.Domain :=
  Edges.ofGraph (fun x i => mem x (level i) (F.path x (level i)) i)
    (fun x i j => edge x (level i) (F.path x (level i+1)) i j)
    (fun i => F.along (level i) (fun x l => mem x (level i) l i) (fun l => mm _ l i))
    (fun i j => F.along (level i+1) (fun x l => edge x (level i) l i j) (fun l => me _ l i j))

end Rows

/-- The Borel test `large` is precisely infinitude of the quotient. -/
theorem large_iff (D : Occurrences X) (x : X) :
    D.large x ↔ Infinite (Quotient (D.relation x)) := by
  constructor
  · intro h
    exact Infinite.of_injective _ (D.enumerate ⟨x,h⟩).injective
  · intro h
    have hi : {i | D.first x i}.Infinite := by
      intro hf
      have := hf.to_subtype
      let f : {i | D.first x i} → Quotient (D.relation x) :=
        fun i => Quotient.mk (D.relation x) ⟨i.val,i.property.1⟩
      have hs : Surjective f := by
        intro q
        obtain ⟨i,hf,he⟩ := D.representative x q.out
        exact ⟨⟨i,hf⟩, (@Quotient.sound _ (D.relation x) ⟨i,hf.1⟩ q.out he).trans q.out_eq⟩
      exact h.not_finite (Finite.of_surjective f hs)
    intro n
    obtain ⟨i,hi,hn⟩ := hi.exists_gt n
    exact ⟨i,hn.le,hi⟩

/-- A catalog of candidate blocks. It is enough to know the membership
of every occurrence, together with the predicate for being a block. -/
structure Blocks (D : Occurrences X) where
  listed : X → ℕ → Prop
  mem : X → ℕ → ℕ → Prop
  ml : ∀ b, Measurable (fun x => listed x b)
  mm : ∀ b i, Measurable (fun x => mem x b i)

/-- A local test on a particular block and a particular ordering of
the representatives. It can also read a nullary predicate. -/
structure Test (X : Type u) [MeasurableSpace X] (n : ℕ) where
  holds : X → ℕ → (Fin n → ℕ) → Prop
  mh : ∀ b t, Measurable (fun x => holds x b t)

namespace Blocks

variable {D : Occurrences X} (B : Blocks D) {n : ℕ}

def continuing (x : X) (b : ℕ) : Prop :=
  B.listed x b ∧ ∀ i, B.mem x b i → D.valid x i

theorem mcontinuing (b : ℕ) : Measurable (fun x => B.continuing x b) :=
  (B.ml b).and (Measurable.forall fun i =>
    (B.mm b i).imp (measurableSet_setOfPred.mp (D.mv i)))

def covers (x : X) (b : ℕ) (a y : Fin n → ℕ) : Prop :=
  B.continuing x b ∧ ∀ k, B.mem x b (y k) ∧ D.same x (y k) (a k)

theorem mcovers (b : ℕ) (a y : Fin n → ℕ) : Measurable (fun x => B.covers x b a y) :=
  (B.mcontinuing b).and (Measurable.forall fun k =>
    (B.mm b (y k)).and (measurableSet_setOfPred.mp (D.ms (y k) (a k))))

/-- Search over all continuing blocks, allowing a different representative
of each vertex in the tuple. -/
def search (T : Test X n) (x : X) (a : Fin n → ℕ) : Prop :=
  ∃ b y, B.covers x b a y ∧ T.holds x b y

theorem msearch (T : Test X n) (a : Fin n → ℕ) : Measurable (fun x => B.search T x a) :=
  Measurable.exists fun b => Measurable.exists fun y =>
    (B.mcovers b a y).and (T.mh b y)

noncomputable def read (T : Test X n) (x : D.Domain) (a : Fin n → ℕ) : Prop :=
  B.search T x (D.enum x ∘ a)

theorem mread (T : Test X n) (a : Fin n → ℕ) : Measurable (fun x => B.read T x a) :=
  D.read_measurable (B.search T) (B.msearch T) a

/-- Coherence and coverage turn the countable existential search into
the intended truth value, without choosing a block invariantly. -/
theorem read_iff (T : Test X n) (x : D.Domain) (a : Fin n → ℕ) (P : Prop)
    (covered : ∃ b y, B.covers x b (D.enum x ∘ a) y)
    (agree : ∀ b y, B.covers x b (D.enum x ∘ a) y → (T.holds x b y ↔ P)) :
    B.read T x a ↔ P := by
  constructor
  · rintro ⟨b,y,hb,ht⟩
    exact (agree b y hb).mp ht
  · intro hp
    obtain ⟨b,y,hb⟩ := covered
    exact ⟨b,y,hb,(agree b y hb).mpr hp⟩

end Blocks

/-- A position number includes the index of its vertex and a slot number.
The tests can depend on these numbers, for example by reading their slot
components. They are evaluated at representatives inside a common block. -/
structure Labels {D : Occurrences X} (B : Blocks D) (R : ℕ → Type v) where
  vertex : ℕ → ℕ
  present : ℕ → Test X 1
  equal : ℕ → ℕ → Test X 2
  rel : ∀ n, R n → (Fin n → ℕ) → Test X n

namespace Labels

variable {D : Occurrences X} {B : Blocks D} {R : ℕ → Type v} (L : Labels B R)

noncomputable def valid (x : D.Domain) (i : ℕ) : Prop :=
  B.read (L.present i) x (fun _ => L.vertex i)

noncomputable def same (x : D.Domain) (i j : ℕ) : Prop :=
  B.read (L.equal i j) x (fun k => if k.val = 0 then L.vertex i else L.vertex j)

theorem mv (i : ℕ) : Measurable (fun x => L.valid x i) :=
  B.mread (L.present i) (fun _ => L.vertex i)

theorem ms (i j : ℕ) : Measurable (fun x => L.same x i j) :=
  B.mread (L.equal i j) (fun k => if k.val = 0 then L.vertex i else L.vertex j)

def lawful (x : D.Domain) : Prop :=
  (∀ i, L.valid x i → L.same x i i) ∧
  (∀ i j, L.valid x i → L.valid x j → L.same x i j → L.same x j i) ∧
  (∀ i j k, L.valid x i → L.valid x j → L.valid x k →
    L.same x i j → L.same x j k → L.same x i k)

theorem lawful_measurable : MeasurableSet {x | L.lawful x} := by
  apply Measurable.setOf
  refine Measurable.and (Measurable.forall fun i => (L.mv i).imp (L.ms i i)) ?_
  apply Measurable.and
  · exact Measurable.forall fun i => Measurable.forall fun j =>
      (L.mv i).imp ((L.mv j).imp ((L.ms i j).imp (L.ms j i)))
  · exact Measurable.forall fun i => Measurable.forall fun j => Measurable.forall fun k =>
      (L.mv i).imp ((L.mv j).imp ((L.mv k).imp
        ((L.ms i j).imp ((L.ms j k).imp (L.ms i k)))))

abbrev Base := {x : D.Domain // L.lawful x}

noncomputable def positions : Occurrences L.Base where
  valid x := L.valid x
  same x := L.same x
  mv i := ((L.mv i).comp measurable_subtype_coe).setOf
  ms i j := ((L.ms i j).comp measurable_subtype_coe).setOf
  eqv x := by
    constructor
    · exact fun a => x.property.1 _ a.property
    · exact fun {a b} h => x.property.2.1 _ _ a.property b.property h
    · exact fun {a b c} h g => x.property.2.2 _ _ _ a.property b.property c.property h g

noncomputable def atom (x : L.Base) : Normal.Table R ℕ :=
  fun n r a => B.read (L.rel n r a) x (L.vertex ∘ a)

theorem matom (n : ℕ) (r : R n) (a : Fin n → ℕ) :
    Measurable (fun x => L.atom x n r a) :=
  (B.mread (L.rel n r a) (L.vertex ∘ a)).comp measurable_subtype_coe

/-- A relational code on natural numbers from successive enumerations of
the vertex quotient and the position quotient. -/
noncomputable def code (x : L.positions.Domain) : Relational.Code R :=
  fun q => decide (L.atom x q.1.1 q.1.2 (L.positions.enum x ∘ q.2))

theorem code_measurable : Measurable L.code := by
  apply Measurable.of_eval
  rintro ⟨⟨n,r⟩,a⟩
  have hm := L.positions.read_measurable (fun x y => L.atom x n r y) (L.matom n r) a
  exact (measurable_of_countable (fun p : Prop => decide p)).comp hm

theorem read_code (x : L.positions.Domain) :
    Relational.read (L.code x) = Normal.pull (L.atom x) (L.positions.enum x) := by
  funext n r a
  simp [Relational.read,code,Normal.pull]

/-- Interpret the quotient by any representatives. The next lemma
shows that the Borel code represents this structure whenever the
local diagrams agree on equivalent positions. -/
noncomputable def quotientTable (x : L.Base) :
    Normal.Table R (Quotient (L.positions.relation x)) :=
  Normal.pull (L.atom x) (fun q => q.out.val)

def respects (x : L.Base) : Prop :=
  ∀ n (r : R n) (a b : Fin n → {i // L.positions.valid x i}),
    (∀ k, L.positions.same x (a k) (b k)) →
    (L.atom x n r (Subtype.val ∘ a) ↔ L.atom x n r (Subtype.val ∘ b))

theorem represents (x : L.positions.Domain) (h : L.respects x) :
    Normal.Preserves (Relational.read (L.code x)) (L.quotientTable x) (L.positions.enumerate x) := by
  rw [L.read_code]
  intro n r a
  let p := fun k => (⟨_, (L.positions.enum_first x (a k)).1⟩ :
    {i // L.positions.valid x i})
  let q := fun k => (L.positions.enumerate x (a k)).out
  have he (k : Fin n) : L.positions.same x (p k) (q k) :=
    @Quotient.exact _ (L.positions.relation x) (p k) (q k)
      (L.positions.enumerate x (a k)).out_eq.symm
  exact h n r p q he

/-- Given the actual value represented by each position, equality of
values supplies all three laws used in the second quotient. -/
theorem lawful_of_values {x : D.Domain} {Y : Type*}
    (value : {i // L.valid x i} → Y)
    (he : ∀ a b : {i // L.valid x i}, L.same x a b ↔ value a = value b) : L.lawful x := by
  refine ⟨fun i hi => (he ⟨i,hi⟩ ⟨i,hi⟩).mpr rfl, ?_, ?_⟩
  · intro i j hi hj h
    exact (he ⟨j,hj⟩ ⟨i,hi⟩).mpr ((he ⟨i,hi⟩ ⟨j,hj⟩).mp h).symm
  · intro i j k hi hj hk h g
    exact (he ⟨i,hi⟩ ⟨k,hk⟩).mpr
      (((he ⟨i,hi⟩ ⟨j,hj⟩).mp h).trans ((he ⟨j,hj⟩ ⟨k,hk⟩).mp g))

/-- Compare the actual output to an independently supplied interpretation
of the list positions, for example `Normal.Lists.read`. -/
theorem realizes (x : L.positions.Domain) {Y : Type} (M : Normal.Table R Y)
    (value : {i // L.positions.valid x i} → Y) (onto : Surjective value)
    (he : ∀ a b : {i // L.positions.valid x i}, L.positions.same x a b ↔ value a = value b)
    (hr : ∀ n (r : R n) (a : Fin n → {i // L.positions.valid x i}),
      L.atom x n r (Subtype.val ∘ a) ↔ M n r (value ∘ a)) :
    ∃ e : ℕ ≃ Y, Normal.Preserves (Relational.read (L.code x)) M e := by
  let p := fun k => (⟨_, (L.positions.enum_first x k).1⟩ : {i // L.positions.valid x i})
  have hb : Bijective (value ∘ p) := by
    constructor
    · intro i j hij
      apply (strictMono_nat_of_lt_succ (L.positions.enum_step x)).injective
      exact L.positions.unique (L.positions.enum_first x i) (L.positions.enum_first x j)
        ((he (p i) (p j)).mpr hij)
    · intro y
      obtain ⟨a,rfl⟩ := onto y
      obtain ⟨i,hi,h⟩ := L.positions.representative x a
      obtain ⟨n,rfl⟩ := L.positions.enum_onto x hi
      exact ⟨n,(he (p n) a).mp h⟩
  rw [L.read_code]
  exact ⟨Equiv.ofBijective _ hb,fun n r a => hr n r (p ∘ a)⟩

end Labels

/-! ## The unused part of a one-sorted presentation -/

namespace Unused

/-- Every even code `2*n` represents exactly n unused points. Code
one represents infinitely many. The zero piece thus has no unused points. -/
def size (s : Set ℕ) (i : ℕ) : Prop :=
  (∃ n, i = 2*n ∧ Nonempty (Fin n ≃ s)) ∨ (i = 1 ∧ s.Infinite)

theorem exists_size (s : Set ℕ) : ∃ i, size s i := by
  rcases s.finite_or_infinite with h | h
  · have := h.to_subtype
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin s
    exact ⟨2*n,Or.inl ⟨n,rfl,⟨e.symm⟩⟩⟩
  · exact ⟨1,Or.inr ⟨rfl,h⟩⟩

theorem zero_iff (s : Set ℕ) : size s 0 ↔ s = ∅ := by
  constructor
  · rintro (⟨n,h,⟨e⟩⟩ | ⟨h,_⟩)
    · have hn : n = 0 := by omega
      subst n
      exact Set.eq_empty_of_forall_notMem fun i hi => Fin.elim0 (e.symm ⟨i,hi⟩)
    · contradiction
  · intro hs
    subst s
    exact Or.inl ⟨0,rfl,⟨Equiv.equivOfIsEmpty _ _⟩⟩

theorem equipotent {s t : Set ℕ} {i : ℕ} (hs : size s i) (ht : size t i) :
    Nonempty (s ≃ t) := by
  rcases hs with ⟨m,hm,⟨e⟩⟩ | ⟨hi,hs⟩ <;> rcases ht with ⟨n,hn,⟨f⟩⟩ | ⟨hj,ht⟩
  · have h : m = n := by omega
    subst n
    exact ⟨e.symm.trans f⟩
  · omega
  · omega
  · have := infinite_coe_iff.mpr hs
    have := infinite_coe_iff.mpr ht
    exact nonempty_equiv_of_countable

private theorem finite_test (s : Set ℕ) (n : ℕ) :
    Nonempty (Fin n ≃ s) ↔
      ∃ f : Fin n → ℕ, Injective f ∧ ∀ j, j ∈ s ↔ ∃ k, f k = j := by
  constructor
  · rintro ⟨e⟩
    refine ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, fun j => ⟨?_,?_⟩⟩
    · intro hj
      exact ⟨e.symm ⟨j,hj⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
    · rintro ⟨k,rfl⟩
      exact (e k).property
  · rintro ⟨f,hf,h⟩
    let g := fun k => (⟨f k, (h (f k)).mpr ⟨k,rfl⟩⟩ : s)
    refine ⟨Equiv.ofBijective g ⟨fun _ _ he => hf (congrArg Subtype.val he),?_⟩⟩
    intro a
    obtain ⟨k,hk⟩ := (h _).mp a.property
    exact ⟨k,Subtype.ext hk⟩

theorem measurable {s : X → Set ℕ} (h : ∀ j, Measurable (fun x => j ∈ s x)) (i : ℕ) :
    Measurable (fun x => size (s x) i) := by
  simp only [size, finite_test, infinite_iff_exists_gt]
  apply Measurable.or
  · refine Measurable.exists fun n => Measurable.and measurable_const ?_
    refine Measurable.exists fun f => Measurable.and measurable_const ?_
    exact Measurable.forall fun j => (h j).iff measurable_const
  · refine Measurable.and measurable_const ?_
    exact Measurable.forall fun a => Measurable.exists fun b => (h b).and measurable_const

def remainder (sorts : X → ℕ → ℕ → Prop) (x : X) : Set ℕ :=
  {j | ∀ n, ¬ sorts x n j}

theorem remainder_measurable {sorts : X → ℕ → ℕ → Prop}
    (h : ∀ n j, Measurable (fun x => sorts x n j)) (i : ℕ) :
    Measurable (fun x => size (remainder sorts x) i) :=
  measurable (fun j => Measurable.forall fun n => (h n j).not) i

end Unused

/-! ## Borel pieces in the original space of presentations -/

namespace Labels
variable {D : Occurrences X} {B : Blocks D} {R : ℕ → Type v} (L : Labels B R)
  (σ : Normal.Formula R 0) {Z : Type*} [MeasurableSpace Z] (input : X → Z)
  (sorts : Z → ℕ → ℕ → Prop)

/-- Forget both infinitude witnesses and the equivalence check. The
function `input` can forget prior restrictions such as cofinality. -/
def original (x : L.positions.Domain) : Z := input x.val.val.val

theorem original_embedding (h : MeasurableEmbedding input) :
    MeasurableEmbedding (L.original input) :=
  h.comp ((MeasurableEmbedding.subtype_coe D.large_borel).comp
    ((MeasurableEmbedding.subtype_coe L.lawful_measurable).comp
      (MeasurableEmbedding.subtype_coe L.positions.large_borel)))

def accepted (i : ℕ) : Set L.positions.Domain :=
  {x | L.code x ∈ Relational.models σ ∧
    Unused.size (Unused.remainder sorts (L.original input x)) i}

theorem accepted_measurable (h : MeasurableEmbedding input)
    (hs : ∀ n j, Measurable (fun z => sorts z n j)) (i : ℕ) :
    MeasurableSet (L.accepted σ input sorts i) :=
  (L.code_measurable (Relational.models_measurable σ)).inter
    (((Unused.remainder_measurable hs i).comp (L.original_embedding input h).measurable).setOf)

def forget (i : ℕ) (x : L.accepted σ input sorts i) : Z := L.original input x

theorem forget_embedding (h : MeasurableEmbedding input)
    (hs : ∀ n j, Measurable (fun z => sorts z n j)) (i : ℕ) :
    MeasurableEmbedding (L.forget σ input sorts i) :=
  (L.original_embedding input h).comp
    (MeasurableEmbedding.subtype_coe (L.accepted_measurable σ input sorts h hs i))

def part (i : ℕ) : Set Z := Set.range (L.forget σ input sorts i)

theorem part_measurable (h : MeasurableEmbedding input)
    (hs : ∀ n j, Measurable (fun z => sorts z n j)) (i : ℕ) :
    MeasurableSet (L.part σ input sorts i) :=
  (L.forget_embedding σ input sorts h hs i).measurableSet_range

omit [MeasurableSpace Z] in
theorem in_some_part (z : Z) :
    (∃ i, z ∈ L.part σ input sorts i) ↔
    ∃ x, L.original input x = z ∧ L.code x ∈ Relational.models σ := by
  constructor
  · rintro ⟨i,x,rfl⟩
    exact ⟨x,rfl,x.property.1⟩
  · rintro ⟨x,rfl,hx⟩
    obtain ⟨i,hi⟩ := Unused.exists_size (Unused.remainder sorts (L.original input x))
    exact ⟨i,⟨x,hx,hi⟩,rfl⟩

variable (h : MeasurableEmbedding input) (hs : ∀ n j, Measurable (fun z => sorts z n j))

noncomputable def decode (i : ℕ) (z : L.part σ input sorts i) : Relational.models σ :=
  let x := (L.forget_embedding σ input sorts h hs i).equivRange.symm z
  ⟨L.code x,x.property.1⟩

theorem decode_measurable (i : ℕ) :
    Measurable (fun z => (L.decode σ input sorts h hs i z).val) :=
  L.code_measurable.comp (measurable_subtype_coe.comp
    (L.forget_embedding σ input sorts h hs i).equivRange.symm.measurable)

theorem decode_at (i : ℕ) (x : L.accepted σ input sorts i) :
    (L.decode σ input sorts h hs i ⟨L.forget σ input sorts i x,mem_range_self x⟩).val = L.code x := by
  change L.code ((L.forget_embedding σ input sorts h hs i).equivRange.symm
    ⟨L.forget σ input sorts i x,mem_range_self x⟩).val = L.code x
  rw [MeasurableEmbedding.equivRange_symm_apply_mk]

omit [MeasurableSpace Z] in
theorem unused_size {i : ℕ} {z : Z} (hz : z ∈ L.part σ input sorts i) :
    Unused.size (Unused.remainder sorts z) i := by
  obtain ⟨x,rfl⟩ := hz
  exact x.property.2

end Labels

/-! ## Connecting the readout to the counting argument -/

namespace Labels

open FirstOrder VaughtChallenge

variable {D : Occurrences X} {B : Blocks D} {R : ℕ → Type v} (L : Labels B R)
  (σ : Normal.Formula R 0) {J : Language.{0,0}} (T : J.Theory)
  (input : X → Tables J) (sorts : Tables J → ℕ → ℕ → Prop)

/-- The Borel fields of `Decoding` follow from the readout. The remaining
hypotheses are statements about isomorphism and existence of models.
They refer directly to the two quotient enumerations, before the partition
by the size of the unused set. -/
noncomputable def decoding (h : MeasurableEmbedding input)
    (hs : ∀ n j, Measurable (fun z => sorts z n j))
    (small : (cls '' {M : NatModel T |
      ¬ ∃ x, L.original input x = tables M ∧ L.code x ∈ Relational.models σ}).Countable)
    (lift : ∀ (M N : NatModel T) (x y : L.positions.Domain),
      L.original input x = tables M → L.original input y = tables N →
      Nonempty (Unused.remainder sorts (tables M) ≃ Unused.remainder sorts (tables N)) →
      ∀ hx hy, (Relational.iso σ).r ⟨L.code x,hx⟩ ⟨L.code y,hy⟩ → Isomorphic M N)
    (respect : ∀ (M N : NatModel T) (x y : L.positions.Domain),
      L.original input x = tables M → L.original input y = tables N →
      Unused.remainder sorts (tables M) = ∅ → Unused.remainder sorts (tables N) = ∅ →
      ∀ hx hy, Isomorphic M N → (Relational.iso σ).r ⟨L.code x,hx⟩ ⟨L.code y,hy⟩)
    (onto : ∀ a : Relational.models σ, ∃ (M : NatModel T) (x : L.positions.Domain),
      L.original input x = tables M ∧ Unused.remainder sorts (tables M) = ∅ ∧
      ∃ hx, (Relational.iso σ).r ⟨L.code x,hx⟩ a) :
    Decoding T (Relational.models σ) (Relational.iso σ) := by
  let get (i : ℕ) (z : L.part σ input sorts i) :=
    (L.forget_embedding σ input sorts h hs i).equivRange.symm z
  have get_eq (i : ℕ) (z : L.part σ input sorts i) :
      L.original input (get i z).val = z.val := by
    rcases z with ⟨_,x,rfl⟩
    exact congrArg (L.forget σ input sorts i)
      ((L.forget_embedding σ input sorts h hs i).equivRange_symm_apply_mk x)
  refine ⟨L.part σ input sorts,L.part_measurable σ input sorts h hs,
    L.decode σ input sorts h hs,L.decode_measurable σ input sorts h hs,?_,?_,?_,?_⟩
  · apply small.mono
    apply image_mono
    intro M hM he
    obtain ⟨i,hi⟩ := (L.in_some_part σ input sorts (tables M)).mpr he
    exact hM i hi
  · intro i M N hm hn he
    let a : L.part σ input sorts i := ⟨tables M,hm⟩
    let b : L.part σ input sorts i := ⟨tables N,hn⟩
    have hu := Unused.equipotent (L.unused_size σ input sorts hm) (L.unused_size σ input sorts hn)
    exact lift M N (get i a).val (get i b).val (get_eq i a) (get_eq i b)
      hu (get i a).property.1 (get i b).property.1 he
  · intro M N hm hn he
    let a : L.part σ input sorts 0 := ⟨tables M,hm⟩
    let b : L.part σ input sorts 0 := ⟨tables N,hn⟩
    exact respect M N (get 0 a).val (get 0 b).val (get_eq 0 a) (get_eq 0 b)
      ((Unused.zero_iff _).mp (L.unused_size σ input sorts hm))
      ((Unused.zero_iff _).mp (L.unused_size σ input sorts hn))
      (get 0 a).property.1 (get 0 b).property.1 he
  · intro a
    obtain ⟨M,x,he,hu,hx,ha⟩ := onto a
    let z : L.accepted σ input sorts 0 :=
      ⟨x,hx,(Unused.zero_iff _).mpr (by rw [he]; exact hu)⟩
    have hm : tables M ∈ L.part σ input sorts 0 := ⟨z,he⟩
    refine ⟨M,hm,?_⟩
    have hv : L.decode σ input sorts h hs 0 ⟨tables M,hm⟩ = ⟨L.code x,hx⟩ := by
      have hz : (⟨tables M,hm⟩ : L.part σ input sorts 0) =
          ⟨L.forget σ input sorts 0 z,mem_range_self z⟩ := Subtype.ext he.symm
      rw [hz]
      exact Subtype.ext (L.decode_at σ input sorts h hs 0 z)
    rw [hv]
    exact ha

end Labels
end Transfer.Readout

#print axioms Transfer.Readout.Labels.decoding
#print axioms Transfer.Readout.Labels.realizes
#print axioms Transfer.Readout.Rows.branch
#print axioms Transfer.Readout.Edges.vertices
#print axioms Transfer.Readout.large_iff

