/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.PathLifting
import Transfer.Stabilization

/-!
# One-sided closure for the path lifting argument

We use two different closure operations. First close a finite selection
through a bounded level, including ancestors and all the requested side
nodes. From then on only the image on the distinguished edge is taken,
followed by strong closure in its target. No off-path node is added there.

The argument works with actual representatives. In particular the old
tail is included point by point, even when two representatives of one
class have not yet merged. To restart stabilization it suffices to reach
a single empty slice or a single continuing block.
-/

namespace Transfer.PathLifting
open Audit.Ideals.System Audit.LateCut

variable {Q D : Type} {le : Q → Q → Prop} {canon : ∀ _n k : Nat, (Fin k → Q) → D}

/-- Finite closure through a prescribed last level, as in §4.
The seed need not be closed under the parent maps. -/
def BoundedEnlargement (M : Base le canon) : Prop :=
  ∀ m (s : Family M.U),
    (∀ i, i ≤ m → ∃ l : List M.U, ∀ x, s i x → x ∈ l) →
    (∀ i, i ≤ m → ∀ x, s i x → M.level x = i) →
    ∃ g, M.Closed g m ∧ ∀ i, i ≤ m → ∀ x, s i x → g i x

/-- The least strong set containing the defined images on the
distinguished edge. Since the target is on the path, its selected
representatives have no off-path parent, and no child is selected. -/
structure ForwardClosure (M : Base le canon) where
  next : Nat → (M.U → Prop) → (M.U → Prop)
  closed : ∀ i A, M.closed i A → M.closed (i+1) (next i A)
  onPath : ∀ i A, M.closed i A → ∀ y, next i A y →
    M.parent y = none ∧ ¬ M.child y
  takes : ∀ i A, M.closed i A → ∀ x, A x → ∀ y,
    M.edge none x = some y → next i A y
  least : ∀ i A B, M.closed i A → M.closed (i+1) B →
    (∀ x, A x → ∀ y, M.edge none x = some y → B y) →
    ∀ y, next i A y → B y

variable {M : Base le canon}

theorem BoundedEnlargement.add (h : BoundedEnlargement M)
    {f : Family M.U} {m : Nat} (hf : M.Closed f m) (x : M.U) (hx : M.level x ≤ m) :
    ∃ g, M.Closed g m ∧ g (M.level x) x ∧ ∀ i, i ≤ m → ∀ y, f i y → g i y := by
  let s : Family M.U := fun i y => f i y ∨ (M.level x = i ∧ y = x)
  have finite (i) (hi : i ≤ m) : ∃ l : List M.U, ∀ y, s i y → y ∈ l := by
    obtain ⟨l,hl⟩ := M.finite i _ (hf.1 i hi)
    refine ⟨x :: l,?_⟩
    rintro y (hy|⟨_,rfl⟩)
    · exact List.mem_cons_of_mem x (hl y hy)
    · exact List.mem_cons_self
  have timed (i) (hi : i ≤ m) : ∀ y, s i y → M.level y = i := by
    rintro y (hy|⟨eq,rfl⟩)
    · exact M.timed i _ (hf.1 i hi) _ hy
    · exact eq
  obtain ⟨g,hg,inc⟩ := h m s finite timed
  exact ⟨g,hg,inc _ hx _ (.inr ⟨rfl,rfl⟩),fun i hi y hy => inc i hi y (.inl hy)⟩

namespace ForwardClosure
variable (C : ForwardClosure M)

/-- Monotonicity follows from the least-strong-superset property. -/
theorem mono {i A B} (ha : M.closed i A) (hb : M.closed i B)
    (sub : ∀ x, A x → B x) : ∀ y, C.next i A y → C.next i B y :=
  C.least i A _ ha (C.closed i B hb)
    (fun x hx => C.takes i B hb x (sub x hx))

/-- A continuing block is carried in full. Strong closure adds nothing,
since the next block is itself strong. This also handles an empty slice. -/
theorem on_slice {i} {A : M.X → Prop} (ha : Slice M.S i A) :
    C.next i (image M.pt A) = image M.pt (push M.S.step A) := by
  have ca := M.strong ha
  funext y
  apply propext
  constructor
  · refine C.least _ _ _ ca (M.strong ha.step) ?_ y
    rintro _ ⟨u,hu,rfl⟩ z h
    rw [M.onPath] at h
    exact ⟨_,⟨u,hu,rfl⟩,Option.some.inj h⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact C.takes _ _ ca _ ⟨u,hu,rfl⟩ _ (M.onPath u)

def Iterates (f : Family M.U) (m : Nat) : Prop :=
  ∀ i, m ≤ i → f (i+1) = C.next i (f i)

/-- A previously stabilized tail is an actual sequence of strong
closures of images, not just a sequence with the same quotient. -/
theorem iterates_of_settled {f : Family M.U} {m} (h : M.Settled f m) :
    C.Iterates f m := by
  obtain ⟨a,r,eq⟩ := h
  intro i hi
  rw [eq i hi,eq (i+1) (Nat.le.step hi)]
  unfold Base.tail
  rw [r.next i hi,C.on_slice (r.sliceAt hi)]

/-- Keep the selected levels through m, then follow the path alone. -/
def follow (g : Family M.U) (m : Nat) : Family M.U
  | 0 => g 0
  | i+1 => if i < m then g (i+1) else C.next i (follow g m i)

theorem before {g : Family M.U} {m i} (hi : i ≤ m) :
    C.follow g m i = g i := by
  cases i with
  | zero => rfl
  | succ i => rw [follow, ite_eq_left (show i < m from hi)]

theorem after (g : Family M.U) (m) : C.Iterates (C.follow g m) m := by
  intro i hi
  rw [follow, ite_eq_right (Nat.not_lt.mpr hi)]

theorem closed_at {g : Family M.U} {m} (hg : M.Closed g m) (i) :
    M.closed i (C.follow g m i) := by
  rcases Nat.le_total i m with hi|hi
  · rw [C.before hi]
    exact hg.1 i hi
  · induction hi with
    | refl => rw [C.before (Nat.le_refl _)]; exact hg.1 _ (Nat.le_refl _)
    | @step j hj ih => rw [C.after g m j hj]; exact C.closed _ _ ih

theorem closed_through {g : Family M.U} {m} (hg : M.Closed g m) (r) :
    M.Closed (C.follow g m) r := by
  refine ⟨fun i _ => C.closed_at hg i,?_⟩
  intro i _
  by_cases hi : i < m
  · rw [C.before (show i+1 ≤ m from hi),C.before (Nat.le_of_lt hi)]
    exact hg.2 i hi
  · rw [C.after g m i (Nat.not_lt.mp hi)]
    have hc := C.closed_at hg i
    constructor
    · intro z hz x hx
      rw [(C.onPath _ _ hc z hz).1] at hx
      cases hx
    · intro c h
      rcases h with rfl|⟨z,hz,child,_⟩
      · exact C.takes _ _ hc
      · exact ((C.onPath _ _ hc z hz).2 child).elim

/-- The old tail is included without requiring a global injectivity
property of the partial edge map. -/
theorem retains {g f : Family M.U} {m}
    (hg : M.Closed g m) (hf : ∀ r, M.Closed f r) (run : M.Settled f m)
    (sub : ∀ i, i ≤ m → ∀ x, f i x → g i x) :
    ∀ i x, f i x → C.follow g m i x := by
  intro i
  rcases Nat.le_total i m with hi|hi
  · rw [C.before hi]; exact sub i hi
  · induction hi with
    | refl => rw [C.before (Nat.le_refl _)]; exact sub _ (Nat.le_refl _)
    | @step j hj ih =>
      rw [C.after g m j hj,C.iterates_of_settled run j hj]
      exact C.mono ((hf j).1 _ (Nat.le_refl _)) (C.closed_at hg j) ih


/-- Once an iterate is the image of a slice, it determines the entire
run from that level. The sequence on X is constructed by forward
transport, so the earlier levels of the family require no choices. -/
theorem settled_of_slice {f : Family M.U} {m k} (it : C.Iterates f m)
    (hk : m ≤ k) {A : M.X → Prop} (ha : Slice M.S k A)
    (e : f k = image M.pt A) : M.Settled f k := by
  let a : Family M.X := fun i =>
    Nat.rec (motive := fun _ => M.X → Prop) A (fun _ b => push M.S.step b) (i-k)
  have init : a k = A := by unfold a; rw [Nat.sub_self]; rfl
  have r : Run M.S k a := by
    refine ⟨by rw [init]; exact ha,?_⟩
    intro j hj
    unfold a
    rw [Nat.succ_sub hj]
  refine ⟨a,r,?_⟩
  intro i hi
  unfold Base.tail
  induction hi with
  | refl => rw [init,e]
  | @step j hj ih =>
    rw [it j (Nat.le_trans hk hj),ih,r.next j hj,C.on_slice (r.sliceAt hj)]

/-- Stabilization of sequences with no selections after the initial
one. This hypothesis has no enlargement or extension requirement. -/
def Stabilizes : Prop :=
  ∀ (f : Family M.U) m, M.closed m (f m) → C.Iterates f m →
    ∃ k, m ≤ k ∧ M.Settled f k

theorem stabilizes_of_slice
    (hit : ∀ (f : Family M.U) m, M.closed m (f m) → C.Iterates f m →
      ∃ k, m ≤ k ∧ ∃ A, Slice M.S k A ∧ f k = image M.pt A) :
    C.Stabilizes := by
  intro f m h it
  obtain ⟨k,hk,A,ha,e⟩ := hit f m h it
  exact ⟨k,hk,C.settled_of_slice it hk ha e⟩

/-- The one-sided closure needed for a move in §5.3. -/
theorem hulls (bounded : BoundedEnlargement M) (stabilizes : C.Stabilizes) :
    Hulls M := by
  intro f n settled hf x
  let m := max n (M.level x)
  have hn : n ≤ m := Nat.le_max_left _ _
  have hx : M.level x ≤ m := Nat.le_max_right _ _
  obtain ⟨g,hg,selected,sub⟩ := bounded.add (hf m) x hx
  obtain ⟨k,hk,stop⟩ := stabilizes (C.follow g m) m (C.closed_at hg m) (C.after g m)
  exact ⟨C.follow g m,k,Nat.le_trans hn hk,Nat.le_trans hx hk,
    by rw [C.before hx]; exact selected,
    C.retains hg hf (settled.shift hn) sub,C.closed_through hg,stop⟩

open Audit.Stabilization

/-- Relating a concrete sequence of selected sets to the finite tables
in the stabilization lemma. Empty enumerations have no members.
An infinite chain of isomorphic blocks is represented in the system
of continuing blocks. No assumption that the chain exists is made. -/
structure Tables {I : Type} [LE I] [Std.IsPreorder I]
    (M : Base le canon) (f : Family M.U) (start : Nat) (p : Path I) : Prop where
  rules : Rules p start
  empty : ∀ k, start ≤ k → p.size k = 0 → ∀ x, ¬ f k x
  continuing : ∀ k, start ≤ k →
    (∀ i, k ≤ i → p.block i ∧ p.Iso i) →
    ∃ b, M.S.height b = k ∧ f k = image M.pt (M.S.mem b)

/-- Applying the cofinality and eventual-cardinality argument. -/
theorem Tables.hit {I : Type} [LE I] [Std.IsPreorder I]
    {f : Family M.U} {start : Nat} {p : Path I} (h : Tables M f start p) :
    ∃ k, start ≤ k ∧ ∃ A, Slice M.S k A ∧ f k = image M.pt A := by
  obtain ⟨k,hk,case⟩ := stabilization h.rules
  refine ⟨k,hk,?_⟩
  rcases case with empty|⟨_,blocks⟩
  · refine ⟨fun _ => False,.empty (by simp),?_⟩
    funext x
    apply propext
    exact iff_of_false (h.empty k hk (empty k (Nat.le_refl _)) x)
      (fun ⟨_,hx,_⟩ => hx)
  · obtain ⟨b,hb,eq⟩ := h.continuing k hk
      (fun i hi => ⟨(blocks i hi).1,(blocks i hi).2.2⟩)
    exact ⟨_,.block b hb rfl,eq⟩

/-- The first step discards any off-path material at the last level of
the bounded enlargement. The numerical stabilization rules therefore
need only hold from the following level on. -/
theorem hulls_of_tables {I : Type} [LE I] [Std.IsPreorder I]
    (bounded : BoundedEnlargement M)
    (tables : ∀ (f : Family M.U) m, M.closed m (f m) → C.Iterates f m →
      ∃ p : Path I, Tables M f (m+1) p) : Hulls M := by
  apply C.hulls bounded
  apply C.stabilizes_of_slice
  intro f m h it
  obtain ⟨p,H⟩ := tables f m h it
  obtain ⟨k,hk,rest⟩ := H.hit
  exact ⟨k,Nat.le_trans (Nat.le_succ m) hk,rest⟩

#print axioms hulls
#print axioms hulls_of_tables

end ForwardClosure

/-- A finite selection at just one level. Finiteness is expressed with
a covering list, so no decidable equality on representatives is required. -/
def Selection (M : Base le canon) (i : Nat) (A : M.U → Prop) : Prop :=
  (∃ l : List M.U, ∀ x, A x → x ∈ l) ∧ ∀ x, A x → M.level x = i

/-- An alternative, adjacent-level hypothesis for bounded enlargement.
For a selection at level i+1, first specify the required parents P.
Once a closed level i containing P is given, we can take strong closures
of the selection and of the forward images on included child edges. -/
structure LocalEnlargement (M : Base le canon) : Prop where
  root : ∀ A, Selection M 0 A → ∃ B, M.closed 0 B ∧ ∀ x, A x → B x
  adjacent : ∀ i A, Selection M (i+1) A → ∃ P, Selection M i P ∧
    ∀ B, M.closed i B → (∀ u, P u → B u) →
    ∃ C, M.closed (i+1) C ∧ (∀ z, A z → C z) ∧
      (∀ z, C z → ∀ x, M.parent z = some x → B x) ∧
      ∀ c, (c = none ∨ ∃ z, C z ∧ M.child z ∧ c = some z) →
        ∀ x, B x → ∀ y, M.edge c x = some y → C y

/-- Work back down the levels for parents and up again for images. -/
theorem LocalEnlargement.bounded (L : LocalEnlargement M) : BoundedEnlargement M := by
  intro m
  induction m with
  | zero =>
    intro s finite timed
    obtain ⟨B,hb,inc⟩ := L.root (s 0) ⟨finite 0 (Nat.le_refl _),timed 0 (Nat.le_refl _)⟩
    refine ⟨fun _ => B,⟨?_,fun i hi => (Nat.not_lt_zero i hi).elim⟩,?_⟩
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact hb
    · intro i hi
      obtain rfl := Nat.eq_zero_of_le_zero hi
      exact inc
  | succ m ih =>
    intro s finite timed
    obtain ⟨P,⟨⟨l,hl⟩,ht⟩,build⟩ := L.adjacent m (s (m+1))
      ⟨finite _ (Nat.le_refl _),timed _ (Nat.le_refl _)⟩
    let seed : Family M.U := fun i x => s i x ∨ (i = m ∧ P x)
    have sf (i) (hi : i ≤ m) : ∃ r : List M.U, ∀ x, seed i x → x ∈ r := by
      obtain ⟨r,hr⟩ := finite i (Nat.le.step hi)
      exact ⟨r ++ l,fun x h => List.mem_append.mpr (h.imp (hr x) (fun hx => hl x hx.2))⟩
    have st (i) (hi : i ≤ m) : ∀ x, seed i x → M.level x = i := by
      rintro x (hx|⟨rfl,hx⟩)
      · exact timed i (Nat.le.step hi) x hx
      · exact ht x hx
    obtain ⟨g,hg,inc⟩ := ih seed sf st
    obtain ⟨C,hc,top,link⟩ := build (g m) (hg.1 m (Nat.le_refl _))
      (fun x hx => inc m (Nat.le_refl _) x (.inr ⟨rfl,hx⟩))
    let G : Family M.U := fun i => if i ≤ m then g i else C
    have old (i) (hi : i ≤ m) : G i = g i := ite_eq_left hi
    have last : G (m+1) = C := ite_eq_right (Nat.not_succ_le_self m)
    refine ⟨G,⟨?_,?_⟩,?_⟩
    · intro i hi
      by_cases h : i ≤ m
      · rw [old i h]; exact hg.1 i h
      · obtain rfl : i = m+1 := by omega
        rw [last]
        exact hc
    · intro i hi
      by_cases h : i < m
      · rw [old _ (show i+1 ≤ m from h),old _ (Nat.le_of_lt h)]
        exact hg.2 i h
      · obtain rfl : i = m := by omega
        rw [last,old _ (Nat.le_refl _)]
        exact link
    · intro i hi
      by_cases h : i ≤ m
      · rw [old i h]
        exact fun x hx => inc i h x (.inl hx)
      · obtain rfl : i = m+1 := by omega
        rw [last]
        exact top

#print axioms LocalEnlargement.bounded

end Transfer.PathLifting


namespace Transfer.PathLifting

open Audit.Stabilization

variable {Q D : Type} {le : Q → Q → Prop} {canon : ∀ _n k : Nat, (Fin k → Q) → D}
    {M N : Base le canon} {I : Type} [LE I] [Std.IsPreorder I]

/-- Lemma 5.3 over a fixed identification of the quotient diagrams.
Only bounded extension is needed in the two directions. The one-sided
closure properties follow from the local tests and cofinal deadlines. -/
theorem lift_from_tables (a : ForwardClosure M) (b : ForwardClosure N)
    (am : LocalEnlargement M) (bn : LocalEnlargement N)
    (st : ∀ (f : Family M.U) m, M.closed m (f m) → a.Iterates f m →
      ∃ p : Path I, ForwardClosure.Tables M f (m+1) p)
    (tt : ∀ (f : Family N.U) m, N.closed m (f m) → b.Iterates f m →
      ∃ p : Path I, ForwardClosure.Tables N f (m+1) p)
    (e : Extends M N) (f : Extends N M) (p : Listing M.U) (q : Listing N.U) :
    Nonempty (Iso M N) :=
  lift e f (a.hulls_of_tables am.bounded st) (b.hulls_of_tables bn.bounded tt) p q

#print axioms lift_from_tables
end Transfer.PathLifting
