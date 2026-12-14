/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Admissible

/-!
# Chain lengths after attaching one finite ideal

The two shapes use the same numbers for old vertices. A strict chain
below the new top stays in the old vertices, or has a final segment
of fresh vertices. In the second case its old prefix, when present,
ends in the gluing ideal. Replace the fresh segment by the chain
witnessing the original distance bound.
-/

namespace Transfer.Normal.Admission

variable {A : Type} {S T : Shape A} {m : ℕ} {P Q : ℕ → Prop}

namespace GlueDistance

private theorem below {x n : ℕ} (h : Span S.r Q x n) {u : ℕ} (hu : Q u) :
    S.r u x := by
  induction h with
  | zero _ h => exact h _ hu
  | step _ hxy _ ih => exact S.trans ih hxy

private theorem restrict {x n : ℕ} (h : Span S.r P x n) (sub : ∀ y, Q y → P y) :
    Span S.r Q x n := by
  induction h with
  | zero x h => exact .zero x fun y hy => h y (sub y hy)
  | step _ hxy ne ih => exact .step ih hxy ne

private theorem concatenate {x y i j : ℕ} (h : Span S.r Q x i) (hx : P x)
    (t : Span S.r P y j) : ∃ k, Span S.r Q y k ∧ i+j ≤ k := by
  induction t with
  | zero y hy =>
    by_cases e : x = y
    · subst y
      exact ⟨i,h,le_rfl⟩
    exact ⟨i+1,.step h (hy x hx) e,by omega⟩
  | step _ hxy ne ih =>
    obtain ⟨k,hk,hi⟩ := ih
    exact ⟨k+1,.step hk hxy ne,by omega⟩

/-- Predecessors of an old vertex are old. -/
private theorem old_lower {x y : ℕ} (hy : y < S.n) (h : S.r x y) : x < S.n :=
  lt_of_le_of_ne (S.mem h).1 (fun he => hy.ne (S.antisymm (S.top hy.le)
    (show S.r S.n y from he ▸ h)))

/-- F is the fresh final segment, excluding the new top. The two cases
inside the last disjunction distinguish an entirely fresh chain from one
whose last old vertex is z. -/
private theorem split_chain
    (old : ∀ y, y < S.n → ∀ x, T.r x y ↔ S.r x y)
    (cross : ∀ x y, x < S.n → S.n ≤ y → y < T.n → T.r x y → P x)
    {x n : ℕ} (h : Span T.r Q x n) (hx : x < T.n) :
    (x < S.n ∧ Span S.r Q x n) ∨
    (S.n ≤ x ∧ ∃ F : Finset ℕ,
      (∀ a ∈ F, S.n ≤ a ∧ a < T.n ∧ T.r a x) ∧
      ((n < F.card ∧ ∀ a, Q a → a < S.n → P a) ∨
       ∃ z j, P z ∧ Span S.r Q z j ∧ n ≤ j + F.card)) := by
  induction h with
  | zero x hu =>
    by_cases hxo : x < S.n
    · exact Or.inl ⟨hxo,.zero x fun a ha => (old x hxo a).mp (hu a ha)⟩
    have hxf := le_of_not_gt hxo
    refine Or.inr ⟨hxf,{x},?_,Or.inl ⟨by simp,?_⟩⟩
    · intro a ha
      obtain rfl := Finset.mem_singleton.mp ha
      exact ⟨hxf,hx,T.refl hx.le⟩
    · exact fun a ha hao => cross a x hao hxf hx (hu a ha)
  | @step x y n _ hxy ne ih =>
    have hx' : x < T.n := old_lower hx hxy
    rcases ih hx' with ⟨hxo,ho⟩ | ⟨hxf,F,hF,hcase⟩
    · by_cases hyo : y < S.n
      · exact Or.inl ⟨hyo,.step ho ((old y hyo _).mp hxy) ne⟩
      have hyf := le_of_not_gt hyo
      refine Or.inr ⟨hyf,{y},?_,Or.inr ⟨x,n,cross x y hxo hyf hx hxy,ho,by simp⟩⟩
      intro a ha
      obtain rfl := Finset.mem_singleton.mp ha
      exact ⟨hyf,hx,T.refl hx.le⟩
    · have hyf : S.n ≤ y := le_of_not_gt fun hyo =>
        (old_lower hyo ((old y hyo x).mp hxy)).not_ge hxf
      have fresh : y ∉ F := fun hy => ne (T.antisymm hxy (hF y hy).2.2)
      refine Or.inr ⟨hyf,insert y F,?_,?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact ⟨hyf,hx,T.refl hx.le⟩
        obtain ⟨hf,ht,hle⟩ := hF a ha
        exact ⟨hf,ht,T.trans hle hxy⟩
      · rw [Finset.card_insert_of_notMem fresh]
        rcases hcase with ⟨hl,hp⟩ | ⟨z,j,hp,hj,hl⟩
        · exact Or.inl ⟨by omega,hp⟩
        exact Or.inr ⟨z,j,hp,hj,by omega⟩

private theorem fresh_bound (grow : S.n ≤ T.n) (count : T.n ≤ S.n + m)
    {x : ℕ} {F : Finset ℕ} (hF : ∀ a ∈ F, S.n ≤ a ∧ a < T.n ∧ T.r a x) :
    F.card ≤ m := by
  have hs : F ⊆ Finset.range T.n \ Finset.range S.n := by
    intro a ha
    obtain ⟨ho,ht,_⟩ := hF a ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ht,
      fun h => ho.not_gt (Finset.mem_range.mp h)⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_sdiff_of_subset (Finset.range_mono grow), Finset.card_range,
    Finset.card_range] at hc
  omega

private theorem replace_tail (pos : 0 < m) (base : Distance S.r P S.n m)
    (grow : S.n ≤ T.n) (count : T.n ≤ S.n + m)
    (old : ∀ y, y < S.n → ∀ x, T.r x y ↔ S.r x y)
    (cross : ∀ x y, x < S.n → S.n ≤ y → y < T.n → T.r x y → P x)
    (hq : ∀ y, Q y → y < S.n) {n : ℕ} (chain : Span T.r Q T.n n) :
    ∃ k, Span S.r Q S.n k ∧ n ≤ k := by
  cases chain with
  | zero => exact ⟨0,.zero _ (fun y hy => S.top (hq y hy).le),le_rfl⟩
  | @step x _ i h hxt ne =>
    have hx : x < T.n := lt_of_le_of_ne (T.mem hxt).1 ne
    rcases split_chain old cross h hx with ⟨hxo,ho⟩ | ⟨_,F,hF,hcase⟩
    · exact ⟨i+1,.step ho (S.top hxo.le) hxo.ne,le_rfl⟩
    have bound := fresh_bound grow count hF
    obtain ⟨d,hd,hlen⟩ := base
    rcases hcase with ⟨hi,hq'⟩ | ⟨z,j,hz,hj,hi⟩
    · exact ⟨d,restrict hd (fun a ha => hq' a ha (hq a ha)),by omega⟩
    · have hd' := hlen.resolve_right (fun he => he.1 z hz)
      obtain ⟨k,hk,hle⟩ := concatenate hj hz hd
      exact ⟨k,hk,by omega⟩

end GlueDistance

open GlueDistance

/-- Old distance tests can only be lost on gluing. A chain above a fresh
vertex has length at most the number m of vertices in the attached copy. -/
theorem glue_distance {A : Type} {S T : Shape A} {m : ℕ} {P : ℕ → Prop}
    (pos : 0 < m) (base : Distance S.r P S.n m) (grow : S.n ≤ T.n)
    (count : T.n ≤ S.n + m)
    (old : ∀ y, y < S.n → ∀ x, T.r x y ↔ S.r x y)
    (cross : ∀ x y, x < S.n → S.n ≤ y → y < T.n → T.r x y → P x) :
    (∀ Q k, (∀ y, Q y → y < S.n) → Distance T.r Q T.n k → Distance S.r Q S.n k) ∧
    ∀ y, S.n ≤ y → y < T.n → ∀ k, Span T.r (fun x => x = y) T.n k → k ≤ m := by
  constructor
  · rintro Q k hq ⟨n,hn,hlen⟩
    obtain ⟨d,hd,hnd⟩ := replace_tail pos base grow count old cross hq hn
    refine ⟨d,hd,?_⟩
    rcases hlen with h | ⟨e,h⟩
    · exact Or.inl (h.trans hnd)
    exact Or.inr ⟨e,by omega⟩
  · intro y hy _ k chain
    have no_old (x j : ℕ) (h : Span S.r (fun a => a = y) x j) (hx : x < S.n) : False :=
      (old_lower hx (below h rfl)).not_ge hy
    cases chain with
    | zero => exact Nat.zero_le _
    | @step x _ i h hxt ne =>
      have hx := lt_of_le_of_ne (T.mem hxt).1 ne
      rcases split_chain old cross h hx with ⟨hxo,ho⟩ | ⟨_,F,hF,hcase⟩
      · exact (no_old _ _ ho hxo).elim
      have bound := fresh_bound grow count hF
      rcases hcase with ⟨hi,_⟩ | ⟨z,j,hz,hj,_⟩
      · omega
      have hzt : z ≤ S.n := (S.mem (below hj rfl)).2
      have hz' : z ≠ S.n := by
        intro he
        obtain ⟨d,hd,hlen⟩ := base
        have hlong := hlen.resolve_right (fun h => h.1 z hz)
        cases hd with
        | zero => omega
        | step h' hxy hne =>
          have hc := below h' hz
          rw [he] at hc
          exact hne (S.antisymm hxy hc)
      exact (no_old _ _ hj (lt_of_le_of_ne hzt hz')).elim

end Transfer.Normal.Admission

#print axioms Transfer.Normal.Admission.glue_distance
