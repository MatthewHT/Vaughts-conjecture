/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Relational

/-!
# Individual isomorphism classes are Borel

Code a permutation by listing both its value and its inverse value
at each natural number. For a fixed structure, choose the least such
list in each fibre of its orbit map, comparing pairs by their natural
number codes. The minimality tests use only the automorphisms of the
fixed structure. Each test is closed, so the restricted orbit map is a
continuous injection on a closed subset of a Polish space.
-/

namespace Transfer.Relational
open Normal
universe u

namespace Orbit
open Filter Topology

abbrev Lists := ℕ → ℕ × ℕ

def rank (p : ℕ × ℕ) := Nat.pair p.1 p.2

def FirstAt (n : ℕ) (a b : Lists) : Prop :=
  (∀ i < n, a i = b i) → rank (a n) ≤ rank (b n)

theorem unique {a b : Lists} (h : ∀ n, FirstAt n a b) (k : ∀ n, FirstAt n b a) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have e := Nat.le_antisymm (h n ih) (k n (fun i hi => (ih i hi).symm))
    simpa only [rank,Nat.unpair_pair] using congrArg Nat.unpair e

theorem minimum {S : Set Lists} (hc : IsClosed S) (hne : S.Nonempty) :
    ∃ a ∈ S, ∀ b ∈ S, ∀ n, FirstAt n a b := by
  classical
  have step (a : S) (n : ℕ) : ∃ b : S, (∀ i < n, b.val i = a.val i) ∧
      ∀ c : S, (∀ i < n, c.val i = a.val i) → rank (b.val n) ≤ rank (c.val n) := by
    have ex : ∃ m : ℕ, ∃ b : S, (∀ i < n, b.val i = a.val i) ∧ rank (b.val n) = m :=
      ⟨_,a,fun _ _ => rfl,rfl⟩
    obtain ⟨b,h,e⟩ := Nat.find_spec ex
    exact ⟨b,h,fun c g => by rw [e]; exact Nat.find_min' ex ⟨c,g,rfl⟩⟩
  choose pick hn hl using step
  let z : ℕ → S := Nat.rec (motive := fun _ => S) ⟨hne.choose,hne.choose_spec⟩ (fun n a => pick a n)
  let a : Lists := fun i => (z (i+1)).val i
  have eq (i n : ℕ) (lt : i < n) : (z n).val i = a i := by
    change i+1 ≤ n at lt
    induction n,lt using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (hn (z m) m i hm).trans ih
  have lim : Tendsto (fun n => (z n).val) atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    exact (eventually_gt_atTop i).mono fun n hn' => (eq i n hn').symm
  refine ⟨a,hc.mem_of_tendsto lim (Eventually.of_forall (fun n => (z n).property)),?_⟩
  intro b hb n e
  exact hl (z n) n ⟨b,hb⟩ (fun i hi => (e i hi).symm.trans (eq i n hi).symm)

theorem closed_forall {X I : Type*} [TopologicalSpace X] {p : X → I → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem closed_first (n : ℕ) (f : Lists → Lists) (hf : Continuous f) :
    IsClosed {z : Lists | FirstAt n z (f z)} := by
  let C := Fin (n+1) → ℕ × ℕ
  let cut : Lists → (Fin (n+1) → ℕ × ℕ) := fun z i => z i.val
  have hcut : Continuous cut := continuous_pi fun i => continuous_apply i.val
  let test : Set (C × C) := {p | (∀ i : ℕ, ∀ h : i < n,
    p.1 ⟨i,Nat.lt_succ_of_lt h⟩ = p.2 ⟨i,Nat.lt_succ_of_lt h⟩) →
    rank (p.1 (Fin.last n)) ≤ rank (p.2 (Fin.last n))}
  exact (isClosed_discrete test).preimage (hcut.prodMk (hcut.comp hf))

def valid : Set Lists := {z | ∀ i j : ℕ, (z i).1 = j ↔ (z j).2 = i}

theorem valid_closed : IsClosed valid := by
  apply closed_forall
  intro i
  apply closed_forall
  intro j
  exact (isClosed_discrete {p : ℕ × ℕ | p.1 = j ↔ p.2 = i}).preimage
    (((show Continuous (fun z : Lists => z i) from continuous_apply i).fst).prodMk
      (show Continuous (fun z : Lists => z j) from continuous_apply j).snd)

def perm (z : Lists) (h : z ∈ valid) : ℕ ≃ ℕ where
  toFun i := (z i).1
  invFun i := (z i).2
  left_inv i := (h i _).mp rfl
  right_inv i := (h _ i).mpr rfl

def code (e : ℕ ≃ ℕ) : Lists := fun i => (e i,e.symm i)

theorem code_valid (e : ℕ ≃ ℕ) : code e ∈ valid :=
  fun _ _ => e.eq_symm_apply.symm.trans eq_comm

variable {R : ℕ → Type u} (x : Code R)

def act (z : Lists) : Code R := fun q => x ⟨q.1,fun i => (z (q.2 i)).2⟩

theorem act_cont : Continuous (act x) := by
  apply continuous_pi
  rintro ⟨⟨n,r⟩,t⟩
  have h : Continuous (fun s : Fin n → ℕ => x ⟨⟨n,r⟩,s⟩) := continuous_of_discreteTopology
  exact h.comp (continuous_pi (fun i => (continuous_apply (t i)).snd))

theorem act_iff (e : ℕ ≃ ℕ) (y : Code R) :
    act x (code e) = y ↔ Preserves (read x) (read y) e := by
  constructor
  · rintro rfl n r t
    simp only [read,act,code,Function.comp_apply,Equiv.symm_apply_apply]
  · intro h
    funext q
    rcases q with ⟨⟨n,r⟩,t⟩
    have k : act x (code e) ⟨⟨n,r⟩,t⟩ = true ↔ y ⟨⟨n,r⟩,t⟩ = true := by
      simpa only [act,code,read,Function.comp_def,Equiv.apply_symm_apply] using h n r (e.symm ∘ t)
    exact Bool.eq_iff_iff.mpr k

def changeBy (e : ℕ ≃ ℕ) (z : Lists) : Lists := fun i => ((z (e i)).1,e.symm (z i).2)

theorem change_cont (e : ℕ ≃ ℕ) : Continuous (changeBy e) :=
  continuous_pi fun i => (continuous_apply (e i)).fst.prodMk
    ((show Continuous e.symm from continuous_of_discreteTopology).comp (continuous_apply i).snd)

def least : Set Lists := {z | z ∈ valid ∧ ∀ e : {g : ℕ ≃ ℕ // Preserves (read x) (read x) g},
    ∀ n : ℕ, FirstAt n z (changeBy e.val z)}

theorem least_closed : IsClosed (least x) :=
  valid_closed.inter (closed_forall fun e : {g : ℕ ≃ ℕ // Preserves (read x) (read x) g} =>
    closed_forall fun n =>
    closed_first n (changeBy e.val) (change_cont e.val))

theorem comparison {a b : Lists} (ha : a ∈ least x) (hb : b ∈ valid)
    (eq : act x a = act x b) : ∀ n, FirstAt n a b := by
  let g := perm a ha.1
  let f := perm b hb
  let e := f.trans g.symm
  have ga := (act_iff x g (act x b)).mp eq
  have fb := (act_iff x f (act x b)).mp rfl
  have h : Preserves (read x) (read x) e := by
    intro n r t
    exact (fb n r t).trans (by
      simpa only [e,Equiv.trans_apply,Function.comp_def,Equiv.apply_symm_apply] using
        (ga n r (e ∘ t)).symm)
  have he : changeBy e a = b := by
    change changeBy (f.trans g.symm) (code g) = code f
    funext i
    simp [changeBy,code]
  rw [← he]
  exact ha.2 ⟨e,h⟩

theorem least_inj : Set.InjOn (act x) (least x) :=
  fun _ ha _ hb e => unique (comparison x ha hb.1 e) (comparison x hb ha.1 e.symm)

theorem image_iff (y : Code R) :
    y ∈ act x '' least x ↔ ∃ e, Preserves (read x) (read y) e := by
  constructor
  · rintro ⟨z,h,hz⟩
    exact ⟨perm z h.1,(act_iff x (perm z h.1) y).mp hz⟩
  · rintro ⟨e,he⟩
    let S := valid ∩ {z | act x z = y}
    have hc : IsClosed S := valid_closed.inter (isClosed_eq (act_cont x) continuous_const)
    obtain ⟨a,ha,hm⟩ := minimum hc ⟨code e,code_valid e,(act_iff x e y).mpr he⟩
    refine ⟨a,⟨ha.1,?_⟩,ha.2⟩
    intro g
    apply hm
    let f := perm a ha.1
    have hf := (act_iff x f y).mp ha.2
    exact ⟨code_valid (g.val.trans f),(act_iff x (g.val.trans f) y).mpr
      (fun n r t => (g.property n r t).trans (hf n r (g.val ∘ t)))⟩

end Orbit

variable {R : ℕ → Type u} [Countable (Σ n, R n)]

theorem orbit_measurable (σ : Formula R 0) (x : models σ) :
    MeasurableSet {y : models σ | (iso σ).r x y} := by
  let : BorelSpace (Code R) := borel
  have h := (Orbit.least_closed x.val).measurableSet_image_of_continuousOn_injOn
    (Orbit.act_cont x.val).continuousOn (Orbit.least_inj x.val)
  have e : {y : models σ | (iso σ).r x y} =
      Subtype.val ⁻¹' (Orbit.act x.val '' Orbit.least x.val) :=
    Set.ext fun y => (Orbit.image_iff x.val y.val).symm
  rw [e]
  exact measurable_subtype_coe h

end Transfer.Relational
#print axioms Transfer.Relational.orbit_measurable
