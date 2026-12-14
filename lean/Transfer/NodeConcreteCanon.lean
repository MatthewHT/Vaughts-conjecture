/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.NodeConcreteFacts
import Transfer.NodeConcreteClosed
import Transfer.ModelBorelPresentation
import Transfer.PathTransfer

/-!
# Matching codes on two concrete paths

We use the decoded vertices of the first path as common names.
A comparison of principal diagrams carries every tuple of surviving
representatives on the second path to an occurrence of the same
finite tuple code on the first. This supplies the decorations used
in the bounded extension argument.
-/

namespace Transfer.Concrete.Readout
open DiagramTypes Normal Finset VaughtChallenge PathLifting
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

universe w
variable {R : ℕ → Type w} {σ : Formula R 0} {c : Codes σ}
    (C : Coding c) (A B : Input C.menu.theory)

def canon : ∀ n k : ℕ, (Fin k → (actualPath C A).V) → Spine.Facts :=
  canonical C (actualPath C A).principal

theorem canon_empty (l : ℕ → ℕ) (n : ℕ) (xs : Fin 0 → (spine C B).U)
    (qs : Fin 0 → (actualPath C A).V) :
    (spine C B).facts l n 0 xs = canon C A n 0 qs :=
  (facts_empty C (spine C B) n xs l).trans (canonical_empty C (actualPath C A).principal n qs).symm

private theorem written_symbol (n : ℕ) (d : Entry c) (t : Fin d.val.n → ℕ) :
    tableAt C A n d t ↔ block A.val.val n t (C.code d) := by
  have eq {m : ℕ} (pos : 0 < m) (x : Fin m → ℕ) :
      signature.holds A.val.val
        ⟨.block n (m-1) (C.code d),Nat.sub_add_cancel pos⟩ x ↔
        block A.val.val n x (C.code d) := by
    cases m with
    | zero => exact (Nat.lt_irrefl 0 pos).elim
    | succ _ => rfl
  exact eq (Fin.pos d.val.root) t

theorem written_facts (l : ℕ → ℕ) (b : (actualPath C A).D.Continuing) (k : ℕ)
    (f : Fin k → Fin ((actualPath C A).F.d b).val.n) :
    (spine C A).facts l ((actualPath C A).D.level ((actualPath C A).D.top b).val) k
      (fun i => put C A ((actualPath C A).F.row b (f i)).val) =
    finiteFacts C ((actualPath C A).D.level ((actualPath C A).D.top b).val)
      ((actualPath C A).F.d b) f := by
  let P := actualPath C A
  obtain ⟨n,t,_,ht,he⟩ := P.test.written b
  have eq (i) : P.D.level (P.F.row b i).val = n ∧ (put C A (P.F.row b i).val).val = t i := by
    have e := congrArg Nat.unpair ((put_tag C A (P.F.row b i).val).symm.trans (he i))
    simpa only [Nat.unpair_pair,Prod.mk.injEq] using e
  have lev : P.D.level (P.D.top b).val = n :=
    (congrArg (fun z : P.D.Rep => P.D.level z.val) (P.F.top b).symm).trans (eq _).1
  have sym := (written_symbol C A _ _ _).mp ht
  obtain ⟨_,hx⟩ := ((actualScene C A).blocks n).located sym
  have items : Items A.val.val n ((spine C A).path (n+1)) t := by
    refine ⟨?_,hx.2⟩
    intro i
    rw [← (eq i).2,← (eq i).1]
    exact put_owns C A _
  rw [lev]
  exact facts_on_block C (spine C A) (d := P.F.d b) items sym f _
    (funext fun i => (eq (f i)).2) l

variable {j : (actualPath C B).V ≃ (actualPath C A).V}

theorem record_carries
    (e : (actualPath C B).principal.Carries (actualPath C A).principal j)
    (l : ℕ → ℕ) (b : (actualPath C B).D.Continuing) (k : ℕ)
    (xs : Fin k → (actualPath C B).D.Rep) (hx : ∀ i, (xs i).val ∈ b.val) :
    (spine C B).facts l ((actualPath C B).D.level ((actualPath C B).D.top b).val) k
      (fun i => put C B (xs i).val) =
    canon C A ((actualPath C B).D.level ((actualPath C B).D.top b).val) k
      (fun i => j ((actualPath C B).D.system.cls (xs i))) := by
  cases k with
  | zero => exact canon_empty C A B l _ _ _
  | succ k =>
    let P := actualPath C B
    let Q := actualPath C A
    let v : P.V := P.D.system.cls (P.D.system.top b)
    let n := P.D.level (P.D.top b).val
    choose f hf using fun i => (P.F.mem b (xs i)).mp (hx i)
    have cmp : P.F.Maps b (P.F.block v) :=
      P.F.compare _ _ (by rw [P.F.block_spec]; exact (P.D.orderedBlocks P.F.orders).reflQ _)
    obtain ⟨p,hp⟩ := cmp
    obtain ⟨q,hq⟩ := e v
    let g := q.vertex ∘ p.vertex ∘ f
    have he : Q.principal.vertex (j v) ∘ g = (fun i => j (P.D.system.cls (xs i))) := by
      funext i
      exact (hq _).trans (congrArg j ((hp _).trans (congrArg P.D.system.cls (hf i))))
    have he' : (fun i => put C B (xs i).val) =
        (fun i => put C B (P.F.row b (f i)).val) :=
      funext fun i => congrArg (fun z : P.D.Rep => put C B z.val) (hf i).symm
    refine (congrArg ((spine C B).facts l n (k+1)) he').trans ?_
    refine (written_facts C B l b (k+1) f).trans ?_
    refine (finiteFacts_restrict C n (P.F.d b) (P.principal.d v) p f).trans ?_
    refine (finiteFacts_restrict C n (P.principal.d v) (Q.principal.d (j v)) q
      (p.vertex ∘ f)).trans ?_
    exact (canonical_eq C Q.principal n (Nat.zero_lt_succ k) (j v) g).symm.trans
      (congrArg (canonical C Q.principal n (k+1)) he)

theorem record (e : (actualPath C B).principal.Iso (actualPath C A).principal)
    (l : ℕ → ℕ) (b : (actualPath C B).D.Continuing) (k : ℕ)
    (xs : Fin k → (actualPath C B).D.Rep) (hx : ∀ i, (xs i).val ∈ b.val) :
    (spine C B).facts l ((actualPath C B).D.level ((actualPath C B).D.top b).val) k
      (fun i => put C B (xs i).val) =
    canon C A ((actualPath C B).D.level ((actualPath C B).D.top b).val) k
      (fun i => e.vertex ((actualPath C B).D.system.cls (xs i))) :=
  record_carries C A B e.carries l b k xs hx

theorem self_carries :
    (actualPath C A).principal.Carries (actualPath C A).principal (Equiv.refl _) :=
  fun v => ⟨Restriction.refl ((actualPath C A).principal.d v).property,fun _ => rfl⟩

theorem record_self (l : ℕ → ℕ) (b : (actualPath C A).D.Continuing) (k : ℕ)
    (xs : Fin k → (actualPath C A).D.Rep) (hx : ∀ i, (xs i).val ∈ b.val) :
    (spine C A).facts l ((actualPath C A).D.level ((actualPath C A).D.top b).val) k
      (fun i => put C A (xs i).val) =
    canon C A ((actualPath C A).D.level ((actualPath C A).D.top b).val) k
      (fun i => (actualPath C A).D.system.cls (xs i)) :=
  record_carries C A A (self_carries C A) l b k xs hx

/-- Use the vertex set of A as the common coordinate space. -/
def actualDecorated
    (e : (actualPath C B).principal.Carries (actualPath C A).principal j)
    (l : ℕ → ℕ) :
    Decorated (actualPath C B).D (spine C B).U (· ≤ ·) (canon C A) where
  orders := (actualPath C B).F.orders
  sub := (actualPath C B).F.subblocks
  j := j
  order := e.order
  i := put C B
  level := (spine C B).time
  time := put_time C B
  child := (spine C B).child
  rep := put_rep C B
  parent := (spine C B).pred
  noParent := put_noParent C B
  edge := (spine C B).step
  along := put_along C B
  source := put_source C B
  code := (spine C B).facts l
  canon_empty := canon_empty C A B l
  record := record_carries C A B e l
  closed := (spine C B).Closed
  finite := fun _ _ h => (spine C B).finite h
  timed := fun _ _ h => h.2.1
  empty := (spine C B).closed_empty
  block := closed_block C B
  forward := closed_forward C B
  least := least C B

def actualSelf (l : ℕ → ℕ) :
    Decorated (actualPath C A).D (spine C A).U (· ≤ ·) (canon C A) :=
  actualDecorated C A A (self_carries C A) l

theorem actualUses
    (e : (actualPath C B).principal.Carries (actualPath C A).principal j)
    (l : ℕ → ℕ) : Spine.Uses (spine C B) l (actualDecorated C A B e l) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem selfUses (l : ℕ → ℕ) : Spine.Uses (spine C A) l (actualSelf C A l) :=
  actualUses C A A (self_carries C A) l

/-- Choose the target decoded set as the common set of vertex names
for two paths whose underlying label models are related. -/
theorem common (h : (actualPath C A).principal.Related (actualPath C B).principal)
    (l r : ℕ → ℕ) :
    ∃ (D : Decorated (actualPath C A).D (spine C A).U (· ≤ ·) (canon C B))
      (E : Decorated (actualPath C B).D (spine C B).U (· ≤ ·) (canon C B)),
      Spine.Uses (spine C A) l D ∧ Spine.Uses (spine C B) r E := by
  obtain ⟨e⟩ := Principal.related_iso h
  exact ⟨_,_,actualUses C B A e.carries l,selfUses C B r⟩

end
end Transfer.Concrete.Readout
#print axioms Transfer.Concrete.Readout.record
#print axioms Transfer.Concrete.Readout.actualDecorated
#print axioms Transfer.Concrete.Readout.common
