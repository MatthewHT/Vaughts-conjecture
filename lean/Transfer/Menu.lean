/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Language

namespace Transfer.Concrete

structure Menu where
  list : ℕ → Finset (ℕ × ℕ)
  N : ℕ → ℕ
  F : ℕ → ℕ → ℕ
  span : ∀ {k : ℕ}, ℕ → Finset (Fin k) → Finset (Fin k)
  part : ∀ {k m : ℕ}, ℕ → ℕ → (Fin m → Fin k) → Prop

end Transfer.Concrete

