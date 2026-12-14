/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import Transfer.Absorb
import Transfer.Orbit
import Transfer.FullReduction
import Transfer.Precise

/-!
# From an infinitary sentence to a complete first-order theory

The input is the full class of nonempty countable models of a sentence,
with functions permitted. The conclusion includes the Borel decoding
on the sorted models outside countably many exceptional classes.
-/

namespace Transfer.AllModels
open FirstOrder
universe u v
variable {L : Language.{u,v}} [Countable L.Symbols]

theorem precise_transfer (p : L.Sentenceω) (h : ThinSource (models p) (iso p)) :
    Precise (iso p) := by
  obtain ⟨σ,hs,f,mf,rf,co⟩ := graph_inclusion p h
  obtain ⟨g,mg,rg,sg⟩ := absorb_countable (Relational.iso σ) (iso p) hs.many
    (Relational.orbit_measurable σ) f mf rf co
  exact Concrete.Readout.precise_of_graph hs (iso p) g mg rg sg

theorem transfer_spectrum (p : L.Sentenceω) (h : ThinSource (models p) (iso p)) :
    CompleteSpectrum (Cardinal.mk (Quotient (iso p))) := by
  obtain ⟨count,T,A,_,many,thin,size,_⟩ := precise_transfer p h
  exact ⟨Concrete.L,count,A.val,size,many,thin⟩

end Transfer.AllModels

#check Transfer.AllModels.precise_transfer
#print axioms Transfer.AllModels.precise_transfer
#print axioms Transfer.AllModels.transfer_spectrum
