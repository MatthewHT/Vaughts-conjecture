/-
Copyright (c) 2026 Matthew Harrison-Trainor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Harrison-Trainor
-/

import AFKBatch.Gf010b9bf17348
import Transfer.Infinitary
import Transfer.Relational
import Transfer.Translate

/-!
# Specialization to the infinitary density sentence

This is the only module of the reduction requiring the full AFK proof.
The proof of `afkSource` uses the theorem on the natural-number codes.
The original ambient space and its product topology are retained.
-/

namespace Transfer

open FirstOrder Language VaughtConjecture baseLanguage

theorem afkSource :
    ThinSource (ModelsOf densitySentence.{0}) (isoSetoid densitySentence.{0}) :=
  fromSpectrum (structureIsoSetoid baseLanguage.{0}) (fun _ _ => isoSetoid_r_iff)
    Cardinal.aleph0_lt_aleph_one MainTheorem.densitySentence_hasThinAlephOneSpectrum_levels

theorem afkQueries : Countable (Relational.Query baseLanguage.{0}.Relations) :=
  Relational.query_countable

theorem afkPolish : PolishSpace (StructureSpace baseLanguage.{0}) :=
  Relational.polish (R := baseLanguage.{0}.Relations)

theorem afkBorel : BorelSpace (StructureSpace baseLanguage.{0}) :=
  Relational.borel (R := baseLanguage.{0}.Relations)

/-- A sentence for the relational normalization, in the same language. -/
noncomputable def afkFormula : Normal.Formula baseLanguage.{0}.Relations 0 :=
  Translate.translate densitySentence.{0} id

theorem afkNormalized :
    ThinSource (Relational.models afkFormula) (Relational.iso afkFormula) :=
  Translate.normalize densitySentence.{0} afkSource
    (fun _ => Iff.rfl) (fun _ _ => isoSetoid_r_iff)

end Transfer
