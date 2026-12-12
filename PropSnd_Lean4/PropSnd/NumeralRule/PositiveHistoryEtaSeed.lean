import PropSnd.NumeralRule.PositiveHistoryVectorParity
import PropSnd.NumeralRule.PositiveHistoryDepth
import PropSnd.NumeralRule.WitnessVectorBase
import PropSnd.NumeralRule.HistoryTableReadout

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessTable WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 220000
set_option allowUnsafeReducibility true
attribute [local irreducible] vectorNamedProvability Parity.sigmaProgram

noncomputable def vectorSigmaZeroP : Program :=
  .call (Parity.sigmaProgram vectorNamedProvability)
    (.pair (.fst .arg) (.pair (.call vectorPrefixTheoryP .arg) .zero))

theorem vectorSigmaZeroP_exact (p z : V) :
    vectorSigmaZeroP.eval ⟪p,z⟫ =
      vectorSigma p z 0 := by
  simp [vectorSigmaZeroP,vectorSigma,Parity.sigma,vectorPrefixTheory]

theorem sent_vectorSigmaZeroP (p z : V) : Sent (vectorSigmaZeroP.eval ⟪p,z⟫) := by
  rw [vectorSigmaZeroP_exact]
  exact vectorSigma_sent _ _ _

noncomputable def historySeedP : Program :=
  .snoc (.call vectorPrefixTheoryP .arg) (.call vectorSigmaZeroP .arg)

noncomputable def historySeed (p z : V) : V := historySeedP.eval ⟪p,z⟫

theorem historySeed_exact (p z : V) :
    historySeed p z = concat (concat 0 (signedPrefix p z)) (vectorSigmaZeroP.eval ⟪p,z⟫) := by
  simp [historySeed,historySeedP,vectorPrefixTheoryP_exact]

theorem historySeed_vector_exact (p z : V) : historySeed p z = vectorInitialTheory p z := by
  rw [historySeed_exact,vectorSigmaZeroP_exact,vectorInitialTheory,vectorPrefixTheory,vectorPrefixTheoryP_exact]

theorem historySeed_has_prefix (p z : V) : hasEntry (historySeed p z) (signedPrefix p z) := by
  rw [historySeed_exact]
  let L := concat (0:V) (signedPrefix p z)
  have h : (0:V) < len L := by simp [L]
  change hasEntry (concat L (vectorSigmaZeroP.eval ⟪p,z⟫)) (signedPrefix p z)
  have h' : len L < len (concat L (vectorSigmaZeroP.eval ⟪p,z⟫)) := by simp
  refine ⟨0,h.trans h',?_⟩
  rw [concat_nth_lt _ _ h]
  simp [L]

theorem historySeed_has_sigmaZero (p z : V) : hasEntry (historySeed p z) (vectorSigmaZeroP.eval ⟪p,z⟫) := by
  rw [historySeed_exact]
  let L := concat (0:V) (signedPrefix p z)
  change hasEntry (concat L (vectorSigmaZeroP.eval ⟪p,z⟫)) (vectorSigmaZeroP.eval ⟪p,z⟫)
  exact ⟨len L,by simp,concat_nth_len _ _⟩

noncomputable def historySeedBoundP : Program :=
  .plus .one (maxP (.fst .arg) (maxP (.snd .arg)
    (maxP (.call historySeedP .arg)
      (maxP (.call vectorSigmaZeroP .arg) (.call vectorSigmaOneP .arg)))))

noncomputable def historySeedBound (p z : V) : V := historySeedBoundP.eval ⟪p,z⟫

theorem historySeedBound_exact (p z : V) :
    historySeedBound p z = 1 + max p (max z (max (historySeed p z)
      (max (vectorSigmaZeroP.eval ⟪p,z⟫) (vectorSigmaOneP.eval ⟪p,z⟫)))) := by
  simp [historySeedBound,historySeedBoundP,historySeed]


end PropSnd.NumeralRule.PositiveHistory
