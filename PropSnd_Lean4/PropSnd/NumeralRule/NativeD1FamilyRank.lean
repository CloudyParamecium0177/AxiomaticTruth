import PropSnd.NumeralRule.NativeD1BoxFamilies
import PropSnd.NumeralRule.PositiveHistoryNativeD1StepPR

/-! Exact D1 applied to the opaque diagonal biconditional. The rank of the
box, the box premise list, the rank of the diagonal and its premise list
are mutually independent internal inputs. -/
namespace PropSnd.NumeralRule.NativeD1Wire
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize FinitePAProof NativeSeedFour
open NativeOpaqueCircuit (Circuit seedFive seedFive_checked)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

open private reindex from PropSnd.NumeralRule.NativeGroundBoxSeed
open private checkedState checkedNext from PropSnd.NumeralRule.NativeSentenceProofFold

open NamedEncode PropSnd.Arithmetic.Code PropSnd.Witness WitnessVectorBase
open NativeLobOpaqueDiagonal PositiveHistory

/-- Input ⟪r,J,i,K⟫; old sentence w(i,K), output P_r(J,w(i,K)). -/
def rankArg (w seed : Program) : Program :=
  let r := Program.fst .arg
  let J := Program.fst (.snd .arg)
  let iK := Program.snd (.snd .arg)
  .pair r (.pair J (.pair (.call w iK)
    (.call seed (.pair (.fst iK) (.pair (.snd iK) J)))))

theorem rankArg_exact (w seed : Program) (r J i K : V) :
    (rankArg w seed).eval ⟪r,J,i,K⟫ = ⟪r,J,w.eval ⟪i,K⟫,seed.eval ⟪i,K,J⟫⟫ := by
  simp only [rankArg,Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_arg,
    Program.eval_call,pi₁_pair,pi₂_pair]

def rankProof (w seed : Program) := Program.call nativeD1FoldP (rankArg w seed)
def rankTarget (w seed : Program) := Program.call (nativeD1CodeP false) (rankArg w seed)

theorem rank_checked (w seed : Program) (r J i K : V)
    (h : Proof 0 (seed.eval ⟪i,K,J⟫)
      (encodeFormula (Internal.atCode vectorNamedProvability 0 J (w.eval ⟪i,K⟫)))) :
    let t := encodeFormula (Internal.atCode vectorNamedProvability r J (w.eval ⟪i,K⟫))
    Proof 0 ((rankProof w seed).eval ⟪r,J,i,K⟫) t ∧ (rankTarget w seed).eval ⟪r,J,i,K⟫ = t := by
  dsimp only [rankProof,rankTarget]
  rw [Program.eval_call,Program.eval_call,rankArg_exact,nativeD1CodeP_exact]
  exact ⟨nativeD1FoldP_checked _ _ _ _ h,rfl⟩

def oldRankP (base : Semisentence ℒₒᵣ 2) := rankProof (oldDiagonalP base) (oldBoxP base)
def oldRankTarget (base : Semisentence ℒₒᵣ 2) := rankTarget (oldDiagonalP base) (oldBoxP base)

theorem oldRankP_primrec (base : Semisentence ℒₒᵣ 2) : Primrec (Native.run (oldRankP base)) :=
  Native.run_primrec _

attribute [local irreducible] oldDiagonalP oldBoxP nativeD1FoldP

theorem oldRankP_checked (base : Semisentence ℒₒᵣ 2) (r J i K : V) :
    let t := encodeFormula (Internal.atCode vectorNamedProvability r J (oldDiagonal base i K))
    Proof 0 ((oldRankP base).eval ⟪r,J,i,K⟫) t ∧ (oldRankTarget base).eval ⟪r,J,i,K⟫ = t := by
  have h := (oldBoxP_checked base i K J).1
  rw [←oldDiagonalP_exact] at h
  have k := rank_checked (oldDiagonalP base) (oldBoxP base) r J i K h
  rw [oldDiagonalP_exact] at k
  exact k

theorem paVerifiesOldRank (base : Semisentence ℒₒᵣ 2) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesOutputs (oldRankP base) (oldRankTarget base) := by
  apply pa_outputs
  intro M _ _ x
  have e : x = ⟪π₁ x,π₁ (π₂ x),π₁ (π₂ (π₂ x)),π₂ (π₂ (π₂ x))⟫ := by simp
  have h := oldRankP_checked base (π₁ x) (π₁ (π₂ x)) (π₁ (π₂ (π₂ x))) (π₂ (π₂ (π₂ x)))
  rw [e,h.2]
  exact h.1

def familyRankP (w : Wire) (h : IsTheoremFamily w) := rankProof w.value (familyZeroP w h)
def familyRankTarget (w : Wire) (h : IsTheoremFamily w) := rankTarget w.value (familyZeroP w h)

theorem familyRankP_primrec (w : Wire) (h : IsTheoremFamily w) :
    Primrec (Native.run (familyRankP w h)) := Native.run_primrec _

attribute [local irreducible] rankProof rankTarget familyZeroP vectorNamedProvability encodeFormula
theorem familyRankP_checked (w : Wire) (h : IsTheoremFamily w) (r J i K : V) :
    let t := encodeFormula (Internal.atCode vectorNamedProvability r J (w.value.eval ⟪i,K⟫))
    Proof 0 ((familyRankP w h).eval ⟪r,J,i,K⟫) t ∧ (familyRankTarget w h).eval ⟪r,J,i,K⟫ = t :=
  by simpa only [familyRankP,familyRankTarget] using
       (rank_checked w.value (familyZeroP w h) r J i K (familyZeroP_checked w h i K J).1)

theorem paVerifiesFamilyRank (w : Wire) (h : IsTheoremFamily w) :
    (𝗣𝗔 : ArithmeticTheory) ⊢ verifiesOutputs (familyRankP w h) (familyRankTarget w h) := by
  apply pa_outputs
  intro M _ _ x
  have e : x = ⟪π₁ x,π₁ (π₂ x),π₁ (π₂ (π₂ x)),π₂ (π₂ (π₂ x))⟫ := by simp
  have hh := familyRankP_checked w h (π₁ x) (π₁ (π₂ x)) (π₁ (π₂ (π₂ x))) (π₂ (π₂ (π₂ x)))
  rw [e,hh.2]
  exact hh.1

end
end PropSnd.NumeralRule.NativeD1Wire
