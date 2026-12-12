import PropSnd.NumeralRule.PositiveHistoryEta
import PropSnd.NumeralRule.Parity
import PropSnd.NumeralRule.NamedPremiseEncode

/-! Specialize the eta wrapper's odd-parity generator using the actual
named-to-native finite PA extension checker and a literal singleton list
containing the signed prefix. The positive-history formula generator
and Aω cutoff checker remain explicit inputs. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.NumeralRule
open scoped LO.FirstOrder.Arithmetic Classical

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def prefixTheoryP : Program :=
  .ins (.pair .zero (.call signedPrefixP .arg)) .zero

theorem prefixTheoryP_exact (p z : V) :
    prefixTheoryP.eval ⟪p,z⟫ = !⟦signedPrefix p z⟧ := by
  have h0 : lh (0:V) = 0 := by simpa only [emptyset_def] using (lh_empty (V := V))
  simp [prefixTheoryP, signedPrefix, seqCons, emptyset_def, h0]

theorem singleton_encoded (a : V) :
    NamedEncode.encodePremises !⟦a⟧ = !⟦NamedEncode.encodeFormula a⟧ := by
  have hl : lh !⟦a⟧ = (1 : V) := by simp
  have h0 : znth !⟦a⟧ (0:V) = a :=
    (singleton_seq a).znth_eq_of_mem (by simp [mem_singleton_seq_iff])
  change NamedEncode.premisePrefix !⟦a⟧ (lh !⟦a⟧) = _
  rw [hl,show (1:V) = 0+1 from (zero_add 1).symm,
    NamedEncode.premisePrefix_succ,NamedEncode.premisePrefix_zero,h0]

theorem prefix_base_exact (p z w : V) :
    Semiformula.Evalbm V ![prefixTheoryP.eval ⟪p,z⟫, w] NamedEncode.namedProvability ↔
      FinitePAProof.Provable !⟦NamedEncode.encodeFormula (signedPrefix p z)⟧
        (NamedEncode.encodeFormula w) := by
  rw [NamedEncode.namedProvability_exact]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,prefixTheoryP_exact,singleton_encoded]

/-- Actual odd parity sentence with K the literal PA-extension singleton. -/
noncomputable def sigmaOneP : Program :=
  .call (Parity.sigmaProgram NamedEncode.namedProvability)
    (.pair (.fst .arg) (.pair (.call prefixTheoryP .arg) .one))

theorem sigmaOneP_exact (p z : V) :
    sigmaOneP.eval ⟪p,z⟫ =
      Parity.sigma NamedEncode.namedProvability !⟦signedPrefix p z⟧ 1 p := by
  simp [sigmaOneP,Parity.sigma,prefixTheoryP_exact]

theorem sent_sigmaOneP (p z : V) : Code.Sent (sigmaOneP.eval ⟪p,z⟫) := by
  rw [sigmaOneP_exact]
  exact Parity.sent_sigma NamedEncode.namedProvability _ _ _

theorem sigmaOneP_ge (p z : V) : p ≤ sigmaOneP.eval ⟪p,z⟫ := by
  rw [sigmaOneP_exact]
  exact Parity.sigma_size NamedEncode.namedProvability _ _ _

noncomputable def etaWithSigma (test hist : Program) : Program := etaProgram test sigmaOneP hist

theorem etaWithSigma_primrec (test hist : Program) :
    Primrec (Native.run (etaWithSigma test hist)) := Native.run_primrec _

theorem etaWithSigma_sent (test hist : Program) (s : V) (hs : Code.Sent s)
    (legalHist : ∀ p z : V, CanonicalSignTable p z → Code.Sent (hist.eval ⟪p,⟪z,s⟫⟫)) :
    Code.Sent ((etaWithSigma test hist).eval s) :=
  etaProgram_sent test sigmaOneP hist s hs (fun p z _ => sent_sigmaOneP p z) legalHist

theorem truth_etaWithSigma_selected {U : V → Prop} (cl : Clauses U)
    (ind : (PropSnd.Arithmetic.Object.expanded U).toStruc ⊧
      PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (test hist : Program) (p s : V) (hs : Code.Sent s)
    (hp : (BoundedCutoff.inclusive test).eval s = p+1)
    (legalHist : ∀ z, CanonicalSignTable p z → Code.Sent (hist.eval ⟪p,⟪z,s⟫⟫)) :
    ∃ z, CanonicalSignTable p z ∧ U (signedPrefix p z) ∧
      (U ((etaWithSigma test hist).eval s) ↔
        if U (Parity.sigma NamedEncode.namedProvability !⟦signedPrefix p z⟧ 1 p)
        then U (hist.eval ⟪p,⟪z,s⟫⟫) else U s) := by
  simpa only [etaWithSigma,sigmaOneP_exact] using
    truth_eta_selected cl ind test sigmaOneP hist p s hs hp
      (fun z _ => sent_sigmaOneP p z) legalHist

end PropSnd.NumeralRule.PositiveHistory
