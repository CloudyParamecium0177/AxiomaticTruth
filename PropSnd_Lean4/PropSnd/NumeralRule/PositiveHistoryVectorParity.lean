import PropSnd.NumeralRule.PositiveHistoryEtaSigma
import PropSnd.NumeralRule.CountableWitness
import PropSnd.NumeralRule.WitnessVectorDeduction

/-! The positive-history rank compiler and the parity decision must use the
same literal extension chart. This module keeps the Foundation-Seq wrapper
intact and instantiates the arithmetic program with the old Vec checker. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Hilbert.Object
open PropSnd.NumeralRule.CountableWitness PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic Classical

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def vectorPrefixTheoryP : Program := .snoc .zero (.call signedPrefixP .arg)

theorem vectorPrefixTheoryP_exact (p z : V) :
    vectorPrefixTheoryP.eval ⟪p,z⟫ = concat 0 (signedPrefix p z) := by
  simp [vectorPrefixTheoryP,signedPrefix]

noncomputable def vectorPrefixTheory (p z : V) : V :=
  vectorPrefixTheoryP.eval ⟪p,z⟫

noncomputable def vectorSigma (p z b : V) : V :=
  Parity.sigma vectorNamedProvability (vectorPrefixTheory p z) b p

noncomputable def vectorSigmaOneP : Program :=
  .call (Parity.sigmaProgram vectorNamedProvability)
    (.pair (.fst .arg) (.pair (.call vectorPrefixTheoryP .arg) .one))

theorem vectorSigmaOneP_exact (p z : V) :
    vectorSigmaOneP.eval ⟪p,z⟫ = vectorSigma p z 1 := by
  simp [vectorSigmaOneP,vectorSigma,Parity.sigma, vectorPrefixTheory]

theorem vectorSigma_sent (p z b : V) : Sent (vectorSigma p z b) :=
  Parity.sent_sigma vectorNamedProvability _ _ _

theorem vectorSigma_ge (p z b : V) : p ≤ vectorSigma p z b :=
  Parity.sigma_size vectorNamedProvability _ _ _

noncomputable def vectorInitialTheory (p z : V) : V :=
  concat (vectorPrefixTheory p z) (vectorSigma p z 0)

private theorem vectorPrefix_nth (p z i : V) (hi : i < len (vectorPrefixTheory p z)) :
    nth (vectorPrefixTheory p z) i = signedPrefix p z := by
  unfold vectorPrefixTheory at hi ⊢
  rw [vectorPrefixTheoryP_exact] at hi ⊢
  have hL : len (0:V) = 0 := by simp
  have hz : i = 0 := by
    rw [len_concat, hL] at hi
    exact le_antisymm (lt_succ_iff_le.mp hi) (zero_le _)
  have hi0 : i = len (0:V) := hz.trans hL.symm
  rw [hi0,concat_nth_len]

theorem vectorInitialTheory_sent (p z : V) :
    ∀ i < len (vectorInitialTheory p z), Sent (nth (vectorInitialTheory p z) i) := by
  have hPrefix (i : V) (hi : i < len (vectorPrefixTheory p z)) :
      Sent (nth (vectorPrefixTheory p z) i) :=
    (vectorPrefix_nth p z i hi).symm ▸ signedPrefix_sent z p
  unfold vectorInitialTheory
  rw [len_concat]
  intro i hi
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hlt | he
  · rw [concat_nth_lt _ _ hlt]
    exact hPrefix i hlt
  · rw [he,concat_nth_len]
    exact vectorSigma_sent _ _ _

noncomputable def etaWithVectorSigma (test hist : Program) : Program :=
  etaProgram test vectorSigmaOneP hist

theorem etaWithVectorSigma_primrec (test hist : Program) :
    Primrec (Native.run (etaWithVectorSigma test hist)) := Native.run_primrec _

theorem etaWithVectorSigma_sent (test hist : Program) (s : V) (hs : Sent s)
    (legalHist : ∀ p z : V, CanonicalSignTable p z → Sent (hist.eval ⟪p,⟪z,s⟫⟫)) :
    Sent ((etaWithVectorSigma test hist).eval s) :=
  etaProgram_sent test vectorSigmaOneP hist s hs
    (fun p z _ => (vectorSigmaOneP_exact p z).symm ▸ vectorSigma_sent p z 1) legalHist

theorem truth_etaWithVectorSigma_selected {T : V → Prop} (cl : Clauses T)
    (ind : (expanded T).toStruc ⊧
      PropSnd.Hilbert.Object.inductionSentenceRaw sourceCodingB)
    (test hist : Program) (p s : V) (hs : Sent s)
    (hp : (BoundedCutoff.inclusive test).eval s = p+1)
    (legalHist : ∀ z, CanonicalSignTable p z → Sent (hist.eval ⟪p,⟪z,s⟫⟫)) :
    ∃ z, CanonicalSignTable p z ∧ T (signedPrefix p z) ∧
      (T ((etaWithVectorSigma test hist).eval s) ↔
        if T (vectorSigma p z 1) then T (hist.eval ⟪p,⟪z,s⟫⟫) else T s) := by
  simpa only [etaWithVectorSigma,vectorSigmaOneP_exact] using
    truth_eta_selected cl ind test vectorSigmaOneP hist p s hs hp
      (fun z _ => (vectorSigmaOneP_exact p z).symm ▸ vectorSigma_sent p z 1) legalHist

private theorem eq_nat_of_le (n : ℕ) (h : V) (hle : h ≤ (n : V)) :
    ∃ j : ℕ, h = (j : V) := by
  induction n generalizing h with
  | zero => exact ⟨0,le_antisymm hle (by simp)⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hle
    rcases lt_or_eq_of_le hle with lt|eq
    · exact ih h (lt_succ_iff_le.mp lt)
    · exact ⟨n+1,by simpa using eq⟩

/-- The actual vector Σ₁ names a first nonstandard failure. Reflection is
invoked only for the original U and the prefix already true in it. -/
theorem vectorSigmaOne_first_nonstandard {T : V → Prop}
    (cl : Clauses T) (θ : ThetaInduction T)
    (p z : V) (ordinary : ∀ w, Sent w → VBase (vectorPrefixTheory p z) w → T w)
    (hσ : T (vectorSigma p z 1)) :
    ∃ h ≤ p, h%2=1 ∧ Nonstandard h ∧
      T (Parity.q vectorNamedProvability (vectorPrefixTheory p z) h) ∧
      ∀ i<h, ¬T (Parity.q vectorNamedProvability (vectorPrefixTheory p z) i) := by
  obtain ⟨h,hp,hOdd,hTrue,hFirst⟩ :=
    (Parity.sigma_read cl.toAtomBool θ vectorNamedProvability (vectorPrefixTheory p z) 1 p).mp hσ
  refine ⟨h,hp,hOdd,?_,hTrue,hFirst⟩
  intro n
  by_contra! hle
  obtain ⟨i,hi⟩ := eq_nat_of_le n h hle
  rw [hi,Parity.q_exact,FreeGenerator.atCode_eq] at hTrue
  have trueBottom : T (Code.neg (Code.eqn 0 0)) :=
    Internal.generated_sound cl vectorNamedProvability (vectorPrefixTheory p z) ordinary
      i (Code.neg (Code.eqn 0 0)) hTrue
  exact ((cl.neg _ sentZeroEq).mp trueBottom) cl.atomTrue

end PropSnd.NumeralRule.PositiveHistory
