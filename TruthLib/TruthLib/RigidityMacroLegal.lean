import TruthLib.RigidityReflectionSpecifiedStage
import TruthLib.RigidityNegationCertificate

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem macro_matrix_cast {n : ℕ} (e : Fin n → ℕ) :
    (↑(matrixToVec (V := ℕ) e) : V) = matrixToVec (fun i => (e i : V)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [matrixToVec_succ,Matrix.vecHead,Matrix.vecTail,adjoin_def,nat_cast_pair,Function.comp_def,ih]

theorem macro_termVec_legal {n k : ℕ} (v : Fin n → ClosedSemiterm ℒₒᵣ k) :
    IsSemitermVec ℒₒᵣ (n : V) (k : V) ((matrixToVec (fun i => (⌜v i⌝ : ℕ)) : ℕ) : V) := by
  let tw : SemitermVec V ℒₒᵣ n k := fun i => ⌜v i⌝
  have he : (↑(matrixToVec (V := ℕ) (fun i => (⌜v i⌝ : ℕ))) : V) = tw.val := by
    rw [macro_matrix_cast]
    unfold SemitermVec.val
    congr 1
    funext i
    simp [tw, ← Semiterm.empty_quote_eq, Semiterm.empty_quote_eq_encode]
  rw [he]
  exact tw.isSemitermVec

theorem Macro.modelRaw_legal (f : Macro k) (s p : V)
    (hs : IsSemiformula ℒₒᵣ 1 s) (hp : IsSemiformula ℒₒᵣ 1 p) :
    IsSemiformula ℒₒᵣ (k : V) (f.modelRaw s p) := by
  induction f with
  | const f => simpa [Macro.modelRaw,Sentence.quote_eq_encode] using
      (Sentence.quote_isSemiformula (V := V) f)
  | sigma => simpa [Macro.modelRaw] using hs
  | pi => simpa [Macro.modelRaw] using hp
  | subst f v ih => exact IsSemiformula.subst ih (macro_termVec_legal v)
  | conj f g ihf ihg | disj f g ihf ihg => simp [Macro.modelRaw,ihf,ihg]
  | neg f ih => simp [Macro.modelRaw,ih]
  | all f ih | exs f ih => simpa [Macro.modelRaw] using ih

theorem Macro.negEdge_exact (f : Macro k) (s p y : V)
    (hs : IsSemiformula ℒₒᵣ 1 s) (hp : IsSemiformula ℒₒᵣ 1 p) :
    (∃ C : V, V ⊧/![C, f.modelRaw s p, y] negCertificate.val) ↔
    y = (Macro.neg f).modelRaw s p :=
  negCertificate_iff _ _ (f.modelRaw_legal s p hs hp).isUFormula

open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic

private theorem ssnum1_legal (c : V) (f : ArithmeticSemisentence 2) :
    IsSemiformula ℒₒᵣ 1 (substNumeralParams 1 ((⌜f⌝ : ℕ) : V) c) := by
  have hf : IsSemiformula ℒₒᵣ (2 : V) ((⌜f⌝ : ℕ) : V) := by
    simpa [Sentence.quote_eq_encode] using (Sentence.quote_isSemiformula (V := V) f)
  apply IsSemiformula.subst hf
  simp [Matrix.vecHead, Matrix.vecTail]

theorem modelStageStep_legal (x : V)
    (hs : IsSemiformula ℒₒᵣ 1 (π₁ x)) (hp : IsSemiformula ℒₒᵣ 1 (π₂ x)) :
    IsSemiformula ℒₒᵣ 1 (π₁ (modelStageStep x)) ∧
    IsSemiformula ℒₒᵣ 1 (π₂ (modelStageStep x)) := by
  unfold modelStageStep
  simp only [pi₁_pair,pi₂_pair,IsSemiformula.or]
  exact ⟨⟨hs, ssnum1_legal _ sigmaTemplate⟩, ⟨hp, ssnum1_legal _ piTemplate⟩⟩

instance specifiedStage_defined : 𝚺ᴬ₁-Function₁ (specifiedStage : V → V) via stageBlueprint.resultDef :=
  .mk fun v => by
    simpa [specifiedStage,Semiformula.Evalb,Matrix.empty_eq] using
      (stageConstruction (V := V)).result_defined_iff v

instance specifiedStage_definable : 𝚺ᴬ₁-Function₁ (specifiedStage : V → V) :=
  specifiedStage_defined.to_definable

theorem specifiedStage_legal (n : V) :
    IsSemiformula ℒₒᵣ 1 (π₁ (specifiedStage n)) ∧
    IsSemiformula ℒₒᵣ 1 (π₂ (specifiedStage n)) := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  · rw [specifiedStage_zero]
    change IsSemiformula ℒₒᵣ 1 (π₁ (↑(⟪(stageCodes 0).1,(stageCodes 0).2⟫ : ℕ) : V)) ∧
      IsSemiformula ℒₒᵣ 1 (π₂ (↑(⟪(stageCodes 0).1,(stageCodes 0).2⟫ : ℕ) : V))
    rw [nat_cast_pair, pi₁_pair, pi₂_pair]
    constructor
    · simpa [stageCodes,axiomCodes,Sentence.quote_eq_encode] using
        (Sentence.quote_isSemiformula (V := V) (stage 0).Δ₁ch.sigma.val)
    · simpa [stageCodes,axiomCodes,Sentence.quote_eq_encode] using
        (Sentence.quote_isSemiformula (V := V) (stage 0).Δ₁ch.pi.val)
  · rename_i n ih
    rw [specifiedStage_succ]
    exact modelStageStep_legal _ ih.1 ih.2

/-- The bounded witness may be attached to an actual negation edge at
any internally indexed stage, not only to a standard computation. -/
theorem specifiedStage_negEdge_exact (f : Macro k) (n y : V) :
    (∃ C : V, V ⊧/![C, f.modelRaw (π₁ (specifiedStage n)) (π₂ (specifiedStage n)), y]
      negCertificate.val) ↔
    y = (Macro.neg f).modelRaw (π₁ (specifiedStage n)) (π₂ (specifiedStage n)) :=
  f.negEdge_exact _ _ _ (specifiedStage_legal n).1 (specifiedStage_legal n).2

end TruthLib.RigidityFullReflection
