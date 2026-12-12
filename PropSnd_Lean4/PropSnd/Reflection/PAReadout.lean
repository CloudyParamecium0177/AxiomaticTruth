import PropSnd.Reflection.OldPaperIIEndpoint
import PropSnd.Reflection.OldPrefixBridge

/-! Internal PA reflection at arbitrary assignments. The common proof
depends neither on an added-axiom list nor on a particular application of
reflection. All truth values are read using the original named predicate. -/
namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic

noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne

/-- Original named closed instance of a Foundation arithmetic formula. -/
noncomputable def kernelCloseInstance {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (p e : V) : V :=
  close (kernelDecoder p) (PropSnd.Witness.restr (foundationOddEnv e) (fvl (kernelDecoder p)))

theorem kernelCloseInstance_sent {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (p e : V) :
    Code.Sent (kernelCloseInstance p e) :=
  sent_close (legal_restr _ _)

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Full PA leaf and logical laws. In particular, recognized induction
instances may have arbitrary internal matrix codes and prefix depths. -/
theorem PA_vector_rules {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T) :
    RuleReadout (VectorRead T) (𝗣𝗔 : Theory ℒₒᵣ) :=
  kernelPARules_of_induction_valid cl ind (fun _ h e => recognizes_vector_valid cl ind h e)

/-- Any accepted singleton reads true if the actual checker unfolds into
the ten rules and all its legal non-PA leaves read true at every assignment.
No converse unfolding or standard bound on the set of added axioms is
required. D may depend on internal parameters. Only the numeral clauses
(with vacuous quantification) and the bounded theta instance on T are used. -/
theorem PA_reflection_of_step {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {X D : V → Prop} [𝚫₁.Definable (fun v : Fin 1 → V => D (v 0))]
    (step : ∀ {i}, D i → RuleStep X D i)
    (leaf : ∀ p, IsFormula ℒₒᵣ p → X p →
      p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class ∨ ∀ e, T (kernelCloseInstance p e))
    {p : V} (proof : ∃ d, fstIdx d = {p} ∧ D d) (e : V) :
    T (kernelCloseInstance p e) := by
  have laws := PA_vector_rules cl ind
  have valid (a : V) (ha : IsFormula ℒₒᵣ a) (hx : X a) : ∀ v, VectorRead T a v := by
    rcases leaf a ha hx with base | extra
    · exact laws.axiomTrue a base
    · exact fun v => ⟨legal_restr _ _, extra v⟩
  exact (singleton_readout_of_step ind cl.toAtomBool.atomTrue laws.toLogicalReadout valid step
    (namedSetSentence kernelDecoder kernelScope)
    (fun _ hs => kernelSentence_vector_truth cl ind hs) proof e).2

/-- Direct original-language reflection without REG, for every internally
provable code and every internal assignment. -/
theorem PA_global_reflection_old_codes {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    {T : V → Prop} (ct : (expanded T).toStruc ⊧* CT0) {p : V}
    (hp : (𝗣𝗔 : Theory ℒₒᵣ).Provable p) (e : V) :
    T (kernelCloseInstance p e) := by
  exact PA_reflection_of_step (extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl))))
    (theta_of_CT0 ct) (D := (𝗣𝗔 : ArithmeticTheory).Derivation)
    (X := fun p => p ∈ (𝗣𝗔 : ArithmeticTheory).Δ₁Class)
    (fun h => foundation_step h) (fun _ _ h => .inl h) hp e

end
end PropSnd.Reflection.OldKernel
