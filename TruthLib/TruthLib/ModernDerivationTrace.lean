import TruthLib.ModernTruthBox
import TruthLib.ModernDerivationRules

namespace TruthLib.FirstOrderReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PAInductionTruth (TraceInduction)

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {A : Theory ℒₒᵣ} [A.Δ₁]

private noncomputable def guardCode (G : M → M) (i : M) : M := by
  classical
  exact if Derivation A i then G (fstIdx i) else ^⊤

private instance (G : M → M) [𝚺ᴬ₁-Function₁ G] :
    𝚺ᴬ₁-Function₁ (guardCode (A := A) G) := by
  apply FFL.FirstOrder.Bounding.HierarchySymbol.Definable.of_iff
    (Q := fun v : Fin 2 → M =>
      (Derivation A (v 1) ∧ v 0 = G (fstIdx (v 1))) ∨
        (¬Derivation A (v 1) ∧ v 0 = ^⊤))
  · definability
  · intro v
    by_cases h : Derivation A (v 1) <;> simp [guardCode,h]

/-- Once one arithmetically obtained sentence reads every assignment to a
sequent, the actual internal Foundation proof codes can be checked with
weak positive trace induction alone. We do not use induction on the
external assertion “all assignments satisfy the sequent.” -/
theorem derivation_valid_of_sequent_sentence {T : M → Prop} {R : M → M → Prop}
    (ind : TraceInduction T)
    (bot : ¬ T (^⊥ : M)) (top : T (^⊤ : M))
    (orT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (p ^⋎ q) ↔ T p ∨ T q))
    (negT : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬ T p))
    (laws : RuleReadout R A) (G : M → M) [𝚺ᴬ₁-Function₁ G]
    (gSent : ∀ s, IsFormulaSet ℒₒᵣ s → (ℒₒᵣ).IsSentence (G s))
    (gTruth : ∀ s, IsFormulaSet ℒₒᵣ s → (T (G s) ↔ ∀ e, SeqSat R s e))
    {d : M} (hd : Derivation A d) :
    ∀ e, SeqSat R (fstIdx d) e := by
  classical
  let F := fun (_ : M) i => guardCode (A := A) G i
  have : 𝚺ᴬ₁-Function₂ F := by dsimp [F]; definability
  have hf : ∀ i, (ℒₒᵣ).IsSentence (F 0 i) := by
    intro i
    by_cases h : Derivation A i
    · simpa [F,guardCode,h] using gSent _ (Derivation.case h).1
    · simp [F,guardCode,h]
  have hr : ∀ i, T (F 0 i) ↔ (Derivation A i → ∀ e, SeqSat R (fstIdx i) e) := by
    intro i
    by_cases h : Derivation A i
    · simpa [F,guardCode,h] using gTruth _ (Derivation.case h).1
    · simp [F,guardCode,h,top]
  let H := fun n : M => boxCode F 0 n
  have : 𝚺ᴬ₁-Function₁ H := by dsimp [H]; definability
  have hbox (n : M) : T (H n) ↔ ∀ i < n, T (F 0 i) :=
    boxCode_truth ind bot orT negT F 0 n (fun i _ => hf i)
  have hAll : T (H (d + 1)) := trace_of_arithmetic_function ind H (d+1)
    ((hbox 0).mpr (by simp)) (by
      intro n _ h
      apply (hbox (n+1)).mpr
      intro i hi
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi' | hEq
      · exact (hbox n).mp h i hi'
      · subst i
        apply (hr n).mpr
        intro hp
        exact readout_progress laws hp (fun k hk => (hr k).mp ((hbox n).mp h k hk)))
  exact (hr d).mp ((hbox (d+1)).mp hAll d (by simp)) hd

/-- The conclusion is about Foundation's actual Provable predicate and
its actual singleton sequent, not a substitute first-order proof system. -/
theorem provable_true_of_sequent_sentence {T : M → Prop}
    (ind : TraceInduction T) (bot : ¬ T (^⊥ : M)) (top : T (^⊤ : M))
    (orT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (p ^⋎ q) ↔ T p ∨ T q))
    (negT : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬ T p))
    (laws : RuleReadout (fun p f => T (fvAssign f p)) A)
    (G : M → M) [𝚺ᴬ₁-Function₁ G]
    (gSent : ∀ s, IsFormulaSet ℒₒᵣ s → (ℒₒᵣ).IsSentence (G s))
    (gTruth : ∀ s, IsFormulaSet ℒₒᵣ s → (T (G s) ↔ ∀ f, SeqSat (fun p e => T (fvAssign e p)) s f))
    {p : M} (hp : (ℒₒᵣ).IsSentence p) (proof : Provable A p) : T p := by
  obtain ⟨d, hseq, hd⟩ := proof
  have h := derivation_valid_of_sequent_sentence ind bot top orT negT laws G gSent gTruth hd 0
  rw [hseq] at h
  obtain ⟨q,hmem,ht⟩ := h
  have hq : q = p := by simpa using hmem
  rwa [hq, fvAssign_eq_self hp] at ht

end TruthLib.FirstOrderReflection
