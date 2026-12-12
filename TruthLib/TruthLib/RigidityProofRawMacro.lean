import TruthLib.RigidityFormulaCompiler

/-! Native proof-formula raw compiler, preserving the exact syntax of
the pinned derivation fixpoint. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping.Derivation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
local notation "L" => ℒₒᵣ

private def Macro.imp (f g : Macro k) := Macro.disj (.neg f) g

private noncomputable def axmTail (sub : Macro 1) : Macro 2 :=
  .exs (.conj (.const “s d C. s < d”)
    (.exs (.conj (.const “p s d C. p < d”)
      (.conj (.const “p s d C. !axmGraph d s p”)
        (.conj (.const “p s d C. p ∈ s”) (.subst sub ![#0]))))))

private noncomputable def coreSigma : Macro 2 :=
  .conj (.const “d C. (∃ fst, !fstIdxDef fst d ∧ !(isFormulaSet L).sigma fst)”)
    (.disj (.const “d C. (∃ s < d, ∃ p < d, !axLGraph d s p ∧ p ∈ s ∧ ∃ np, !(negGraph L) np p ∧ np ∈ s)”)
    (.disj (.const “d C. (∃ s < d, !verumIntroGraph d s ∧ ∃ vrm, !qqVerumDef vrm ∧ vrm ∈ s)”)
    (.disj (.const “d C. (∃ s < d, ∃ p < d, ∃ q < d, ∃ dp < d, ∃ dq < d,
        !andIntroGraph d s p q dp dq ∧ (∃ and, !qqAndDef and p q ∧ and ∈ s) ∧
          (∃ c, !fstIdxDef c dp ∧ !insertDef c p s ∧ dp ∈ C) ∧
          (∃ c, !fstIdxDef c dq ∧ !insertDef c q s ∧ dq ∈ C))”)
    (.disj (.const “d C. (∃ s < d, ∃ p < d, ∃ q < d, ∃ dpq < d,
        !orIntroGraph d s p q dpq ∧ (∃ or, !qqOrDef or p q ∧ or ∈ s) ∧
        ∃ c, !fstIdxDef c dpq ∧ ∃ c', !insertDef c' q s ∧ !insertDef c p c' ∧ dpq ∈ C)”)
    (.disj (.const “d C. (∃ s < d, ∃ p < d, ∃ dp < d,
        !allIntroGraph d s p dp ∧ (∃ all, !qqAllDef all p ∧ all ∈ s) ∧
        ∃ c, !fstIdxDef c dp ∧ ∃ fp, !(freeGraph L) fp p ∧ ∃ ss, !(setShiftGraph L) ss s ∧
        !insertDef c fp ss ∧ dp ∈ C)”)
    (.disj (.const “d C. (∃ s < d, ∃ p < d, ∃ t < d, ∃ dp < d,
        !exsIntroGraph d s p t dp ∧ (∃ ex, !qqExsDef ex p ∧ ex ∈ s) ∧
        !(isSemiterm L).sigma 0 t ∧ ∃ c, !fstIdxDef c dp ∧ ∃ pt, !(substs1Graph L) pt t p ∧
        !insertDef c pt s ∧ dp ∈ C)”)
    (.disj (.const “d C. (∃ s < d, ∃ d' < d,
        !wkRuleGraph d s d' ∧ ∃ c, !fstIdxDef c d' ∧ !bitSubsetDef c s ∧ d' ∈ C)”)
    (.disj (.const “d C. (∃ s < d, ∃ d' < d,
        !shiftRuleGraph d s d' ∧ ∃ c, !fstIdxDef c d' ∧ !(setShiftGraph L) s c ∧ d' ∈ C)”)
    (.disj (.const “d C. (∃ s < d, ∃ p < d, ∃ d₁ < d, ∃ d₂ < d,
        !cutRuleGraph d s p d₁ d₂ ∧
        (∃ c, !fstIdxDef c d₁ ∧ !insertDef c p s ∧ d₁ ∈ C) ∧
        (∃ c, !fstIdxDef c d₂ ∧ ∃ np, !(negGraph L) np p ∧ !insertDef c np s ∧ d₂ ∈ C))”)
      (axmTail .sigma))))))))))

private noncomputable def corePi : Macro 2 :=
  .conj (.const “d C. (∀ fst, !fstIdxDef fst d → !(isFormulaSet L).pi fst)”)
    (.disj (.const “d C. (∃ s < d, ∃ p < d, !axLGraph d s p ∧ p ∈ s ∧ ∀ np, !(negGraph L) np p → np ∈ s)”)
    (.disj (.const “d C. (∃ s < d, !verumIntroGraph d s ∧ ∀ vrm, !qqVerumDef vrm → vrm ∈ s)”)
    (.disj (.const “d C. (∃ s < d, ∃ p < d, ∃ q < d, ∃ dp < d, ∃ dq < d,
        !andIntroGraph d s p q dp dq ∧ (∀ and, !qqAndDef and p q → and ∈ s) ∧
          (∀ c, !fstIdxDef c dp → !insertDef c p s ∧ dp ∈ C) ∧
          (∀ c, !fstIdxDef c dq → !insertDef c q s ∧ dq ∈ C))”)
    (.disj (.const “d C. (∃ s < d, ∃ p < d, ∃ q < d, ∃ dpq < d,
        !orIntroGraph d s p q dpq ∧ (∀ or, !qqOrDef or p q → or ∈ s) ∧
        ∀ c, !fstIdxDef c dpq → ∀ c', !insertDef c' q s → !insertDef c p c' ∧ dpq ∈ C)”)
    (.disj (.const “d C. (∃ s < d, ∃ p < d, ∃ dp < d,
        !allIntroGraph d s p dp ∧ (∀ all, !qqAllDef all p → all ∈ s) ∧
        ∀ c, !fstIdxDef c dp → ∀ fp, !(freeGraph L) fp p → ∀ ss, !(setShiftGraph L) ss s →
          !insertDef c fp ss ∧ dp ∈ C)”)
    (.disj (.const “d C. (∃ s < d, ∃ p < d, ∃ t < d, ∃ dp < d,
        !exsIntroGraph d s p t dp ∧ (∀ ex, !qqExsDef ex p → ex ∈ s) ∧
        !(isSemiterm L).pi 0 t ∧
        ∀ c, !fstIdxDef c dp → ∀ pt, !(substs1Graph L) pt t p → !insertDef c pt s ∧ dp ∈ C)”)
    (.disj (.const “d C. (∃ s < d, ∃ d' < d,
        !wkRuleGraph d s d' ∧ ∀ c, !fstIdxDef c d' → !bitSubsetDef c s ∧ d' ∈ C)”)
    (.disj (.const “d C. (∃ s < d, ∃ d' < d,
        !shiftRuleGraph d s d' ∧ ∀ c, !fstIdxDef c d' → ∀ ss, !(setShiftGraph L) ss c →
        s = ss ∧ d' ∈ C)”)
    (.disj (.const “d C. (∃ s < d, ∃ p < d, ∃ d₁ < d, ∃ d₂ < d,
        !cutRuleGraph d s p d₁ d₂ ∧
        (∀ c, !fstIdxDef c d₁ → !insertDef c p s ∧ d₁ ∈ C) ∧
        (∀ c, !fstIdxDef c d₂ → ∀ np, !(negGraph L) np p → !insertDef c np s ∧ d₂ ∈ C))”)
      (axmTail .pi))))))))))

private noncomputable def succM : Macro 3 :=
  .all (.imp (.const “#0 < !!(Rew.bShift (‘(#0 + (#2 + 1))’ : ArithmeticSemiterm Empty 3))”)
    (.conj
      (.imp (.const “x u ih s. x ∈ u”)
        (.conj (.const “x u ih s. x ≤ s”) (.subst coreSigma (#0 :> #2 :> fun i : Fin 0 => #(BinderNotation.finSuccItr i 4)))))
      (.imp (.conj (.const “x u ih s. x ≤ s”) (.subst corePi (#0 :> #2 :> fun i : Fin 0 => #(BinderNotation.finSuccItr i 4))))
        (.const “x u ih s. x ∈ u”))))

private def zeroStep : 𝚺ᴬ₁.Semisentence 1 := .mkSigma “x. x = 0”

private noncomputable def cseqM : Macro 1 :=
  .conj (.const “s. :Seq s”)
    (.conj (.const “s. ∃ z < s, !zeroStep z ⋯ ∧ 0 ∼[s] z”)
      (.all (.imp (.const “#0 < !!(Rew.bShift (‘(2 * #0)’ : ArithmeticSemiterm Empty 1))”)
        (.imp (.const “i s. ∃ l <⁺ 2 * s, !lhDef l s ∧ i + 1 < l”)
          (.all (.imp (.const “#0 < !!(Rew.bShift (#1 : ArithmeticSemiterm Empty 2))”)
            (.imp (.const “z i s. i ∼[s] z”)
              (.exs (.conj (.const “#0 < !!(Rew.bShift (#2 : ArithmeticSemiterm Empty 3))”)
                (.conj (.subst succM (#0 :> #1 :> #2 :> fun i : Fin 0 => #(BinderNotation.finSuccItr i 4)))
                  (.const “u z i s. i + 1 ∼[s] u”)))))))))))

private noncomputable def resultM : Macro 2 :=
  .exs (.conj (.subst cseqM (#0 :> fun i : Fin 0 => #(BinderNotation.finSuccItr i 3))) (.const “s z u. u ∼[s] z”))

private noncomputable def derivationM : Macro 1 :=
  .exs (.conj (.subst resultM (#0 :> ‘(#1 + 1)’ :> fun i : Fin 0 => #(BinderNotation.finSuccItr i 2))) (.const “ell x. x ∈ ell”))

private noncomputable def derivationOfM : Macro 2 :=
  .conj (.const “d s. !fstIdxDef s d”) (.subst derivationM ![#0])

private noncomputable def proofM : Macro 2 :=
  .exs (.conj (.const “s d φ. !insertDef s φ 0”)
    (.subst derivationOfM ![#1,#0]))

noncomputable def provM : Macro 1 :=
  .exs (.subst proofM ![#0,#1])

noncomputable def provRaw (z : ℕ × ℕ) : ℕ := provM.raw z.1 z.2

theorem provRaw_computable : Computable provRaw := provM.computable_raw

section
variable (T : ArithmeticTheory) [T.Δ₁]
local notation "S" => T.Δ₁ch.sigma.val
local notation "P" => T.Δ₁ch.pi.val

private theorem coreSigma_eval : coreSigma.eval S P = (blueprint T).core.sigma.val := by rfl

private theorem corePi_eval : corePi.eval S P = (blueprint T).core.pi.val := by rfl

private theorem succ_eval : succM.eval S P = (blueprint T).succDef.val := by
  simp only [succM, Macro.imp, Macro.eval, coreSigma_eval, corePi_eval, Fixpoint.Blueprint.succDef, Semiformula.ballLT, ball]
  rfl

private theorem cseq_eval : cseqM.eval S P = (blueprint T).prBlueprint.cseqDef.val := by
  simp only [cseqM, Macro.imp, Macro.eval, succ_eval, PR.Blueprint.cseqDef, Fixpoint.Blueprint.prBlueprint, Semiformula.ballLT, Semiformula.bexsLT, bexs, ball]
  rfl

private theorem result_eval : resultM.eval S P = (blueprint T).limSeqDef.val := by
  simp only [resultM, Macro.eval, cseq_eval, Fixpoint.Blueprint.limSeqDef, PR.Blueprint.resultDef]
  rfl

private theorem derivation_eval : derivationM.eval S P = (derivation T).sigma.val := by
  simp only [derivationM, Macro.eval, result_eval]
  rfl

private theorem derivationOf_eval : derivationOfM.eval S P = (derivationOf T).sigma.val := by
  simp only [derivationOfM, Macro.eval, derivation_eval]
  rfl

private theorem proof_eval : proofM.eval S P = (proof T).sigma.val := by
  simp only [proofM, Macro.eval, derivationOf_eval]
  rfl

private theorem provM_eval : provM.eval S P = (provable T).val := by
  simp only [provM, Macro.eval, proof_eval]
  rfl

end

theorem provRaw_quote (T : ArithmeticTheory) [T.Δ₁] :
    provRaw (⌜T.Δ₁ch.sigma.val⌝, ⌜T.Δ₁ch.pi.val⌝) =
      (⌜(provable T).val⌝ : ℕ) := by
  rw [provRaw, Macro.quote_eq, provM_eval]

end TruthLib.RigidityFullReflection
