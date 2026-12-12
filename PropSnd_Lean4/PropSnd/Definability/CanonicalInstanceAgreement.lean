import PropSnd.Definability.TemplateInstanceSemantics
import PropSnd.Definability.TemplateTermQuote
import PropSnd.Definability.CanonicalTermShift
import PropSnd.Definability.CanonicalTermSubst

namespace PropSnd.Definability
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping
open CanonicalTermValue
variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

private def arAtom (e : List M) (_k r v : M) : Prop :=
  (r = ⌜(Language.Eq.eq : (ℒₒᵣ).Rel 2)⌝ ∧ value (codeEnv e) 0 v.[0] = value (codeEnv e) 0 v.[1]) ∨
  (r = ⌜(Language.LT.lt : (ℒₒᵣ).Rel 2)⌝ ∧ value (codeEnv e) 0 v.[0] < value (codeEnv e) 0 v.[1])

private def Compatible (n : ℕ) (w : M) (e : List M) (u : Fin n → M) : Prop :=
  IsSemitermVec ℒₒᵣ (n : M) (e.length : M) w ∧
  ∃ c : M, (∀ i < (n : M), value (codeEnv e) 0 w.[i] = c.[i]) ∧
    ∀ j : Fin n, c.[(j.val : M)] = u j

private theorem liftCompatible {n w e u} (h : Compatible n w e u) (a : M) :
    Compatible (n+1) (qVec ℒₒᵣ w) (a :: e) (a :> u) := by
  obtain ⟨hw,c,hc,hu⟩ := h
  refine ⟨by simpa [Nat.cast_succ] using hw.qVec, a ∷ c, ?_, ?_⟩
  · intro i hi
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · simp
    · have hj : j < (n : M) := by simpa [Nat.cast_succ] using hi
      simpa using (value_qVec_succ a (codeEnv e) 0 _ w j hw.isUTerm hj).trans (hc j hj)
  · intro j
    cases j using Fin.cases with
    | zero => simp
    | succ j => simpa [Nat.cast_succ] using hu j

private theorem atomsCompatible {n k} (R : (ℒₒᵣ).Rel k)
    (v : Fin k → Semiterm ℒₒᵣ Empty n) {w e u} (h : Compatible n w e u) :
    arAtom e (k : M) (⌜R⌝ : M)
        (termSubstVec ℒₒᵣ (k : M) w
          (SemitermVec.val fun i ↦ (⌜(Rew.emb : Rew ℒₒᵣ Empty n ℕ n) (v i)⌝ : Bootstrapping.Semiterm M ℒₒᵣ n))) ↔
      Semiformula.Evalbm M u (.rel R v) := by
  obtain ⟨hw,c,hc,hu⟩ := h
  let ts : SemitermVec M ℒₒᵣ k n :=
    fun i ↦ (⌜(Rew.emb : Rew ℒₒᵣ Empty n ℕ n) (v i)⌝ : Bootstrapping.Semiterm M ℒₒᵣ n)
  have terms (i : Fin k) :
      value (codeEnv e) 0 (termSubstVec ℒₒᵣ (k:M) w ts.val).[(i.val:M)] =
        FirstOrder.Semiterm.val (standardModel M) u Empty.elim (v i) := by
    have hi : (i.val : M) < (k : M) := by exact_mod_cast i.isLt
    rw [value_termSubstVec_nth hw hc ts.isSemitermVec hi, SemitermVec.val_nth_eq ts i]
    exact value_quote c 0 u hu (v i)
  cases R with
  | eq =>
    change arAtom e (2 : M) (⌜(Language.Eq.eq : (ℒₒᵣ).Rel 2)⌝ : M)
        (termSubstVec ℒₒᵣ 2 w ts.val) ↔ _
    have t0 := terms 0
    have t1 := terms 1
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at t0 t1
    unfold arAtom
    rw [t0, t1]
    simp [← numeral_eq_natCast, GödelQuote.quote]
    rfl
  | lt =>
    change arAtom e (2 : M) (⌜(Language.LT.lt : (ℒₒᵣ).Rel 2)⌝ : M)
        (termSubstVec ℒₒᵣ 2 w ts.val) ↔ _
    have t0 := terms 0
    have t1 := terms 1
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at t0 t1
    unfold arAtom
    rw [t0, t1]
    simp [← numeral_eq_natCast, GödelQuote.quote]
    rfl

private theorem closedTermSemantics (φ : Semisentence ℒₒᵣ 1) (t : M)
    (ht : IsSemiterm ℒₒᵣ 0 t) :
    CodeSemantics arAtom [] (substs1 ℒₒᵣ t (standardCode M φ))
      (Semiformula.Evalbm M ![value 0 0 t] φ) := by
  have h : Compatible 1 (?[t] : M) [] ![value 0 0 t] := by
    refine ⟨by simp [ht], ?[value 0 0 t], ?_, ?_⟩
    · intro i hi
      have : i = 0 := lt_one_iff_eq_zero.mp (by simpa using hi)
      subst i
      simp
    · intro i
      have : i = 0 := Subsingleton.elim _ _
      subst i
      simp
  have cert := templateSemantics_of_atoms arAtom Compatible liftCompatible atomsCompatible φ h
  change CodeSemantics arAtom [] (subst ℒₒᵣ (?[t] : M)
    (⌜(Rewriting.emb φ : SyntacticSemiformula ℒₒᵣ 1)⌝ : M)) (Semiformula.Evalbm M ![value 0 0 t] φ) at cert
  simpa only [substs1, standardCode, ← Sentence.quote_eq_encode, Sentence.quote_def] using cert

/-- Two literal substitution presentations of the same internal code agree
semantically. This also allows nonstandard term codes; free variables, if any,
are read in the fixed free environment zero throughout. -/
theorem closedTermInstance_agreement (φ ψ : Semisentence ℒₒᵣ 1) {t s : M}
    (ht : IsSemiterm ℒₒᵣ 0 t) (hs : IsSemiterm ℒₒᵣ 0 s)
    (eqn : substs1 ℒₒᵣ t (standardCode M φ) = substs1 ℒₒᵣ s (standardCode M ψ)) :
    Semiformula.Evalbm M ![value 0 0 t] φ ↔ Semiformula.Evalbm M ![value 0 0 s] ψ :=
  CodeSemantics.agree arAtom (closedTermSemantics φ t ht) (eqn ▸ closedTermSemantics ψ s hs)

theorem canonicalInstance_agreement : InstanceAgreement M := by
  intro φ ψ x y eqn
  simpa using closedTermInstance_agreement φ ψ (successorNumeral_closed x) (successorNumeral_closed y) eqn

end PropSnd.Definability
