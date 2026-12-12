import TruthLib.PAAssignmentClosure
import TruthLib.ModernFiniteDisjunction
import Foundation.FirstOrder.Incompleteness.Definability

/-! # Assignment to the remaining bound slots of internally long prefixes -/
namespace TruthLib.PAAxiomPrefixes
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bootstrapping.Arithmetic (numeral numeral_substs numeral_semiterm numeral_shift)
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def numeralVector (e : M) : M :=
  termFvAssignVec (len e) e (fvarVec (len e))

private theorem fvarVec_terms (n : M) : IsUTermVec ℒₒᵣ n (fvarVec n) :=
  (isSemitermVec_fvarVec (L := ℒₒᵣ) n 0).isUTerm

instance numeralVector_definable : 𝚺ᴬ₁-Function₁ (numeralVector : M → M) := by
  unfold numeralVector
  definability

@[simp] theorem numeralVector_len (e : M) : len (numeralVector e) = len e := by
  exact len_termFvAssignVec (fvarVec_terms (len e))

theorem numeralVector_nth {e i : M} (hi : i < len e) :
    (numeralVector e).[i] = numeral e.[i] := by
  rw [numeralVector, nth_termFvAssignVec (fvarVec_terms _) hi, nth_fvarVec _ _ hi, termFvAssign_fvar]

@[simp] theorem numeralVector_zero : numeralVector (0 : M) = 0 := by
  exact nth_ext' (0 : M) (by simp) (by simp) (by simp)

theorem numeralVector_semiterVec (e : M) : IsSemitermVec ℒₒᵣ (len e) 0 (numeralVector e) := by
  refine IsSemitermVec.iff.mpr ⟨numeralVector_len e, ?_⟩
  intro i hi
  rw [numeralVector_nth hi]
  exact numeral_semiterm _ _

theorem numeralVector_shift (e : M) : termShiftVec ℒₒᵣ (len e) (numeralVector e) = numeralVector e := by
  have ht := (numeralVector_semiterVec e).isUTerm
  apply nth_ext' (len e) (by simp [ht]) (by simp)
  intro i hi
  rw [nth_termShiftVec ht hi, numeralVector_nth hi, numeral_shift]

/-- Reading an opened formula against numeric assignments is exactly literal
simultaneous numeral substitution in the closed de Bruijn body. -/
theorem fvAssign_subst_fvarVec {p n e : M} (hp : (ℒₒᵣ).IsSemisentence n p) (he : len e = n) :
    fvAssign e (subst ℒₒᵣ (fvarVec n) p) = subst ℒₒᵣ (numeralVector e) p := by
  rw [← he, fvAssign_subst (isSemitermVec_fvarVec _ 0) (he ▸ hp.isSemiformula),
    fvAssign_eq_self hp, numeralVector]

private theorem numeralVector_adjoin (a e : M) :
    numeralVector (a ∷ e) = numeral a ∷ numeralVector e := by
  apply nth_ext' (len e+1) (by simp) (by simp)
  intro i hi
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · rw [numeralVector_nth (by simp)]
    simp
  · rw [numeralVector_nth (by simpa using hi), nth_adjoin_succ,
      nth_adjoin_succ, numeralVector_nth (by simpa using hi)]

/-- One exact quantifier step for de Bruijn-coded numeric assignments. -/
theorem subst_numeralVector_all_instance {p e : M}
    (hp : IsSemiformula ℒₒᵣ (len e+1) p) (a : M) :
    substs1 ℒₒᵣ (numeral a) (subst ℒₒᵣ (qVec ℒₒᵣ (numeralVector e)) p) =
      subst ℒₒᵣ (numeralVector (a ∷ e)) p := by
  rw [substs1_subst_qVec (numeralVector_semiterVec e) hp (numeral_semiterm 0 a),
    numeralVector_adjoin]

theorem subst_numeralVector_closes {p n e : M} (hp : (ℒₒᵣ).IsSemisentence n p)
    (he : len e = n) : (ℒₒᵣ).IsSentence (subst ℒₒᵣ (numeralVector e) p) :=
  (he ▸ hp).subst (numeralVector_semiterVec e) (numeralVector_shift e)

/-- Compositional quantifier step for a code with all its remaining bound
slots instantiated by an internal vector of numeral values. -/
theorem numeralVector_true_all {T : M → Prop}
    (allT : ∀ {p : M}, (ℒₒᵣ).IsSemisentence 1 p →
      (T (qqAll p) ↔ ∀ a : M, T (substs1 ℒₒᵣ (numeral a) p)))
    {p n e : M} (hp : (ℒₒᵣ).IsSemisentence (n + 1) p) (he : len e = n) :
    T (subst ℒₒᵣ (numeralVector e) (qqAll p)) ↔
      ∀ a : M, T (subst ℒₒᵣ (numeralVector (a ∷ e)) p) := by
  have h := numeralVector_semiterVec e
  rw [← he] at hp
  have hc : (ℒₒᵣ).IsSemisentence 1 (subst ℒₒᵣ (qVec ℒₒᵣ (numeralVector e)) p) := by
    have hw : IsSemitermVec ℒₒᵣ (len e+1) 1 (qVec ℒₒᵣ (numeralVector e)) := by simpa using h.qVec
    apply hp.subst hw
    rw [termShift_qVec h, numeralVector_shift]
  rw [substs_all hp.isSemiformula.isUFormula, allT hc]
  exact forall_congr' fun a => by rw [subst_numeralVector_all_instance hp.isSemiformula a]

private theorem nlt_closed {n t u : M} (ht : (ℒₒᵣ).IsClosedSemiterm n t)
    (hu : (ℒₒᵣ).IsClosedSemiterm n u) :
    (ℒₒᵣ).IsSemisentence n (Bootstrapping.Arithmetic.qqNLT t u) := by
  apply Language.IsSemisentence.of_shift_eq
  · simp [Bootstrapping.Arithmetic.qqNLT, ht.isSemiterm, hu.isSemiterm]
  · have hv : IsUTermVec ℒₒᵣ 2 (?[t,u] : M) :=
      (IsSemitermVec.doubleton.mpr ⟨ht.isSemiterm, hu.isSemiterm⟩).isUTerm
    rw [Bootstrapping.Arithmetic.qqNLT, shift_nrel (by simp) hv,
      termShiftVec_cons₂ ht.isSemiterm.isUTerm hu.isSemiterm.isUTerm, ht.termShift_eq, hu.termShift_eq]

/-- Guarded universal truth using exactly the internal numeral-vector
assignment. The body may have any internal arity. -/
theorem numeralVector_true_ball {T : M → Prop}
    (allT : ∀ {p : M}, (ℒₒᵣ).IsSemisentence 1 p →
      (T (qqAll p) ↔ ∀ a : M, T (substs1 ℒₒᵣ (numeral a) p)))
    (orT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (p ^⋎ q) ↔ T p ∨ T q))
    (nltT : ∀ a b : M, T (Bootstrapping.Arithmetic.qqNLT (numeral a) (numeral b)) ↔ ¬a < b)
    {p n e : M} (hp : (ℒₒᵣ).IsSemisentence (n + 1) p) (he : len e = n) (b : M) :
    T (subst ℒₒᵣ (numeralVector e) (qqBall (numeral b) p)) ↔
      ∀ a < b, T (subst ℒₒᵣ (numeralVector (a ∷ e)) p) := by
  have hnum : (ℒₒᵣ).IsClosedSemiterm (n+1) (numeral b) := .numeral _ _
  have hvar : (ℒₒᵣ).IsClosedSemiterm (n+1) (^#0 : M) := by
    exact .of_termShift_eq (by simp) (termShift_bvar 0)
  have htest := nlt_closed hvar hnum
  rw [qqBall, numeralVector_true_all allT (Language.IsSemisentence.or_iff.mpr ⟨htest,hp⟩) he]
  apply forall_congr'
  intro a
  have hw : len (a ∷ e) = n+1 := by simp [he]
  have hn : (numeralVector (a ∷ e)).[0] = numeral a := by rw [numeralVector_adjoin]; simp
  rw [substs_or htest.isSemiformula.isUFormula hp.isSemiformula.isUFormula,
    orT (subst_numeralVector_closes htest hw) (subst_numeralVector_closes hp hw),
    subst_qqNLT hvar.isSemiterm.isUTerm hnum.isSemiterm.isUTerm,
    termSubst_bvar, hn, numeral_substs (numeralVector_semiterVec (a ∷ e)), nltT]
  tauto

private theorem qqAlls_remaining_arity {p m : M} (hp : (ℒₒᵣ).IsSemisentence m p)
    (k : M) (hk : k ≤ m) : (ℒₒᵣ).IsSemisentence (m-k) (qqAlls p k) := by
  refine .of_shift_eq ?_ (by rw [shift_qqAlls hp.isSemiformula.isUFormula, hp.shift_eq])
  exact IsSemiformula.qqAlls (by
    rw [sub_add_self_of_le hk]
    exact hp.isSemiformula)

private theorem remaining_arity_succ {k m : M} (hk : k < m) :
    m-k = m-(k+1)+1 := by
  rw [← Arithmetic.sub_sub, sub_add_self_of_le
    (le_tsub_of_add_le_left (by simpa [add_comm] using (lt_iff_succ_le.mp hk)))]

/-- Truth of the ordinary (not artificially bounded) universal prefix
follows from all numeric assignments to its matrix. The induction is on a
coded trace of the auxiliary formula closure, not on an unbounded
quantification over assignments in the expanded language. -/
theorem qqAlls_truth_of_arithmetic_closure {T : M → Prop}
    (ind : PAInductionTruth.TraceInduction T)
    (allT : ∀ {p : M}, (ℒₒᵣ).IsSemisentence 1 p →
      (T (qqAll p) ↔ ∀ a : M, T (substs1 ℒₒᵣ (numeral a) p)))
    (closure : M → M → M) [𝚺ᴬ₁-Function₂ closure]
    (closureOK : ∀ {p n : M}, (ℒₒᵣ).IsSemisentence n p →
      (T (closure p n) ↔ ∀ w : M, len w = n → T (subst ℒₒᵣ (numeralVector w) p)))
    {p m : M} (hp : (ℒₒᵣ).IsSemisentence m p)
    (matrix : ∀ w : M, len w = m → T (subst ℒₒᵣ (numeralVector w) p)) :
    T (qqAlls p m) := by
  let f (k : M) : M := closure (qqAlls p k) (m-k)
  have hf : 𝚺ᴬ₁-Function₁ f := by unfold f; definability
  have base : T (f 0) := by simpa [f] using (closureOK hp).mpr matrix
  have all := FirstOrderReflection.trace_of_arithmetic_function ind f m base (by
    intro k hk ht
    have hk' : k+1 ≤ m := lt_iff_succ_le.mp hk
    have hprev := qqAlls_remaining_arity hp k hk.le
    have hcur := qqAlls_remaining_arity hp (k+1) hk'
    have prev := (closureOK hprev).mp ht
    apply (closureOK hcur).mpr
    intro w hw
    have hprev' : (ℒₒᵣ).IsSemisentence ((m-(k+1))+1) (qqAlls p k) := by
      simpa only [← remaining_arity_succ hk] using hprev
    rw [qqAlls_succ, numeralVector_true_all allT hprev' hw]
    intro a
    apply prev (a ∷ w)
    rw [len_adjoin, hw, remaining_arity_succ hk])
  have hfinal := qqAlls_remaining_arity hp m le_rfl
  have h := (closureOK hfinal).mp all (0 : M) (by simp)
  have hzero : IsSemiformula ℒₒᵣ 0 (qqAlls p m) := by simpa using hfinal.isSemiformula
  have hid : subst ℒₒᵣ (0 : M) (qqAlls p m) = qqAlls p m :=
    subst_eq_self hzero (IsSemitermVec.nil (0 : M)) (by simp)
  simpa only [numeralVector_zero, hid] using h

/-- Every code accepted by the Foundation induction axiom recognizer is
sentence-typed, including arbitrary internal closure lengths. -/
theorem inductionR_sentence {r : M} (hr : InductionR (fun _ => True) r) :
    (ℒₒᵣ).IsSentence r := by
  obtain ⟨m, _, p, _, rfl, hp, hs, hn, _⟩ := hr
  have hclose : (ℒₒᵣ).IsSemisentence m p := .of_shift_eq (hn ▸ hp.isSemiformula) hs
  simpa only [tsub_self] using qqAlls_remaining_arity hclose m le_rfl

/-- The actual Foundation inductive-axiom recognizer is sound once the
arithmetic bounded closure reader is available. -/
theorem inductionR_truth_of_arithmetic_closure {T : M → Prop}
    (ind : PAInductionTruth.TraceInduction T)
    (impT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (imp ℒₒᵣ p q) ↔ (T p → T q)))
    (allT : ∀ {p : M}, (ℒₒᵣ).IsSemisentence 1 p →
      (T (qqAll p) ↔ ∀ a : M, T (substs1 ℒₒᵣ (numeral a) p)))
    (zeroStep : ∀ {K : M}, (ℒₒᵣ).IsSemisentence 1 K →
      (T (substs1 ℒₒᵣ (Bootstrapping.Arithmetic.qqAdd (numeral 0) (numeral 1)) K) ↔
       T (substs1 ℒₒᵣ (numeral 1) K)))
    (closure : M → M → M) [𝚺ᴬ₁-Function₂ closure]
    (closureOK : ∀ {p n : M}, (ℒₒᵣ).IsSemisentence n p →
      (T (closure p n) ↔ ∀ w : M, len w = n → T (subst ℒₒᵣ (numeralVector w) p)))
    {r : M} (hr : InductionR (fun _ => True) r) : T r := by
  obtain ⟨m, _, p, _, rfl, hp, hs, hn, K, _, hK, _, he⟩ := hr
  have hclose : (ℒₒᵣ).IsSemisentence m p := .of_shift_eq (hn ▸ hp.isSemiformula) hs
  apply qqAlls_truth_of_arithmetic_closure ind allT closure closureOK hclose
  intro w hw
  rw [← fvAssign_subst_fvarVec hclose hw, he]
  exact PAInductionTruth.indBodyVal_true_under_assignment impT allT zeroStep ind hK w

end TruthLib.PAAxiomPrefixes
