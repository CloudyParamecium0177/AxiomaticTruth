import TruthLib.ModernBoundedPrefix
import TruthLib.ModernPrefixAgreement
import TruthLib.PAAxiomPrefixes
import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Hierarchy

namespace TruthLib.FirstOrderReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Bootstrapping.Arithmetic
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Layer k leaves m−k genuine value slots and one outer guard slot;
the next bound uses the guard at slot m−k underneath that binder. -/
private def scopeBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “y m p. y = p”
  succ := .mkSigma “y ih k m p. ∃ j u, !subDef.val j m k ∧ !qqBvarDef u j ∧ !qqBallDef y u ih”

private noncomputable def scopeConstruction : PR.Construction M scopeBlueprint where
  zero := fun v => v 1
  succ := fun v k q => qqBall (^#(v 0-k)) q
  zero_defined := .mk fun v => by simp [scopeBlueprint]
  succ_defined := .mk fun v => by simp [scopeBlueprint, (qqBall_defined (V := M)).df, (sub_defined (V := M)).df]

noncomputable def guardScope (m p k : M) : M := scopeConstruction.result ![m,p] k

@[simp] theorem guardScope_zero (m p : M) : guardScope m p 0 = p := by
  simp [guardScope, scopeConstruction]

@[simp] theorem guardScope_succ (m p k : M) :
    guardScope m p (k+1) = qqBall (^#(m-k)) (guardScope m p k) := by
  simp [guardScope, scopeConstruction]

noncomputable def guardScopeGraph : 𝚺ᴬ₁.Semisentence 4 :=
  scopeBlueprint.resultDef |>.rew (Rew.subst ![#0,#3,#1,#2])

instance guardScope.defined : 𝚺ᴬ₁-Function₃ (guardScope : M → M → M → M) via guardScopeGraph :=
  .mk fun v => by simp [scopeConstruction.result_defined_iff, guardScopeGraph, guardScope]

instance guardScope.definable : 𝚺ᴬ₁-Function₃ (guardScope : M → M → M → M) :=
  guardScope.defined.to_definable

/-- The intended single outer quantifier. The exact instance equation to the
fixed-bound prefix is a separate binding/substitution obligation. -/
noncomputable def universalBoundClosure (m p : M) : M := qqAll (guardScope m p m)


/-- There is one more bound slot than actual value slots at every internal stage. -/
theorem guardScope_arity {m p : M} (hp : IsSemiformula ℒₒᵣ m p) :
    ∀ k ≤ m, IsSemiformula ℒₒᵣ (m-k+1) (guardScope m p k) := by
  intro k
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    intro _
    rw [guardScope_zero, tsub_zero]
    exact isSemiformula_iff.mpr ⟨hp.isUFormula, le_trans hp.bv_le (by simp)⟩
  case succ k ih =>
    intro h
    have hk : k ≤ m := le_trans (by simp) h
    have harity : m-k = m-(k+1)+1 := by
      rw [← Arithmetic.sub_sub, sub_add_self_of_le (le_tsub_of_add_le_left (by simpa [add_comm] using h))]
    have hq := ih hk
    rw [harity] at hq
    rw [guardScope_succ, harity]
    simp [qqBall, Arithmetic.qqNLT, hq]


/-- The old slots are identities; only the current last guard slot is
replaced by the numeral. -/
noncomputable def guardVector (n b : M) : M := concat (bvarVec 0 n) (numeral b)

@[simp] theorem guardVector_len (n b : M) : len (guardVector n b) = n+1 := by
  simp [guardVector, len_bvarVec]

@[simp] theorem guardVector_guard (n b : M) : (guardVector n b).[n] = numeral b := by
  exact concat_nth_len' _ _ (len_bvarVec _ _)

theorem guardVector_value {n i : M} (b : M) (hi : i < n) :
    (guardVector n b).[i] = ^#i := by
  rw [guardVector, concat_nth_lt _ _ (by simpa [len_bvarVec] using hi), nth_bvarVec _ _ _ hi, zero_add]

theorem guardVector_typed (n b : M) : IsSemitermVec ℒₒᵣ (n+1) n (guardVector n b) := by
  apply IsSemitermVec.iff.mpr
  refine ⟨guardVector_len _ _, ?_⟩
  intro i hi
  rcases lt_or_eq_of_le ((add_le_add_iff_right (1 : M)).mp (lt_iff_succ_le.mp hi)) with h | rfl
  · rw [guardVector_value _ h]
    simpa using h
  · simp

theorem qVec_guardVector (n b : M) :
    qVec ℒₒᵣ (guardVector n b) = guardVector (n+1) b := by
  have ht := guardVector_typed n b
  apply nth_ext' (n+1+1) (len_qVec ht.isUTerm) (guardVector_len _ _)
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · rw [nth_qVec_zero, guardVector_value _ (by simp)]
  · have hil : i < n+1 := (add_lt_add_iff_right (1 : M)).mp hi
    rw [nth_qVec_succ ht.isUTerm hil]
    rcases lt_or_eq_of_le ((add_le_add_iff_right (1 : M)).mp (lt_iff_succ_le.mp hil)) with h | rfl
    · rw [guardVector_value _ h, guardVector_value _ ((add_lt_add_iff_right (1 : M)).mpr h), termBShift_bvar]
    · simp


/-- Exact internal substitution of the common bound, not an alpha-equivalence
claim. The matrix can have internal nonstandard arity and logical depth. -/
theorem guardScope_subst {m p : M} (hp : IsSemiformula ℒₒᵣ m p) (b : M) :
    ∀ k ≤ m, subst ℒₒᵣ (guardVector (m-k) b) (guardScope m p k) =
      boundedPrefix (numeral b) p k := by
  intro k
  induction k using ISigma1.sigma1_succ_induction
  · unfold guardVector
    definability
  case zero =>
    intro _
    rw [guardScope_zero, boundedPrefix_zero, tsub_zero]
    exact subst_eq_self_of_le hp (guardVector_typed m b).isUTerm (by simp) (fun i hi => guardVector_value b hi)
  case succ k ih =>
    intro h
    have hk : k ≤ m := le_trans (by simp) h
    have harity : m-k = m-(k+1)+1 := by
      rw [← Arithmetic.sub_sub, sub_add_self_of_le (le_tsub_of_add_le_left (by simpa [add_comm] using h))]
    have hq := guardScope_arity hp k hk
    have ht : IsSemiterm ℒₒᵣ (m-(k+1)+1) (^#(m-(k+1)) : M) := by simp
    rw [guardScope_succ, boundedPrefix_succ]
    rw [show (^#(m-k) : M) = termBShift ℒₒᵣ (^#(m-(k+1))) by rw [termBShift_bvar, harity]]
    rw [subst_qqBall (guardVector_typed (m-(k+1)) b) ht hq.isUFormula,
      qVec_guardVector, ← harity, ih hk, termSubst_bvar, guardVector_guard, numeral_bShift]

/-- The outer guard instance of the actual shifted-prefix construction is
literally the fixed-bound prefix whose truth is established by the trace. -/
theorem universalBoundClosure_instance {m p : M} (hp : IsSemiformula ℒₒᵣ m p) (b : M) :
    substs1 ℒₒᵣ (numeral b) (guardScope m p m) =
      boundedPrefix (numeral b) p m := by
  have h := guardScope_subst hp b m le_rfl
  simpa [guardVector, substs1] using h


/-- No free variables are introduced by the shared-guard Binder. -/
theorem guardScope_closed {m p : M} (hp : (ℒₒᵣ).IsSemisentence m p) :
    ∀ k ≤ m, (ℒₒᵣ).IsSemisentence (m-k+1) (guardScope m p k) := by
  intro k hk
  apply Language.IsSemisentence.of_shift_eq (guardScope_arity hp.isSemiformula k hk)
  revert hk
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; simpa using hp.shift_eq
  case succ k ih =>
    intro hk
    have hk' : k ≤ m := le_trans (by simp) hk
    have hq := (guardScope_arity hp.isSemiformula k hk').isUFormula
    have hn : IsUFormula ℒₒᵣ (Arithmetic.qqNLT (^#0 : M) (^#(m-k))) := by
      simp [Arithmetic.qqNLT]
    rw [guardScope_succ, qqBall, shift_all (by simp [hn,hq]), shift_or hn hq, ih hk']
    simp [Arithmetic.qqNLT, shift_nrel, termShiftVec_cons₂]

theorem universalBoundClosure_sent {m p : M} (hp : (ℒₒᵣ).IsSemisentence m p) :
    (ℒₒᵣ).IsSentence (universalBoundClosure m p) := by
  apply Language.IsSemisentence.all_iff.mpr
  simpa [universalBoundClosure] using guardScope_closed hp m le_rfl

instance universalBoundClosure.definable :
    𝚺ᴬ₁-Function₂ (universalBoundClosure : M → M → M) := by unfold universalBoundClosure; definability


theorem boundedPrefix_closed {m p : M} (hp : (ℒₒᵣ).IsSemisentence m p) (b : M) :
    ∀ k ≤ m, (ℒₒᵣ).IsSemisentence (m-k) (boundedPrefix (numeral b) p k) := by
  have hu : ∀ n, IsSemiterm ℒₒᵣ n (numeral b) := fun n => numeral_semiterm n b
  intro k hk
  apply Language.IsSemisentence.of_shift_eq (boundedPrefix_arity hu hp.isSemiformula k hk)
  revert hk
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _; simpa using hp.shift_eq
  case succ k ih =>
    intro hk
    have hk' : k ≤ m := le_trans (by simp) hk
    have hq := (boundedPrefix_arity hu hp.isSemiformula k hk').isUFormula
    have hn : IsUFormula ℒₒᵣ (Arithmetic.qqNLT (^#0 : M) (numeral b)) := by
      simp [Arithmetic.qqNLT]
    rw [boundedPrefix_succ, qqBall, shift_all (by simp [hn,hq]), shift_or hn hq, ih hk']
    simp [Arithmetic.qqNLT, shift_nrel, termShiftVec_cons₂, (hu 0).isUTerm]

open PAAxiomPrefixes (numeralVector subst_numeralVector_closes numeralVector_true_ball)
open PAInductionTruth (TraceInduction)

/-- The actual closed assignment code. The padding branch is used only
for arranging a total arithmetic table. -/
noncomputable def numeralRead (p e : M) : M := by
  classical
  exact if (ℒₒᵣ).IsSemisentence (len e) p then subst ℒₒᵣ (numeralVector e) p else ^⊤

instance numeralRead.definable : 𝚺ᴬ₁-Function₂ (numeralRead : M → M → M) := by
  apply FFL.FirstOrder.Bounding.HierarchySymbol.Definable.of_iff
    (Q := fun v : Fin 3 → M =>
      ((ℒₒᵣ).IsSemisentence (len (v 2)) (v 1) ∧ v 0 = subst ℒₒᵣ (numeralVector (v 2)) (v 1)) ∨
      (¬ (ℒₒᵣ).IsSemisentence (len (v 2)) (v 1) ∧ v 0 = ^⊤))
  · definability
  · intro v
    by_cases h : (ℒₒᵣ).IsSemisentence (len (v 2)) (v 1) <;> simp [numeralRead, h]

noncomputable def numeralReader : ArithmeticReader M where
  code := numeralRead
  defCode := numeralRead.definable
  legal := by
    intro p e
    unfold numeralRead
    split
    · next h => exact subst_numeralVector_closes h rfl
    · simp

theorem numeralRead_eq {p n e : M} (hp : (ℒₒᵣ).IsSemisentence n p) (he : len e = n) :
    numeralRead p e = subst ℒₒᵣ (numeralVector e) p := by simp [numeralRead, he, hp]

/-- Exact all-valuation reading of one closed code, for internal arity.
Every truth hypothesis is a local compositional clause or a coded truth trace
induction, never a block-quantifier or global soundness assumption. -/
theorem universalBoundClosure_truth {T : M → Prop} (ind : TraceInduction T)
    (top : T (^⊤ : M)) (bot : ¬T (^⊥ : M))
    (orT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (p ^⋎ q) ↔ T p ∨ T q))
    (negT : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬ T p))
    (iffT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (Bootstrapping.iff ℒₒᵣ p q) ↔ (T p ↔ T q)))
    (allT : ∀ {p : M}, (ℒₒᵣ).IsSemisentence 1 p →
      (T (qqAll p) ↔ ∀ a : M, T (substs1 ℒₒᵣ (numeral a) p)))
    (nltT : ∀ a b : M, T (Bootstrapping.Arithmetic.qqNLT (numeral a) (numeral b)) ↔ ¬a < b)
    {p m : M} (hp : (ℒₒᵣ).IsSemisentence m p) :
    T (universalBoundClosure m p) ↔ ∀ e, len e = m → T (subst ℒₒᵣ (numeralVector e) p) := by
  have agree (b : M) :
      PrefixAgreement (fun q e => T (numeralRead q e)) b (numeral b) p m m := by
    apply prefixAgreement_of_trace numeralReader ind top bot orT negT iffT
    intro k hk e he
    change (T (numeralRead _ _) ↔ ∀ a < b, T (numeralRead _ _))
    have hk' : k ≤ m := le_trans (by simp) hk
    have hbody := boundedPrefix_closed hp b k hk'
    have harity : m-k = m-(k+1)+1 := by
      rw [← Arithmetic.sub_sub, sub_add_self_of_le (le_tsub_of_add_le_left (by simpa [add_comm] using hk))]
    have houter := boundedPrefix_closed hp b (k+1) hk
    rw [boundedPrefix_succ] at houter
    rw [numeralRead_eq houter he.1]
    apply (numeralVector_true_ball allT orT nltT (harity ▸ hbody) he.1 b).trans
    apply forall_congr'
    intro a
    apply imp_congr_right
    intro _
    rw [numeralRead_eq hbody (by rw [harity]; simp [he.1])]
  have hguard := guardScope_closed hp m le_rfl
  have hroot (b : M) : (ℒₒᵣ).IsSentence (boundedPrefix (numeral b) p m) := by
    simpa using boundedPrefix_closed hp b m le_rfl
  unfold universalBoundClosure
  rw [allT (by simpa using hguard)]
  simp only [universalBoundClosure_instance hp.isSemiformula]
  have hrootRead (b : M) :
      numeralRead (boundedPrefix (numeral b) p m) 0 = boundedPrefix (numeral b) p m := by
    rw [numeralRead_eq (hroot b) (by simp), PAAxiomPrefixes.numeralVector_zero]
    exact subst_eq_self (hroot b).isSemiformula (by simp) (by simp)
  rw [show (∀ b, T (boundedPrefix (numeral b) p m)) ↔
      (∀ b, T (numeralRead (boundedPrefix (numeral b) p m) 0)) by simp [hrootRead],
      allAssignments_of_boundedPrefix numeral agree]
  exact forall_congr' fun e => imp_congr_right fun he => by rw [numeralRead_eq hp he]

end TruthLib.FirstOrderReflection
