import PropSnd.Reflection.OldSequentVector
import PropSnd.Reflection.FoundationQuantDualStep
import PropSnd.Hilbert.PAInductionCodeValidity

namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open PropSnd.Hilbert.PAInductionRecognizer
open scoped LO.FirstOrder.Arithmetic
open HierarchySymbol
set_option maxHeartbeats 550000
open private allPrefixInv from PropSnd.Hilbert.PAInductionCodeValidity
open private finalNamedSlots_tempFixed from PropSnd.Reflection.FoundationQuantDualStep
open private exists_dense_env from PropSnd.Reflection.OldSequentSentence

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def slotsP : Program :=
  .recN .zero (.plus (.pair
    (.varTerm (.times (.plus (.fst Program.par) (.minus (.snd Program.par) Program.k)) (.constant 4)))
    Program.acc) .one)

noncomputable def prefixSlots (c m n : V) : V := slotsP.eval ⟪n,⟪c,m⟫⟫

private instance prefixSlots_def : 𝚺₁-Function₃ (prefixSlots : V → V → V → V) := by
  unfold prefixSlots
  letI : 𝚺₁-Function₁ (slotsP.eval : V → V) := (Program.impl slotsP).spec.to_definable
  definability

@[simp] theorem prefixSlots_zero (c m : V) : prefixSlots c m 0 = 0 := by
  simp [prefixSlots, slotsP]

@[simp] theorem prefixSlots_succ (c m n : V) :
    prefixSlots c m (n+1) = Code.variableTerm ((c+(m-n))*4) ∷ prefixSlots c m n := by
  simp [prefixSlots, slotsP, Program.par, Program.k, Program.acc, Program.varTerm,
    Program.tag, Code.variableTerm, adjoin_def]

@[simp] theorem prefixSlots_len (c m : V) : ∀ n, len (prefixSlots c m n) = n := by
  intro n
  induction n using paInd
  · arith_def
  case z => simp
  case step n ih => simp [ih]

theorem prefixSlots_final (c m : V) : ∀ n, FinalNamedSlots (prefixSlots c m n) := by
  intro n
  induction n using paInd
  · unfold FinalNamedSlots
    arith_def
  case z => intro i hi; simp at hi
  case step n ih =>
    rw [prefixSlots_succ]
    exact finalNamedSlots_push ih (by simp)

private theorem allPrefix_complexity (p : V) (hU : IsUFormula ℒₒᵣ p)
    (hS : Bootstrapping.shift ℒₒᵣ p = p) :
    ∀ k, formulaComplexity ℒₒᵣ (allPrefix p k) = formulaComplexity ℒₒᵣ p + k := by
  intro k
  induction k using paInd
  · arith_def
  case z => simp
  case step k ih =>
    rw [allPrefix_succ, formulaComplexity_all (allPrefixInv p k hU hS).1, ih, add_assoc]

private noncomputable def namedAssignmentBound (q w : V) : V := (q+len w+1)*4+w+1

noncomputable def namedAssignmentSentence (q w : V) : V :=
  oldBoundClosure (namedAssignmentBound q w) (foundationEnvFormula w q)

private instance : 𝚺₁-Function₂ (namedAssignmentSentence : V → V → V) := by
  letI : 𝚺₁-Function₁ (namedOpenP.eval : V → V) :=
    (Program.impl namedOpenP).spec.to_definable
  have hG : 𝚺₁-Function₂ (namedAssignmentBound : V → V → V) := by
    unfold namedAssignmentBound
    definability
  have hQ : 𝚺₁-Function₂ (Code.allQ : V → V → V) := by unfold Code.allQ; definability
  have hd : 𝚺₁-Function₂ (fun q w : V => foundationEnvFormula w q) :=
    DefinableFunction.retraction foundationEnvFormula_definable (![1,0] : Fin 2 → Fin 2)
  have hp : 𝚺₁-Function₂ (fun q w => pair (namedAssignmentBound q w) (foundationEnvFormula w q)) :=
    DefinableFunction₂.comp (F := pair) hG hd
  have hpp : 𝚺₁-Function₂ (fun q w => pair (namedAssignmentBound q w)
      (pair (namedAssignmentBound q w) (foundationEnvFormula w q))) :=
    DefinableFunction₂.comp (F := pair) hG hp
  have ho : 𝚺₁-Function₂ (fun q w => namedOpenP.eval (pair (namedAssignmentBound q w)
      (pair (namedAssignmentBound q w) (foundationEnvFormula w q)))) :=
    DefinableFunction₁.comp (F := (namedOpenP.eval : V → V)) hpp
  exact DefinableFunction₂.comp (F := Code.allQ) hG ho

open private subFormulaTest from PropSnd.Arithmetic.Legality

theorem namedAssignment_scope {q w : V} (hq : IsUFormula ℒₒᵣ q) (hw : FinalNamedSlots w) :
    ∀ x r, namedAssignmentBound q w ≤ x →
      Code.replace x r (foundationEnvFormula w q) = foundationEnvFormula w q := by
  intro x r hx
  have hb : (q+len w+1)*4 ≤ x := le_trans (by unfold namedAssignmentBound; exact le_trans le_self_add le_self_add) hx
  apply subFormulaTest _ _ _
  left
  apply foundationEnvFormula_above q hq w x hb
  intro i
  by_cases hi : i < len w
  · obtain ⟨y,_,he⟩ := hw i hi
    have hle : y ≤ w := by
      have hvar : y < Code.variableTerm y := by
        simpa [Code.variableTerm] using Code.tag_lt y 1 (by decide)
      exact hvar.le.trans (he ▸ (nth_le w i))
    have hlt : w < x := by
      apply lt_of_lt_of_le _ hx
      unfold namedAssignmentBound
      exact lt_succ_iff_le.mpr (by simp)
    simp [he,ne_of_lt (hle.trans_lt hlt)]
  · rw [nth_lt_len (le_of_not_gt hi)]
    simp

theorem namedAssignment_truth {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {q w : V} (hq : IsUFormula ℒₒᵣ q) (hw : FinalNamedSlots w) :
    T (namedAssignmentSentence q w) ↔ ∀ e, Dx (Dof T) (foundationEnvFormula w q) e := by
  unfold namedAssignmentSentence
  rw [oldBoundClosure_valuations cl ind _ _ (namedAssignment_scope hq hw)]
  constructor
  · intro h e
    obtain ⟨row,hlen,he⟩ := exists_dense_env (namedAssignmentBound q w) e
    apply (Dx_congr _ (fun x hx => he x (lt_of_not_ge (fun hg => by
      obtain ⟨r,hr⟩ := hx
      exact hr (namedAssignment_scope hq hw x r hg))))).mp
    exact h row hlen
  · intro h _ _
    exact h _



private theorem arithmetic_trace {T : V → Prop} (ind : ThetaInduction T)
    (F : V → V) [𝚺₁-Function₁ F] (d : V) (base : T (F 0))
    (step : ∀ i < d, T (F i) → T (F (i+1))) : T (F d) := by
  obtain ⟨p,pl,pn⟩ := sigmaOne_skolem_vec
    (R := fun i y : V => y = F i) (l := d+1)
    (by
      have h : 𝚺₁-Function₁ F := inferInstance
      exact Definable.retraction h (![1,0] : Fin 2 → Fin 2)) (fun _ _ => ⟨_,rfl⟩)
  have ht := strong_truth_trace ind p (by
    intro i hi ih
    rw [pl] at hi
    rw [pn i hi]
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · exact base
    · have hj : j < d := by simpa using hi
      have hprev := ih j (by simp)
      rw [pn j (hj.trans (by simp))] at hprev
      exact step j hj hprev)
  exact pn d (by simp) ▸ ht d (by rw [pl]; simp)

private theorem remaining_succ {k m : V} (hk : k < m) :
    m-k = m-(k+1)+1 := by
  rw [← Arithmetic.sub_sub, sub_add_self_of_le
    (le_tsub_of_add_le_left (by simpa [add_comm] using (lt_iff_succ_le.mp hk)))]

private theorem prefix_body_legal {p k m : V} (hp : IsSemiformula ℒₒᵣ m p)
    (hS : Bootstrapping.shift ℒₒᵣ p = p) :
    IsSemiformula ℒₒᵣ (m-k) (allPrefix p k) := by
  obtain ⟨hU,_,hB⟩ := allPrefixInv p k hp.isUFormula hS
  exact ⟨hU,hB.symm ▸ tsub_le_tsub_right hp.bv_le _⟩

/-- Truth of an actual internally long universal prefix, from the matrix at
all assignments to its actual named slots. Induction uses an arithmetic
sentence-valued trace; an external universal semantic assertion is never an
induction formula. The recognized induction body is a separate duty. -/
theorem universalPrefix_readout {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {p m : V} (hp : IsSemiformula ℒₒᵣ m p) (hS : Bootstrapping.shift ℒₒᵣ p = p)
    (base : ∀ e, Dx (Dof T) (foundationEnvFormula (prefixSlots (formulaComplexity ℒₒᵣ p) m m) p) e) :
    ∀ e, Dx (Dof T) (foundationEnvFormula 0 (allPrefix p m)) e := by
  let c := formulaComplexity ℒₒᵣ p
  let W (k : V) := prefixSlots c m (m-k)
  let F (k : V) := namedAssignmentSentence (allPrefix p k) (W k)
  haveI : 𝚺₁-Function₁ F := by
    unfold F
    have ha : 𝚺₁-Function₁ (fun i : V => allPrefix p i) :=
      DefinableFunction₂.comp (F := allPrefix) (hF := allPrefix_definable) (DefinableFunction.const p) (DefinableFunction.var 0)
    have hW : 𝚺₁-Function₁ W := by
      unfold W
      exact DefinableFunction₃.comp (F := prefixSlots) (hF := prefixSlots_def) (DefinableFunction.const c) (DefinableFunction.const m)
        (by definability)
    letI : 𝚺₁-Function₂ (namedAssignmentSentence : V → V → V) := inferInstance
    exact DefinableFunction₂.comp (F := namedAssignmentSentence) ha hW
  have read (k : V) : T (F k) ↔ ∀ e, Dx (Dof T) (foundationEnvFormula (W k) (allPrefix p k)) e :=
    namedAssignment_truth cl ind (prefix_body_legal (k := k) hp hS).isUFormula (prefixSlots_final c m _)
  have all := arithmetic_trace ind F m ((read 0).mpr (by simpa [W,c] using base)) (by
    intro k hk ht
    apply (read (k+1)).mpr
    have hR := remaining_succ hk
    have hp' := prefix_body_legal (k := k) hp hS
    have hw : len (W (k+1)) = m-(k+1) := by simp [W]
    have hA : IsSemiformula ℒₒᵣ (m-(k+1)+1) (allPrefix p k) := by rwa [← hR]
    have hslots : FinalNamedSlots (W (k+1)) := prefixSlots_final c m _
    have hn : m-(m-(k+1)) = k+1 := by
      exact tsub_tsub_cancel_of_le (lt_iff_succ_le.mp hk)
    have hvec : W k =
        Code.variableTerm (foundationEnvBinder (allPrefix p k)) ∷ W (k+1) := by
      unfold W
      rw [hR, prefixSlots_succ, hn]
      unfold foundationEnvBinder
      rw [allPrefix_complexity _ hp.isUFormula hS k]
      simp [c, add_assoc]
    have cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
    intro e
    rw [allPrefix_succ, foundationEnvFormula_all _ hp'.isUFormula,
      foundationEnvFormula_rename_final hA hw (fun i hi => finalNamedSlots_tempFixed hslots _ i (hw.symm ▸ hi)),
      Dx_allQ cs, ← hvec]
    exact fun a => (read k).mp ht _)
  simpa [W] using (read m).mp all



/-- Each actual de Bruijn slot of an internally long prefix has the exact
final binder name dictated by the residual source formula complexity. -/
theorem prefixSlots_nth (c m : V) :
    ∀ n ≤ m, ∀ i < n,
      (prefixSlots c m n).[i] = Code.variableTerm ((c+(m-n)+i+1)*4) := by
  intro n
  induction n using paInd
  · arith_def
  case z => intro _ i hi; simp at hi
  case step n ih =>
    intro hn i hi
    have hnm : n < m := lt_iff_succ_le.mpr hn
    have hr := remaining_succ hnm
    rw [prefixSlots_succ]
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · simp [hr,add_assoc]
    · rw [nth_adjoin_succ]
      have hi' : i < n := by simpa using hi
      rw [ih hnm.le i hi', hr]
      congr 2
      ac_rfl

theorem prefixSlots_nth_full (c m : V) {i : V} (hi : i < m) :
    (prefixSlots c m m).[i] = Code.variableTerm ((c+i+1)*4) := by
  simpa using prefixSlots_nth c m m le_rfl i hi

end PropSnd.Reflection.OldKernel
