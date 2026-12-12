import PropSnd.NumeralRule.NativeDeductiveShape

namespace PropSnd.NumeralRule.NativeDeductive
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic FinitePAProof NativeOpen NativeShiftProgram
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open NativeAbstraction NativeOpenDeduction NativeDeductionMonoShape NamedEncode WitnessVectorBase
open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend

/-- Bind exactly the selected name at slot s, underneath the existing
guard binders. No substitution of a bound variable as a closed term. -/
def bindP : Program :=
  let s := Program.fst .arg
  let p := Program.call (Internal.templateProgram vectorNamedProvability) (.snd .arg)
  .call abstractFreeP (.pair s (.pair .zero (.call encodeFormulaP p)))

theorem bindP_exact (i K : V) (s : Fin 2) :
    bindP.eval ⟪(↑s:V),i,K⟫ =
    ((rankPayload i K).subst ![Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ) s]).val := by
  let p := Internal.template vectorNamedProvability i K
  have he : abstractFreeP.eval ⟪(↑s:V),0,encodeFormula p⟫ =
      abstractFree (↑s:V) 0 (encodeFormula p) :=
    NativeAbstraction.formulaOut_exact _ _ _ (encode_signed p).1.isUFormula
  have ht : (Internal.templateProgram vectorNamedProvability).eval ⟪i,K⟫ = p := rfl
  simp only [bindP,Program.eval_call,Program.eval_fst,Program.eval_snd,Program.eval_arg,
    Program.eval_pair,Program.eval_zero,pi₁_pair,pi₂_pair,ht,encodeFormulaP_exact,he]
  rw [WitnessTable.abstractFree_at_bound_slot]
  rfl

private def body (a : Program) := Program.snd (.minus a .one)
private def mk (k : Nat) (a : Program) := Program.plus (.pair (.constant k) a) .one
private def orP (a b : Program) := mk 5 (.pair a b)
private def impP (a b : Program) := orP (.call nativeNegProgram a) b
private def replaceTail : Program :=
  let g := body (body (.fst .arg))
  let nS := Program.fst (body g)
  let nI := Program.fst (body (.snd (body g)))
  let p := Program.fst (.snd .arg)
  let q := Program.snd (.snd .arg)
  let e := mk 4 (.pair (impP p q) (impP q p))
  mk 6 (mk 6 (orP nS (orP nI e)))

private theorem replaceTail_exact (a b c p q : F V 2) :
    replaceTail.eval ⟪(∀' ∀' (a ➝ b ➝ c) : Form V).val,p.val,q.val⟫ =
    (∀' ∀' (a ➝ b ➝ (p ⭤ q)) : Form V).val := by
  have en (x : F V 2) : nativeNegProgram.eval x.val = neg ℒₒᵣ x.val :=
    nativeNegCode_exact x.isSemiformula.isUFormula
  simp only [replaceTail,body,mk,impP,orP,Program.eval_call,Program.eval_plus,Program.eval_one,
    Program.eval_constant,Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_arg,
    Program.eval_minus,pi₁_pair,pi₂_pair,Bootstrapping.Semiformula.val_all,
    Bootstrapping.Semiformula.val_imp,Bootstrapping.Semiformula.val_iff,
    Bootstrapping.iff,Bootstrapping.imp,qqAll,qqOr,qqAnd,add_tsub_cancel_right,en]
  rfl

/-- Reuse the two literal guards of the checked zero state. Replace just
the tail by the corresponding equivalence at the requested internal rank. -/
def target : Program :=
  let i := Program.fst .arg
  let K := Program.fst (.snd .arg)
  let v := Program.snd (.snd .arg)
  let g := Program.call zeroTargetP (.snd .arg)
  let p := Program.call bindP (.pair .one (.pair i (.snoc K v)))
  let q := Program.call bindP (.pair .zero (.pair i K))
  .call replaceTail (.pair g (.pair p q))

theorem target_primrec : Primrec (Native.run target) := Native.run_primrec _

attribute [local irreducible] zeroTargetP bindP replaceTail in
theorem target_exact (i K v : V) (hv : Code.Sent v) :
    target.eval ⟪i,K,v⟫ = (deductionTarget i K v).val := by
  have ez : zeroTargetP.eval ⟪K,v⟫ = (deductionTarget 0 K v).val := by
    rw [←zeroTarget_exact,zeroTargetP,Program.eval_snd]
    exact (zeroState_checked K v hv).2
  have e₀ := bindP_exact i K 0
  have e₁ := bindP_exact i (concat K v) 1
  simp only [Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one] at e₀ e₁
  simp only [target,Program.eval_call,Program.eval_fst,Program.eval_snd,Program.eval_arg,
    Program.eval_pair,Program.eval_one,Program.eval_zero,Program.eval_snoc,pi₁_pair,pi₂_pair,ez,e₀,e₁]
  let x : Tm V 2 := Bootstrapping.Semiterm.bvar 1
  let y : Tm V 2 := Bootstrapping.Semiterm.bvar 0
  let S := (⌜SG⌝ : F V 1).subst ![x]
  let I := (⌜IG⌝ : F V 3).subst ![y,(NativeProofNumeralSpecialize.SNum v).bShift.bShift,x]
  let L (j : V) := (rankPayload j (concat K v)).subst ![x]
  let R (j : V) := (rankPayload j K).subst ![y]
  exact replaceTail_exact S I (L 0 ⭤ R 0) (L i) (R i)
end
end PropSnd.NumeralRule.NativeDeductive

