import PropSnd.NumeralRule.WitnessTupleArithmetic
import PropSnd.NumeralRule.NativeFixedFormulaQuote

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.NumeralRule.NamedEncode
open PropSnd.NumeralRule.NativeFixedNormalize PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1600000

private def bridgeArithmetic : Semisentence ℒₒᵣ 6 :=
  normalFormula adjoinDef.val ⇜ ![#2,#1,#0]

private def tupleGraphStd : Semisentence ℒₒᵣ 3 :=
  .ex (.ex (.ex (“#2 = #3” ⋏ (“#1 = #4” ⋏ (“#0 = #5” ⋏ bridgeArithmetic)))))

noncomputable abbrev tupleGraphNative : Bootstrapping.Semiformula V ℒₒᵣ 3 :=
  ⌜tupleGraphStd⌝

private theorem tupleGraphStd_eval (a : Fin 3 → V) :
    Semiformula.Evalbm V a tupleGraphStd ↔ a 0=(a 1 ∷ a 2) := by
  have ha (w : Fin 6 → V) : Semiformula.Evalbm V w bridgeArithmetic ↔ w 2=(w 1 ∷ w 0) := by
    unfold bridgeArithmetic
    change Semiformula.Eval (standardModel V) w Empty.elim (normalFormula adjoinDef.val ⇜ ![#2,#1,#0]) ↔ _
    rw [Semiformula.eval_substs]
    exact (normalFormula_eval _ _).trans adjoin_defined.iff
  change Semiformula.Evalbm V a (∃' ∃' ∃' (“#2 = #3” ⋏ (“#1 = #4” ⋏ (“#0 = #5” ⋏ bridgeArithmetic)))) ↔ _
  simp [ha]

theorem tupleGraphStd_total_PA : 𝗣𝗔 ⊢ (∀' ∀' ∃' tupleGraphStd) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,tupleGraphStd_eval]

open private prepGraphCode from PropSnd.NumeralRule.WitnessTupleAssembler
open private cap_ex encode_and encode_eqn from PropSnd.NumeralRule.NativeFixedFormulaQuote

private theorem liftAlias (x : V) (xs : List V) (h₀ : x≠0) (h₁ : x≠1) (h₂ : x≠2) :
    capTerm 0 (2::1::0::xs) (^&x) =
      termBShift ℒₒᵣ (termBShift ℒₒᵣ (termBShift ℒₒᵣ (capTerm 0 xs (^&x)))) := by
  simp only [capTerm,PropSnd.NumeralRule.NativeAbstraction.absTerm_fvar,
    h₀,h₁,h₂,if_false]
  rw [capTerm_fvar_shift,capTerm_fvar_shift,capTerm_fvar_shift]

theorem prependGraph_cap_exact {t y u : V} (ht:2<t) (hy:2<y) (hu:2<u)
    (xs : List V) (w : Bootstrapping.SemitermVec V ℒₒᵣ 3 xs.length)
    (hwt : (w 0).val = capTerm 0 xs (^&t))
    (hwy : (w 1).val = capTerm 0 xs (^&y))
    (hwu : (w 2).val = capTerm 0 xs (^&u)) :
    capFormula 0 xs (encodeFormula (prependGraph t y u)) =
      ((tupleGraphNative (V:=V)).subst w).val := by
  have h01 : (0:V) ≠ 1 := by simp
  have h02 : (0:V) ≠ 2 := by exact_mod_cast (by decide : (0:Nat)≠2)
  have h12 : (1:V) ≠ 2 := by exact_mod_cast (by decide : (1:Nat)≠2)
  have H0 : capTerm 0 (2::1::0::xs) (^&0 : V) = ^#2 := by
    simp [capTerm,PropSnd.NumeralRule.NativeAbstraction.absTerm_fvar,h01,h02,one_add_one_eq_two]
  have H1 : capTerm 0 (2::1::0::xs) (^&1 : V) = ^#1 := by
    simp [capTerm,PropSnd.NumeralRule.NativeAbstraction.absTerm_fvar,h12]
  have H2 : capTerm 0 (2::1::0::xs) (^&2 : V) = ^#0 := by
    simp [capTerm,PropSnd.NumeralRule.NativeAbstraction.absTerm_fvar]
  let X := 2::1::0::xs
  let w' : Bootstrapping.SemitermVec V ℒₒᵣ 3 (X.length) := ![
    Bootstrapping.Semiterm.bvar ⟨2, by simp [X]⟩,Bootstrapping.Semiterm.bvar ⟨1, by simp [X]⟩,
    Bootstrapping.Semiterm.bvar ⟨0, by simp [X]⟩]
  let a : Fin 3 → V := ![variableTerm 0,variableTerm 1,variableTerm 2]
  have hSlots : ∀ i, Slot (bname 4 3 : V) (a i) := by
    intro i
    have h0 : (0:V) < (bname 4 3 : V) := by exact_mod_cast (by decide : 0<(4+3 : ℕ))
    have h1 : (1:V) < (bname 4 3 : V) := by exact_mod_cast (by decide : 1<(4+3 : ℕ))
    have h2 : (2:V) < (bname 4 3 : V) := by exact_mod_cast (by decide : 2<(4+3 : ℕ))
    refine Fin.cases (Or.inr ⟨0,h0,rfl⟩) (fun j => ?_) i
    refine Fin.cases (Or.inr ⟨1,h1,rfl⟩) (fun j => ?_) j
    exact Fin.cases (Or.inr ⟨2,h2,rfl⟩) (fun j => Fin.elim0 j) j
  have hSlots' : ∀ i, (w' i).val = capTerm 0 X (encodeTerm (a i)) := by
    intro i
    refine Fin.cases (by simpa [w',a,X] using H0.symm) (fun j => ?_) i
    refine Fin.cases (by simpa [w',a,X] using H1.symm) (fun j => ?_) j
    exact Fin.cases (by simpa [w',a,X] using H2.symm) (fun j => Fin.elim0 j) j
  have hArithmetic := encode_qf_captured 4 adjoinDef.val a X w' hSlots hSlots'
  have lift (v : V) (hv : 2<v) (i : Fin 3) (h : (w i).val = capTerm 0 xs (^&v)) :
      capTerm 0 X (^&v) = ((w i).bShift.bShift.bShift).val := by
    have hl : (1:V)<2 := by exact_mod_cast (by decide : (1:Nat)<2)
    rw [show X=2::1::0::xs from rfl,
      liftAlias v xs (ne_of_gt ((zero_le (2:V)).trans_lt hv)) (ne_of_gt (hl.trans hv)) (ne_of_gt hv),
      ←h]
    rfl
  unfold prependGraph
  rw [cap_ex,cap_ex,cap_ex]
  repeat rw [encode_and,capFormula_and _ (encode_signed _).1 (encode_signed _).1]
  repeat rw [encode_eqn,capFormula_eq _ (encodeTerm_arity _ _) (encodeTerm_arity _ _)]
  simp only [encode_variableTerm]
  change qqEx (qqEx (qqEx (qqAnd
    (qqEQ (capTerm 0 X (^&0)) (capTerm 0 X (^&t)))
    (qqAnd (qqEQ (capTerm 0 X (^&1)) (capTerm 0 X (^&y)))
      (qqAnd (qqEQ (capTerm 0 X (^&2)) (capTerm 0 X (^&u)))
        (capFormula 0 X (encodeFormula prepGraphCode))))))) = _
  rw [show (prepGraphCode (V:=V)) = qf 4 a adjoinDef.val from rfl,hArithmetic,H0,H1,H2,
    lift t ht 0 hwt,lift y hy 1 hwy,lift u hu 2 hwu]
  change _ = ((⌜(∃' ∃' ∃' (“#2 = #3” ⋏ (“#1 = #4” ⋏ (“#0 = #5” ⋏ bridgeArithmetic))))⌝ :
    Bootstrapping.Semiformula V ℒₒᵣ 3).subst w).val
  simp only [LCWQIsoGödelQuote.ex,Bootstrapping.Semiformula.substs_ex,
    LCWQIsoGödelQuote.and,Bootstrapping.Semiformula.substs_and,Sentence.typed_quote_eq,
    FirstOrder.Semiterm.empty_typed_quote_bvar, substs_equals]
  have hmod : 2 % (xs.length+1+1+1) = 2 := Nat.mod_eq_of_lt (by omega)
  simp [Bootstrapping.SemitermVec.q, bridgeArithmetic, Sentence.typed_quote_def,
    Rewriting.emb_subst_eq_subst_emb, Bootstrapping.Semiformula.substs_substs, w', X, hmod,
    Matrix.vecHead, Matrix.vecTail]

end
end PropSnd.NumeralRule.WitnessTable
