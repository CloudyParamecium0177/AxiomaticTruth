import TruthLib.RigidityDirectPlanMacro
import TruthLib.PortableDirectRowShell
import TruthLib.RigidityNativeDirectProofRow

namespace TruthLib.RigidityFullReflection.SlotRow
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Derivation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded ATPortableBounded.DirectRow TruthLib.RigidityCompactLiteral
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

private def rawMem : 𝚺ᴬ₀.Semisentence 2 := .mkSigma “x y. x ∈ y”
def rowLeaves (ax : 𝚺ᴬ₀.Semisentence 2) : Leaves where
  allIntroGraph := portableLeaf allIntroGraph
  andIntroGraph := portableLeaf andIntroGraph
  axLGraph := portableLeaf axLGraph
  axiomCheck := portableLeaf ax
  axmGraph := portableLeaf axmGraph
  bitSubsetDef := portableLeaf bitSubsetDef
  contextShiftCertificate := portableLeaf contextShiftCertificate
  cutRuleGraph := portableLeaf cutRuleGraph
  exsIntroGraph := portableLeaf exsIntroGraph
  fstIdxDef := portableLeaf fstIdxDef
  insertDef := portableLeaf insertDef
  memberLeaf := portableLeaf rawMem
  nativeFormulaSetCertificate := portableLeaf nativeFormulaSetCertificate
  nativeFreeCertificate := portableLeaf nativeFreeCertificate
  nativeSingleTermSubst := portableLeaf nativeSingleTermSubst
  negCertificate := portableLeaf negCertificate
  orIntroGraph := portableLeaf orIntroGraph
  qqAllDef := portableLeaf qqAllDef
  qqAndDef := portableLeaf qqAndDef
  qqExsDef := portableLeaf qqExsDef
  qqOrDef := portableLeaf qqOrDef
  qqVerumDef := portableLeaf qqVerumDef
  scopedFormulaCertificate := portableLeaf scopedFormulaCertificate
  scopedTermCertificate := portableLeaf scopedTermCertificate
  shiftRuleGraph := portableLeaf shiftRuleGraph
  verumIntroGraph := portableLeaf verumIntroGraph
  wkRuleGraph := portableLeaf wkRuleGraph

section
variable {V : Type} [ORingStructure V]
private theorem num0 (v : Fin 0 → V) (x : Empty → V) :
    FirstOrder.Semiterm.val v x (Semiterm.Operator.numeral ℒₒᵣ 0).term = 0 := by rfl

private theorem push {n : Nat} (x : V) (e : Fin n → V) : Fin.cases x e = x :> e := by
  funext i
  cases i using Fin.cases <;> rfl
private theorem rowOr_eval (a b : MacroFormula n) (e : Fin n → V) :
    (rowOr a b).holds e ↔ a.holds e ∨ b.holds e := by
  classical
  by_cases h : a.holds e <;> simp [rowOr,MacroFormula.holds,h]

private theorem call1_eval (f : MacroFormula 1) (t0 : ATPortableBounded.Term m) (e : Fin m → V) :
    (call1 f t0).holds e ↔ f.holds ![t0.val e] := by
  change f.holds (fun i : Fin 1 => (((Fin.cases t0 Fin.elim0) : Fin 1 → ATPortableBounded.Term m) i).val e) ↔ _
  have hw : (fun i : Fin 1 => (((Fin.cases t0 Fin.elim0) : Fin 1 → ATPortableBounded.Term m) i).val e) = ![t0.val e] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  rw [hw]

private theorem call2_eval (f : MacroFormula 2) (t0 t1 : ATPortableBounded.Term m) (e : Fin m → V) :
    (call2 f t0 t1).holds e ↔ f.holds ![t0.val e,t1.val e] := by
  change f.holds (fun i : Fin 2 => (((Fin.cases t0 (Fin.cases t1 Fin.elim0)) : Fin 2 → ATPortableBounded.Term m) i).val e) ↔ _
  have hw : (fun i : Fin 2 => (((Fin.cases t0 (Fin.cases t1 Fin.elim0)) : Fin 2 → ATPortableBounded.Term m) i).val e) = ![t0.val e,t1.val e] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact Fin.elim0 i
  rw [hw]

private theorem call3_eval (f : MacroFormula 3) (t0 t1 t2 : ATPortableBounded.Term m) (e : Fin m → V) :
    (call3 f t0 t1 t2).holds e ↔ f.holds ![t0.val e,t1.val e,t2.val e] := by
  change f.holds (fun i : Fin 3 => (((Fin.cases t0 (Fin.cases t1 (Fin.cases t2 Fin.elim0))) : Fin 3 → ATPortableBounded.Term m) i).val e) ↔ _
  have hw : (fun i : Fin 3 => (((Fin.cases t0 (Fin.cases t1 (Fin.cases t2 Fin.elim0))) : Fin 3 → ATPortableBounded.Term m) i).val e) = ![t0.val e,t1.val e,t2.val e] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Fin.elim0 i
  rw [hw]

private theorem call4_eval (f : MacroFormula 4) (t0 t1 t2 t3 : ATPortableBounded.Term m) (e : Fin m → V) :
    (call4 f t0 t1 t2 t3).holds e ↔ f.holds ![t0.val e,t1.val e,t2.val e,t3.val e] := by
  change f.holds (fun i : Fin 4 => (((Fin.cases t0 (Fin.cases t1 (Fin.cases t2 (Fin.cases t3 Fin.elim0)))) : Fin 4 → ATPortableBounded.Term m) i).val e) ↔ _
  have hw : (fun i : Fin 4 => (((Fin.cases t0 (Fin.cases t1 (Fin.cases t2 (Fin.cases t3 Fin.elim0)))) : Fin 4 → ATPortableBounded.Term m) i).val e) = ![t0.val e,t1.val e,t2.val e,t3.val e] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => exact Fin.elim0 i
  rw [hw]

private theorem call5_eval (f : MacroFormula 5) (t0 t1 t2 t3 t4 : ATPortableBounded.Term m) (e : Fin m → V) :
    (call5 f t0 t1 t2 t3 t4).holds e ↔ f.holds ![t0.val e,t1.val e,t2.val e,t3.val e,t4.val e] := by
  change f.holds (fun i : Fin 5 => (((Fin.cases t0 (Fin.cases t1 (Fin.cases t2 (Fin.cases t3 (Fin.cases t4 Fin.elim0))))) : Fin 5 → ATPortableBounded.Term m) i).val e) ↔ _
  have hw : (fun i : Fin 5 => (((Fin.cases t0 (Fin.cases t1 (Fin.cases t2 (Fin.cases t3 (Fin.cases t4 Fin.elim0))))) : Fin 5 → ATPortableBounded.Term m) i).val e) = ![t0.val e,t1.val e,t2.val e,t3.val e,t4.val e] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i => exact Fin.elim0 i
  rw [hw]

private theorem call6_eval (f : MacroFormula 6) (t0 t1 t2 t3 t4 t5 : ATPortableBounded.Term m) (e : Fin m → V) :
    (call6 f t0 t1 t2 t3 t4 t5).holds e ↔ f.holds ![t0.val e,t1.val e,t2.val e,t3.val e,t4.val e,t5.val e] := by
  change f.holds (fun i : Fin 6 => (((Fin.cases t0 (Fin.cases t1 (Fin.cases t2 (Fin.cases t3 (Fin.cases t4 (Fin.cases t5 Fin.elim0)))))) : Fin 6 → ATPortableBounded.Term m) i).val e) ↔ _
  have hw : (fun i : Fin 6 => (((Fin.cases t0 (Fin.cases t1 (Fin.cases t2 (Fin.cases t3 (Fin.cases t4 (Fin.cases t5 Fin.elim0)))))) : Fin 6 → ATPortableBounded.Term m) i).val e) = ![t0.val e,t1.val e,t2.val e,t3.val e,t4.val e,t5.val e] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i =>
            cases i using Fin.cases with
            | zero => rfl
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ i => exact Fin.elim0 i
  rw [hw]

private def native_format  : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “K d C. (∃ fst < K, (!fstIdxDef fst d ∧ (∃ I < K, !nativeFormulaSetCertificate I fst)))”

private theorem format_exact (ax : 𝚺ᴬ₀.Semisentence 2) (K d C : V) :
    (formatCase (rowLeaves ax)).holds ![K,d,C] ↔ V ⊧/![K,d,C] (native_format).val := by
  simp [formatCase,rowLeaves,native_format,MacroFormula.holds,ATPortableBounded.Term.val,
    call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,portableLeaf_exact,
    push,Semiformula.Evalb,Semiterm.Operator.val,num0,rawMem,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

private def native_axL  : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “K d C. (∃ s < d, (∃ p < d, (!axLGraph d s p ∧ (p ∈ s ∧ (∃ np < K, ((∃ B < K, !negCertificate B p np) ∧ np ∈ s))))))”

private theorem axL_exact (ax : 𝚺ᴬ₀.Semisentence 2) (K d C : V) :
    (axLCase (rowLeaves ax)).holds ![K,d,C] ↔ V ⊧/![K,d,C] (native_axL).val := by
  simp [axLCase,rowLeaves,native_axL,MacroFormula.holds,ATPortableBounded.Term.val,
    call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,portableLeaf_exact,
    push,Semiformula.Evalb,Semiterm.Operator.val,num0,rawMem,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

private def native_verum  : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “K d C. (∃ s < d, (!verumIntroGraph d s ∧ (∃ vrm < K, (!qqVerumDef vrm ∧ vrm ∈ s))))”

private theorem verum_exact (ax : 𝚺ᴬ₀.Semisentence 2) (K d C : V) :
    (verumCase (rowLeaves ax)).holds ![K,d,C] ↔ V ⊧/![K,d,C] (native_verum).val := by
  simp [verumCase,rowLeaves,native_verum,MacroFormula.holds,ATPortableBounded.Term.val,
    call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,portableLeaf_exact,
    push,Semiformula.Evalb,Semiterm.Operator.val,num0,rawMem,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

private def native_andIntro  : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “K d C. (∃ s < d, (∃ p < d, (∃ q < d, (∃ dp < d, (∃ dq < d, (!andIntroGraph d s p q dp dq ∧ ((∃ and < K, (!qqAndDef and p q ∧ and ∈ s)) ∧ ((∃ c < K, (!fstIdxDef c dp ∧ (!insertDef c p s ∧ dp ∈ C))) ∧ (∃ c < K, (!fstIdxDef c dq ∧ (!insertDef c q s ∧ dq ∈ C)))))))))))”

private theorem andIntro_exact (ax : 𝚺ᴬ₀.Semisentence 2) (K d C : V) :
    (andIntroCase (rowLeaves ax)).holds ![K,d,C] ↔ V ⊧/![K,d,C] (native_andIntro).val := by
  simp [andIntroCase,rowLeaves,native_andIntro,MacroFormula.holds,ATPortableBounded.Term.val,
    call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,portableLeaf_exact,
    push,Semiformula.Evalb,Semiterm.Operator.val,num0,rawMem,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

private def native_orIntro  : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “K d C. (∃ s < d, (∃ p < d, (∃ q < d, (∃ dpq < d, (!orIntroGraph d s p q dpq ∧ ((∃ or < K, (!qqOrDef or p q ∧ or ∈ s)) ∧ (∃ c < K, (!fstIdxDef c dpq ∧ (∃ c' < K, (!insertDef c' q s ∧ (!insertDef c p c' ∧ dpq ∈ C)))))))))))”

private theorem orIntro_exact (ax : 𝚺ᴬ₀.Semisentence 2) (K d C : V) :
    (orIntroCase (rowLeaves ax)).holds ![K,d,C] ↔ V ⊧/![K,d,C] (native_orIntro).val := by
  simp [orIntroCase,rowLeaves,native_orIntro,MacroFormula.holds,ATPortableBounded.Term.val,
    call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,portableLeaf_exact,
    push,Semiformula.Evalb,Semiterm.Operator.val,num0,rawMem,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

private def native_allIntro  : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “K d C. (∃ s < d, (∃ p < d, (∃ dp < d, (!allIntroGraph d s p dp ∧ ((∃ all < K, (!qqAllDef all p ∧ all ∈ s)) ∧ (∃ c < K, (!fstIdxDef c dp ∧ (∃ fp < K, ((∃ B < K, !nativeFreeCertificate B p fp) ∧ (∃ ss < K, ((∃ B < K, !contextShiftCertificate B s ss) ∧ (!insertDef c fp ss ∧ dp ∈ C))))))))))))”

private theorem allIntro_exact (ax : 𝚺ᴬ₀.Semisentence 2) (K d C : V) :
    (allIntroCase (rowLeaves ax)).holds ![K,d,C] ↔ V ⊧/![K,d,C] (native_allIntro).val := by
  simp [allIntroCase,rowLeaves,native_allIntro,MacroFormula.holds,ATPortableBounded.Term.val,
    call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,portableLeaf_exact,
    push,Semiformula.Evalb,Semiterm.Operator.val,num0,rawMem,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

private def native_exsIntro  : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “K d C. (∃ s < d, (∃ p < d, (∃ t < d, (∃ dp < d, (!exsIntroGraph d s p t dp ∧ ((∃ ex < K, (!qqExsDef ex p ∧ ex ∈ s)) ∧ ((∃ B < K, !scopedTermCertificate B 0 t) ∧ (∃ c < K, (!fstIdxDef c dp ∧ (∃ pt < K, ((∃ B < K, (∃ J < K, !nativeSingleTermSubst B J t p pt)) ∧ (!insertDef c pt s ∧ dp ∈ C))))))))))))”

private theorem exsIntro_exact (ax : 𝚺ᴬ₀.Semisentence 2) (K d C : V) :
    (exsIntroCase (rowLeaves ax)).holds ![K,d,C] ↔ V ⊧/![K,d,C] (native_exsIntro).val := by
  simp [exsIntroCase,rowLeaves,native_exsIntro,MacroFormula.holds,ATPortableBounded.Term.val,
    call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,portableLeaf_exact,
    push,Semiformula.Evalb,Semiterm.Operator.val,num0,rawMem,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

private def native_weak  : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “K d C. (∃ s < d, (∃ d' < d, (!wkRuleGraph d s d' ∧ (∃ c < K, (!fstIdxDef c d' ∧ (!bitSubsetDef c s ∧ d' ∈ C))))))”

private theorem weak_exact (ax : 𝚺ᴬ₀.Semisentence 2) (K d C : V) :
    (weakCase (rowLeaves ax)).holds ![K,d,C] ↔ V ⊧/![K,d,C] (native_weak).val := by
  simp [weakCase,rowLeaves,native_weak,MacroFormula.holds,ATPortableBounded.Term.val,
    call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,portableLeaf_exact,
    push,Semiformula.Evalb,Semiterm.Operator.val,num0,rawMem,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

private def native_shift  : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “K d C. (∃ s < d, (∃ d' < d, (!shiftRuleGraph d s d' ∧ (∃ c < K, (!fstIdxDef c d' ∧ ((∃ I < K, !nativeFormulaSetCertificate I c) ∧ ((∃ B < K, !contextShiftCertificate B c s) ∧ d' ∈ C)))))))”

private theorem shift_exact (ax : 𝚺ᴬ₀.Semisentence 2) (K d C : V) :
    (shiftCase (rowLeaves ax)).holds ![K,d,C] ↔ V ⊧/![K,d,C] (native_shift).val := by
  simp [shiftCase,rowLeaves,native_shift,MacroFormula.holds,ATPortableBounded.Term.val,
    call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,portableLeaf_exact,
    push,Semiformula.Evalb,Semiterm.Operator.val,num0,rawMem,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

private def native_cut  : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “K d C. (∃ s < d, (∃ p < d, (∃ d₁ < d, (∃ d₂ < d, (!cutRuleGraph d s p d₁ d₂ ∧ ((∃ B < K, (∃ I < K, !scopedFormulaCertificate B I 0 p)) ∧ ((∃ c < K, (!fstIdxDef c d₁ ∧ (!insertDef c p s ∧ d₁ ∈ C))) ∧ (∃ c < K, (!fstIdxDef c d₂ ∧ (∃ np < K, ((∃ B < K, !negCertificate B p np) ∧ (!insertDef c np s ∧ d₂ ∈ C))))))))))))”

private theorem cut_exact (ax : 𝚺ᴬ₀.Semisentence 2) (K d C : V) :
    (cutCase (rowLeaves ax)).holds ![K,d,C] ↔ V ⊧/![K,d,C] (native_cut).val := by
  simp [cutCase,rowLeaves,native_cut,MacroFormula.holds,ATPortableBounded.Term.val,
    call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,portableLeaf_exact,
    push,Semiformula.Evalb,Semiterm.Operator.val,num0,rawMem,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

private def native_axiom (ax : 𝚺ᴬ₀.Semisentence 2) : 𝚺ᴬ₀.Semisentence 3 := .mkSigma “K d C. (∃ s < d, (∃ p < d, (!axmGraph d s p ∧ (p ∈ s ∧ (∃ w < K, !ax w p)))))”

private theorem axiom_exact (ax : 𝚺ᴬ₀.Semisentence 2) (K d C : V) :
    (axiomCase (rowLeaves ax)).holds ![K,d,C] ↔ V ⊧/![K,d,C] (native_axiom ax).val := by
  simp [axiomCase,rowLeaves,native_axiom,MacroFormula.holds,ATPortableBounded.Term.val,
    call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,portableLeaf_exact,
    push,Semiformula.Evalb,Semiterm.Operator.val,num0,rawMem,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

/-- The identical eleven typed blocks implement all ten actual direct rule
disjuncts plus their common context check, at unchanged proof-row bounds. -/
theorem shell_exact (ax : 𝚺ᴬ₀.Semisentence 2) (K d C : V) :
    (shell (rowLeaves ax)).holds ![K,d,C] ↔ V ⊧/![K,d,C] (directProofRow ax).val := by
  simp only [shell,MacroFormula.holds,rowOr_eval,format_exact ax,axL_exact ax,verum_exact ax,andIntro_exact ax,orIntro_exact ax,allIntro_exact ax,exsIntro_exact ax,weak_exact ax,shift_exact ax,cut_exact ax,axiom_exact ax]
  simp [native_format,native_axL,native_verum,native_andIntro,native_orIntro,native_allIntro,native_exsIntro,native_weak,native_shift,native_cut,native_axiom,directProofRow,Semiformula.Evalb]

#print axioms shell_exact

end
end TruthLib.RigidityFullReflection.SlotRow
