import TruthLib.RigiditySlotRowSpecialized
import TruthLib.SlotDictionaryTags

namespace TruthLib.RigidityFullReflection.SlotDictionary
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Derivation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ATPortableBounded ATPortableBounded.DirectRow ATPortableBounded.SlotDictionary
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
theorem num0 (v : Fin 0 → V) (x : Empty → V) :
    FirstOrder.Semiterm.val v x (Semiterm.Operator.numeral ℒₒᵣ 0).term = 0 := by rfl

theorem push {n : Nat} (x : V) (e : Fin n → V) : Fin.cases x e = x :> e := by
  funext i
  cases i using Fin.cases <;> rfl
theorem rowOr_eval (a b : MacroFormula n) (e : Fin n → V) :
    (rowOr a b).holds e ↔ a.holds e ∨ b.holds e := by
  classical
  by_cases h : a.holds e <;> simp [rowOr,MacroFormula.holds,h]

theorem call1_eval (f : MacroFormula 1) (t0 : ATPortableBounded.Term m) (e : Fin m → V) :
    (call1 f t0).holds e ↔ f.holds ![t0.val e] := by
  change f.holds (fun i : Fin 1 => (((Fin.cases t0 Fin.elim0) : Fin 1 → ATPortableBounded.Term m) i).val e) ↔ _
  have hw : (fun i : Fin 1 => (((Fin.cases t0 Fin.elim0) : Fin 1 → ATPortableBounded.Term m) i).val e) = ![t0.val e] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Fin.elim0 i
  rw [hw]

theorem call2_eval (f : MacroFormula 2) (t0 t1 : ATPortableBounded.Term m) (e : Fin m → V) :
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

theorem call3_eval (f : MacroFormula 3) (t0 t1 t2 : ATPortableBounded.Term m) (e : Fin m → V) :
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

theorem call4_eval (f : MacroFormula 4) (t0 t1 t2 t3 : ATPortableBounded.Term m) (e : Fin m → V) :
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

theorem call5_eval (f : MacroFormula 5) (t0 t1 t2 t3 t4 : ATPortableBounded.Term m) (e : Fin m → V) :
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

theorem call6_eval (f : MacroFormula 6) (t0 t1 t2 t3 t4 t5 : ATPortableBounded.Term m) (e : Fin m → V) :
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


theorem dnat_val (e : Fin n → V) (k : Nat) : (dnat k).val e = (↑k : V) := by
  rw [← numeral_eq_natCast]
  induction k with
  | zero => rfl
  | succ k ih => cases k <;> simp_all [dnat,ATPortableBounded.Term.val,ORingStructure.numeral]

theorem allLt_eval (t : ATPortableBounded.Term n) (a : MacroFormula (n+1)) (e : Fin n → V) :
    (allLt t a).holds e ↔ ∀ x < t.val e, a.holds (Fin.cases x e) := by
  simp [allLt,MacroFormula.holds]
theorem mImp_eval (a b : MacroFormula n) (e : Fin n → V) :
    (mImp a b).holds e ↔ (a.holds e → b.holds e) := by
  simp [mImp,MacroFormula.holds]
theorem mIff_eval (a b : MacroFormula n) (e : Fin n → V) :
    (mIff a b).holds e ↔ (a.holds e ↔ b.holds e) := by
  simp [mIff,MacroFormula.holds,mImp_eval,iff_iff_implies_and_implies]
theorem call7_eval (f : MacroFormula 7) (a b c d g h k : ATPortableBounded.Term m) (e : Fin m → V) :
    (call7 f a b c d g h k).holds e ↔ f.holds ![a.val e,b.val e,c.val e,d.val e,g.val e,h.val e,k.val e] := by
  apply Iff.of_eq; apply congrArg (MacroFormula.holds f)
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
            | succ i =>
              cases i using Fin.cases with
              | zero => rfl
              | succ i => exact Fin.elim0 i

theorem dpairDef_exact (a0 a1 a2 : V) :
    dpairDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] pairDef.val := by
  simp [dpairDef,pairDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dpairDef_exact

theorem dpair₄Def_exact (a0 a1 a2 a3 a4 : V) :
    dpair₄Def.holds ![a0,a1,a2,a3,a4] ↔ V ⊧/![a0,a1,a2,a3,a4] pair₄Def.val := by
  simp [dpair₄Def,pair₄Def,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dpair₄Def_exact

theorem dallIntroGraph_exact (a0 a1 a2 a3 : V) :
    dallIntroGraph.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] allIntroGraph.val := by
  simp [dallIntroGraph,allIntroGraph,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpair₄Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dallIntroGraph_exact

theorem dpair₅Def_exact (a0 a1 a2 a3 a4 a5 : V) :
    dpair₅Def.holds ![a0,a1,a2,a3,a4,a5] ↔ V ⊧/![a0,a1,a2,a3,a4,a5] pair₅Def.val := by
  simp [dpair₅Def,pair₅Def,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dpair₅Def_exact

theorem dpair₆Def_exact (a0 a1 a2 a3 a4 a5 a6 : V) :
    dpair₆Def.holds ![a0,a1,a2,a3,a4,a5,a6] ↔ V ⊧/![a0,a1,a2,a3,a4,a5,a6] pair₆Def.val := by
  simp [dpair₆Def,pair₆Def,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpairDef_exact,dpair₅Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dpair₆Def_exact

theorem dandIntroGraph_exact (a0 a1 a2 a3 a4 a5 : V) :
    dandIntroGraph.holds ![a0,a1,a2,a3,a4,a5] ↔ V ⊧/![a0,a1,a2,a3,a4,a5] andIntroGraph.val := by
  simp [dandIntroGraph,andIntroGraph,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpair₆Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dandIntroGraph_exact

theorem dpair₃Def_exact (a0 a1 a2 a3 : V) :
    dpair₃Def.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] pair₃Def.val := by
  simp [dpair₃Def,pair₃Def,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dpair₃Def_exact

theorem daxLGraph_exact (a0 a1 a2 : V) :
    daxLGraph.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] axLGraph.val := by
  simp [daxLGraph,axLGraph,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpair₃Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms daxLGraph_exact

theorem daxmGraph_exact (a0 a1 a2 : V) :
    daxmGraph.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] axmGraph.val := by
  simp [daxmGraph,axmGraph,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpair₃Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms daxmGraph_exact

theorem dcutRuleGraph_exact (a0 a1 a2 a3 a4 : V) :
    dcutRuleGraph.holds ![a0,a1,a2,a3,a4] ↔ V ⊧/![a0,a1,a2,a3,a4] cutRuleGraph.val := by
  simp [dcutRuleGraph,cutRuleGraph,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpair₅Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dcutRuleGraph_exact

theorem dexsIntroGraph_exact (a0 a1 a2 a3 a4 : V) :
    dexsIntroGraph.holds ![a0,a1,a2,a3,a4] ↔ V ⊧/![a0,a1,a2,a3,a4] exsIntroGraph.val := by
  simp [dexsIntroGraph,exsIntroGraph,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpair₅Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dexsIntroGraph_exact

theorem dorIntroGraph_exact (a0 a1 a2 a3 a4 : V) :
    dorIntroGraph.holds ![a0,a1,a2,a3,a4] ↔ V ⊧/![a0,a1,a2,a3,a4] orIntroGraph.val := by
  simp [dorIntroGraph,orIntroGraph,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpair₅Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dorIntroGraph_exact

theorem dqqAllDef_exact (a0 a1 : V) :
    dqqAllDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] qqAllDef.val := by
  simp [dqqAllDef,qqAllDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dqqAllDef_exact

theorem dqqAndDef_exact (a0 a1 a2 : V) :
    dqqAndDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] qqAndDef.val := by
  simp [dqqAndDef,qqAndDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpair₃Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dqqAndDef_exact

theorem dqqExsDef_exact (a0 a1 : V) :
    dqqExsDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] qqExsDef.val := by
  simp [dqqExsDef,qqExsDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dqqExsDef_exact

theorem dqqOrDef_exact (a0 a1 a2 : V) :
    dqqOrDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] qqOrDef.val := by
  simp [dqqOrDef,qqOrDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpair₃Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dqqOrDef_exact

theorem dqqVerumDef_exact (a0 : V) :
    dqqVerumDef.holds ![a0] ↔ V ⊧/![a0] qqVerumDef.val := by
  simp [dqqVerumDef,qqVerumDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dqqVerumDef_exact

theorem dshiftRuleGraph_exact (a0 a1 a2 : V) :
    dshiftRuleGraph.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] shiftRuleGraph.val := by
  simp [dshiftRuleGraph,shiftRuleGraph,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpair₃Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dshiftRuleGraph_exact

theorem dverumIntroGraph_exact (a0 a1 : V) :
    dverumIntroGraph.holds ![a0,a1] ↔ V ⊧/![a0,a1] verumIntroGraph.val := by
  simp [dverumIntroGraph,verumIntroGraph,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpair₃Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dverumIntroGraph_exact

theorem dwkRuleGraph_exact (a0 a1 a2 : V) :
    dwkRuleGraph.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] wkRuleGraph.val := by
  simp [dwkRuleGraph,wkRuleGraph,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpair₃Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dwkRuleGraph_exact

theorem dqqRelDef_exact (a0 a1 a2 a3 : V) :
    dqqRelDef.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] qqRelDef.val := by
  simp [dqqRelDef,qqRelDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpair₄Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dqqRelDef_exact

theorem dqqNRelDef_exact (a0 a1 a2 a3 : V) :
    dqqNRelDef.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] qqNRelDef.val := by
  simp [dqqNRelDef,qqNRelDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpair₄Def_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dqqNRelDef_exact

theorem dqqFalsumDef_exact (a0 : V) :
    dqqFalsumDef.holds ![a0] ↔ V ⊧/![a0] qqFalsumDef.val := by
  simp [dqqFalsumDef,qqFalsumDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dqqFalsumDef_exact

theorem dqqFuncDef_exact (a0 a1 a2 a3 : V) :
    dqqFuncDef.holds ![a0,a1,a2,a3] ↔ V ⊧/![a0,a1,a2,a3] qqFuncDef.val := by
  simp [dqqFuncDef,qqFuncDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dqqFuncDef_exact

theorem dqqFvarDef_exact (a0 a1 : V) :
    dqqFvarDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] qqFvarDef.val := by
  simp [dqqFvarDef,qqFvarDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dqqFvarDef_exact

theorem dqqBvarDef_exact (a0 a1 : V) :
    dqqBvarDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] qqBvarDef.val := by
  simp [dqqBvarDef,qqBvarDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dqqBvarDef_exact

theorem dadjoinDef_exact (a0 a1 a2 : V) :
    dadjoinDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] adjoinDef.val := by
  simp [dadjoinDef,adjoinDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,call4_eval,call5_eval,call6_eval,call7_eval,
    dpairDef_exact,push,Semiformula.Evalb,num0,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dadjoinDef_exact

end TruthLib.RigidityFullReflection.SlotDictionary
