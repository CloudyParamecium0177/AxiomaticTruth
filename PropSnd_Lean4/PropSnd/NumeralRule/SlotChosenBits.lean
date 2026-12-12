import PropSnd.NumeralRule.SlotChosenProgram
import PropSnd.NumeralRule.SlotChosenMarker

namespace PropSnd.NumeralRule.SlotDirectCutoff.Marker
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open ATPortableBounded ATPortableBounded.DirectRow ATPortableBounded.SlotDictionary
open scoped LO.FirstOrder.Arithmetic
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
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


theorem dnat_val (e : Fin n → V) (k : Nat) : (dnat k).val e = (↑k : V) := by
  induction k with
  | zero => simp [dnat, ATPortableBounded.Term.val]
  | succ k ih =>
    cases k with
    | zero => simp [dnat, ATPortableBounded.Term.val]
    | succ k =>
      change (dnat (k+1)).val e + 1 = _
      rw [ih, Nat.cast_succ (k+1)]
theorem allLt_eval (t : ATPortableBounded.Term n) (a : MacroFormula (n+1)) (e : Fin n → V) :
    (allLt t a).holds e ↔ ∀ x < t.val e, a.holds (Fin.cases x e) := by
  simp [allLt,MacroFormula.holds]
theorem mImp_eval (a b : MacroFormula n) (e : Fin n → V) :
    (mImp a b).holds e ↔ (a.holds e → b.holds e) := by
  simp [mImp,MacroFormula.holds]
theorem mIff_eval (a b : MacroFormula n) (e : Fin n → V) :
    (mIff a b).holds e ↔ (a.holds e ↔ b.holds e) := by
  simp [mIff,MacroFormula.holds,mImp_eval,iff_iff_implies_and_implies]
theorem dpairDef_exact (a0 a1 a2 : V) :
    dpairDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] pairDef.val := by
  simp [dpairDef,pairDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dpairDef_exact
theorem dpi₁Def_exact (a0 a1 : V) :
    dpi₁Def.holds ![a0,a1] ↔ V ⊧/![a0,a1] pi₁Def.val := by
  simp [dpi₁Def,pi₁Def,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    dpairDef_exact,push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dpi₁Def_exact

theorem dsubDef_exact (a0 a1 a2 : V) :
    dsubDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] subDef.val := by
  simp [dsubDef,subDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dsubDef_exact

theorem dfstIdxDef_exact (a0 a1 : V) :
    dfstIdxDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] fstIdxDef.val := by
  simp [dfstIdxDef,fstIdxDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    dpi₁Def_exact,dsubDef_exact,push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dfstIdxDef_exact

theorem ddivDef_exact (a0 a1 a2 : V) :
    ddivDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] divDef.val := by
  simp [ddivDef,divDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms ddivDef_exact

theorem dremDef_exact (a0 a1 a2 : V) :
    dremDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] remDef.val := by
  simp [dremDef,remDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    ddivDef_exact,dsubDef_exact,push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dremDef_exact

theorem dextDef_exact (a0 a1 a2 : V) :
    dextDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] extDef.val := by
  simp [dextDef,extDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    ddivDef_exact,dremDef_exact,push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dextDef_exact

theorem ddvd_exact (a0 a1 : V) :
    ddvd.holds ![a0,a1] ↔ V ⊧/![a0,a1] FirstOrder.Arithmetic.dvd.val := by
  simp [ddvd,FirstOrder.Arithmetic.dvd,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms ddvd_exact

theorem dlenbitDef_exact (a0 a1 : V) :
    dlenbitDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] lenbitDef.val := by
  simp [dlenbitDef,lenbitDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    ddivDef_exact,ddvd_exact,push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dlenbitDef_exact

theorem dpow2Def_exact (a0 : V) :
    dpow2Def.holds ![a0] ↔ V ⊧/![a0] pow2Def.val := by
  simp [dpow2Def,pow2Def,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    ddvd_exact,push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dpow2Def_exact

theorem dsqrtDef_exact (a0 a1 : V) :
    dsqrtDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] sqrtDef.val := by
  simp [dsqrtDef,sqrtDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dsqrtDef_exact

theorem dsppow2Def_exact (a0 : V) :
    dsppow2Def.holds ![a0] ↔ V ⊧/![a0] sppow2Def.val := by
  simp [dsppow2Def,sppow2Def,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    dlenbitDef_exact,dpow2Def_exact,dsqrtDef_exact,push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dsppow2Def_exact

theorem dppow2Def_exact (a0 : V) :
    dppow2Def.holds ![a0] ↔ V ⊧/![a0] ppow2Def.val := by
  simp [dppow2Def,ppow2Def,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    dlenbitDef_exact,dpow2Def_exact,dsppow2Def_exact,push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dppow2Def_exact

theorem dExpSequence_exact (a0 a1 a2 : V) :
    dExpSequence.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] Exponential.Seqₛ.def.val := by
  simp [dExpSequence,Exponential.Seqₛ.def,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    dextDef_exact,dppow2Def_exact,pow_four,sq,mul_assoc,push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dExpSequence_exact

theorem dexponentialDef_exact (a0 a1 : V) :
    dexponentialDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] exponentialDef.val := by
  simp [dexponentialDef,exponentialDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    dExpSequence_exact,dextDef_exact,dppow2Def_exact,pow_four,sq,mul_assoc,push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dexponentialDef_exact

theorem dexpDef_exact (a0 a1 : V) :
    dexpDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] expDef.val := by
  simp [dexpDef,expDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    dexponentialDef_exact,push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dexpDef_exact

theorem dbitDef_exact (a0 a1 : V) :
    dbitDef.holds ![a0,a1] ↔ V ⊧/![a0,a1] bitDef.val := by
  simp [dbitDef,bitDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    dexpDef_exact,dlenbitDef_exact,push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dbitDef_exact

theorem dinsertDef_exact (a0 a1 a2 : V) :
    dinsertDef.holds ![a0,a1,a2] ↔ V ⊧/![a0,a1,a2] insertDef.val := by
  simp [dinsertDef,insertDef,MacroFormula.holds,ATPortableBounded.Formula.holds,ATPortableBounded.Term.val,
    rowOr_eval,allLt_eval,mImp_eval,mIff_eval,call1_eval,call2_eval,call3_eval,
    dbitDef_exact,dexpDef_exact,push,← le_iff_lt_succ,dnat_val,numeral_eq_natCast]

#print axioms dinsertDef_exact

end PropSnd.NumeralRule.SlotDirectCutoff.Marker
