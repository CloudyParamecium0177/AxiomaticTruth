import PropSnd.NumeralRule.NativeTraceTermRows

namespace PropSnd.NumeralRule.NativeTrace
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability
open ATPortableBounded.GroundTrace
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000


open NamedEncode NativeOpen
open ATPortableBounded

def out0 : Option V → V
  | none => 1
  | some _ => 0

def out1 : Option V → V
  | none => 0
  | some _ => 1

theorem sign0 (r : Option V) : GroundTrace.sign r 0 (out0 r) := by
  cases r <;> simp [GroundTrace.sign,out0,GroundTrace.bit]

theorem sign1 (r : Option V) : GroundTrace.sign r 1 (out1 r) := by
  cases r <;> simp [GroundTrace.sign,out1,GroundTrace.bit]

theorem formula_rows {r : Option V} (hr : allowed r) {B : V} {T F : Table V}
    (hT : TermTable r B T) (hF : FormulaTable r B F)
    (k x y : V) (hy : F.seen k x y) : FormulaRow r T F k x y := by
  obtain ⟨hB,⟨hx,hs⟩,rfl⟩ := (hF _ _ _).mp hy
  rcases (IsSemiformula.case_iff (L:=ℒₒᵣ)).mp hx with
    ⟨m,j,v,hj,hv,rfl⟩ | ⟨m,j,v,hj,hv,rfl⟩ | rfl | rfl |
    ⟨p,q,hp,hq,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
  · obtain ⟨rfl,hbit⟩ := rels.mp hj
    rw [shift_rel hj hv.isUTerm,qqRel_inj] at hs
    obtain ⟨a,b,rfl,ha,hb⟩ := vec2_cases hv hs.2.2
    have h₁ : a < ^rel 2 j (?[a,b]) := by
      simpa using nth_lt_qqRel_of_lt (i:=0) (k:=2) (r:=j) (v:=?[a,b]) (by simp)
    have h₂ : b < ^rel 2 j (?[a,b]) := by
      simpa using nth_lt_qqRel_of_lt (i:=1) (k:=2) (r:=j) (v:=?[a,b]) (by simp)
    refine .inl ⟨_,_,j,a,b,_,_,sign0 r,hbit,hT.child hB ha h₁,hT.child hB hb h₂,
      (atom_pos j a b).symm,?_⟩
    cases r with
    | none => rw [out0,atom_neg,formulaResult,neg_rel hj hv.isUTerm]; rfl
    | some z =>
      have hz : IsTerm ℒₒᵣ z := hr
      obtain ⟨w,hw⟩ := stack_exists hz k
      rw [out0,atom_pos,formulaResult,formulaOut_exact _ _ _ _ (closed_bshift hz) hw hx,
        substs_rel hj hv.isUTerm,termSubstVec_cons₂ ha.1.isUTerm hb.1.isUTerm,
        termResult,termOut_exact _ _ _ _ hw ha.1,termResult,termOut_exact _ _ _ _ hw hb.1]
  · obtain ⟨rfl,hbit⟩ := rels.mp hj
    rw [shift_nrel hj hv.isUTerm,qqNRel_inj] at hs
    obtain ⟨a,b,rfl,ha,hb⟩ := vec2_cases hv hs.2.2
    have h₁ : a < ^nrel 2 j (?[a,b]) := by
      simpa using nth_lt_qqNRel_of_lt (i:=0) (k:=2) (r:=j) (v:=?[a,b]) (by simp)
    have h₂ : b < ^nrel 2 j (?[a,b]) := by
      simpa using nth_lt_qqNRel_of_lt (i:=1) (k:=2) (r:=j) (v:=?[a,b]) (by simp)
    refine .inl ⟨_,_,j,a,b,_,_,sign1 r,hbit,hT.child hB ha h₁,hT.child hB hb h₂,
      (atom_neg j a b).symm,?_⟩
    cases r with
    | none => rw [out1,atom_pos,formulaResult,neg_nrel hj hv.isUTerm]; rfl
    | some z =>
      have hz : IsTerm ℒₒᵣ z := hr
      obtain ⟨w,hw⟩ := stack_exists hz k
      rw [out1,atom_neg,formulaResult,formulaOut_exact _ _ _ _ (closed_bshift hz) hw hx,
        substs_nrel hj hv.isUTerm,termSubstVec_cons₂ ha.1.isUTerm hb.1.isUTerm,
        termResult,termOut_exact _ _ _ _ hw ha.1,termResult,termOut_exact _ _ _ _ hw hb.1]
  · refine .inr (.inl ⟨_,_,sign0 r,prop_pos.symm,?_⟩)
    cases r with
    | none => rw [out0,prop_neg,formulaResult,neg_verum (L:=ℒₒᵣ)]
    | some z =>
      have hz : IsTerm ℒₒᵣ z := hr
      obtain ⟨w,hw⟩ := stack_exists hz k
      rw [out0,prop_pos,formulaResult,formulaOut_exact _ _ _ _ (closed_bshift hz) hw hx,
        substs_verum (L:=ℒₒᵣ)]
  · refine .inr (.inl ⟨_,_,sign1 r,prop_neg.symm,?_⟩)
    cases r with
    | none => rw [out1,prop_pos,formulaResult,neg_falsum (L:=ℒₒᵣ)]
    | some z =>
      have hz : IsTerm ℒₒᵣ z := hr
      obtain ⟨w,hw⟩ := stack_exists hz k
      rw [out1,prop_neg,formulaResult,formulaOut_exact _ _ _ _ (closed_bshift hz) hw hx,
        substs_falsum (L:=ℒₒᵣ)]
  · rw [shift_and hp.isUFormula hq.isUFormula,qqAnd_inj] at hs
    refine .inr (.inr (.inl ⟨_,_,p,q,_,_,sign0 r,
      hF.child hB ⟨hp,hs.1⟩ (lt_K!_left p q),hF.child hB ⟨hq,hs.2⟩ (lt_K!_right p q),
      (bool_pos p q).symm,?_⟩))
    cases r with
    | none => rw [out0,bool_neg,formulaResult,neg_and hp.isUFormula hq.isUFormula]; rfl
    | some z =>
      have hz : IsTerm ℒₒᵣ z := hr
      obtain ⟨w,hw⟩ := stack_exists hz k
      rw [out0,bool_pos,formulaResult,formulaOut_exact _ _ _ _ (closed_bshift hz) hw hx,
        substs_and hp.isUFormula hq.isUFormula,formulaResult,
        formulaOut_exact _ _ _ _ (closed_bshift hz) hw hp,formulaResult,
        formulaOut_exact _ _ _ _ (closed_bshift hz) hw hq]
  · rw [shift_or hp.isUFormula hq.isUFormula,qqOr_inj] at hs
    refine .inr (.inr (.inl ⟨_,_,p,q,_,_,sign1 r,
      hF.child hB ⟨hp,hs.1⟩ (lt_or_left p q),hF.child hB ⟨hq,hs.2⟩ (lt_or_right p q),
      (bool_neg p q).symm,?_⟩))
    cases r with
    | none => rw [out1,bool_pos,formulaResult,neg_or hp.isUFormula hq.isUFormula]; rfl
    | some z =>
      have hz : IsTerm ℒₒᵣ z := hr
      obtain ⟨w,hw⟩ := stack_exists hz k
      rw [out1,bool_neg,formulaResult,formulaOut_exact _ _ _ _ (closed_bshift hz) hw hx,
        substs_or hp.isUFormula hq.isUFormula,formulaResult,
        formulaOut_exact _ _ _ _ (closed_bshift hz) hw hp,formulaResult,
        formulaOut_exact _ _ _ _ (closed_bshift hz) hw hq]
  · rw [shift_all hp.isUFormula,qqAll_inj] at hs
    refine .inr (.inr (.inr ⟨_,_,p,_,sign0 r,hF.body hB ⟨hp,hs⟩ (lt_forall p),
      (quant_pos p).symm,?_⟩))
    cases r with
    | none => rw [out0,quant_neg,formulaResult,neg_all hp.isUFormula]; rfl
    | some z =>
      have hz : IsTerm ℒₒᵣ z := hr
      obtain ⟨w,hw⟩ := stack_exists hz k
      rw [out0,quant_pos,formulaResult,formulaOut_exact _ _ _ _ (closed_bshift hz) hw hx,
        substs_all hp.isUFormula,formulaResult,
        formulaOut_exact _ _ _ _ (closed_bshift hz) (hw.qVec (closed_bshift hz)) hp]
  · rw [shift_ex hp.isUFormula,qqEx_inj] at hs
    refine .inr (.inr (.inr ⟨_,_,p,_,sign1 r,hF.body hB ⟨hp,hs⟩ (lt_exists p),
      (quant_neg p).symm,?_⟩))
    cases r with
    | none => rw [out1,quant_pos,formulaResult,neg_ex hp.isUFormula]; rfl
    | some z =>
      have hz : IsTerm ℒₒᵣ z := hr
      obtain ⟨w,hw⟩ := stack_exists hz k
      rw [out1,quant_neg,formulaResult,formulaOut_exact _ _ _ _ (closed_bshift hz) hw hx,
        substs_ex hp.isUFormula,formulaResult,
        formulaOut_exact _ _ _ _ (closed_bshift hz) (hw.qVec (closed_bshift hz)) hp]

theorem computes_of_FF {r : Option V} (hr : allowed r) {k p : V} (hp : FF (slots r k) p) :
    Computes r k p (formulaResult r k p) := by
  obtain ⟨T,hT⟩ := make_term_table r (p+k)
  obtain ⟨F,hF⟩ := make_formula_table r (p+k)
  exact ⟨T,F,(hF _ _ _).mpr ⟨le_rfl,hp,rfl⟩,term_rows hr hT,formula_rows hr hT hF⟩

end
end PropSnd.NumeralRule.NativeTrace
