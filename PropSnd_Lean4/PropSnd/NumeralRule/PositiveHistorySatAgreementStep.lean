import PropSnd.NumeralRule.PositiveHistorySatRecursion
import Mathlib.Tactic.FinCases
import PropSnd.Reflection.NamedNativeTruthChartScope
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code PropSnd.Reflection
open private subFormulaTest from PropSnd.Arithmetic.Legality
open private dx_closed from PropSnd.Reflection.GlobalNamedFixedChart
open private lookup_zip_restr from PropSnd.Witness.Satisfaction
open private lt_negF lt_andL lt_andR lt_allQF from PropSnd.Hilbert.LogicalTree
open private mod4_eqn mod4_neg mod4_and mod4_allQ from PropSnd.Witness.Generator
open private dx_iff from PropSnd.Reflection.FoundationTruthChart
open private graphQuote named cst bindSome bindAll from PropSnd.NumeralRule.PositiveHistorySatCompiler
open private named_at_fresh eval_num_at from PropSnd.NumeralRule.PositiveHistorySatRecursion
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private fixed_ex fixed_and fixed_eqn fixed_quote from PropSnd.NumeralRule.PositiveHistorySatScope

/-- Assignment to the actual free-variable list of a named formula,
obtained by restricting the externally bound coded guide environment. -/
def guideAssignP : Program := restrictP (.snd .arg) (fvP (.fst .arg))

def guideAssignDef : Semisentence ℒₒᵣ 3 :=
  “f e a. ∃ p, !pairDef p f e ∧ !guideAssignP.graph a p”

private theorem guideAssign_read (f e a : V) :
    Semiformula.Evalbm V ![f,e,a] guideAssignDef ↔ a = Witness.restr e (fvl f) := by
  have h : Semiformula.Evalbm V ![f,e,a] guideAssignDef ↔ a = guideAssignP.eval ⟪f,e⟫ := by
    simp [guideAssignDef,(Program.impl (V := V) guideAssignP).spec.iff]
  rw [h]
  simp [guideAssignP]

noncomputable def guideAssignCode (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] : V :=
  qf 10 ![variableTerm 0,variableTerm 6,variableTerm 1] guideAssignDef



set_option allowUnsafeReducibility true
attribute [local irreducible] Program.eval qf graphQuote named applyAssignP guideAssignCode
attribute [local irreducible] Code.neg Code.and Code.exQ Code.allQ
noncomputable def satGuided (d f y : V) : V :=
  exQ 6 (Code.and (eqn (variableTerm 6) (variableTerm y))
    (exQ 0 (Code.and (eqn (variableTerm 0) (num f))
      (exQ 1 (Code.and (guideAssignCode V) (satCode d))))))

theorem satGuided_only (d f y : V) : Only y (satGuided d f y) := by
  intro x r hx
  unfold satGuided
  apply fixed_ex
  intro h6
  apply fixed_and
  · apply fixed_eqn <;> rw [sub_variableTerm,if_neg (by first | exact h6 | exact Ne.symm hx)]
  · apply fixed_ex
    intro h0
    apply fixed_and
    · apply fixed_eqn
      · rw [sub_variableTerm,if_neg h0]
      · exact num_closed f x r
    · apply fixed_ex
      intro h1
      apply fixed_and
      · unfold guideAssignCode
        apply fixed_quote
        intro i
        fin_cases i
        · exact (sub_variableTerm x r 0).trans (if_neg h0)
        · exact (sub_variableTerm x r 6).trans (if_neg h6)
        · exact (sub_variableTerm x r 1).trans (if_neg h1)
      · exact satCode_scope x r (Ne.symm h0) (Ne.symm h1) d

private noncomputable def satGuidedP : Program :=
  bindSome 6 (.conj (.eqn (named 6) (.varTerm (.snd (.snd .arg))))
    (bindSome 0 (.conj (.eqn (named 0) (.num (.fst (.snd .arg))))
      (bindSome 1 (.conj (graphQuote ![named 0,named 6,named 1] guideAssignDef)
        (.call satCompilerP (.fst .arg)))))))

theorem satGuided_exact (d f y : V) : satGuidedP.eval ⟪d,⟪f,y⟫⟫ = satGuided d f y := by
  simp only [satGuidedP,satGuided,bindSome,interp_exQ,interp_conj,interp_eqn,named_eval',interp_var,
    interp_num,cst,Program.eval_constant,Program.eval_call,Program.eval_fst,Program.eval_snd,Program.eval_arg,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,graphQuote_eval',guideAssignCode,satCode]
  have l : π₁ (⟪d,⟪f,y⟫⟫ : V) = d := by simp
  have m : π₁ (π₂ (⟪d,⟪f,y⟫⟫ : V)) = f := by simp
  have r : π₂ (π₂ (⟪d,⟪f,y⟫⟫ : V)) = y := by simp
  rw [l,m,r]
  congr 7
  funext i
  fin_cases i
  · exact named_eval' 0 _
  · simpa using (named_eval' 6 (⟪d,⟪f,y⟫⟫ : V))
  · simpa using (named_eval' 1 (⟪d,⟪f,y⟫⟫ : V))

instance : Language.DefinableFunction₃ ℒₒᵣ (satGuided (V:=V)) := by
  let g (d f y : V) := satGuidedP.eval ⟪d,⟪f,y⟫⟫
  have hg : Language.DefinableFunction₃ ℒₒᵣ g := by unfold g; arith_def
  have h : g = satGuided := funext fun d => funext fun f => funext fun y => satGuided_exact d f y
  exact h ▸ hg

private theorem guideAssignCode_read {D : V → V → Prop} (cs : CSClauses D) (e : V) :
    Dx D (guideAssignCode V) e ↔ lookupE e 1 = Witness.restr (lookupE e 6) (fvl (lookupE e 0)) := by
  unfold guideAssignCode
  have fresh : SlotFresh 10 3 (![variableTerm (0:V),variableTerm 6,variableTerm 1]) := by
    intro i m _ en u
    fin_cases i
    · simpa only [named_eval',Nat.cast_zero] using named_at_fresh 0 (by decide) en m en u
    · simpa only [named_eval',Nat.cast_ofNat] using named_at_fresh 6 (by decide) en m en u
    · simpa only [named_eval',Nat.cast_one] using named_at_fresh 1 (by decide) en m en u
  have tv : (fun i => tvalE e ((![variableTerm (0:V),variableTerm 6,variableTerm 1]) i)) =
      ![lookupE e 0,lookupE e 6,lookupE e 1] := by
    funext i
    fin_cases i
    · exact tvalE_var e 0
    · exact tvalE_var e 6
    · exact tvalE_var e 1
  exact (sat_qf cs 10 _ _ fresh e).trans (by rw [tv]; exact guideAssign_read _ _ _)

theorem satGuided_read {D : V → V → Prop} (cs : CSClauses D) (d f y e : V) (hy : 6 ≠ y) :
    Dx D (satGuided d f y) e ↔ satAt D d f (Witness.restr (lookupE e y) (fvl f)) := by
  have n60 : (6:V) ≠ 0 := by simp
  have n61 : (6:V) ≠ 1 := by simp
  have n06 : (0:V) ≠ 6 := Ne.symm n60
  have n16 : (1:V) ≠ 6 := Ne.symm n61
  simp only [satGuided,Dx_exQ cs,Dx_and cs,Dx_eqn cs,tvalE_var,guideAssignCode_read cs,satAt_env,
    lookupE_concat,if_neg hy,if_neg n06,if_neg n16,if_neg Arithmetic.one_ne_zero,if_true]
  have hv (en : V) : tvalE en (num f) = f := by
    simpa only [interp_num,Program.eval_arg] using eval_num_at f en .arg
  simp only [hv]
  constructor
  · rintro ⟨a,rfl,b,rfl,c,rfl,h⟩
    exact h
  · intro h
    exact ⟨_,rfl,_,rfl,_,rfl,h⟩

private def identitySlot (x : V) : V := x

instance : Language.DefinableFunction₁ ℒₒᵣ (identitySlot (V:=V)) := by
  unfold identitySlot
  arith_def

private def guideBound (f : V) : V := f+6

private theorem guideBound_ge (f : V) : (6:V) ≤ guideBound f := le_add_self

private theorem identitySlot_lt {f i : V} (hi : i < f+1) : identitySlot i < guideBound f := by
  exact hi.trans_le (add_le_add_left (by simp : (1:V) ≤ 6) _)

private theorem source_support (f x : V) (h : FreeIn x f) :
    ∃ i < f+1, identitySlot i=x := by
  have hx : x ≤ f := by
    by_contra hn
    exact ((freeIn_iff_zero _ _).mp h) (subFormulaTest f x 0 (Or.inr (lt_of_not_ge hn)))
  exact ⟨x,(lt_succ_iff_le).mpr hx,rfl⟩

noncomputable def satAgreementRow (d f : V) : V :=
  let g := guideBound f
  let y := g+1
  allQ y (Code.iffCode (guidedBranch identitySlot (f+1) y g f) (satGuided d f y))

instance : Language.DefinableFunction₂ ℒₒᵣ (satAgreementRow (V:=V)) := by
  unfold satAgreementRow guideBound
  haveI : Language.DefinableFunction₂ ℒₒᵣ (Code.iffCode (V := V)) := by
    change Language.DefinableFunction₂ ℒₒᵣ (fun p q : V => Code.and (Code.imp p q) (Code.imp q p))
    arith_def
  arith_def

theorem satAgreementRow_sent (d f : V) : Sent (satAgreementRow d f) := by
  let g := guideBound f
  let y := g+1
  change Sent (allQ y (Code.iffCode (guidedBranch identitySlot (f+1) y g f) (satGuided d f y)))
  apply sent_all
  intro x r hx
  rw [sub_iff, guidedBranch_scope identitySlot (guideBound_ge f) (fun _ h => identitySlot_lt (f:=f) h)
        (source_support f) hx r, satGuided_only d f y x r hx]

theorem satAgreementRow_read {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U) (d f : V) :
    U (satAgreementRow d f) ↔
      ∀ e, Dx (Dof U) f e ↔ satAt (Dof U) d f (Witness.restr e (fvl f)) := by
  let cs := Dof_clauses ((wclauses_num_iff U).mpr cl)
  let g := guideBound f
  let y := g+1
  have gy : g < y := lt_add_one _
  rw [← dx_closed (T:=U) (satAgreementRow_sent d f) (0:V)]
  change Dx (Dof U) (allQ y (Code.iffCode (guidedBranch identitySlot (f+1) y g f) (satGuided d f y))) 0 ↔ _
  rw [Dx_allQ cs]
  apply forall_congr'
  intro e
  rw [dx_iff cs]
  rw [guidedBranch_eval cl θ identitySlot identitySlot (guideBound_ge f) gy (fun _ h => identitySlot_lt (f:=f) h)
    (fun _ _ => rfl) (source_support f) (d:=e) (fun i _ => by rw [lookupE_concat,if_pos rfl]; rfl)]
  rw [satGuided_read cs _ _ _ _ ((guideBound_ge f).trans_lt gy).ne,lookupE_concat,if_pos rfl]

private theorem satEnv_lookup0 (f a : V) : lookupE (satEnv f a) 0 = f := by
  simp only [satEnv,lookupE_concat,if_true,if_neg Arithmetic.one_ne_zero]

private theorem satEnv_lookup1 (f a : V) : lookupE (satEnv f a) 1 = a := by
  simp only [satEnv,lookupE_concat,if_true]

private theorem satAt_depth0 {D : V → V → Prop} (cs : CSClauses D) (f e : V)
    (hd : logicalDepth f ≤ 0) :
    Dx D f e ↔ satAt D 0 f (Witness.restr e (fvl f)) := by
  let E := zipEnv (fvl f) (Witness.restr e (fvl f))
  have he : Dx D f e ↔ Dx D f E := by
    apply Dx_congr D
    intro w hw
    exact (lookup_zip_restr (fvl_distinct _) ((fvl_mem _ _).mpr hw)).symm
  rw [he]
  unfold satAt
  rw [satBase_read cs]
  simp only [satEnv_lookup0,satEnv_lookup1,legal_restr,hd,true_and]
  change Dx D f E ↔ f % 4 = 0 ∧ tvalE E (π₁ (f / 4)) = tvalE E (π₂ (f / 4))
  rcases formulaCases f with ⟨a,b,rfl⟩ | ⟨g,rfl⟩ | ⟨g,h,rfl⟩ | ⟨x,g,rfl⟩
  · rw [Dx_eqn cs]
    simp [eqn]
  · rw [logicalDepth_neg] at hd
    exact False.elim ((not_lt_of_ge hd) (pos_iff_one_le.mpr le_add_self))
  · rw [logicalDepth_and] at hd
    exact False.elim ((not_lt_of_ge hd) (pos_iff_one_le.mpr le_add_self))
  · rw [logicalDepth_allQ] at hd
    exact False.elim ((not_lt_of_ge hd) (pos_iff_one_le.mpr le_add_self))

private theorem satAt_succ {D : V → V → Prop} (cs : CSClauses D) (d f e : V)
    (hd : logicalDepth f ≤ d+1)
    (ih : ∀ g < f, logicalDepth g ≤ d → ∀ e',
      Dx D g e' ↔ satAt D d g (Witness.restr e' (fvl g))) :
    Dx D f e ↔ satAt D (d+1) f (Witness.restr e (fvl f)) := by
  let E := zipEnv (fvl f) (Witness.restr e (fvl f))
  have he : Dx D f e ↔ Dx D f E := by
    apply Dx_congr D
    intro w hw
    exact (lookup_zip_restr (fvl_distinct _) ((fvl_mem _ _).mpr hw)).symm
  rw [he]
  conv_rhs => unfold satAt
  rw [satSucc_read cs]
  simp only [satEnv_lookup0,satEnv_lookup1,legal_restr,hd,true_and]
  have eqCode : ∀ {f : V}, f % 4 = 0 → f = eqn (π₁ (f/4)) (π₂ (f/4)) := by
    intro p h
    rcases formulaCases p with ⟨a,b,rfl⟩ | ⟨g,rfl⟩ | ⟨g,k,rfl⟩ | ⟨x,g,rfl⟩
    · simp [eqn]
    · simp [mod4_neg] at h
    · simp [mod4_and] at h
    · simp [mod4_allQ] at h
  change Dx D f E ↔
    (f % 4 = 0 ∧ tvalE E (π₁ (f/4)) = tvalE E (π₂ (f/4))) ∨
    (∃ g, f = Code.neg g ∧ ¬ satAt D d g (Witness.restr E (fvl g))) ∨
    (∃ g h, f = Code.and g h ∧ satAt D d g (Witness.restr E (fvl g)) ∧
      satAt D d h (Witness.restr E (fvl h))) ∨
    (∃ x g, f = allQ x g ∧ ∀ v, satAt D d g (Witness.restr (concat E ⟪x,v⟫) (fvl g)))
  have en : ∀ g, f = Code.neg g → (Dx D f E ↔ ¬satAt D d g (Witness.restr E (fvl g))) := by
    intro g hg
    rw [hg,logicalDepth_neg,add_le_add_iff_right] at hd
    rw [hg,Dx_neg cs,← ih g (hg.symm ▸ lt_negF g) hd E]
  have ea : ∀ g h, f = Code.and g h → (Dx D f E ↔
      satAt D d g (Witness.restr E (fvl g)) ∧ satAt D d h (Witness.restr E (fvl h))) := by
    intro g h heq
    rw [heq,logicalDepth_and,add_le_add_iff_right,max_le_iff] at hd
    rw [heq,Dx_and cs,← ih g (heq.symm ▸ lt_andL g h) hd.1 E,← ih h (heq.symm ▸ lt_andR g h) hd.2 E]
  have eu : ∀ x g, f = allQ x g → (Dx D f E ↔
      ∀ v, satAt D d g (Witness.restr (concat E ⟪x,v⟫) (fvl g))) := by
    intro x g heq
    rw [heq,logicalDepth_allQ,add_le_add_iff_right] at hd
    rw [heq,Dx_allQ cs]
    exact forall_congr' fun v => ih g (heq.symm ▸ lt_allQF x g) hd (concat E ⟪x,v⟫)
  have ee (h : f % 4 = 0) : Dx D f E ↔ tvalE E (π₁ (f/4)) = tvalE E (π₂ (f/4)) := by
    conv_lhs => rw [eqCode h,Dx_eqn cs]
  constructor
  · intro hx
    rcases formulaCases f with ⟨a,b,hh⟩ | ⟨g,hh⟩ | ⟨g,h,hh⟩ | ⟨x,g,hh⟩
    · have hm : f%4=0 := hh.symm ▸ mod4_eqn a b
      exact Or.inl ⟨hm,(ee hm).mp hx⟩
    · exact Or.inr (Or.inl ⟨g,hh,(en g hh).mp hx⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨g,h,hh,(ea g h hh).mp hx⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x,g,hh,(eu x g hh).mp hx⟩))
  · rintro (⟨hm,h⟩ | ⟨g,hg,h⟩ | ⟨g,j,hg,h⟩ | ⟨x,g,hg,h⟩)
    · exact (ee hm).mpr h
    · exact (en g hg).mpr h
    · exact (ea g j hg).mpr h
    · exact (eu x g hg).mpr h

end PropSnd.NumeralRule.PositiveHistory
