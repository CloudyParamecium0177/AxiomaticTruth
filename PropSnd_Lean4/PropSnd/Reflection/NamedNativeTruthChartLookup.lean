import PropSnd.Reflection.NamedNativeTruthChartGuide
import PropSnd.Reflection.OldNamedDisjunction

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1000000

private def guideGraph : 𝚺₁.Semisentence 3 :=
  .mkSigma “v e i. ∃ z, !pairDef z e i ∧ !lookupP.graph v z”

private theorem guideGraph_spec (v : Fin 3 → V) :
    Semiformula.Evalbm V v guideGraph.val ↔ v 0 = lookupE (v 1) (v 2) := by
  simp [guideGraph,(lookupP.impl.spec).iff,eval_lookupP]

private noncomputable def lookupQ (a b c : V) : V :=
  qf 6 ![variableTerm a,variableTerm b,variableTerm c] guideGraph.val

private theorem lookupQ_eval {D : V → V → Prop} (cs : CSClauses D)
    {a b c : V} (ha : a < 6) (hb : b < 6) (hc : c < 6) (e : V) :
    Dx D (lookupQ a b c) e ↔ lookupE e a = lookupE (lookupE e b) (lookupE e c) := by
  have hh (x : V) (hx : x < 6) (m : ℕ) (u d : V) :
      tvalE (concat u ⟪(bname 6 m : V),d⟫) (variableTerm x) = tvalE u (variableTerm x) := by
    have he : (6:V) ≤ bname 6 m := by
      exact_mod_cast (Nat.le_add_right 6 m)
    rw [tvalE_var,tvalE_var,lookupE_concat,if_neg (ne_of_gt (hx.trans_le he))]
  have hS : SlotFresh 6 3 (![variableTerm a,variableTerm b,variableTerm c] : Fin 3 → V) := by
    intro i m _ u d
    refine Fin.cases (hh a ha m u d) (fun i => ?_) i
    refine Fin.cases (hh b hb m u d) (fun i => ?_) i
    refine Fin.cases (hh c hc m u d) (fun i => Fin.elim0 i) i
  rw [lookupQ,sat_qf cs _ _ _ hS,guideGraph_spec]
  simp

private noncomputable def pickGuard (a b c slot guide i : V) : V :=
  exQ a (exQ b (exQ c
    (Code.and (Code.eqn (variableTerm a) (variableTerm slot))
      (Code.and (Code.eqn (variableTerm b) (variableTerm guide))
        (Code.and (Code.eqn (variableTerm c) (Code.num i)) (lookupQ a b c))))))

/-- A lookup comparison using one of two disjoint blocks of small true
binder names. These names never collide with the input slot. -/
noncomputable def guideRead (slot guide i : V) : V :=
  if slot < 3 then pickGuard 3 4 5 slot guide i else pickGuard 0 1 2 slot guide i

open private tval_num_chart from PropSnd.Reflection.NamedNativeTruthChartGuide in
private theorem pickGuard_eval {D : V → V → Prop} (cs : CSClauses D)
    {a b c slot guide i : V} (ha : a < 6) (hb : b < 6) (hc : c < 6)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hA : a ≠ slot) (hB : b ≠ slot) (hC : c ≠ slot)
    (hag : a ≠ guide) (hbg : b ≠ guide) (hcg : c ≠ guide) (e : V) :
    Dx D (pickGuard a b c slot guide i) e ↔ lookupE e slot = lookupE (lookupE e guide) i := by
  simp only [pickGuard,Dx_exQ cs,Dx_and cs,Dx_eqn cs,tvalE_var,tval_num_chart]
  simp only [lookupQ_eval cs ha hb hc,lookupE_concat,if_neg hac.symm,
    if_neg hbc.symm,if_neg hab.symm,if_neg hA,if_neg hB,if_neg hC,
    if_neg hag,if_neg hbg,if_neg hcg]
  constructor
  · rintro ⟨A,B,C,rfl,rfl,rfl,h⟩
    exact h
  · intro h
    exact ⟨_,_,_,rfl,rfl,rfl,h⟩

theorem guideRead_eval {D : V → V → Prop} (cs : CSClauses D)
    {slot guide i : V} (hg : 5 < guide) (e : V) :
    Dx D (guideRead slot guide i) e ↔ lookupE e slot = lookupE (lookupE e guide) i := by
  unfold guideRead
  by_cases h : slot < 3
  · rw [if_pos h]
    have h34 : (3 : V) < 4 := by exact_mod_cast (by decide : (3:ℕ)<4)
    have h35 : (3 : V) < 5 := by exact_mod_cast (by decide : (3:ℕ)<5)
    have h45 : (4 : V) < 5 := by exact_mod_cast (by decide : (4:ℕ)<5)
    have h56 : (5 : V) < 6 := by exact_mod_cast (by decide : (5:ℕ)<6)
    exact pickGuard_eval cs (a:=3) (b:=4) (c:=5)
      (h35.trans h56) (h45.trans h56) h56 h34.ne h35.ne h45.ne
      h.ne.symm (h.trans h34).ne.symm (h.trans h35).ne.symm
      (h35.trans hg).ne (h45.trans hg).ne hg.ne e
  · rw [if_neg h]
    have hs : (3:V) ≤ slot := le_of_not_gt h
    have h01 : (0:V)<1 := by simp
    have h12 : (1:V)<2 := by simp
    have h23 : (2:V)<3 := by exact_mod_cast (by decide : (2:ℕ)<3)
    have h35 : (3:V)<5 := by exact_mod_cast (by decide : (3:ℕ)<5)
    have h56 : (5:V)<6 := by exact_mod_cast (by decide : (5:ℕ)<6)
    have h25 := h23.trans h35
    exact pickGuard_eval cs (a:=0) (b:=1) (c:=2)
      (h01.trans (h12.trans (h25.trans h56))) (h12.trans (h25.trans h56))
      (h25.trans h56) h01.ne (h01.trans h12).ne h12.ne
      ((h01.trans (h12.trans h23)).trans_le hs).ne
      ((h12.trans h23).trans_le hs).ne (h23.trans_le hs).ne
      (h01.trans (h12.trans (h25.trans hg))).ne
      (h12.trans (h25.trans hg)).ne (h25.trans hg).ne e

private theorem lookupQ_scope {a b c x : V} (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x) (r : V) :
    Code.replace x r (lookupQ a b c) = lookupQ a b c := by
  let slots : Fin 3 → V := ![variableTerm a,variableTerm b,variableTerm c]
  have h : ∀ i, Code.replaceTerm x r (slots i) = slots i := by
    intro i
    refine Fin.cases (by simp [slots,ha]) (fun i => ?_) i
    refine Fin.cases (by simp [slots,hb]) (fun i => ?_) i
    refine Fin.cases (by simp [slots,hc]) (fun i => Fin.elim0 i) i
  change Code.replace x r (qf 6 slots guideGraph.val) = qf 6 slots guideGraph.val
  rw [replace_qf _ _ _ _ _ (fun _ _ _ => h),funext h]

private theorem pickGuard_scope {a b c slot guide x : V} (ha : a ≠ x) (hb : b ≠ x)
    (hc : c ≠ x) (hs : slot ≠ x) (hg : guide ≠ x) (i r : V) :
    Code.replace x r (pickGuard a b c slot guide i) = pickGuard a b c slot guide i := by
  simp [pickGuard,ha,hb,hc,hs,hg,lookupQ_scope ha hb hc r]

theorem guideRead_scope {slot guide x : V} (hx : 6 ≤ x) (hs : slot ≠ x)
    (hg : guide ≠ x) (i r : V) :
    Code.replace x r (guideRead slot guide i) = guideRead slot guide i := by
  unfold guideRead
  have ne (k : V) (hk : k < 6) : k ≠ x := (hk.trans_le hx).ne
  split
  · exact pickGuard_scope
      (ne 3 (by exact_mod_cast (by decide : (3:ℕ)<6)))
      (ne 4 (by exact_mod_cast (by decide : (4:ℕ)<6)))
      (ne 5 (by exact_mod_cast (by decide : (5:ℕ)<6))) hs hg i r
  · exact pickGuard_scope
      (ne 0 (by exact_mod_cast (by decide : (0:ℕ)<6)))
      (ne 1 (by exact_mod_cast (by decide : (1:ℕ)<6)))
      (ne 2 (by exact_mod_cast (by decide : (2:ℕ)<6))) hs hg i r

private theorem pickGuard_def (a b c : V) :
    Language.DefinableFunction₃ ℒₒᵣ (pickGuard a b c) := by
  let graphCode : V := lookupQ a b c
  change Language.DefinableFunction₃ ℒₒᵣ
    (fun slot guide i : V => exQ a (exQ b (exQ c
      (Code.and (Code.eqn (variableTerm a) (variableTerm slot))
      (Code.and (Code.eqn (variableTerm b) (variableTerm guide))
        (Code.and (Code.eqn (variableTerm c) (Code.num i)) graphCode))))))
  haveI : Language.DefinableFunction₂ ℒₒᵣ (Code.exQ (V := V)) := by unfold Code.exQ; arith_def
  arith_def

instance guideRead_def : Language.DefinableFunction₃ ℒₒᵣ (guideRead : V → V → V → V) := by
  haveI : Language.DefinableFunction₃ ℒₒᵣ (pickGuard (3:V) 4 5) := pickGuard_def ..
  haveI : Language.DefinableFunction₃ ℒₒᵣ (pickGuard (0:V) 1 2) := pickGuard_def ..
  let P (v s e i : V) :=
    (s < 3 ∧ v = pickGuard 3 4 5 s e i) ∨ (3 ≤ s ∧ v = pickGuard 0 1 2 s e i)
  have hp : Language.DefinableRel₄ ℒₒᵣ P := by
    unfold P
    arith_def
  apply hp.of_iff
  intro v
  unfold P guideRead
  by_cases h : v 1 < 3 <;> simp [h,not_le.mpr,le_of_not_gt]

end PropSnd.Reflection
