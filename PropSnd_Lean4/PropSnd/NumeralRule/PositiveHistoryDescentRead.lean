import PropSnd.NumeralRule.PositiveHistoryDescentSyntax
import PropSnd.NumeralRule.PositiveHistoryBadRank

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private unaryDx closedTerm_value_env from PropSnd.NumeralRule.PositiveHistorySourceAtom
open private eval_terminal eval_range from PropSnd.NumeralRule.Interpretation
set_option maxHeartbeats 380000

private theorem numeral_E (e k : V) : tvalE e (num k) = k :=
  (closedTerm_value_env e (num k) (num_closed k)).trans (val_num k)

private theorem fresh_small_slots {n : ℕ} (a : Fin n → V)
    (h : ∀ j, ClosedTerm (a j) ∨ ∃ x ≤ (3:V), a j = variableTerm x) : SlotFresh 5 n a := by
  intro j k _ e c
  rcases h j with hc | ⟨x,hx,he⟩
  · rw [closedTerm_value_env _ _ hc,closedTerm_value_env _ _ hc]
  · have H : (3:V) < (bname 5 k : V) := by
      change (3:V) < ((5+k : ℕ) : V)
      exact_mod_cast (show (3:ℕ) < 5+k by omega)
    rw [he,tvalE_var,tvalE_var,lookupE_concat,if_neg (ne_of_gt (hx.trans_lt H))]

private theorem directUnary {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U)
    (x m e : V) (hm : Only x m) :
    Dx (Dof U) m e ↔ U (replace x (num (lookupE e x)) m) := by
  trans Dx (Dof U) m (concat e ⟪x,lookupE e x⟫)
  · apply Dx_congr
    intro y _
    rw [lookupE_concat]
    split <;> simp_all
  · exact unaryDx cl θ x m e _ hm

theorem descentGuard_dx {D : V → V → Prop} (cs : CSClauses D) (m e : V) :
    Dx D (descentGuard m) e ↔
      lookupE e 1 = ⟪lookupE e 0,lookupE e 2⟫ ∧ lookupE e 3 = replace 0 (num (lookupE e 0)) m := by
  unfold descentGuard
  have fresh : SlotFresh 5 5 ![variableTerm 1,variableTerm 0,variableTerm 2,variableTerm 3,num m] := by
    apply fresh_small_slots
    intro j
    match j with
    | ⟨0,_⟩ => exact Or.inr ⟨1,by exact_mod_cast (by decide : (1:ℕ)≤3),rfl⟩
    | ⟨1,_⟩ => exact Or.inr ⟨0,zero_le _,rfl⟩
    | ⟨2,_⟩ => exact Or.inr ⟨2,by exact_mod_cast (by decide : (2:ℕ)≤3),rfl⟩
    | ⟨3,_⟩ => exact Or.inr ⟨3,le_rfl,rfl⟩
    | ⟨4,_⟩ => exact Or.inl (num_closed m)
  rw [sat_qf cs 5 _ _ fresh]
  have eval : (fun j : Fin 5 =>
      tvalE e (![variableTerm 1,variableTerm 0,variableTerm 2,variableTerm 3,num m] j)) =
      ![lookupE e 1,lookupE e 0,lookupE e 2,lookupE e 3,m] := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => simp [tvalE_var,numeral_E]
  rw [eval,descentDecodeGraph_read]

theorem descentTerminal_dx {D : V → V → Prop} (cs : CSClauses D) (K e : V) :
    Dx D (descentTerminal K) e ↔ Sent (lookupE e 3) ∧ Sent (allQ 0 (lookupE e 2)) ∧
      VBase K (imp (allQ 0 (lookupE e 2)) (lookupE e 3)) := by
  unfold descentTerminal
  have fresh : SlotFresh 5 3 ![num K,variableTerm 3,variableTerm 2] := by
    apply fresh_small_slots
    intro j
    match j with
    | ⟨0,_⟩ => exact Or.inl (num_closed K)
    | ⟨1,_⟩ => exact Or.inr ⟨3,le_rfl,rfl⟩
    | ⟨2,_⟩ => exact Or.inr ⟨2,by exact_mod_cast (by decide : (2:ℕ)≤3),rfl⟩
  rw [sat_qf cs 5 _ _ fresh]
  have eval : (fun j : Fin 3 => tvalE e (![num K,variableTerm 3,variableTerm 2] j)) =
      ![K,lookupE e 3,lookupE e 2] := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp [tvalE_var,numeral_E]
  rw [eval]
  exact eval_terminal vectorNamedProvability _ _ _

theorem descentRange_dx {D : V → V → Prop} (cs : CSClauses D) (e : V) :
    Dx D (descentRange : V) e ↔ ∃ x, lookupE e 0 = replace 0 (num x) (lookupE e 2) := by
  unfold descentRange
  have fresh : SlotFresh 5 2 ![variableTerm (2:V),variableTerm 0] := by
    apply fresh_small_slots
    intro j
    match j with
    | ⟨0,_⟩ => exact Or.inr ⟨2,by exact_mod_cast (by decide : (2:ℕ)≤3),rfl⟩
    | ⟨1,_⟩ => exact Or.inr ⟨0,zero_le _,rfl⟩
  rw [sat_qf cs 5 _ _ fresh]
  have eval : (fun j : Fin 2 => tvalE e (![variableTerm 2,variableTerm 0] j)) =
      ![lookupE e 2,lookupE e 0] := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ => simp [tvalE_var]
  rw [eval,eval_range]

theorem descentQuery_dx {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U) (K i e : V) :
    Dx (Dof U) (allQ 0 (imp descentRange (Internal.template vectorNamedProvability i K))) e ↔
      ∀ x, U (Internal.atCode vectorNamedProvability i K (replace 0 (num x) (lookupE e 2))) := by
  let cs := Dof_clauses ((wclauses_num_iff U).mpr cl)
  rw [Dx_allQ cs]
  have row (a : V) :
      Dx (Dof U) (imp descentRange (Internal.template vectorNamedProvability i K)) (concat e ⟪0,a⟫) ↔
      ((∃ x, a = replace 0 (num x) (lookupE e 2)) → U (Internal.atCode vectorNamedProvability i K a)) := by
    rw [Dx_imp cs,descentRange_dx cs,unaryDx cl θ 0 _ e a (Internal.only_template vectorNamedProvability K i)]
    simp [lookupE_concat]
    rfl
  simp only [row]
  exact ⟨fun H x => H _ ⟨x,rfl⟩,fun H a ⟨x,hx⟩ => hx.symm ▸ H x⟩

end PropSnd.NumeralRule.PositiveHistory
