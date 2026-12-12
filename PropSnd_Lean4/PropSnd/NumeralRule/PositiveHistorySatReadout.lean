import PropSnd.NumeralRule.PositiveHistorySatCompiler
import PropSnd.Reflection.NamedSemanticSubst
import PropSnd.Witness.Satisfaction
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code
open private graphQuote named cst bindSome bindAll from PropSnd.NumeralRule.PositiveHistorySatCompiler
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem graphQuote_eval' {n : ℕ} (a : Fin n → Program) (φ : Semisentence ℒₒᵣ n) (v : V) :
    (graphQuote a φ).eval v = qf 10 (fun i => (a i).eval v) φ := eval_qfP _ _ _ _

theorem named_eval' (i : ℕ) (v : V) :
    (named i).eval v = variableTerm (i:V) := by
  rw [named, interp_var, cst, Program.eval_constant]

theorem applyAssignP_eval' (f : Program) (g b : ℕ) (v : V) :
    (applyAssignP f g b).eval v =
    exQ 0 (Code.and (eqn (variableTerm 0) (variableTerm (g:V)))
      (exQ 1 (Code.and (eqn (variableTerm 1) (variableTerm (b:V))) (f.eval v)))) := by
  simp only [applyAssignP,bindSome,interp_exQ,interp_conj,interp_eqn,named_eval',
    cst,Program.eval_constant,Nat.cast_zero,Nat.cast_one]

theorem localSatCode_exact' (d : V) :
    localSatCode d =
    Code.and (qf 10 (![variableTerm (0:V)]) sentenceDef)
      (exQ 1 (Code.and (eqn (variableTerm 1) (0:V)) (satCode d))) := by
  simp only [localSatCode,localSatP,interp_conj,graphQuote_eval',bindSome,interp_exQ,interp_eqn,
    named_eval',cst,Program.eval_constant,Nat.cast_one,Program.eval_zero,
    Program.eval_arg,Program.eval_call,satCode]
  congr 2
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simpa using (named_eval' 0 d)

theorem localSatCode_read' {D : V → V → Prop} (cs : CSClauses D) (d e : V) :
    Dx D (localSatCode d) e ↔
      Sent (lookupE e 0) ∧ Dx D (satCode d) (concat e ⟪1,0⟫) := by
  have fresh : SlotFresh 10 1 (![variableTerm (0:V)]) := by
    intro i m _ env c
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [Matrix.cons_val_zero,tvalE_var,lookupE_concat]
    rw [if_neg]
    intro h
    simp [bname] at h
  have tv : (fun i => tvalE e ((![variableTerm (0:V)]) i)) =
      ![lookupE e 0] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [tvalE_var]
  have quoted := sat_qf cs 10 sentenceDef _ fresh e
  rw [tv, eval_sentence] at quoted
  simp only [Matrix.cons_val_zero] at quoted
  rw [localSatCode_exact', Dx_and cs, quoted, Dx_exQ cs]
  simp only [Dx_and cs,Dx_eqn cs,tvalE_var,lookupE_concat,tvalE_zero]
  exact and_congr_right (fun _ => ⟨fun ⟨a,ha,h⟩ => ha ▸ h, fun h => ⟨0,rfl,h⟩⟩)
end PropSnd.NumeralRule.PositiveHistory
