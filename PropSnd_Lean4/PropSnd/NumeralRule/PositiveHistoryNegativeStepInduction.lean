import PropSnd.NumeralRule.PositiveHistoryNegativeStepSucc
import PropSnd.NumeralRule.PositiveHistoryVectorNegativeSeed
import PropSnd.NumeralRule.PositiveHistoryLiteralRankDepth
import PropSnd.NumeralRule.PositiveHistoryLocalInduction
import PropSnd.NumeralRule.PositiveHistoryRankDeduction

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

open private eval_lift eval_tr from PropSnd.Arithmetic.Theory
open private dedRankQuery dedRankQuery_read from PropSnd.NumeralRule.PositiveHistoryRankDeduction

private noncomputable def negRankP : Program := .neg (.call (Internal.atProgram vectorNamedProvability) .arg)

private noncomputable def negRankGraph : Semisentence ℒₒᵣ 4 :=
  “i k w q. ∃ kw a, !pairDef kw k w ∧ !pairDef a i kw ∧ !negRankP.graph q a”

private theorem negRankGraph_read (i k w q : V) :
    Semiformula.Evalbm V ![i,k,w,q] negRankGraph ↔
      q = Code.neg (Internal.atCode vectorNamedProvability i k w) := by
  have h : negRankP.eval ⟪i,⟪k,w⟫⟫ = Code.neg (Internal.atCode vectorNamedProvability i k w) := by
    simp [negRankP,interp_neg]
  simp [negRankGraph,(Program.impl (V:=V) negRankP).spec.iff,h]

private noncomputable def nextRankP : Program :=
  .call (Internal.atProgram vectorNamedProvability) (.pair (.plus (.fst .arg) .one) (.snd .arg))

private noncomputable def nextRankQuery : Semisentence L 3 :=
  let graph : Semisentence ℒₒᵣ 4 :=
    “i k w q. ∃ kw a, !pairDef kw k w ∧ !pairDef a i kw ∧ !nextRankP.graph q a”
  “i k w. ∃ q, !(lift graph) i k w q ∧ !tr q”

private theorem nextRankQuery_read (P : V → Prop) (i k w : V) :
    Semiformula.Eval (expanded P) ![i,k,w] Empty.elim nextRankQuery ↔
      P (Internal.atCode vectorNamedProvability (i+1) k w) := by
  have h : nextRankP.eval ⟪i,⟪k,w⟫⟫ = Internal.atCode vectorNamedProvability (i+1) k w := by
    simp [nextRankP]
  simp [nextRankQuery,eval_lift,eval_tr,(Program.impl (V:=V) nextRankP).spec.iff,h]

set_option allowUnsafeReducibility true
attribute [local irreducible] dedRankQuery negRankGraph nextRankQuery vectorNamedProvability

private noncomputable def negativeRankCondition : Semisentence L 3 :=
  “i r k. (¬ r<i) → ∀ w q, !(lift sentenceDef) w → !(lift negRankGraph) i k w q →
    ¬ !(dedRankQuery vectorNamedProvability) i k w →
    !nextRankQuery i k q”

private theorem negativeRankCondition_read (P : V → Prop) (i r k : V) :
    Semiformula.Eval (expanded P) ![i,r,k] Empty.elim negativeRankCondition ↔
      i≤r → ∀ w, Sent w → ¬P (Internal.atCode vectorNamedProvability i k w) →
        P (Internal.atCode vectorNamedProvability (i+1) k
          (Code.neg (Internal.atCode vectorNamedProvability i k w))) := by
  have hG (w q : V) : (fun a : Fin 4 => Semiterm.val (expanded P) ![q,w,i,r,k] Empty.elim (![#2,#4,#1,#0] a)) = ![i,k,w,q] := by
    funext a; match a with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => rfl
  have hL (w q : V) : (fun a : Fin 3 => Semiterm.val (expanded P) ![q,w,i,r,k] Empty.elim (![#2,#4,#1] a)) = ![i,k,w] := by
    funext a; match a with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  have hR (w q : V) : (fun a : Fin 3 => Semiterm.val (expanded P) ![q,w,i,r,k] Empty.elim (![#2,#4,#0] a)) = ![i,k,q] := by
    funext a; match a with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  simp [negativeRankCondition,eval_lift,not_lt,hG,hL,hR,negRankGraph_read,dedRankQuery_read,nextRankQuery_read]

/-- Exact source negative lifting from just the terminal-checker rank-one
rejection. The one local rank chart covers all queries i and i+1. -/
theorem truth_rank_negative_step_of_terminal {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (r K w : V) (hw : Sent w)
    (terminalRankOne : ∀ u m, Sent u →
      let term := qf 3 ![num K,num u,num m] (Internal.terminal vectorNamedProvability)
      ¬T term → T (Internal.atCode vectorNamedProvability 1 K (Code.neg term))) :
    ¬T (Internal.atCode vectorNamedProvability r K w) →
    T (Internal.atCode vectorNamedProvability (r+1) K
      (Code.neg (Internal.atCode vectorNamedProvability r K w))) := by
  let b := vectorNamedProvability
  let d := logicalDepth (FreeGenerator.p b (r+1))
  let Z := localTruthAt T d
  have agree {i : V} (hi : i ≤ r+1) (u : V) :
      Z (Internal.atCode b i K u) ↔ T (Internal.atCode b i K u) :=
    localLiteralRank_agreement cl θ b (r+1) i K u hi
  let pars : Fin 2 → V := ![r,K]
  have read (i : V) :
      Semiformula.Eval (expanded Z) (i :> pars) Empty.elim negativeRankCondition ↔
        i≤r → ∀ u, Sent u → ¬Z (Internal.atCode b i K u) →
          Z (Internal.atCode b (i+1) K (Code.neg (Internal.atCode b i K u))) :=
    negativeRankCondition_read Z i r K
  have done := localTruthAt_fullInduction cl θ d negativeRankCondition pars (by
    apply (read 0).mpr
    intro hi u hu H
    apply (agree (add_le_add_right hi 1) _).mpr
    simpa only [zero_add] using truth_rank_negative_vector_zero cl θ K u hu
      (fun t => H ((agree (hi.trans (lt_add_one r).le) _).mpr t))) (by
    intro i I
    apply (read (i+1)).mpr
    intro hi u hu H
    have hi' := (lt_add_one i).le.trans hi
    have ia := hi.trans (lt_add_one r).le
    apply (agree (add_le_add_right hi 1) _).mpr
    apply truth_rank_negative_step_succ cl θ i K u hu (fun h => H ((agree ia _).mpr h)) ?_
      (fun m => terminalRankOne u m hu)
    intro y hy hY
    exact (agree ia _).mp ((read i).mp I hi' y hy
      (fun H' => hY ((agree (hi'.trans (lt_add_one r).le) _).mp H'))))
  intro H
  exact (agree le_rfl _).mp ((read r).mp (done r) le_rfl w hw
    (fun h => H ((agree (lt_add_one r).le _).mp h)))

end PropSnd.NumeralRule.PositiveHistory
