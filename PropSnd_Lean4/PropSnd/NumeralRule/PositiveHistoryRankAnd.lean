import PropSnd.NumeralRule.PositiveHistoryLiteralRankDepth
import PropSnd.NumeralRule.PositiveHistoryLocalInduction
import PropSnd.NumeralRule.WitnessVectorJointLogic
import PropSnd.NumeralRule.Interpretation

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

open private eval_lift eval_tr from PropSnd.Arithmetic.Theory

private def rankQuery (base : Semisentence ℒₒᵣ 2) : Semisentence L 3 :=
  let graph : Semisentence ℒₒᵣ 4 :=
    “i k w q. ∃ kw a, !pairDef kw k w ∧ !pairDef a i kw ∧ !(Internal.atProgram base).graph q a”
  “i k w. ∃ q, !(lift graph) i k w q ∧ !tr q”

private theorem rankQuery_read (P : V → Prop) (base : Semisentence ℒₒᵣ 2) (i k w : V) :
    Semiformula.Eval (expanded P) ![i,k,w] Empty.elim (rankQuery base) ↔
      P (Internal.atCode base i k w) := by
  simp [rankQuery,eval_lift,eval_tr,(Program.impl (V:=V) (Internal.atProgram base)).spec.iff]

private def andGraph : Semisentence ℒₒᵣ 3 := binaryApp (Program.conj (.fst .arg) (.snd .arg))

private theorem andGraph_read (a p q : V) :
    Semiformula.Evalbm V ![a,p,q] andGraph ↔ a = Code.and p q := by
  simp [andGraph,interp_conj]

set_option allowUnsafeReducibility true
attribute [local irreducible] rankQuery andGraph vectorNamedProvability

private noncomputable def rankAndCondition : Semisentence L 3 :=
  “i r k. (¬ r<i) → ∀ p q t, !(lift sentenceDef) p → !(lift sentenceDef) q → !(lift andGraph) t p q →
    !(rankQuery vectorNamedProvability) i k p →
    !(rankQuery vectorNamedProvability) i k q →
    !(rankQuery vectorNamedProvability) i k t”

private theorem rankAndCondition_read (P : V → Prop) (i r k : V) :
   Semiformula.Eval (expanded P) ![i,r,k] Empty.elim rankAndCondition ↔
    i≤r → ∀ p q, Sent p → Sent q →
      P (Internal.atCode vectorNamedProvability i k p) →
      P (Internal.atCode vectorNamedProvability i k q) →
      P (Internal.atCode vectorNamedProvability i k (Code.and p q)) := by
  have hG (p q t : V) : (fun a : Fin 3 => Semiterm.val (expanded P) ![t,q,p,i,r,k] Empty.elim (![#0,#2,#1] a)) = ![t,p,q] := by
    funext a; match a with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  have hP (p q t : V) : (fun a : Fin 3 => Semiterm.val (expanded P) ![t,q,p,i,r,k] Empty.elim (![#3,#5,#2] a)) = ![i,k,p] := by
    funext a; match a with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  have hQ (p q t : V) : (fun a : Fin 3 => Semiterm.val (expanded P) ![t,q,p,i,r,k] Empty.elim (![#3,#5,#1] a)) = ![i,k,q] := by
    funext a; match a with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  have hT (p q t : V) : (fun a : Fin 3 => Semiterm.val (expanded P) ![t,q,p,i,r,k] Empty.elim (![#3,#5,#0] a)) = ![i,k,t] := by
    funext a; match a with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  simp [rankAndCondition,eval_lift,not_lt,hG,hP,hQ,hT]
  -- Instantiate the displayed vectors, then use the one computed conjunction.
  constructor
  · intro H hi p q hsP hsQ hp hq
    exact (rankQuery_read P _ i k _).mp (H hi p q _ hsP hsQ ((andGraph_read _ p q).mpr rfl)
      ((rankQuery_read P _ i k p).mpr hp) ((rankQuery_read P _ i k q).mpr hq))
  · intro H hi p q t hsP hsQ he hp hq
    rw [(andGraph_read t p q).mp he]
    exact (rankQuery_read P _ i k _).mpr (H hi p q hsP hsQ ((rankQuery_read P _ i k p).mp hp)
      ((rankQuery_read P _ i k q).mp hq))

open private all_matrix_only from PropSnd.NumeralRule.WitnessVectorDeduction

/-- Arbitrary internal-rank conjunction closure: induction is carried by
the single depth-bounded source chart, not by unrestricted induction in T. -/
theorem truth_rank_and {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (r k p q : V) (hp : Sent p) (hq : Sent q) :
    T (Internal.atCode vectorNamedProvability r k p) →
    T (Internal.atCode vectorNamedProvability r k q) →
    T (Internal.atCode vectorNamedProvability r k (Code.and p q)) := by
  let b := vectorNamedProvability
  let d := logicalDepth (FreeGenerator.p b r)
  let A := localTruthAt T d
  have agree {i : V} (hi : i ≤ r) (w : V) :
      A (Internal.atCode b i k w) ↔ T (Internal.atCode b i k w) :=
    localLiteralRank_agreement cl θ b r i k w hi
  let pars : Fin 2 → V := ![r,k]
  have read (i : V) :
      Semiformula.Eval (expanded A) (i :> pars) Empty.elim rankAndCondition ↔
        i≤r → ∀ p q, Sent p → Sent q →
          A (Internal.atCode b i k p) → A (Internal.atCode b i k q) →
          A (Internal.atCode b i k (Code.and p q)) :=
    rankAndCondition_read A i r k
  have done := localTruthAt_fullInduction cl θ d rankAndCondition pars (by
    apply (read 0).mpr
    intro h p q hp hq hP hQ
    apply (agree h _).mpr
    have Hp := (Internal.truth_atCode_standard cl b 0 k p).mp
      (by simpa only [Nat.cast_zero] using (agree h p).mp hP)
    have Hq := (Internal.truth_atCode_standard cl b 0 k q).mp
      (by simpa only [Nat.cast_zero] using (agree h q).mp hQ)
    have out := (Internal.truth_atCode_standard cl b 0 k (Code.and p q)).mpr
      ⟨sentAnd _ _ hp hq,vector_base_and Hp.2 Hq.2⟩
    simpa only [Nat.cast_zero] using out) (by
    intro i ih
    apply (read (i+1)).mpr
    intro hi p q hp hq hP hQ
    have hb := (lt_add_one i).le.trans hi
    have I := (read i).mp ih hb
    obtain ⟨m,hm,hIm,hBm⟩ :=
      (Internal.truth_atCode_last cl b i k p hp (vector_base_vacuous_terminal hp k)).mp ((agree hi p).mp hP)
    obtain ⟨n,hn,hIn,hBn⟩ :=
      (Internal.truth_atCode_last cl b i k q hq (vector_base_vacuous_terminal hq k)).mp ((agree hi q).mp hQ)
    have hC : Sent (allQ 0 (Code.and m n)) := by
      apply sent_all
      intro x s hx
      rw [sub_and,all_matrix_only hm x s hx,all_matrix_only hn x s hx]
    apply (agree hi _).mpr
    apply (Internal.truth_atCode_succ cl b i k (Code.and p q)).mpr
    refine Or.inr ⟨sentAnd _ _ hp hq,Code.and m n,hC,?_,vector_base_terminal_join hC hBm hBn⟩
    intro t
    rw [sub_and]
    exact (agree hb _).mp (I _ _ (sentInstance hm t) (sentInstance hn t)
      ((agree hb _).mpr (hIm t)) ((agree hb _).mpr (hIn t))))
  intro hP hQ
  exact (agree le_rfl _).mp ((read r).mp (done r) le_rfl p q hp hq
    ((agree le_rfl _).mpr hP) ((agree le_rfl _).mpr hQ))

end PropSnd.NumeralRule.PositiveHistory
