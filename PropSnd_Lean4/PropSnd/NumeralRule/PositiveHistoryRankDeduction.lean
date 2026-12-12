import PropSnd.NumeralRule.PositiveHistoryLiteralRankDepth
import PropSnd.NumeralRule.InternalRankBaseTransport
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

private def dedRankQuery (base : Semisentence ℒₒᵣ 2) : Semisentence L 3 :=
  let graph : Semisentence ℒₒᵣ 4 :=
    “i k w q. ∃ kw a, !pairDef kw k w ∧ !pairDef a i kw ∧ !(Internal.atProgram base).graph q a”
  “i k w. ∃ q, !(lift graph) i k w q ∧ !tr q”

private theorem dedRankQuery_read (P : V → Prop) (base : Semisentence ℒₒᵣ 2) (i k w : V) :
    Semiformula.Eval (expanded P) ![i,k,w] Empty.elim (dedRankQuery base) ↔
      P (Internal.atCode base i k w) := by
  simp [dedRankQuery,eval_lift,eval_tr,(Program.impl (V:=V) (Internal.atProgram base)).spec.iff]


private def impGraph : Semisentence ℒₒᵣ 3 := binaryApp (Program.imp (.fst .arg) (.snd .arg))

private theorem impGraph_read (a p q : V) :
    Semiformula.Evalbm V ![a,p,q] impGraph ↔ a = Code.imp p q := by
  simp [impGraph,interp_imp]

set_option allowUnsafeReducibility true
attribute [local irreducible] dedRankQuery impGraph vectorNamedProvability

private noncomputable def rankDedForwardCondition : Semisentence L 5 :=
  “i r k j v. (¬ r<i) → ∀ w u, !(lift sentenceDef) w → !(lift impGraph) u v w →
    !(dedRankQuery vectorNamedProvability) i j w →
    !(dedRankQuery vectorNamedProvability) i k u”

private theorem rankDedForwardCondition_read (P : V → Prop) (i r k j v : V) :
    Semiformula.Eval (expanded P) ![i,r,k,j,v] Empty.elim rankDedForwardCondition ↔
      i≤r → ∀ w, Sent w → P (Internal.atCode vectorNamedProvability i j w) →
        P (Internal.atCode vectorNamedProvability i k (Code.imp v w)) := by
  have hG (w u : V) : (fun a : Fin 3 => Semiterm.val (expanded P) ![u,w,i,r,k,j,v] Empty.elim (![#0,#6,#1] a)) = ![u,v,w] := by
    funext a; match a with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  have hL (w u : V) : (fun a : Fin 3 => Semiterm.val (expanded P) ![u,w,i,r,k,j,v] Empty.elim (![#2,#5,#1] a)) = ![i,j,w] := by
    funext a; match a with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  have hR (w u : V) : (fun a : Fin 3 => Semiterm.val (expanded P) ![u,w,i,r,k,j,v] Empty.elim (![#2,#4,#0] a)) = ![i,k,u] := by
    funext a; match a with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => rfl
  simp [rankDedForwardCondition,eval_lift,not_lt,hG,hL,hR,impGraph_read,dedRankQuery_read]

open private all_matrix_only from PropSnd.NumeralRule.WitnessVectorDeduction

/-- Source forward deduction at arbitrary internal ranks, on the actual
old Vec append code and literal named implication. The cutoff chart is
used only to obtain induction for the fixed quantified statement. -/
theorem truth_rank_deduction_forward {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (r k v w : V) (hv : Sent v) (hw : Sent w) :
    T (Internal.atCode vectorNamedProvability r (concat k v) w) →
    T (Internal.atCode vectorNamedProvability r k (Code.imp v w)) := by
  let b := vectorNamedProvability
  let d := logicalDepth (FreeGenerator.p b r)
  let A := localTruthAt T d
  let K := concat k v
  have agree {i : V} (hi : i ≤ r) (L w : V) :
      A (Internal.atCode b i L w) ↔ T (Internal.atCode b i L w) :=
    localLiteralRank_agreement cl θ b r i L w hi
  let pars : Fin 4 → V := ![r,k,K,v]
  have read (i : V) :
      Semiformula.Eval (expanded A) (i :> pars) Empty.elim rankDedForwardCondition ↔
      i≤r → ∀ w, Sent w → A (Internal.atCode b i K w) →
        A (Internal.atCode b i k (Code.imp v w)) :=
    rankDedForwardCondition_read A i r k K v
  have done := localTruthAt_fullInduction cl θ d rankDedForwardCondition pars (by
    apply (read 0).mpr
    intro h w hw hW
    apply (agree h _ _).mpr
    have Hw := (Internal.truth_atCode_standard cl b 0 K w).mp
      (by simpa only [Nat.cast_zero] using (agree h K w).mp hW)
    have out := (Internal.truth_atCode_standard cl b 0 k (Code.imp v w)).mpr
      ⟨sentImp _ _ hv hw,(vector_base_deduction hv).mp Hw.2⟩
    simpa only [Nat.cast_zero] using out) (by
    intro i ih
    apply (read (i+1)).mpr
    intro hi w hw hW
    have hb := (lt_add_one i).le.trans hi
    have I := (read i).mp ih hb
    apply (agree hi _ _).mpr
    apply (Internal.truth_atCode_succ cl b i k (Code.imp v w)).mpr
    rcases (Internal.truth_atCode_succ cl b i K w).mp ((agree hi K w).mp hW) with h | ⟨_,m,hm,hIm,hBm⟩
    · exact Or.inl ((agree hb _ _).mp (I w hw ((agree hb K w).mpr h)))
    · refine Or.inr ⟨sentImp _ _ hv hw,Code.imp v m,?_,?_,vector_base_succ_forward hv hBm⟩
      · apply sent_all
        intro x s hx
        rw [sub_imp,hv x s,all_matrix_only hm x s hx]
      · intro t
        rw [sub_imp,hv]
        exact (agree hb _ _).mp (I _ (sentInstance hm t) ((agree hb _ _).mpr (hIm t))))
  intro H
  exact (agree le_rfl _ _).mp ((read r).mp (done r) le_rfl w hw ((agree le_rfl _ _).mpr H))

theorem truth_rank_deduction {T : V → Prop} (cl : Clauses T) (θ : ThetaInduction T)
    (r k v w : V) (hv : Sent v) (hw : Sent w) :
    T (Internal.atCode vectorNamedProvability r (concat k v) w) ↔
    T (Internal.atCode vectorNamedProvability r k (Code.imp v w)) := by
  refine ⟨truth_rank_deduction_forward cl θ r k v w hv hw,?_⟩
  intro H
  let b := vectorNamedProvability
  rcases zero_or_succ r with hl | ⟨i,hl⟩
  · subst r
    have info := (Internal.truth_atCode_standard cl b 0 k (Code.imp v w)).mp
      (by simpa only [Nat.cast_zero] using H)
    have R := (Internal.truth_atCode_standard cl b 0 (concat k v) w).mpr
      ⟨hw,(vector_base_deduction hv).mpr info.2⟩
    simpa only [Nat.cast_zero] using R
  · subst r
    have hp : Sent (Code.imp v w) := sentImp _ _ hv hw
    obtain ⟨m,hm,hIm,hBm⟩ :=
      (Internal.truth_atCode_last cl b i k _ hp (vector_base_vacuous_terminal hp k)).mp H
    have mono := Internal.truth_atCode_transport_base cl θ b b k (concat k v) i
      (fun w _ => vector_base_append_mono k v w)
    exact (Internal.truth_atCode_succ cl b i (concat k v) w).mpr
      (Or.inr ⟨hw,m,hm,fun x => mono _ (hIm x),vector_base_succ_reverse hBm⟩)

end PropSnd.NumeralRule.PositiveHistory
