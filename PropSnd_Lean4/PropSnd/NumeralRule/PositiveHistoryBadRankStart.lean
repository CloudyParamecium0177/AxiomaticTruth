import PropSnd.NumeralRule.PositiveHistoryBadRankCode

/-! The literal initial request in the history horizon. At the first
positive rank query for a false conclusion, start returns the actual
last-rule matrix, not a bound-dependent or synthetically padded witness. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic hiding body
open PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private query body closedCritical body_instance from PropSnd.NumeralRule.Interpretation

noncomputable def badStart (K i w : V) : V :=
  body vectorNamedProvability K w (variableTerm 1) (Internal.template vectorNamedProvability i K)

theorem badStart_sentence (K i w : V) : Sent (exQ 1 (badStart K i w)) := by
  let b := vectorNamedProvability
  let prev := Internal.template b i K
  have h := Internal.only_template b K i
  exact closedCritical b K w prev ▸ sentInstance (sent_all (Internal.only_critical b K prev h)) w

theorem badStart_only (K i w : V) : Only 1 (badStart K i w) := by
  intro y r hne
  have H : Sent (allQ 1 (Code.neg (badStart K i w))) :=
    (sent_neg_iff _).mp (badStart_sentence K i w)
  have H' := H y r
  rw [sub_allQ,if_neg (Ne.symm hne),Code.sub_neg] at H'
  exact neg_inj (PropSnd.Hilbert.allQ_inj H').2

theorem badStart_instance {U : V → Prop} (cl : Clauses U) (K i w m : V)
    (sw : Sent w) (no : ¬ U w) :
    U (replace 1 (num m) (badStart K i w)) ↔ BadRank U K i w m := by
  have h := Internal.only_template vectorNamedProvability K i
  unfold badStart
  rw [body_instance _ _ _ _ _ h,badRankCode_read cl]
  unfold badRankCode
  rw [cl.and _ _ (sentNeg _ sw) (badRank_body_sent K i w m)]
  simp only [sw,true_and,(cl.neg _ sw).mpr no]

theorem badStart_from_positive {U : V → Prop} (cl : Clauses U) (K i w : V)
    (sw : Sent w) (no : ¬ U w) (yes : U (Internal.atCode vectorNamedProvability (i+1) K w)) :
    U (exQ 1 (badStart K i w)) := by
  obtain ⟨m,hm⟩ := badRank_from_positive cl K i w sw no yes
  apply (((wclauses_num_iff U).mpr cl).truth_exQ witnessClass_num (badStart_sentence K i w)).mpr
  exact ⟨num m,⟨m,rfl⟩,(badStart_instance cl K i w m sw no).mpr hm⟩

noncomputable def badStartP : Program :=
  let K := Program.fst .arg
  let i := Program.fst (.snd .arg)
  let w := Program.snd (.snd .arg)
  let prev := Program.call (Internal.templateProgram vectorNamedProvability) (.pair i K)
  let a := qfP 3 ![.num K,.num w,.varTerm .one] (Internal.terminal vectorNamedProvability)
  let b := qfP 3 ![.varTerm .one,.varTerm .zero] Internal.inRange
  .conj a (.allQ .zero (.imp b prev))

theorem badStartP_exact (K i w : V) :
    badStartP.eval ⟪K,⟪i,w⟫⟫ = badStart K i w := by
  have e₃ : (fun j : Fin 3 =>
      (![Program.num (.fst .arg),.num (.snd (.snd .arg)),.varTerm .one] j).eval
         (⟪K,⟪i,w⟫⟫ : V)) = ![num K,num w,variableTerm 1] := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp
  have e₂ : (fun j : Fin 2 => (![Program.varTerm .one,.varTerm .zero] j).eval
      (⟪K,⟪i,w⟫⟫ : V)) = ![variableTerm 1,variableTerm 0] := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ => simp
  simp [badStartP,badStart,body,query,eval_qfP,e₃,e₂,Internal.template,
    Program.conj,Program.allQ,Program.imp,Program.neg,Program.tag,Code.and,Code.neg,
    Code.allQ,Code.conn,Sequent.Connectives.imp]

theorem badStartP_primrec : Primrec (Native.run badStartP) := Native.run_primrec _

#print axioms badStart_only
#print axioms badStart_instance
#print axioms badStart_from_positive
#print axioms badStartP_exact
#print axioms badStartP_primrec

end PropSnd.NumeralRule.PositiveHistory
