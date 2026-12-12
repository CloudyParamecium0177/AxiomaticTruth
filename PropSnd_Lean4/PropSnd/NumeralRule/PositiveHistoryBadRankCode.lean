import PropSnd.NumeralRule.PositiveHistoryBadRank

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic hiding body
open PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private query body closedCritical body_instance truth_query numQuote eval_terminal map₃ from PropSnd.NumeralRule.Interpretation

/-- The bounded descent can code one U-answer per triple. This is the
literal closed last-rule conjunction, not a universal sequence of
U-queries over all possible numeral instances. -/
noncomputable def badRankCode (K i w m : V) : V :=
  Code.and (Code.neg w) (body vectorNamedProvability K w (num m)
    (Internal.template vectorNamedProvability i K))

theorem badRank_body_sent (K i w m : V) :
    Sent (body vectorNamedProvability K w (num m) (Internal.template vectorNamedProvability i K)) := by
  let base := vectorNamedProvability
  let prev := Internal.template base i K
  have hp := Internal.only_template base K i
  have hs : Sent (exQ 1 (body base K w (variableTerm 1) prev)) := closedCritical base K w prev ▸
    sentInstance (sent_all (Internal.only_critical base K prev hp)) w
  have h := sent_of_sent_allQ (sent_of_sent_neg hs) (num_closed m)
  rwa [body_instance base K w m prev hp] at h

theorem badRankCode_read {U : V → Prop} (cl : Clauses U) (K i w m : V) :
    BadRank U K i w m ↔ Sent w ∧ U (badRankCode K i w m) := by
  let base := vectorNamedProvability
  let prev := Internal.template base i K
  have bs : Sent (body base K w (num m) prev) := badRank_body_sent K i w m
  have readBody : U (body base K w (num m) prev) ↔
      (Sent w ∧ Sent (allQ 0 m) ∧ VBase K (imp (allQ 0 m) w)) ∧
      ∀ x : V, U (Internal.atCode base i K (replace 0 (num x) m)) := by
    obtain ⟨s₁,s₂⟩ := sent_of_sent_and bs
    rw [body, cl.and _ _ s₁ s₂, truth_query cl _ _ s₂]
    have H := (numQuote cl ![K,w,m] (Internal.terminal base)).trans (eval_terminal base K w m)
    rw [map₃] at H
    exact and_congr H Iff.rfl
  constructor
  · rintro ⟨hw,no,hm,rows,pr⟩
    exact ⟨hw,(cl.and _ _ (sentNeg _ hw) bs).mpr
      ⟨(cl.neg _ hw).mpr no,readBody.mpr ⟨⟨hw,hm,pr⟩,rows⟩⟩⟩
  · rintro ⟨sw,yes⟩
    have H := (cl.and _ _ (sentNeg _ sw) bs).mp yes
    obtain ⟨⟨hw,hm,pr⟩,rows⟩ := readBody.mp H.2
    exact ⟨hw,(cl.neg _ sw).mp H.1,hm,rows,pr⟩


noncomputable def badRankCodeP : Program :=
  let K := Program.fst .arg
  let i := Program.fst (.snd .arg)
  let w := Program.fst (.snd (.snd .arg))
  let m := Program.snd (.snd (.snd .arg))
  let prev := Program.call (Internal.templateProgram vectorNamedProvability) (.pair i K)
  let a := qfP 3 ![.num K,.num w,.num m] (Internal.terminal vectorNamedProvability)
  let b := qfP 3 ![.num m,.varTerm .zero] Internal.inRange
  .conj (.neg w) (.conj a (.allQ .zero (.imp b prev)))

theorem badRankCodeP_exact (K i w m : V) :
    badRankCodeP.eval ⟪K,⟪i,⟪w,m⟫⟫⟫ = badRankCode K i w m := by
  have e₃ : (fun j : Fin 3 => (![Program.num (.fst .arg),.num (.fst (.snd (.snd .arg))),
      .num (.snd (.snd (.snd .arg)))] j).eval (⟪K,⟪i,⟪w,m⟫⟫⟫ : V)) = ![num K,num w,num m] := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp
  have e₂ : (fun j : Fin 2 => (![Program.num (.snd (.snd (.snd .arg))),.varTerm .zero] j).eval
      (⟪K,⟪i,⟪w,m⟫⟫⟫ : V)) = ![num m,variableTerm 0] := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ => simp
  simp [badRankCodeP,badRankCode,body,query,eval_qfP,e₃,e₂,Internal.template,
    Program.conj,Program.neg,Program.allQ,Program.imp,Program.tag,Code.and,Code.neg,Code.allQ,
    Code.conn,Sequent.Connectives.imp]

theorem badRankCodeP_primrec : Primrec (Native.run badRankCodeP) := Native.run_primrec _

end PropSnd.NumeralRule.PositiveHistory
