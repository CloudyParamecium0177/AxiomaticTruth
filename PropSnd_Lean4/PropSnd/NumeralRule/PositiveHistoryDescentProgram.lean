import PropSnd.NumeralRule.PositiveHistoryDescentSyntax

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 330000
set_option maxRecDepth 4096
set_option allowUnsafeReducibility true
attribute [local irreducible] vectorNamedProvability

/-- K,i,w,m argument order, with w ignored: after finding the false
predecessor instance, its code is computed inside the request. -/
noncomputable def descentMatrixP : Program :=
  let K := Program.fst .arg
  let i := Program.fst (.snd .arg)
  let m := Program.snd (.snd (.snd .arg))
  let z := Program.varTerm .zero
  let slotOne := Program.varTerm .one
  let two := Program.varTerm (.constant 2)
  let three := Program.varTerm (.constant 3)
  let guard := qfP 5 ![slotOne,z,two,three,.num m] descentDecodeGraph
  let term := qfP 5 ![.num K,three,two] (Internal.terminal vectorNamedProvability)
  let range := qfP 5 ![two,z] Internal.inRange
  let prev := Program.call (Internal.templateProgram vectorNamedProvability) (.pair i K)
  .exQ .zero (.exQ (.constant 2) (.exQ (.constant 3)
    (.conj guard (.conj (.neg m) (.conj term (.allQ .zero (.imp range prev)))))))

theorem descentMatrixP_exact (K i w m : V) :
    descentMatrixP.eval ⟪K,⟪i,⟪w,m⟫⟫⟫ = descentMatrix K i m := by
  have g : (fun j : Fin 5 => (![Program.varTerm .one,Program.varTerm .zero,Program.varTerm (.constant 2),
      Program.varTerm (.constant 3),.num (.snd (.snd (.snd .arg)))] j).eval (⟪K,⟪i,⟪w,m⟫⟫⟫ : V)) =
      ![variableTerm 1,variableTerm 0,variableTerm 2,variableTerm 3,num m] := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ => simp
  have t : (fun j : Fin 3 => (![Program.num (.fst .arg),.varTerm (.constant 3),.varTerm (.constant 2)] j).eval (⟪K,⟪i,⟪w,m⟫⟫⟫ : V)) =
      ![num K,variableTerm 3,variableTerm 2] := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp
  have q : (fun j : Fin 2 => (![Program.varTerm (.constant 2),.varTerm .zero] j).eval (⟪K,⟪i,⟪w,m⟫⟫⟫ : V)) =
      ![variableTerm 2,variableTerm 0] := by
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ => simp
  simp [descentMatrixP,descentMatrix,descentGuard,descentTerminal,descentRange,eval_qfP,g,t,q,
    Internal.template,Code.exQ,Code.imp,Code.conn,Sequent.Connectives.imp,Code.and,Code.neg,Code.allQ,
    Program.exQ,Program.allQ,Program.conj,Program.neg,Program.imp,Program.tag]

theorem descentMatrixP_primrec : Primrec (Native.run descentMatrixP) := Native.run_primrec _

/-- i,w,m,u argument order. The witness u is pair(a,m'); the
old numeral substitution hence yields w' exactly. -/
def descentPayloadP : Program :=
  let m := Program.fst (.snd (.snd .arg))
  let u := Program.snd (.snd (.snd .arg))
  .pair (.replace .zero (.num (.fst u)) m) (.snd u)

theorem descentPayloadP_exact (i w m u : V) :
    descentPayloadP.eval ⟪i,⟪w,⟪m,u⟫⟫⟫ = ⟪replace 0 (num (π₁ u)) m,π₂ u⟫ := by
  simp [descentPayloadP]

end PropSnd.NumeralRule.PositiveHistory
