import PropSnd.NumeralRule.NativeOpaqueCircuitLiteral

namespace PropSnd.NumeralRule.NativeOpaqueCircuit
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize
open FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 180000
set_option maxRecDepth 3500

private def numP (p : Program) : Program := .call NamedEncode.encodeTermProgram (.call NativeLobOpaqueDiagonal.oldNumeralP p)

private theorem numP_exact (p : Program) (u : V) :
    (numP p).eval u = successorNumeral (p.eval u) := by
  unfold numP
  rw [Program.eval_call,Program.eval_call,NativeLobOpaqueDiagonal.oldNumeralP_exact]
  exact NamedEncode.encode_numeral _

private def leafProof (p : Program) : Program :=
  .call termReflexivityProgram (numP p)

private def mpP (state minor : Program) : Program := .call mpState (.pair state minor)

private def pairProofP (p q : Circuit) (dp dq : Program) : Program :=
  let s := seedFive (pairCoeff p q) (pa_pairCoeff p q)
    [.fst .arg,.snd .arg,p.program,q.program,.pair p.program q.program]
  .fst (mpP (mpP (mpP s dp) dq) (.call NativeLiteralPairProof.pairProof (.pair p.program q.program)))

private def tagProofP (k : Nat) (p : Circuit) (dp : Program) : Program :=
  let s := seedFive (tagCoeff k p) (pa_tagCoeff k p)
    [.zero,.fst .arg,.snd .arg,p.program,.tag k p.program]
  .fst (mpP (mpP s dp)
    (.call NativeLiteralMulAddGraph.mulAddProof (.pair p.program (.pair (.constant 4) (.constant k)))))

private def numProofP (p : Circuit) (dp : Program) : Program :=
  let s := seedFive (numCoeff p) (pa_numCoeff p)
    [.zero,.fst .arg,.snd .arg,p.program,.num p.program]
  .fst (mpP (mpP s dp) (.call NativeOldNumeralGraph.proofP p.program))

def Circuit.proofProgram : Circuit → Program
  | .left => leafProof (.fst .arg)
  | .right => leafProof (.snd .arg)
  | .cnst n => leafProof (.constant n)
  | .pair p q => pairProofP p q p.proofProgram q.proofProgram
  | .tag k p => tagProofP k p p.proofProgram
  | .num p => numProofP p p.proofProgram

theorem Circuit.proofProgram_primrec (c : Circuit) : Primrec (Native.run c.proofProgram) :=
  Native.run_primrec _

open private checkedState checkedNext from PropSnd.NumeralRule.NativeSentenceProofFold
open private tagNumeral_inst from PropSnd.NumeralRule.NativeLiteralVectorImpTarget

private theorem leafProof_checked (p : Program) (u : V) :
    Proof 0 ((leafProof p).eval u) (qqEQ (successorNumeral (p.eval u)) (successorNumeral (p.eval u))) := by
  rw [leafProof,Program.eval_call,numP_exact]
  exact termReflexivityProgram_checked (successorNumeral_closed _)

attribute [local irreducible] seedFive Circuit.program Circuit.graph mpState NativeOldNumeralGraph.proofP NativeLiteralMulAddGraph.mulAddProof NativeLiteralPairProof.pairProof

theorem Circuit.proofProgram_checked (c : Circuit) (a b : V) :
    Proof 0 (c.proofProgram.eval ⟪a,b⟫) (instanceF c (c.program.eval ⟪a,b⟫) a b).val := by
  induction c with
  | left =>
    rw [Circuit.proofProgram,Circuit.program]
    simpa [instanceF,Circuit.graph,SNum,substs_equals] using leafProof_checked (.fst .arg) ⟪a,b⟫
  | right =>
    rw [Circuit.proofProgram,Circuit.program]
    simpa [instanceF,Circuit.graph,SNum,substs_equals] using leafProof_checked (.snd .arg) ⟪a,b⟫
  | cnst n =>
    rw [Circuit.proofProgram,Circuit.program]
    simpa [instanceF,Circuit.graph,SNum,substs_equals,tagNumeral_inst] using
      leafProof_checked (.constant n) ⟪a,b⟫
  | pair p q hp hq =>
    let u := (⟪a,b⟫ : V)
    let x := p.program.eval u
    let y := q.program.eval u
    let z := (⟪x,y⟫ : V)
    let base := seedFive (pairCoeff p q) (pa_pairCoeff p q)
      [.fst .arg,.snd .arg,p.program,q.program,.pair p.program q.program]
    let A := instanceF p x a b
    let B := instanceF q y a b
    let C := NativeLiteralPairProof.targetF x y
    let D := instanceF (.pair p q) z a b
    have hbase := seedFive_checked (pairCoeff p q) (pa_pairCoeff p q)
      u (.fst .arg) (.snd .arg) p.program q.program (.pair p.program q.program)
    have he : π₂ (base.eval u) = (A ➝ B ➝ C ➝ D).val := by
      refine hbase.2.trans ?_
      simp only [Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_arg,u,
        pi₁_pair,pi₂_pair]
      exact congrArg (fun f : F V 0 => f.val) (pair_literal p q a b x y)
    have h1 := checkedState (p:=A) (q:=B ➝ C ➝ D) hbase.1 he hp
    have h2 := checkedNext (p:=B) (q:=C ➝ D) h1 hq
    have h3 := checkedNext (p:=C) (q:=D) h2 (NativeLiteralPairProof.pairProof_checked x y)
    rw [Circuit.proofProgram,Circuit.program]
    simp only [pairProofP,mpP,Program.eval_fst,Program.eval_call,Program.eval_pair]
    dsimp only [u,x,y,z,D] at h3
    exact h3.1
  | tag k p hp =>
    let u := (⟪a,b⟫ : V)
    let x := p.program.eval u
    let z := x*4+(k:V)
    let base := seedFive (tagCoeff k p) (pa_tagCoeff k p)
      [.zero,.fst .arg,.snd .arg,p.program,.tag k p.program]
    let A := instanceF p x a b
    let B := NativeLiteralMulAddGraph.targetF x 4 (k:V)
    let C := instanceF (.tag k p) z a b
    have hbase := seedFive_checked (tagCoeff k p) (pa_tagCoeff k p)
      u .zero (.fst .arg) (.snd .arg) p.program (.tag k p.program)
    have evalTag : (Program.tag k p.program).eval u = z := by simp [z,x,Program.tag]
    have he : π₂ (base.eval u) = (A ➝ B ➝ C).val := by
      refine hbase.2.trans ?_
      simp only [evalTag,Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_zero,u,
        pi₁_pair,pi₂_pair]
      exact congrArg (fun f : F V 0 => f.val) (tag_literal k p a b x 0)
    have h1 := checkedState (p:=A) (q:=B ➝ C) hbase.1 he hp
    have h2 := checkedNext (p:=B) (q:=C) h1 (NativeLiteralMulAddGraph.mulAddProof_checked x 4 (k:V))
    rw [Circuit.proofProgram,Circuit.program,evalTag]
    simp only [tagProofP,mpP,Program.eval_fst,Program.eval_call,Program.eval_pair,
      Program.eval_constant,Nat.cast_ofNat]
    dsimp only [u,x,z,C] at h2 ⊢
    exact h2.1
  | num p hp =>
    let u := (⟪a,b⟫ : V)
    let x := p.program.eval u
    let z := Code.num x
    let base := seedFive (numCoeff p) (pa_numCoeff p)
      [.zero,.fst .arg,.snd .arg,p.program,.num p.program]
    let A := instanceF p x a b
    let B := NativeOldNumeralGraph.instanceF z x
    let C := instanceF (.num p) z a b
    have hbase := seedFive_checked (numCoeff p) (pa_numCoeff p)
      u .zero (.fst .arg) (.snd .arg) p.program (.num p.program)
    have evalNum : (Program.num p.program).eval u = z := rfl
    have he : π₂ (base.eval u) = (A ➝ B ➝ C).val := by
      refine hbase.2.trans ?_
      simp only [evalNum,Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_zero,u,
        pi₁_pair,pi₂_pair]
      exact congrArg (fun f : F V 0 => f.val) (num_literal p a b x 0)
    have h1 := checkedState (p:=A) (q:=B ➝ C) hbase.1 he hp
    have hnum := NativeOldNumeralGraph.proofP_checked x
    rw [NativeOldNumeralGraph.proofTargetP_exact] at hnum
    have h2 := checkedNext (p:=B) (q:=C) h1 ((proof_empty _ _).mpr hnum)
    rw [Circuit.proofProgram,Circuit.program,evalNum]
    simp only [numProofP,mpP,Program.eval_fst,Program.eval_call,Program.eval_pair]
    dsimp only [u,x,z,C] at h2 ⊢
    exact h2.1

end
end PropSnd.NumeralRule.NativeOpaqueCircuit
