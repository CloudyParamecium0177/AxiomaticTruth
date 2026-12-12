import PropSnd.NumeralRule.NativeD1IterateGraph

namespace PropSnd.NumeralRule.NativeD1Wire
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize FinitePAProof NativeSeedFour
open NativeOpaqueCircuit (Circuit seedFive seedFive_checked)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 700000
set_option maxRecDepth 3500

open private reindex from PropSnd.NumeralRule.NativeGroundBoxSeed
open private checkedState checkedNext from PropSnd.NumeralRule.NativeSentenceProofFold

open private rawTarget triple A quotation from PropSnd.NumeralRule.NativeSentenceProofFold
open NativeProofNumeralSpecialize (binderFold_three_target)

def literalP (G : Rel) (z n b : Program) : Program :=
  rawTarget (∀' ∀' ∀' G) (triple b n z)

theorem literalP_exact (G : Rel) (z n b : Program) (x : V) :
    (literalP G z n b).eval x = (at3 G (z.eval x) (n.eval x) (b.eval x)).val := by
  simp only [literalP,at3,rawTarget,triple,A,Program.eval_call,Program.eval_plus,Program.eval_pair,
    Program.eval_snd,Program.eval_one,Program.eval_zero,Program.eval_constant,
    ←adjoin_def,quotation,binderFold_three_target]
  rfl

def iterInitP (s q : Wire) : Program :=
  let arg0 := Program.pair .zero .arg
  let Z := Program.call s.value arg0
  .fst (mp (seedFour (initCoeff s q) (pa_initCoeff s q) [.zero,.zero,.arg,Z])
    (.call s.certificate arg0))

def iterStepP (s q : Wire) : Program :=
  let y := .call (iterValue s q) (.pair Program.k Program.par)
  let z := .call q.value (.pair y Program.par)
  let d := seedFour (stepCoeff s q) (pa_stepCoeff s q) [Program.par,Program.k,y,z]
  .fst (mp (mp d Program.acc) (.call q.certificate (.pair y Program.par)))

def iterProofP (s q : Wire) : Program := .recN (iterInitP s q) (iterStepP s q)

attribute [local irreducible] seedFour mpState iterG

theorem init_checked (s q : Wire) (b : V) :
    Proof 0 ((iterInitP s q).eval b)
      (at3 (iterG s q) ((iterValue s q).eval ⟪0,b⟫) 0 b).val := by
  let z := s.value.eval ⟪0,b⟫
  let Z := Program.call s.value (.pair .zero .arg)
  let d := seedFour (initCoeff s q) (pa_initCoeff s q) [.zero,.zero,.arg,Z]
  let L := at3 s.relation z 0 b
  let R := at3 (iterG s q) z 0 b
  have hd := seedFour_checked (initCoeff s q) (pa_initCoeff s q) b .zero .zero .arg Z
  have ht : π₂ (d.eval b) = (L ➝ R).val := by
    refine hd.2.trans ?_
    simp only [Z,Program.eval_call,Program.eval_pair,Program.eval_zero,Program.eval_arg]
    exact congrArg (fun f : F V 0 => f.val) (init_literal s q z b)
  have hm := checkedState (p:=L) (q:=R) hd.1 ht (s.checked 0 b)
  rw [iter_zero]
  simp only [iterInitP,mp,Program.eval_fst,Program.eval_call,Program.eval_pair,
    Program.eval_zero,Program.eval_arg]
  exact hm.1

theorem step_checked (s q : Wire) (n d b : V)
    (h : Proof 0 d (at3 (iterG s q) ((iterValue s q).eval ⟪n,b⟫) n b).val) :
    Proof 0 ((iterStepP s q).eval ⟪n,d,b⟫)
      (at3 (iterG s q) ((iterValue s q).eval ⟪n+1,b⟫) (n+1) b).val := by
  let y := (iterValue s q).eval ⟪n,b⟫
  let z := q.value.eval ⟪y,b⟫
  let Y := Program.call (iterValue s q) (.pair Program.k Program.par)
  let Z := Program.call q.value (.pair Y Program.par)
  let r := seedFour (stepCoeff s q) (pa_stepCoeff s q) [Program.par,Program.k,Y,Z]
  let L := at3 (iterG s q) y n b
  let B := at3 q.relation z y b
  let R := at3 (iterG s q) z (n+1) b
  have hr := seedFour_checked (stepCoeff s q) (pa_stepCoeff s q) ⟪n,d,b⟫ Program.par Program.k Y Z
  have ht : π₂ (r.eval ⟪n,d,b⟫) = (L ➝ B ➝ R).val := by
    refine hr.2.trans ?_
    simp only [Z,Y,Program.k,Program.par,Program.eval_call,Program.eval_pair,Program.eval_fst,
      Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]
    exact congrArg (fun f : F V 0 => f.val) (step_literal s q z y n b)
  have hm := checkedState (p:=L) (q:=B ➝ R) hr.1 ht h
  have hh := checkedNext (p:=B) (q:=R) hm (q.checked y b)
  rw [iter_succ]
  simp only [iterStepP,mp,Program.k,Program.par,Program.acc,Program.eval_fst,Program.eval_snd,
    Program.eval_call,Program.eval_pair,Program.eval_arg,pi₁_pair,pi₂_pair]
  exact hh.1

def iterTargetP (s q : Wire) : Program :=
  literalP (iterG s q) (iterValue s q) (.fst .arg) (.snd .arg)

theorem iterTargetP_exact (s q : Wire) (n b : V) :
    (iterTargetP s q).eval ⟪n,b⟫ =
      (at3 (iterG s q) ((iterValue s q).eval ⟪n,b⟫) n b).val := by
  simp only [iterTargetP,literalP_exact,Program.eval_fst,Program.eval_snd,Program.eval_arg,
    pi₁_pair,pi₂_pair]

theorem iterProofP_checked (s q : Wire) (n b : V) :
    Proof 0 ((iterProofP s q).eval ⟪n,b⟫)
      (at3 (iterG s q) ((iterValue s q).eval ⟪n,b⟫) n b).val := by
  have H : ∀ j : V, (𝗣𝗔 : ArithmeticTheory).Proof
      ((iterProofP s q).eval ⟪j,b⟫) ((iterTargetP s q).eval ⟪j,b⟫) := by
    apply paInd
    · haveI : FirstOrder.Language.DefinableRel ℒₒᵣ
          ((𝗣𝗔 : ArithmeticTheory).Proof (V:=V)) := fromSigma
      arith_def
    · rw [iterTargetP_exact,iterProofP,Program.eval_rec_zero]
      exact (proof_empty _ _).mp (init_checked s q b)
    · intro j ih
      rw [iterTargetP_exact] at ih ⊢
      rw [show (iterProofP s q).eval ⟪j+1,b⟫ = (iterStepP s q).eval
        ⟪j,(iterProofP s q).eval ⟪j,b⟫,b⟫ by unfold iterProofP; rw [Program.eval_rec_succ]]
      exact (proof_empty _ _).mp (step_checked s q j _ b ((proof_empty _ _).mpr ih))
  rw [←iterTargetP_exact,proof_empty]
  exact H n

def iterate (s q : Wire) : Wire :=
  ⟨iterValue s q,iterG s q,iterProofP s q,iterG_models s q,iterProofP_checked s q⟩

theorem iterate_zero (s q : Wire) (b : V) :
    (iterate s q).value.eval ⟪0,b⟫ = s.value.eval ⟪0,b⟫ := iter_zero s q b

theorem iterate_succ (s q : Wire) (n b : V) :
    (iterate s q).value.eval ⟪n+1,b⟫ = q.value.eval ⟪(iterate s q).value.eval ⟪n,b⟫,b⟫ :=
  iter_succ s q n b

end
end PropSnd.NumeralRule.NativeD1Wire
