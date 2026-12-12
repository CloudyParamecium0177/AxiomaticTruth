import PropSnd.NumeralRule.NativeOpaqueCircuitProof
import PropSnd.NumeralRule.NativeLobOpaqueProvability

namespace PropSnd.NumeralRule.NativeLobOpaqueDiagonal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeFixedNormalize NativeOpaqueCircuit FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500

private abbrev negC := Circuit.tag 1
private abbrev andC (p q : Circuit) := Circuit.tag 2 (.pair p q)
private abbrev impC (p q : Circuit) := negC (andC p (negC q))
private abbrev allC (v : Nat) (p : Circuit) := Circuit.tag 3 (.pair (.cnst v) p)
private abbrev exC (v : Nat) (p : Circuit) := negC (allC v (negC p))
private abbrev eqC (v : Nat) (p : Circuit) := Circuit.tag 0 (.pair (.cnst (v*4+1)) p)

def wrapCircuit : Circuit :=
  allC 0 (impC
    (exC 1 (andC (eqC 1 (.num .left))
      (exC 2 (andC (eqC 2 (.num .right)) .left))))
    (negC .right))

theorem wrapCircuit_exact (g b : V) :
    wrapCircuit.program.eval ⟪g,b⟫ = opaqueWrap g b := by
  simp [wrapCircuit,Circuit.program,Program.tag,Program.num,Code.interpretShift,
    Code.num,opaqueWrap,opaqueGuard,Code.exQ,Code.allQ,Code.eqn,Code.variableTerm,
    Code.and,Code.neg,Code.conn,Sequent.Connectives.imp]
  exact ⟨by exact_mod_cast (by decide : (5:Nat) = 4+1),
    by exact_mod_cast (by decide : (9:Nat) = 2*4+1)⟩

attribute [local irreducible] opaqueGraph wrapCircuit Circuit.graph

def wrapTransport : Semisentence ℒₒᵣ 3 :=
  “d b g. !(wrapCircuit.graph) d g b → !(normalFormula opaqueGraph) d g b”

theorem pa_wrapTransport : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' wrapTransport := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,wrapTransport]
  intro g b d h
  have e : (fun i => FirstOrder.Semiterm.val (standardModel M) ![d,b,g] Empty.elim
      (![#0,#2,#1] i)) = ![d,g,b] := by
    funext i; fin_cases i <;> simp
  rw [e] at h
  rw [e,normalFormula_eval,opaqueGraph_exact]
  exact ((wrapCircuit.graph_exact d g b).mp h).trans (wrapCircuit_exact g b)

open private oneSeed seeded triple A checkedState from PropSnd.NumeralRule.NativeSentenceProofFold
open private subst_quote_closed from PropSnd.NumeralRule.NativeLiteralVectorImpTarget

def normGraphF (d g b : V) : F V 0 :=
  (⌜normalFormula opaqueGraph⌝ : F V 3).subst ![SNum d,SNum g,SNum b]

private theorem wrapTransport_literal (d g b : V) :
    ((⌜wrapTransport⌝ : F V 3).subst ![SNum d,SNum b,SNum g]) =
      (NativeOpaqueCircuit.instanceF wrapCircuit d g b ➝ normGraphF d g b) := by
  simp [wrapTransport,NativeOpaqueCircuit.instanceF,normGraphF,Semiformula.imp_def]
  exact ⟨subst_quote_closed wrapCircuit.graph ![(#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1]
      ![SNum d,SNum b,SNum g] ![SNum d,SNum g,SNum b] (by intro i; fin_cases i <;> simp),
    subst_quote_closed (normalFormula opaqueGraph) ![(#0 : ClosedSemiterm ℒₒᵣ 3),#2,#1]
      ![SNum d,SNum b,SNum g] ![SNum d,SNum g,SNum b] (by intro i; fin_cases i <;> simp)⟩

def normGraphProofP : Program :=
  let coeff := .call (oneSeed wrapTransport pa_wrapTransport)
    (triple (.fst .arg) (.snd .arg) wrapCircuit.program)
  .fst (.call mpState (.pair coeff wrapCircuit.proofProgram))

theorem normGraphProofP_primrec : Primrec (Native.run normGraphProofP) := Native.run_primrec _

theorem normGraphProofP_checked (g b : V) :
    Proof 0 (normGraphProofP.eval ⟪g,b⟫) (normGraphF (opaqueWrap g b) g b).val := by
  let d := wrapCircuit.program.eval ⟪g,b⟫
  let s := (oneSeed wrapTransport pa_wrapTransport).eval (?[g,b,d]:V)
  have hs := seeded wrapTransport pa_wrapTransport g b d
  dsimp only at hs
  have ht : π₂ s = (NativeOpaqueCircuit.instanceF wrapCircuit d g b ➝ normGraphF d g b).val :=
    hs.2.trans (congrArg (fun f : F V 0 => f.val) (wrapTransport_literal d g b))
  have hf := checkedState hs.1 ht (wrapCircuit.proofProgram_checked g b)
  have e : d = opaqueWrap g b := wrapCircuit_exact g b
  rw [←e]
  have he : normGraphProofP.eval ⟪g,b⟫ = π₁ (mpState.eval ⟪s,wrapCircuit.proofProgram.eval ⟪g,b⟫⟫) := by
    simp only [normGraphProofP,Program.eval_fst,Program.eval_snd,Program.eval_call,Program.eval_pair,
      Program.eval_arg,pi₁_pair,pi₂_pair,triple,A,Program.eval_plus,Program.eval_one,
      Program.eval_zero,←adjoin_def]
    dsimp only [s,d]
  rw [he]
  exact hf.1

end
end PropSnd.NumeralRule.NativeLobOpaqueDiagonal
