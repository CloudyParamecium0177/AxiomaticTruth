import PropSnd.NumeralRule.PortableDirectRowShell
import PropSnd.NumeralRule.PortableBoundedMacroProgram
import PropSnd.NumeralRule.SlotDirectCutoffProgram

namespace PropSnd.NumeralRule.SlotDirectCutoff
open ATPortableBounded ATPortableBounded.DirectRow
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.NumeralRule.PortableBounded
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def pack (a b : Program) : Program := .plus (.pair a b) .one
def rowProgram (L : Leaves) : Program := .call (macroDecide (shell L))
  (pack (.fst .arg) (pack (.fst (.snd .arg)) (pack (.snd (.snd .arg)) .zero)))

theorem rowProgram_packed (L : Leaves) (K i S : V) :
    (rowProgram L).eval ⟪K,⟪i,S⟫⟫ = 1 ↔ (shell L).holds ![K,i,S] := by
  have he : matrixToVec (![K,i,S] : Fin 3 → V) = adjoin K (adjoin i (adjoin S 0)) := by
    simp [matrixToVec_succ]
  simpa only [rowProgram,pack,Program.eval_call,Program.eval_plus,Program.eval_pair,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_zero,Program.eval_one,
    pi₁_pair,pi₂_pair,he,adjoin_def] using macroDecide_correct (shell L) ![K,i,S]

theorem test_rowShell_packed (L : Leaves) (d S B : V) :
   (test (rowProgram L)).eval ⟪d,⟪S,B⟫⟫ = 1 ↔
      d ∈ S ∧ fstIdx d < B ∧ fstIdx d = {13} ∧
        ∀ i ∈ S, ∃ K < B, (shell L).holds ![K,i,S] := by
  simp only [test_packed,rowProgram_packed]

#print axioms rowProgram_packed
#print axioms test_rowShell_packed
end PropSnd.NumeralRule.SlotDirectCutoff
