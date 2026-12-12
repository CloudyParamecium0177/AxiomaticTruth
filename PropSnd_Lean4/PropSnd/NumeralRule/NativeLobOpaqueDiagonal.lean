import PropSnd.NumeralRule.NativeLobDiagonalSyntax

/-! Alternate literal diagonal assembler. Both the arithmetic guard
graph text and the rank matrix are plugged in opaquely. Numerical graph
parameters are bound by explicit equality/existential syntax; the
producer runs no replacement scan. -/
namespace PropSnd.NumeralRule.NativeLobOpaqueDiagonal
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness Code
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- Input (graph text, opaque matrix). Old name 0 is the output; the
graph's slots 1 and 2 are captured intentionally by the guard. -/
def opaqueWrapP : Program :=
  let g := Program.fst .arg
  let b := Program.snd .arg
  let oneV := Program.varTerm .one
  let twoV := Program.varTerm (.constant 2)
  let gEq := Program.eqn oneV (.num g)
  let bEq := Program.eqn twoV (.num b)
  let guard := Program.exQ .one (.conj gEq (.exQ (.constant 2) (.conj bEq g)))
  .allQ .zero (.imp guard (.neg b))

def opaqueGuard (g b : V) : V :=
  exQ 1 (Code.and (eqn (variableTerm 1) (num g))
    (exQ 2 (Code.and (eqn (variableTerm 2) (num b)) g)))

def opaqueWrap (g b : V) : V :=
  allQ 0 (imp (opaqueGuard g b) (Code.neg b))

theorem opaqueWrapP_exact (g b : V) : opaqueWrapP.eval ⟪g,b⟫ = opaqueWrap g b := by
  simp [opaqueWrapP,opaqueWrap,opaqueGuard]

private def opaqueGraphSigma : 𝚺₁.Semisentence 3 :=
  .mkSigma “y g b. ∃ x, !pairDef x g b ∧ !opaqueWrapP.graph y x”

def opaqueGraph : Semisentence ℒₒᵣ 3 := opaqueGraphSigma.val

theorem opaqueGraph_exact (y g b : V) :
    Semiformula.Evalbm V ![y,g,b] opaqueGraph ↔ y = opaqueWrap g b := by
  have e (u : Fin 4 → V) :
      (fun j => FirstOrder.Semiterm.val (standardModel V) u Empty.elim
        (![(#1 : ClosedSemiterm ℒₒᵣ 4),#0] j)) = ![u 1,u 0] := by
    funext j
    fin_cases j <;> rfl
  simp [opaqueGraph,opaqueGraphSigma,e,(Program.impl opaqueWrapP).spec.iff,opaqueWrapP_exact]

def opaqueGuardCode : V :=
  qf 4 ![variableTerm 0, variableTerm 1, variableTerm 2] opaqueGraph

def opaqueGuardP : Program :=
  qfP 4 ![.varTerm .zero,.varTerm .one,.varTerm (.constant 2)] opaqueGraph

theorem opaqueGuardP_exact (x : V) : opaqueGuardP.eval x = (opaqueGuardCode : V) := by
  have E : (fun j : Fin 3 => (![.varTerm .zero,.varTerm .one,.varTerm (.constant 2)] : Fin 3 → Program)
        j |>.eval x) = ![variableTerm 0,variableTerm 1,variableTerm 2] := by
    funext j
    fin_cases j <;> simp
  simp [opaqueGuardP,opaqueGuardCode,eval_qfP,E]

attribute [local irreducible] opaqueGraph
set_option maxHeartbeats 600000 in
theorem guardCode_fixed (x t : V) (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) :
    replace x t (opaqueGuardCode : V) = opaqueGuardCode := by
  unfold opaqueGuardCode
  have E (j : Fin 3) : replaceTerm x t (![variableTerm 0,variableTerm 1,variableTerm 2] j) =
      ![variableTerm 0,variableTerm 1,variableTerm 2] j := by
    fin_cases j <;> simp [Code.sub_variableTerm,Ne.symm h0,Ne.symm h1,Ne.symm h2]
  rw [replace_qf 4 x t _ opaqueGraph (fun _ _ _ => E)]
  congr 1
  funext j
  exact E j

/-- The qf graph's freshly allocated bound names (base 4) cannot
coincide with the intentional output/parameter slots. -/
theorem opaqueBinder_hygiene (m : Nat) :
    bname 4 m ≠ (0:V) ∧ bname 4 m ≠ (1:V) ∧ bname 4 m ≠ (2:V) := by
  change (↑(4+m) : V) ≠ 0 ∧ (↑(4+m) : V) ≠ 1 ∧ (↑(4+m) : V) ≠ 2
  exact ⟨by exact_mod_cast (by omega : 4+m ≠ 0),
    by exact_mod_cast (by omega : 4+m ≠ 1),by exact_mod_cast (by omega : 4+m ≠ 2)⟩

/-- The arbitrary internal rank matrix stays opaque and admits only
the intended free output name. -/
theorem opaqueRank_only (base : Semisentence ℒₒᵣ 2) (i K : V) :
    Only 0 (Internal.template base i K) := Internal.only_template base K i

set_option maxHeartbeats 620000 in
theorem opaqueGuard_only (b : V) : Only 0 (opaqueGuard (opaqueGuardCode : V) b) := by
  intro x t h0
  by_cases h1 : x = 1
  · subst x
    simp [opaqueGuard,Code.exQ]
  · by_cases h2 : x = 2
    · simp [opaqueGuard,Code.exQ,h2,Code.sub_variableTerm]
    · simp [opaqueGuard,Code.exQ,Ne.symm h1,Ne.symm h2,Code.sub_variableTerm,
        guardCode_fixed x t h0 h1 h2]

def opaqueDiag (base : Semisentence ℒₒᵣ 2) (i K : V) : V :=
  opaqueWrap opaqueGuardCode (Internal.template base i K)

def opaqueDiagP (base : Semisentence ℒₒᵣ 2) : Program :=
  .call opaqueWrapP (.pair opaqueGuardP (Internal.templateProgram base))

theorem opaqueDiagP_exact (base : Semisentence ℒₒᵣ 2) (i K : V) :
    (opaqueDiagP base).eval ⟪i,K⟫ = opaqueDiag base i K := by
  simp [opaqueDiagP,opaqueDiag,opaqueGuardP_exact,opaqueWrapP_exact,Internal.template]

theorem opaqueDiagP_primrec (base : Semisentence ℒₒᵣ 2) :
    Primrec (Native.run (opaqueDiagP base)) := Native.run_primrec _

theorem opaqueDiag_sent (base : Semisentence ℒₒᵣ 2) (i K : V) :
    Sent (opaqueDiag base i K) := by
  unfold opaqueDiag opaqueWrap
  apply sent_all
  intro x r hx
  rw [sub_imp,Code.sub_neg,Internal.only_template base K i x r hx,
    opaqueGuard_only (Internal.template base i K) x r hx]

end
end PropSnd.NumeralRule.NativeLobOpaqueDiagonal
