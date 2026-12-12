import PropSnd.NumeralRule.PositiveHistoryOpenTerminalQuote

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment LO.Entailment.FiniteContext
open NativeFixedNormalize
open PropSnd.Definability
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance openFreshDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

private theorem quote_shift_fixed {n : ℕ} (p : Semisentence ℒₒᵣ n) :
    (⌜p⌝ : F V n).shift = ⌜p⌝ := by
  let Fstd : SyntacticSemiformula ℒₒᵣ n := Rewriting.emb p
  change (⌜Fstd⌝ : F V n).shift = ⌜Fstd⌝
  rw [←FirstOrder.Semiformula.typed_quote_shift (V:=V) Fstd]
  congr 1
  unfold Fstd Rewriting.shift Rewriting.emb
  rw [←TransitiveRewriting.comp_app]
  congr 2
  ext x <;> simp

private theorem openImpGraph_shift (a p q : Bootstrapping.Term V ℒₒᵣ) :
    (openImpGraph a p q).shift = openImpGraph a.shift p.shift q.shift := by
  simp [openImpGraph,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]

private theorem openSentGuard_shift (q : Bootstrapping.Term V ℒₒᵣ) :
    (openSentGuard q).shift = openSentGuard q.shift := by
  simp [openSentGuard,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]

private theorem openVectorCheck_shift (K a : Bootstrapping.Term V ℒₒᵣ) :
    (openVectorCheck K a).shift = openVectorCheck K.shift a.shift := by
  simp [openVectorCheck,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]

private def openTerminalMatrix (K p : Bootstrapping.Term V ℒₒᵣ) : F V 1 :=
  (⌜normalFormula (Internal.terminal WitnessVectorBase.vectorNamedProvability)⌝ : F V 3).subst
    ![K.bShift,p.bShift,#'0]

private theorem openTerminalMatrix_free (K p : Bootstrapping.Term V ℒₒᵣ) :
    (openTerminalMatrix K p).free = openTerminalAt K.shift p.shift (Bootstrapping.Semiterm.fvar 0) := by
  simp [openTerminalMatrix,openTerminalAt,Bootstrapping.Semiformula.free,
    Bootstrapping.Semiformula.shift_substs,quote_shift_fixed,
    ←Bootstrapping.Semiterm.bShift_shift_comm,Bootstrapping.Semiformula.substs_substs]

/-- Actual native PA derivation of the fresh-clause consequence at arbitrary
payload and arbitrary open name context. Only the fixed arithmetical
checker, not a truth predicate or an open-rank law, is used. -/
theorem native_open_fresh_postcompose (K p q a : Bootstrapping.Term V ℒₒᵣ) (H : F V 1) :
    [openImpGraph a p q,openSentGuard q,openVectorCheck K a] ⊢[𝓣open]
      (∃' (openTerminalMatrix K p ⋏ H)) ➝ (∃' (openTerminalMatrix K q ⋏ H)) := by
  classical
  apply native_terminal_replace
  simp only [List.map_cons,List.map_nil,openImpGraph_shift,openSentGuard_shift,
    openVectorCheck_shift,openTerminalMatrix_free]
  let t : Bootstrapping.Term V ℒₒᵣ := Bootstrapping.Semiterm.fvar 0
  have hm := native_open_terminalPostcompose_explicit K.shift p.shift q.shift t a.shift
  exact (of'! hm) ⨀ (by exact FiniteContext.by_axm!) ⨀
    (by exact FiniteContext.by_axm!) ⨀ (by exact FiniteContext.by_axm!)


open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
private def openQuery (P : V) : F V 1 :=
  ∀' (((⌜normalFormula Internal.inRange⌝ : F V 2).subst ![#'1,#'0]) ➝
    (oneMatrix 0 P).subst ![#'0])

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
private theorem openSuccessor_instance (K P : V) (p : Bootstrapping.Term V ℒₒᵣ) :
    (openSuccessor K P).subst ![p] =
      (oneMatrix 0 P).subst ![p] ⋎ (∃' (openTerminalMatrix (SNum K) p ⋏ openQuery P)) := by
  simp [openSuccessor,openTerminal,openRange,openTerminalMatrix,openQuery,
    Bootstrapping.Semiformula.substs_substs,Bootstrapping.SemitermVec.q]
  rw [Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ)]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 1 1 := ![p.bShift]
  have e : (SNum K).bShift.subst w = (SNum K).bShift := by
    apply Bootstrapping.Semiterm.ext
    change termSubst ℒₒᵣ w.val (termBShift ℒₒᵣ (successorNumeral K)) =
      termBShift ℒₒᵣ (successorNumeral K)
    simp only [successorNumeral_termBShift,successorNumeral_termSubst K w.isSemitermVec]
  have e' : (SNum K).bShift.subst (Matrix.vecTail ![#'0,p.bShift]) = (SNum K).bShift := e
  rw [e']

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
theorem native_open_successor_postcompose (K P : V) (p q a : Bootstrapping.Term V ℒₒᵣ)
    (h : [openImpGraph a p q,openSentGuard q,openVectorCheck (SNum K) a] ⊢[𝓣open]
      (oneMatrix 0 P).subst ![p] ➝ (oneMatrix 0 P).subst ![q]) :
    [openImpGraph a p q,openSentGuard q,openVectorCheck (SNum K) a] ⊢[𝓣open]
      (openSuccessor K P).subst ![p] ➝ (openSuccessor K P).subst ![q] := by
  classical
  rw [openSuccessor_instance,openSuccessor_instance]
  have hf := native_open_fresh_postcompose (SNum K) p q a (openQuery P)
  have b : 𝓣open ⊢
      ((oneMatrix 0 P).subst ![p] ➝ (oneMatrix 0 P).subst ![q]) ➝
      ((∃' (openTerminalMatrix (SNum K) p ⋏ openQuery P)) ➝
        (∃' (openTerminalMatrix (SNum K) q ⋏ openQuery P))) ➝
      ((oneMatrix 0 P).subst ![p] ⋎ (∃' (openTerminalMatrix (SNum K) p ⋏ openQuery P))) ➝
        ((oneMatrix 0 P).subst ![q] ⋎ (∃' (openTerminalMatrix (SNum K) q ⋏ openQuery P))) := by
    classical
    cl_prover
  exact (of'! b) ⨀ h ⨀ hf

end
end PropSnd.NumeralRule.PositiveHistory
