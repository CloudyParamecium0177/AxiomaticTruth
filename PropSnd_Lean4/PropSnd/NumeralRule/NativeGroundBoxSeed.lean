import PropSnd.NumeralRule.NativeSeedFour
import PropSnd.NumeralRule.NativeRankOneTransport
import PropSnd.NumeralRule.NativeStagePairProgram
import PropSnd.NumeralRule.WitnessVectorBase
import PropSnd.NumeralRule.NamedFormulaEncodeEquations

/-! Exact ground proof specialization. The conclusion below is the actual
old-language boxed code, not the raw arithmetical quotation of its graph.
The four-parameter coefficient is fixed before any model input is supplied. -/
namespace PropSnd.NumeralRule.NativeGroundBoxSeed
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Definability PropSnd.Witness
open NativeFixedNormalize FinitePAProof NamedEncode NativeStagePair WitnessVectorBase NativeSeedFour
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 700000
set_option maxRecDepth 3000

abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

def body (G : Semisentence ℒₒᵣ 3) : Semisentence ℒₒᵣ 4 :=
  “f i K J. !(normalFormula G) f i K → !(normalFormula (stage vectorNamedProvability 0)) J f”

def guard (G : Semisentence ℒₒᵣ 3) (f i K : V) : V :=
  qf 3 (fun j => num (![f,i,K] j)) G

def consequent (J f : V) : V := Internal.atCode vectorNamedProvability 0 J f

private theorem gterm (G : Semisentence ℒₒᵣ 3) (f i K : V) :
    encodeFormula (guard G f i K) =
      ((⌜normalFormula G⌝ : F V 3).subst ![SNum f,SNum i,SNum K]).val := by
  have e := encode_qf_successor 3 ![f,i,K] G
  have v : (fun j => SNum (![f,i,K] j)) = ![SNum f,SNum i,SNum K] := by
    funext j; fin_cases j <;> rfl
  rw [←v]
  exact e

private theorem cterm (J f : V) : encodeFormula (consequent J f) =
    ((⌜normalFormula (stage vectorNamedProvability 0)⌝ : F V 2).subst ![SNum J,SNum f]).val := by
  rw [consequent,literal_at_zero]
  have e := encode_qf_successor 3 ![J,f] (stage vectorNamedProvability 0)
  have v : (fun j => SNum (![J,f] j)) = ![SNum J,SNum f] := by
    funext j; fin_cases j <;> rfl
  have w : (fun j => num (![J,f] j)) = ![num J,num f] := by
    funext j; fin_cases j <;> rfl
  rw [←w,←v]
  exact e

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
private theorem reindex {n m : Nat} (p : Semisentence ℒₒᵣ n) (t : Fin n → ClosedSemiterm ℒₒᵣ m)
    (v : Bootstrapping.SemitermVec V ℒₒᵣ m 0) (u : Bootstrapping.SemitermVec V ℒₒᵣ n 0)
    (hu : ∀ j, (⌜t j⌝ : Bootstrapping.Semiterm V ℒₒᵣ m).subst v = u j) :
    (⌜p ⇜ t⌝ : F V m).subst v = (⌜p⌝ : F V n).subst u := by
  rw [quoteSubst,Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ)]
  congr 1
  funext j
  exact hu j

theorem literal (G : Semisentence ℒₒᵣ 3) (f i K J : V) :
    ((⌜body G⌝ : F V 4).subst ![SNum f,SNum i,SNum K,SNum J]).val =
      encodeFormula (imp (guard G f i K) (consequent J f)) := by
  let v : Bootstrapping.SemitermVec V ℒₒᵣ 4 0 := ![SNum f,SNum i,SNum K,SNum J]
  have L := reindex (normalFormula G) ![(#0 : ClosedSemiterm ℒₒᵣ 4),#1,#2] v
    ![SNum f,SNum i,SNum K] (by intro j; fin_cases j <;> simp [v])
  have R := reindex (normalFormula (stage vectorNamedProvability 0))
    ![(#3 : ClosedSemiterm ℒₒᵣ 4),#0] v ![SNum J,SNum f] (by intro j; fin_cases j <;> simp [v])
  have eq : ((⌜body G⌝ : F V 4).subst v) =
      ((⌜normalFormula G⌝ : F V 3).subst ![SNum f,SNum i,SNum K] ➝
        (⌜normalFormula (stage vectorNamedProvability 0)⌝ : F V 2).subst ![SNum J,SNum f]) := by
    simp [body,Semiformula.imp_def]
    exact ⟨L,R⟩
  rw [encode_imp,(encode_signed _).2.2,gterm,cterm]
  exact congrArg (fun p : F V 0 => p.val) eq

/-- x = ⟪i,K,J⟫. value expects exactly the earlier ⟪i,K⟫ ABI. -/
def seedState (G : Semisentence ℒₒᵣ 3) (h : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' body G)
    (value : Program) : Program :=
  let i := .fst .arg
  let K := .fst (.snd .arg)
  let J := .snd (.snd .arg)
  seedFour (body G) h [J,K,i,.call value (.pair i K)]

theorem seedState_checked (G : Semisentence ℒₒᵣ 3) (h : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' body G)
    (value : Program) (i K J : V) :
    let f := value.eval ⟪i,K⟫
    let s := (seedState G h value).eval ⟪i,K,J⟫
    Proof 0 (π₁ s) (encodeFormula (imp (guard G f i K) (consequent J f))) ∧
      π₂ s = encodeFormula (imp (guard G f i K) (consequent J f)) := by
  have H := seedFour_checked (body G) h (⟪i,K,J⟫:V) (.snd (.snd .arg)) (.fst (.snd .arg))
    (.fst .arg) (.call value (.pair (.fst .arg) (.fst (.snd .arg))))
  change Proof 0 (π₁ ((seedState G h value).eval ⟪i,K,J⟫)) _ ∧ _
  have e : π₂ ((seedState G h value).eval ⟪i,K,J⟫) =
      encodeFormula (imp (guard G (value.eval ⟪i,K⟫) i K) (consequent J (value.eval ⟪i,K⟫))) := by
    refine H.2.trans ?_
    simp only [Program.eval_fst,Program.eval_snd,Program.eval_pair,Program.eval_call,
      Program.eval_arg,pi₁_pair,pi₂_pair]
    exact literal G _ i K J
  exact ⟨e ▸ H.1,e⟩

end
end PropSnd.NumeralRule.NativeGroundBoxSeed
