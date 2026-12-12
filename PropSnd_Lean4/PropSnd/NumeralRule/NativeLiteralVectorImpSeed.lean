import PropSnd.NumeralRule.NativeLiteralVectorImpTarget
import PropSnd.NumeralRule.NativeSixBinderSpecialize
import PropSnd.NumeralRule.NativeLiteralAdjoinProof
import PropSnd.NumeralRule.NativeLiteralVectorImpArithmetic
import PropSnd.NumeralRule.PositiveHistoryTerminalArithmetic

namespace PropSnd.NumeralRule.NativeLiteralVectorImp
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability NativeProofNumeralSpecialize FinitePAProof
open PositiveHistory
open NativeFixedNormalize (normalFormula normalFormula_eval)
open PropSnd.Arithmetic.Code (interp_neg interp_conj)
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

open private Tag Pair IGraph from PropSnd.NumeralRule.NativeLiteralVectorImpArithmetic

attribute [local irreducible] vectorImpCoefficient

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

open private adj arr useMP from PropSnd.NumeralRule.NativeLiteralPairProof
open private useMP_checked useMP_next from PropSnd.NumeralRule.NativeLiteralAdjoinProof

private def P := Program.fst .arg
private def Q := Program.snd .arg
private def C := Program.neg Q
private def D := Program.pair P C
private def E := Program.conj P C
private def Z := Program.neg E

private abbrev coeffProofNat := vectorImpCoeffProofNat
private abbrev coeffFormNat := vectorImpCoeffFormulaNat
private def seed : Program :=
  .call (binderFold 6) (.pair (.pair (.constant coeffProofNat) (.constant coeffFormNat))
    (arr [P,Q,C,D,E,Z]))
private def tagCert (x : Program) (i : Nat) : Program :=
  .call NativeLiteralMulAddGraph.mulAddProof (.pair x (.pair (.constant 4) (.constant i)))

def impState : Program := useMP (useMP (useMP (useMP seed (tagCert Q 1))
  (.call NativeLiteralPairProof.pairProof (.pair P C))) (tagCert D 2)) (tagCert E 1)

def impProof : Program := .fst impState
def impTarget : Program := .snd impState

theorem impProof_primrec : Primrec (Native.run impProof) := Native.run_primrec _

private theorem coeff_seed_native : let B : F V 6 := ⌜vectorImpCoefficient⌝
    (↑coeffFormNat : V) = (∀' ∀' ∀' ∀' ∀' ∀' B).val ∧
    Prefix 6 (∀' ∀' ∀' ∀' ∀' ∀' B).val ∧
    Proof 0 (↑coeffProofNat : V) (∀' ∀' ∀' ∀' ∀' ∀' B).val := by
  let B : F V 6 := ⌜vectorImpCoefficient⌝
  let a : Nat := coeffProofNat
  let f : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' ∀' ∀' vectorImpCoefficient
  have hq : (↑coeffFormNat : V) = (∀' ∀' ∀' ∀' ∀' ∀' B).val := by
    refine (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) f).trans ?_
    simp only [f,B,FirstOrder.Sentence.quote_eq,LCWQIsoGödelQuote.all]
  have hp : Prefix 6 (∀' ∀' ∀' ∀' ∀' ∀' B).val :=
    .succ (.succ (.succ (.succ (.succ (.succ (.zero B.isSemiformula.isUFormula))))))
  have hd : Proof 0 (a : V) (∀' ∀' ∀' ∀' ∀' ∀' B).val :=
    hq ▸ vectorImpCoeffNative
  exact ⟨hq,hp,hd⟩

theorem seed_eval (p q : V) : seed.eval ⟪p,q⟫ =
      (binderFold 6).eval ⟪⟪(coeffProofNat : V),(coeffFormNat : V)⟫,
        ?[p,q,Code.neg q,⟪p,Code.neg q⟫,Code.and p (Code.neg q),Code.imp p q]⟫ := by
    have iz : Code.imp p q = Code.neg (Code.and p (Code.neg q)) := rfl
    simp only [seed,arr,P,Q,C,D,E,Z,List.foldr_cons,List.foldr_nil,adj,
      Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_arg,
      Program.eval_zero,Program.eval_one,Program.eval_plus,Program.eval_constant,pi₁_pair,pi₂_pair,
      ←adjoin_def,interp_neg,interp_conj,iz]


attribute [local irreducible] seed binderFold vectorImpCoeffFormulaNat vectorImpCoeffProofNat in
private theorem seed_complete (p q : V) (B : F V 6) (a f : V)
    (hf : f = (∀' ∀' ∀' ∀' ∀' ∀' B).val)
    (hp : Prefix 6 f) (hd : Proof 0 a f)
    (hs : seed.eval ⟪p,q⟫ = (binderFold 6).eval ⟪⟪a,f⟫,
      ?[p,q,Code.neg q,⟪p,Code.neg q⟫,Code.and p (Code.neg q),Code.imp p q]⟫) :
    Proof 0 (π₁ (seed.eval ⟪p,q⟫)) (π₂ (seed.eval ⟪p,q⟫)) ∧
    π₂ (seed.eval ⟪p,q⟫) =
      (B.subst ![SNum (Code.imp p q),SNum (Code.and p (Code.neg q)),SNum ⟪p,Code.neg q⟫,
        SNum (Code.neg q),SNum q,SNum p]).val := by
  subst f
  rw [hs]
  exact ⟨binderFold_checked (0:V) 6 a _ _ hp hd,
    binderFold_six_target a p q (Code.neg q) ⟪p,Code.neg q⟫ (Code.and p (Code.neg q)) (Code.imp p q) B⟩

attribute [local irreducible] seed binderFold vectorImpCoeffFormulaNat vectorImpCoeffProofNat in
theorem seed_checked (p q : V) :
    let c := Code.neg q
    let d := ⟪p,c⟫
    let e := Code.and p c
    let z := Code.imp p q
    Proof 0 (π₁ (seed.eval ⟪p,q⟫)) (π₂ (seed.eval ⟪p,q⟫)) ∧
    π₂ (seed.eval ⟪p,q⟫) = ((⌜vectorImpCoefficient⌝ : F V 6).subst ![SNum z,SNum e,SNum d,SNum c,SNum q,SNum p]).val := by
  obtain ⟨he,hp,hd⟩ := coeff_seed_native (V:=V)
  exact seed_complete p q (⌜vectorImpCoefficient⌝ : F V 6) _ _ rfl hp hd
    ((seed_eval p q).trans (congrArg (fun u : V => (binderFold 6).eval ⟪⟪(coeffProofNat : V),u⟫,
      ?[p,q,Code.neg q,⟪p,Code.neg q⟫,Code.and p (Code.neg q),Code.imp p q]⟫) he))

theorem state_eval (p q : V) :
  let c := Code.neg q
  let d := ⟪p,c⟫
  let e := Code.and p c
  let w := seed.eval ⟪p,q⟫
  let a := NativeLiteralMulAddGraph.mulAddProof.eval ⟪q,⟪(4:V),1⟫⟫
  let b := NativeLiteralPairProof.pairProof.eval ⟪p,c⟫
  let f := NativeLiteralMulAddGraph.mulAddProof.eval ⟪d,⟪(4:V),2⟫⟫
  let g := NativeLiteralMulAddGraph.mulAddProof.eval ⟪e,⟪(4:V),1⟫⟫
  impState.eval ⟪p,q⟫ =
    mpState.eval ⟪mpState.eval ⟪mpState.eval ⟪mpState.eval ⟪w,a⟫,b⟫,f⟫,g⟫ := by
  simp only [impState,useMP,tagCert,P,Q,C,D,E,Program.eval_fst,Program.eval_snd,
    Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_constant,Nat.cast_ofNat,Nat.cast_one,
    interp_neg,interp_conj,pi₁_pair,pi₂_pair]

end
end PropSnd.NumeralRule.NativeLiteralVectorImp
