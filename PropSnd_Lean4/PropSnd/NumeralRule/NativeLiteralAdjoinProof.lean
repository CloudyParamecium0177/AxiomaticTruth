import PropSnd.NumeralRule.NativeLiteralPairProof

namespace PropSnd.NumeralRule.NativeLiteralAdjoinProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Definability
open PropSnd.Arithmetic NativeProofNumeralSpecialize FinitePAProof NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000

def graph : Semisentence ℒₒᵣ 3 := normalFormula adjoinDef.val

private theorem graph_eval (z a b : V) :
    Semiformula.Evalbm V ![z,a,b] graph ↔ z = a ∷ b :=
  (normalFormula_eval _ _).trans adjoin_defined.iff

private def matrix : Semisentence ℒₒᵣ 4 :=
  “!NativeLiteralPairProof.graph #1 #3 #2 → #1+(0+1)=#0 → !graph #0 #3 #2”

private def cert : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' matrix

private theorem cert_PA : (𝗣𝗔 : ArithmeticTheory) ⊢ cert := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [cert,matrix,models_iff]
  intro a b x y hx hy
  have hp : Semiformula.Evalbm M ![x,a,b] NativeLiteralPairProof.graph := hx
  have he : x=⟪a,b⟫ := (normalFormula_eval _ _).mp hp |> pair_defined.iff.mp
  apply (graph_eval y a b).mpr
  simpa [he, adjoin_def] using hy.symm

private def encoded : Nat := ⌜cert⌝
private def codeProof : Nat := ⌜cert_PA.get⌝

private def addEntry (a b : Program) : Program := .plus (.pair a b) .one

private def tuple : Program :=
  let a := Program.fst .arg
  let b := Program.snd .arg
  let p := Program.pair a b
  addEntry a (addEntry b (addEntry p (addEntry (.plus p .one) .zero)))

private def seed : Program :=
  .call (binderFold 4) (.pair (.pair (.constant codeProof) (.constant encoded)) tuple)

def adjoinState : Program :=
  let s := Program.call mpState (.pair (.call seed .arg) (.call NativeLiteralPairProof.pairProof .arg))
  .call mpState (.pair s (.call NativeLiteralAddProof.addProof (.pair .one .arg)))

def adjoinProof : Program := .fst adjoinState

def adjoinTarget : Program := .snd adjoinState

def targetF (a b : V) : F V 0 := (⌜graph⌝ : F V 3).subst ![SNum (a ∷ b),SNum a,SNum b]

theorem adjoinProof_primrec : Primrec (Native.run adjoinProof) := Native.run_primrec _

private theorem quote_exact :
    (encoded : V) = (∀' ∀' ∀' ∀' (⌜matrix⌝ : F V 4)).val := by
  have h : ((⌜cert⌝ : Nat) : V) = (⌜cert⌝ : V) := FirstOrder.Sentence.coe_quote_eq_quote _ 
  exact h.trans (by simp [cert,FirstOrder.Sentence.quote_eq])

private theorem checker_exact :
    Proof 0 (codeProof : V) (encoded : V) := by
  rw [proof_empty]
  unfold codeProof encoded
  rw [FirstOrder.Sentence.coe_quote_eq_quote (V:=V) cert,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
  exact proof_of_quote_proof (V:=V) cert_PA.get

private theorem seed_checked (a b : V) :
    Proof 0 (π₁ (seed.eval ⟪a,b⟫)) (π₂ (seed.eval ⟪a,b⟫)) ∧
    π₂ (seed.eval ⟪a,b⟫) = ((⌜matrix⌝ : F V 4).subst
      ![SNum (a ∷ b), SNum ⟪a,b⟫, SNum b, SNum a]).val := by
  have hp : Prefix 4 (∀' ∀' ∀' ∀' (⌜matrix⌝ : F V 4)).val :=
    .succ (.succ (.succ (.succ (.zero (⌜matrix⌝ : F V 4).isSemiformula.isUFormula))))
  have hd := checker_exact (V:=V)
  rw [quote_exact] at hd
  simp only [seed,tuple,addEntry,Program.eval_call,Program.eval_pair,Program.eval_constant,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_zero,Program.eval_one,
    Program.eval_plus,pi₁_pair,pi₂_pair,←adjoin_def,quote_exact]
  exact ⟨binderFold_checked (0:V) 4 _ _ _ hp hd,binderFold_four_target _ _ _ _ _ _⟩

private def addF (x : V) : F V 0 := SNum x + SNum (1:V) ≐ SNum (x+1)

private theorem addF_val (x : V) : (addF x).val = NativeLiteralAddProof.target x 1 := rfl

private theorem subst_quote_slots {n m : Nat} (p : Semisentence ℒₒᵣ n)
    (w : Fin n → SyntacticSemiterm ℒₒᵣ m)
    (x : Bootstrapping.SemitermVec V ℒₒᵣ m 0)
    (y : Bootstrapping.SemitermVec V ℒₒᵣ n 0)
    (hw : ∀ i, (⌜w i⌝ : Bootstrapping.Semiterm V ℒₒᵣ m).subst x = y i) :
    (⌜(Rewriting.emb p : SyntacticSemiformula ℒₒᵣ n) ⇜ w⌝ : F V m).subst x = (⌜p⌝ : F V n).subst y := by
  rw [Semiformula.typed_quote_substs (V:=V) (L:=ℒₒᵣ) w (Rewriting.emb p),
    Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ)]
  exact congrArg (fun t : Bootstrapping.SemitermVec V ℒₒᵣ n 0 => (⌜p⌝ : F V n).subst t) (funext hw)

private theorem useMP_checked
    {p q : F V 0} {d t : V} (hd : Proof 0 (π₁ d) (π₂ d))
    (hf : π₂ d = (p ➝ q).val) (ht : Proof 0 t p.val) :
    Proof 0 (π₁ (mpState.eval ⟪d,t⟫)) q.val ∧ π₂ (mpState.eval ⟪d,t⟫) = q.val := by
  rw [Bootstrapping.Semiformula.imp_def p q] at hf
  exact (mpState_checked p.isSemiformula q.isSemiformula hf hd ht).symm

private theorem useMP_next {p q : F V 0} {d t : V}
    (hd : Proof 0 (π₁ d) (p ➝ q).val ∧ π₂ d = (p ➝ q).val)
    (ht : Proof 0 t p.val) :
    Proof 0 (π₁ (mpState.eval ⟪d,t⟫)) q.val ∧ π₂ (mpState.eval ⟪d,t⟫) = q.val :=
  useMP_checked (hd.2 ▸ hd.1) hd.2 ht

private theorem matrix_exact (a b : V) :
    ((⌜matrix⌝ : F V 4).subst ![SNum (a ∷ b),SNum ⟪a,b⟫,SNum b,SNum a]) =
      (NativeLiteralPairProof.targetF a b ➝ addF ⟪a,b⟫ ➝ targetF a b) := by
  have hOne : (𝕹 (0:V) + 𝕹 (1:V) : Bootstrapping.Semiterm V ℒₒᵣ 0) = SNum (1:V) := by
    apply Bootstrapping.Semiterm.ext
    simp [SNum]
    calc
      _ = successorNumeral ((0:V)+1) := by rw [successorNumeral_succ,successorNumeral_zero]
      _ = _ := by rw [zero_add]
  have hh : ⟪a,b⟫+(1:V) = a ∷ b := by rw [adjoin_def]
  simp [matrix,NativeLiteralPairProof.targetF,addF,targetF,Semiformula.imp_def,hOne,hh]
  let xs : Bootstrapping.SemitermVec V ℒₒᵣ 4 0 :=
    ![SNum (a ∷ b), SNum ⟪a,b⟫, SNum b, SNum a]
  constructor
  · exact subst_quote_slots NativeLiteralPairProof.graph
      (![ #1,#3,#2] : Fin 3 → SyntacticSemiterm ℒₒᵣ 4) xs ![SNum ⟪a,b⟫,SNum a,SNum b]
        (by intro j; fin_cases j <;> simp [xs])
  · exact subst_quote_slots graph
      (![ #0,#3,#2] : Fin 3 → SyntacticSemiterm ℒₒᵣ 4) xs ![SNum (a ∷ b),SNum a,SNum b]
        (by intro j; fin_cases j <;> simp [xs])

private theorem checked (a b : V) :
    Proof 0 (adjoinProof.eval ⟪a,b⟫) (targetF a b).val ∧
      adjoinTarget.eval ⟪a,b⟫ = (targetF a b).val := by
  have hs := seed_checked a b
  rw [matrix_exact a b] at hs
  have ha : Proof 0 (NativeLiteralAddProof.addProof.eval ⟪(1:V),⟪a,b⟫⟫) (addF ⟪a,b⟫).val :=
    (addF_val (V:=V) ⟪a,b⟫).symm ▸ NativeLiteralAddProof.addProof_checked ⟪a,b⟫ 1
  have hh := useMP_next (useMP_checked hs.1 hs.2 (NativeLiteralPairProof.pairProof_checked a b)) ha
  simpa only [adjoinProof,adjoinTarget,adjoinState,Program.eval_fst,Program.eval_snd,
    Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_one] using hh

theorem adjoinProof_checked (a b : V) :
    Proof 0 (adjoinProof.eval ⟪a,b⟫) (targetF a b).val := (checked a b).1
theorem adjoinTarget_exact (a b : V) :
    adjoinTarget.eval ⟪a,b⟫ = (targetF a b).val := (checked a b).2

#print axioms adjoinProof_primrec
#print axioms adjoinProof_checked
#print axioms adjoinTarget_exact
end
end PropSnd.NumeralRule.NativeLiteralAdjoinProof