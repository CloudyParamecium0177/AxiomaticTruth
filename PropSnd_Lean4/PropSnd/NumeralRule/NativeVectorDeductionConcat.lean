import PropSnd.NumeralRule.NativeLiteralConcatProof
import PropSnd.NumeralRule.NativeVectorDeductionSeed

namespace PropSnd.NumeralRule.NativeVectorDeductionConcat
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeProofNumeralSpecialize FinitePAProof NativeFixedNormalize
open PropSnd.Arithmetic.Code NativeVectorDeductionSeed
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private abbrev IG : Semisentence ℒₒᵣ 3 :=
  normalFormula (binaryApp (Program.imp (.fst .arg) (.snd .arg)))

/-- Rank zero conclusion guarded only by sentencehood and the implication graph.
Variables are z, J, w, v, K in de Bruijn order. -/
def remaining : Semisentence ℒₒᵣ 5 :=
  “!(normalFormula sentenceDef) #3 → !(normalFormula sentenceDef) #2 →
    !IG #0 #3 #2 → (!N0 #1 #2 ↔ !N0 #4 #0)”

private def matrixFor (g : Semisentence ℒₒᵣ 3) : Semisentence ℒₒᵣ 5 :=
   (g ⇜ ![#1,#4,#3]) ➝ remaining

private def matrix : Semisentence ℒₒᵣ 5 := matrixFor NativeLiteralConcatProof.graph

private def seed : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' ∀' matrix

private theorem matrix_PA : (𝗣𝗔 : ArithmeticTheory) ⊢ seed := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ h
  have old : Semiformula.Evalbm M ![] dedSeed := models_of_provable h pa_dedSeed
  -- The new matrix moves the concat guard to the first position.
  simp [seed,matrix,matrixFor,remaining,models_iff] at *
  unfold dedSeed at old
  simp at old
  intro K v w J z hc
  exact fun hv hw hi => old K v w J z hv hw hc hi

private def proofNat : Nat := ⌜matrix_PA.get⌝
private def formNat : Nat := ⌜seed⌝

private def add (a b : Program) : Program := .plus (.pair a b) .one
private def argsP : Program :=
  let k := Program.fst .arg
  let v := Program.fst (.snd .arg)
  let w := Program.snd (.snd .arg)
  add k (add v (add w (add (.snoc k v) (add (Program.imp v w) .zero))))

private def full : Program := .call (binderFold 5)
  (.pair (.pair (.constant proofNat) (.constant formNat)) argsP)

def state : Program :=
  let kv := Program.pair (.fst .arg) (.fst (.snd .arg))
  .call mpState (.pair (.call full .arg) (.call NativeLiteralConcatProof.concatProof kv))

def proofP : Program := .fst state
def targetP : Program := .snd state

theorem proofP_primrec : Primrec (Native.run proofP) := Native.run_primrec _

def remainingTarget (K v w : V) : F V 0 :=
  (⌜remaining⌝ : F V 5).subst ![SNum (Code.imp v w),SNum (concat K v),SNum w,SNum v,SNum K]

private theorem subst_quote_slots {n m : Nat} (p : Semisentence ℒₒᵣ n)
    (w : Fin n → SyntacticSemiterm ℒₒᵣ m)
    (x : Bootstrapping.SemitermVec V ℒₒᵣ m 0)
    (y : Bootstrapping.SemitermVec V ℒₒᵣ n 0)
    (hw : ∀ i, (⌜w i⌝ : Bootstrapping.Semiterm V ℒₒᵣ m).subst x = y i) :
    (⌜(Rewriting.emb p : SyntacticSemiformula ℒₒᵣ n) ⇜ w⌝ : F V m).subst x = (⌜p⌝ : F V n).subst y := by
  rw [Semiformula.typed_quote_substs (V:=V) (L:=ℒₒᵣ) w (Rewriting.emb p),
    Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ)]
  exact congrArg (fun t : Bootstrapping.SemitermVec V ℒₒᵣ n 0 => (⌜p⌝ : F V n).subst t) (funext hw)


private theorem quote_closed_slots {n m : Nat} (p : Semisentence ℒₒᵣ n)
    (w : Fin n → ClosedSemiterm ℒₒᵣ m) :
    (⌜p ⇜ w⌝ : F V m) = (⌜((Rewriting.emb p : SyntacticSemiformula ℒₒᵣ n) ⇜
          (fun i => (Rew.emb (w i) : SyntacticSemiterm ℒₒᵣ m)))⌝ : F V m) := by
  rw [FirstOrder.Sentence.typed_quote_def (L:=ℒₒᵣ) (V:=V) (p ⇜ w)]
  apply congrArg (fun φ : SyntacticSemiformula ℒₒᵣ m => (⌜φ⌝ : F V m))
  change (Rew.emb (L:=ℒₒᵣ) ▹ (Rew.subst w ▹ p)) =
    Rew.subst (fun i => (Rew.emb (w i) : SyntacticSemiterm ℒₒᵣ m)) ▹
      (Rew.emb ▹ p)
  rw [←TransitiveRewriting.comp_app,←TransitiveRewriting.comp_app]
  apply FirstOrder.Semiformula.ext_rewAux'
  ext i
  · simp [Rew.comp_app]
  · exact Empty.elim i

private theorem subst_closed_slots {n m : Nat} (p : Semisentence ℒₒᵣ n)
    (w : Fin n → ClosedSemiterm ℒₒᵣ m)
    (x : Bootstrapping.SemitermVec V ℒₒᵣ m 0)
    (y : Bootstrapping.SemitermVec V ℒₒᵣ n 0)
    (hw : ∀ i, (⌜(Rew.emb (w i) : SyntacticSemiterm ℒₒᵣ m)⌝ :
        Bootstrapping.Semiterm V ℒₒᵣ m).subst x = y i) :
    (⌜p ⇜ w⌝ : F V m).subst x = (⌜p⌝ : F V n).subst y := by
  rw [quote_closed_slots]
  exact subst_quote_slots p _ x y hw


private theorem graph_matrix_exact (K v w : V) (g : Semisentence ℒₒᵣ 3) :
    ((⌜matrixFor g⌝ : F V 5).subst ![SNum (Code.imp v w),SNum (concat K v),SNum w,SNum v,SNum K]) =
    ((⌜g⌝ : F V 3).subst ![SNum (concat K v),SNum K,SNum v] ➝ remainingTarget K v w) := by
  simp [matrixFor,remainingTarget,Semiformula.imp_def]
  exact subst_closed_slots g (![ #1,#4,#3] : Fin 3 → ClosedSemiterm ℒₒᵣ 5)
      ![SNum (Code.imp v w),SNum (concat K v),SNum w,SNum v,SNum K]
      ![SNum (concat K v),SNum K,SNum v] (by intro j; fin_cases j <;> simp)

private theorem seedQuote :
    (formNat : V) = (∀' ∀' ∀' ∀' ∀' (⌜matrix⌝ : F V 5)).val := by
  have h : ((⌜seed⌝ : Nat) : V) = (⌜seed⌝ : V) := FirstOrder.Sentence.coe_quote_eq_quote _
  exact h.trans (by simp [seed,FirstOrder.Sentence.quote_eq])

private theorem seedProof :
    Proof 0 (proofNat : V) (formNat : V) := by
  rw [proof_empty]
  unfold proofNat formNat
  rw [FirstOrder.Sentence.coe_quote_eq_quote (V:=V) seed,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
  exact proof_of_quote_proof (V:=V) matrix_PA.get

private theorem full_eval (K v w : V) :
    full.eval ⟪K,v,w⟫ = (binderFold 5).eval
      ⟪⟪(proofNat:V),(∀' ∀' ∀' ∀' ∀' (⌜matrix⌝ : F V 5)).val⟫,
        ?[K,v,w,concat K v,Code.imp v w]⟫ := by
  simp only [full,argsP,add,Program.eval_call,Program.eval_pair,Program.eval_constant,
    Program.eval_fst,Program.eval_snd,Program.eval_plus,Program.eval_one,Program.eval_zero,
    Program.eval_snoc,Code.interp_imp,Program.eval_arg,pi₁_pair,pi₂_pair,←adjoin_def,seedQuote]

private theorem full_checked (K v w : V) :
    Proof 0 (π₁ (full.eval ⟪K,v,w⟫)) (π₂ (full.eval ⟪K,v,w⟫)) ∧
    π₂ (full.eval ⟪K,v,w⟫) =
      ((⌜matrix⌝ : F V 5).subst ![SNum (Code.imp v w),SNum (concat K v),SNum w,SNum v,SNum K]).val := by
  have hp : Prefix 5 (∀' ∀' ∀' ∀' ∀' (⌜matrix⌝ : F V 5)).val :=
    .succ (.succ (.succ (.succ (.succ (.zero (⌜matrix⌝ : F V 5).isSemiformula.isUFormula)))))
  have hd := seedProof (V:=V)
  rw [seedQuote] at hd
  rw [full_eval]
  exact ⟨binderFold_checked (0:V) 5 _ _ _ hp hd,binderFold_five_target _ _ _ _ _ _ _⟩

theorem discharge_concat (K v w : V) :
    Proof 0 (proofP.eval ⟪K,v,w⟫) (remainingTarget K v w).val ∧
      targetP.eval ⟪K,v,w⟫ = (remainingTarget K v w).val := by
  let d : V := full.eval ⟪K,v,w⟫
  let p : F V 0 := NativeLiteralConcatProof.targetF K v
  let q : F V 0 := remainingTarget K v w
  have h := full_checked K v w
  have hx : ((⌜matrix⌝ : F V 5).subst ![SNum (Code.imp v w),SNum (concat K v),SNum w,SNum v,SNum K]) =
      (p ➝ q) := by
    simpa only [matrix,p,q,NativeLiteralConcatProof.targetF] using
      graph_matrix_exact K v w NativeLiteralConcatProof.graph
  have hf : π₂ d = (neg ℒₒᵣ p.val ^⋎ q.val) := by
    have hf := h.2.trans (congrArg (fun f : F V 0 => f.val) hx)
    exact hf.trans (congrArg (fun f : F V 0 => f.val) (Bootstrapping.Semiformula.imp_def p q))
  have hh := mpState_checked p.isSemiformula q.isSemiformula hf h.1
    (NativeLiteralConcatProof.concatProof_checked K v)
  simpa only [proofP,targetP,state,Program.eval_call,Program.eval_fst,Program.eval_snd,
      Program.eval_pair,Program.eval_arg,pi₁_pair,pi₂_pair,d,q] using hh.symm

def verification : Sentence ℒₒᵣ :=
  “∀ a, ∃ d f, !proofP.graph d a ∧ !targetP.graph f a ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

theorem paVerifies : (𝗣𝗔 : ArithmeticTheory) ⊢ verification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have he (a : M) : (𝗣𝗔 : ArithmeticTheory).Proof (proofP.eval a) (targetP.eval a) := by
    have e : ⟪π₁ a,π₁ (π₂ a),π₂ (π₂ a)⟫ = a := by simp
    have h := discharge_concat (π₁ a) (π₁ (π₂ a)) (π₂ (π₂ a))
    rw [e] at h
    exact (proof_empty _ _).mp (h.2.symm ▸ h.1)
  simpa [verification,models_iff,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using he

#print axioms proofP_primrec
#print axioms discharge_concat
#print axioms paVerifies

end
end PropSnd.NumeralRule.NativeVectorDeductionConcat