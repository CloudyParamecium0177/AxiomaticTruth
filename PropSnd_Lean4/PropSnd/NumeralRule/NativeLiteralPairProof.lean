import PropSnd.NumeralRule.NativeFixedNormalize
import PropSnd.NumeralRule.NativeLiteralLessProof
import PropSnd.NumeralRule.NativeLiteralMulProof
import PropSnd.NumeralRule.NativeFiveBinderSpecialize
import PropSnd.NumeralRule.NativeMPState

namespace PropSnd.NumeralRule.NativeLiteralPairProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic NativeProofNumeralSpecialize FinitePAProof NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1500000

/-- Exact fixed normalized graph used for native pair evaluations. -/
def graph : Semisentence ℒₒᵣ 3 := normalFormula pairDef.val

private theorem graph_eval (z a b : V) :
    Semiformula.Evalbm V ![z,a,b] graph ↔ z = ⟪a,b⟫ :=
  (normalFormula_eval _ _).trans pair_defined.iff

private def L : Semisentence ℒₒᵣ 2 := “a b. ∃ d, d+1+a=b”

private def ltBranch : Semisentence ℒₒᵣ 4 :=
  “!L #3 #2 → #2*#2=#1 → #1+#3=#0 → !graph #0 #3 #2”

private def geBranch : Semisentence ℒₒᵣ 5 :=
  “¬!L #4 #3 → #4*#4=#2 → #2+#4=#1 → #1+#3=#0 → !graph #0 #4 #3”

private theorem pair_l (a b : V) (h : a < b) : ⟪a,b⟫ = b*b+a :=
  by simp [pair,h]

private theorem pair_r (a b : V) (h : b ≤ a) : ⟪a,b⟫ = a*a+a+b :=
  by simp [pair, not_lt_of_ge h]

private theorem ltBranch_PA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' ∀' ltBranch) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [ltBranch,L,models_iff]
  intro a b t z d hd hm ha
  change d+1+a=b at hd
  have h : a < b := by
    have he : a + 1 ≤ b := by rw [←hd,show d+1+a=d+(a+1) by ac_rfl]; exact le_add_self
    exact lt_iff_succ_le.mpr he
  apply (graph_eval z a b).mpr
  rw [←ha,←hm,pair_l a b h]

private theorem geBranch_PA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' ∀' ∀' geBranch) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [geBranch,L,models_iff]
  intro a b t u z h hm h₁ h₂
  change ∀ x : M, ¬x+1+a=b at h
  have hab : b ≤ a := by
    by_contra hn
    have hh : a + 1 ≤ b := lt_iff_succ_le.mp (lt_of_not_ge hn)
    have he : b-(a+1)+1+a=b := by
      rw [add_assoc,add_comm 1 a,add_comm,add_tsub_cancel_of_le hh]
    exact h (b-(a+1)) he
  apply (graph_eval z a b).mpr
  rw [←h₂,←h₁,←hm,pair_r a b hab]

attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne

private def adj (a b : Program) : Program := .plus (.pair a b) .one

private def st (f : Sentence ℒₒᵣ) (d : (𝗣𝗔 : ArithmeticTheory) ⊢ f) : Program :=
  .pair (.constant ⌜d.get⌝) (.constant ⌜f⌝)

private theorem st_checked (f : Sentence ℒₒᵣ) (d : (𝗣𝗔 : ArithmeticTheory) ⊢ f) (x : V) :
    Proof 0 (π₁ ((st f d).eval x)) (π₂ ((st f d).eval x)) := by
  simp only [st,Program.eval_pair,Program.eval_constant,pi₁_pair,pi₂_pair,proof_empty]
  have hf : ((⌜f⌝ : Nat) : V) = (⌜f⌝ : V) := FirstOrder.Sentence.coe_quote_eq_quote (V:=V) f
  rw [hf]
  simpa only [coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)] using (proof_of_quote_proof (V:=V) d.get)

private def aP := Program.fst .arg
private def bP := Program.snd .arg
private def ttP (p : Program) : Program := .times p p
private def arr (xs : List Program) : Program := xs.foldr adj .zero
private def useN (n : Nat) (f : Sentence ℒₒᵣ) (d : (𝗣𝗔 : ArithmeticTheory) ⊢ f)
    (xs : List Program) : Program :=
  .call (binderFold n) (.pair (st f d) (arr xs))

private def useMP (s d : Program) : Program := .call mpState (.pair s d)
private def addCert (a b : Program) : Program :=
  .call NativeLiteralAddProof.addProof (.pair b a)
private def mulCert (a b : Program) : Program :=
  .call NativeLiteralMulProof.mulProof (.pair b a)

private def yesSeed : Program :=
  useN 4 _ ltBranch_PA [aP,bP,ttP bP,.pair aP bP]
private def noSeed : Program :=
  useN 5 _ geBranch_PA [aP,bP,ttP aP,.plus (ttP aP) aP,.pair aP bP]

private def yesP : Program :=
  useMP (useMP (useMP yesSeed (.call NativeLiteralLessProof.ltProof .arg))
    (mulCert bP bP)) (addCert (ttP bP) aP)

private def noP : Program :=
  useMP (useMP (useMP (useMP noSeed (.call NativeLiteralLessProof.nltProof .arg))
    (mulCert aP aP)) (addCert (ttP aP) aP)) (addCert (.plus (ttP aP) aP) bP)

/-- Primitive recursive construction of a checked native PA proof of the exact
closed normalized arithmetic pairing graph. Input ⟪a,b⟫. -/
def pairState : Program :=
  .condEq (.minus bP aP) .zero noP yesP

def pairProof : Program := .fst pairState

def pairTarget : Program := .snd pairState

theorem pairProof_primrec : Primrec (Native.run pairProof) := Native.run_primrec _

def targetF (a b : V) : F V 0 := (⌜graph⌝ : F V 3).subst ![SNum ⟪a,b⟫, SNum a, SNum b]

private theorem hltQuote :
    (⌜(∀' ∀' ∀' ∀' ltBranch : Sentence ℒₒᵣ)⌝ : V) =
      (∀' ∀' ∀' ∀' (⌜ltBranch⌝ : F V 4)).val := by
  simp [FirstOrder.Sentence.quote_eq]

private theorem hgeQuote :
    (⌜(∀' ∀' ∀' ∀' ∀' geBranch : Sentence ℒₒᵣ)⌝ : V) =
      (∀' ∀' ∀' ∀' ∀' (⌜geBranch⌝ : F V 5)).val := by
  simp [FirstOrder.Sentence.quote_eq]

private theorem yesSeed_checked (a b : V) :
    Proof 0 (π₁ (yesSeed.eval ⟪a,b⟫)) (π₂ (yesSeed.eval ⟪a,b⟫)) ∧
    π₂ (yesSeed.eval ⟪a,b⟫) = ((⌜ltBranch⌝ : F V 4).subst
      ![SNum ⟪a,b⟫,SNum (b*b),SNum b,SNum a]).val := by
  let p : F V 4 := ⌜ltBranch⌝
  let f : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' ltBranch
  let d : Nat := ⌜ltBranch_PA.get⌝
  have hq : ((⌜f⌝ : Nat) : V) = (∀' ∀' ∀' ∀' p).val :=
    (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) f).trans hltQuote
  have hp : Prefix 4 (∀' ∀' ∀' ∀' p).val := .succ (.succ (.succ (.succ (.zero p.isSemiformula.isUFormula))))
  have hd : Proof 0 (d : V) (∀' ∀' ∀' ∀' p).val := by
    have hh := st_checked f ltBranch_PA a
    simp only [st,Program.eval_pair,Program.eval_constant,pi₁_pair,pi₂_pair] at hh
    exact hq ▸ hh
  simp only [yesSeed,useN,arr,st,aP,bP,ttP,List.foldr_cons,List.foldr_nil,adj,
    Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_times,
    Program.eval_arg,Program.eval_zero,Program.eval_one,Program.eval_plus,Program.eval_constant,
    pi₁_pair,pi₂_pair,←adjoin_def]
  rw [show ((⌜(∀' ∀' ∀' ∀' ltBranch : Sentence ℒₒᵣ)⌝ : Nat) : V) = (∀' ∀' ∀' ∀' p).val from hq]
  exact ⟨binderFold_checked (0:V) 4 _ _ _ hp hd, binderFold_four_target _ _ _ _ _ _⟩

private theorem noSeed_checked (a b : V) :
    Proof 0 (π₁ (noSeed.eval ⟪a,b⟫)) (π₂ (noSeed.eval ⟪a,b⟫)) ∧
    π₂ (noSeed.eval ⟪a,b⟫) = ((⌜geBranch⌝ : F V 5).subst
      ![SNum ⟪a,b⟫,SNum (a*a+a),SNum (a*a),SNum b,SNum a]).val := by
  let p : F V 5 := ⌜geBranch⌝
  let f : Sentence ℒₒᵣ := ∀' ∀' ∀' ∀' ∀' geBranch
  let d : Nat := ⌜geBranch_PA.get⌝
  have hq : ((⌜f⌝ : Nat) : V) = (∀' ∀' ∀' ∀' ∀' p).val :=
    (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) f).trans hgeQuote
  have hp : Prefix 5 (∀' ∀' ∀' ∀' ∀' p).val := .succ (.succ (.succ (.succ (.succ (.zero p.isSemiformula.isUFormula)))))
  have hd : Proof 0 (d : V) (∀' ∀' ∀' ∀' ∀' p).val := by
    have hh := st_checked f geBranch_PA a
    simp only [st,Program.eval_pair,Program.eval_constant,pi₁_pair,pi₂_pair] at hh
    exact hq ▸ hh
  simp only [noSeed,useN,arr,st,aP,bP,ttP,List.foldr_cons,List.foldr_nil,adj,
    Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,Program.eval_times,
    Program.eval_arg,Program.eval_zero,Program.eval_one,Program.eval_plus,Program.eval_constant,
    pi₁_pair,pi₂_pair,←adjoin_def]
  rw [show ((⌜(∀' ∀' ∀' ∀' ∀' geBranch : Sentence ℒₒᵣ)⌝ : Nat) : V) = (∀' ∀' ∀' ∀' ∀' p).val from hq]
  exact ⟨binderFold_checked (0:V) 5 _ _ _ hp hd, binderFold_five_target _ _ _ _ _ _ _⟩

private def ltF (a b : V) : F V 0 := (⌜L⌝ : F V 2).subst ![SNum a,SNum b]
private def addF (a b : V) : F V 0 := SNum a + SNum b ≐ SNum (a+b)
private def mulF (a b : V) : F V 0 := SNum a * SNum b ≐ SNum (a*b)

private theorem ltF_val (a b : V) : (ltF a b).val = NativeLiteralLessProof.target a b :=
  (NativeLiteralLessProof.target_eq_external a b).symm
private theorem addF_val (a b : V) : (addF a b).val = NativeLiteralAddProof.target a b := rfl
private theorem mulF_val (a b : V) : (mulF a b).val = NativeLiteralMulProof.target a b := rfl

private theorem subst_quote_slots {n m : Nat} (p : Semisentence ℒₒᵣ n)
    (w : Fin n → SyntacticSemiterm ℒₒᵣ m)
    (x : Bootstrapping.SemitermVec V ℒₒᵣ m 0)
    (y : Bootstrapping.SemitermVec V ℒₒᵣ n 0)
    (hw : ∀ i, (⌜w i⌝ : Bootstrapping.Semiterm V ℒₒᵣ m).subst x = y i) :
    (⌜(Rewriting.emb p : SyntacticSemiformula ℒₒᵣ n) ⇜ w⌝ : F V m).subst x = (⌜p⌝ : F V n).subst y := by
  rw [Semiformula.typed_quote_substs (V:=V) (L:=ℒₒᵣ) w (Rewriting.emb p),
    Bootstrapping.Semiformula.substs_substs (L:=ℒₒᵣ)]
  exact congrArg (fun t : Bootstrapping.SemitermVec V ℒₒᵣ n 0 => (⌜p⌝ : F V n).subst t) (funext hw)

private theorem yes_matrix (a b : V) (h : a < b) :
    ((⌜ltBranch⌝ : F V 4).subst ![SNum ⟪a,b⟫,SNum (b*b),SNum b,SNum a]) =
    (ltF a b ➝ mulF b b ➝ addF (b*b) a ➝ targetF a b) := by
  simp [ltBranch,ltF,mulF,addF,targetF,Semiformula.imp_def,pair_l a b h]
  constructor
  · exact subst_quote_slots L (![#3,#2] : Fin 2 → SyntacticSemiterm ℒₒᵣ 4) ![SNum (b*b+a),SNum (b*b),SNum b,SNum a] ![SNum a,SNum b]
      (by intro j; fin_cases j <;> simp)
  · exact subst_quote_slots graph (![ #0,#3,#2] : Fin 3 → SyntacticSemiterm ℒₒᵣ 4) ![SNum (b*b+a),SNum (b*b),SNum b,SNum a]
      ![SNum (b*b+a), SNum a, SNum b] (by intro j; fin_cases j <;> simp)

private theorem no_matrix (a b : V) (h : b ≤ a) :
    ((⌜geBranch⌝ : F V 5).subst ![SNum ⟪a,b⟫,SNum (a*a+a),SNum (a*a),SNum b,SNum a]) =
    (∼ltF a b ➝ mulF a a ➝ addF (a*a) a ➝ addF (a*a+a) b ➝ targetF a b) := by
  simp [geBranch,ltF,mulF,addF,targetF,Semiformula.imp_def,pair_r a b h]
  constructor
  · exact subst_quote_slots L (![#4,#3] : Fin 2 → SyntacticSemiterm ℒₒᵣ 5) ![SNum (a*a+a+b),SNum (a*a+a), SNum (a*a),SNum b,SNum a] ![SNum a,SNum b]
      (by intro j; fin_cases j <;> simp)
  · exact subst_quote_slots graph (![ #0,#4,#3] : Fin 3 → SyntacticSemiterm ℒₒᵣ 5) ![SNum (a*a+a+b),SNum (a*a+a), SNum (a*a),SNum b,SNum a]
      ![SNum (a*a+a+b), SNum a, SNum b] (by intro j; fin_cases j <;> simp)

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

private theorem yesP_checked (a b : V) (h : a < b) :
    Proof 0 (π₁ (yesP.eval ⟪a,b⟫)) (targetF a b).val ∧
      π₂ (yesP.eval ⟪a,b⟫) = (targetF a b).val := by
  have hs := yesSeed_checked a b
  rw [yes_matrix a b h] at hs
  have hl : Proof 0 (NativeLiteralLessProof.ltProof.eval ⟪a,b⟫) (ltF a b).val :=
    (ltF_val a b).symm ▸ NativeLiteralLessProof.ltProof_checked a b h
  have hm : Proof 0 (NativeLiteralMulProof.mulProof.eval ⟪b,b⟫) (mulF b b).val :=
    (mulF_val b b).symm ▸ NativeLiteralMulProof.mulProof_checked b b
  have ha : Proof 0 (NativeLiteralAddProof.addProof.eval ⟪a,b*b⟫) (addF (b*b) a).val :=
    (addF_val (b*b) a).symm ▸ NativeLiteralAddProof.addProof_checked (b*b) a
  have hc := (useMP_next (useMP_next (useMP_checked hs.1 hs.2 hl) hm) ha)
  simpa only [yesP,useMP,addCert,mulCert,Program.eval_call,Program.eval_pair,Program.eval_arg,
    ttP,aP,bP,Program.eval_snd,Program.eval_fst,Program.eval_times,pi₁_pair,pi₂_pair] using hc

private theorem noP_checked (a b : V) (h : b ≤ a) :
    Proof 0 (π₁ (noP.eval ⟪a,b⟫)) (targetF a b).val ∧
      π₂ (noP.eval ⟪a,b⟫) = (targetF a b).val := by
  have hs := noSeed_checked a b
  rw [no_matrix a b h] at hs
  have hl : Proof 0 (NativeLiteralLessProof.nltProof.eval ⟪a,b⟫) (∼ltF a b).val := by
    change Proof 0 _ (neg ℒₒᵣ (ltF a b).val)
    rw [ltF_val]
    exact NativeLiteralLessProof.nltProof_checked a b h
  have hm : Proof 0 (NativeLiteralMulProof.mulProof.eval ⟪a,a⟫) (mulF a a).val :=
    (mulF_val a a).symm ▸ NativeLiteralMulProof.mulProof_checked a a
  have ha : Proof 0 (NativeLiteralAddProof.addProof.eval ⟪a,a*a⟫) (addF (a*a) a).val :=
    (addF_val (a*a) a).symm ▸ NativeLiteralAddProof.addProof_checked (a*a) a
  have hb : Proof 0 (NativeLiteralAddProof.addProof.eval ⟪b,a*a+a⟫) (addF (a*a+a) b).val :=
    (addF_val (a*a+a) b).symm ▸ NativeLiteralAddProof.addProof_checked (a*a+a) b
  have hc := (useMP_next (useMP_next (useMP_next (useMP_checked hs.1 hs.2 hl) hm) ha) hb)
  simpa only [noP,useMP,addCert,mulCert,Program.eval_call,Program.eval_pair,Program.eval_arg,
    ttP,aP,bP,Program.eval_snd,Program.eval_fst,Program.eval_times,Program.eval_plus,pi₁_pair,pi₂_pair] using hc

private theorem pair_certified (a b : V) :
    Proof 0 (pairProof.eval ⟪a,b⟫) (targetF a b).val ∧
      pairTarget.eval ⟪a,b⟫ = (targetF a b).val := by
  simp only [pairProof,pairTarget,pairState,Program.eval_fst,Program.eval_condEq,Program.eval_minus,Program.eval_snd,
    aP,bP,Program.eval_arg,Program.eval_zero,pi₁_pair,pi₂_pair]
  by_cases h : b ≤ a
  · simpa only [tsub_eq_zero_of_le h,if_pos rfl] using noP_checked a b h
  · have e : b - a ≠ 0 := by intro hz; exact h (tsub_eq_zero_iff_le.mp hz)
    simpa only [if_neg e] using yesP_checked a b (lt_of_not_ge h)

theorem pairProof_checked (a b : V) :
    Proof 0 (pairProof.eval ⟪a,b⟫) (targetF a b).val :=
  (pair_certified a b).1

theorem pairTarget_exact (a b : V) :
    pairTarget.eval ⟪a,b⟫ = (targetF a b).val :=
  (pair_certified a b).2

def pairVerification : Sentence ℒₒᵣ :=
  “∀ e, ∃ d f, !pairProof.graph d e ∧ !pairTarget.graph f e ∧
    !((𝗣𝗔 : ArithmeticTheory).proof).sigma d f”

theorem paVerifiesPairProof : (𝗣𝗔 : ArithmeticTheory) ⊢ pairVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have H (e : M) : (𝗣𝗔 : ArithmeticTheory).Proof (pairProof.eval e) (pairTarget.eval e) := by
    rw [←pair_unpair e,pairTarget_exact]
    exact (proof_empty _ _).mp (pairProof_checked (π₁ e) (π₂ e))
  simpa [pairVerification,models_iff,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using H

#print axioms pairTarget_exact
#print axioms paVerifiesPairProof
#print axioms pairProof_primrec
#print axioms pairProof_checked

end
end PropSnd.NumeralRule.NativeLiteralPairProof