import PropSnd.NumeralRule.NativeReplaceCell
import PropSnd.NumeralRule.NativeSentenceProofFold

namespace PropSnd.NumeralRule.NativeReplaceFormula
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Definability
open NativeProofNumeralSpecialize FinitePAProof NativeFixedNormalize NativeReplaceCell
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1450000
set_option maxRecDepth 12000
open private twoStd fourStd stdS threeStd oneStd tags_literal threeTag_literal oneTag_literal zeroSemiterm
  subst_closed_slots checkedState checkedNext five A allQCode_exact cellTargetProgram cellTarget_exact
  from PropSnd.NumeralRule.NativeReplaceCell
local notation "PG" => NativeLiteralPairProof.graph
local notation "TG" => NativeLiteralMulAddGraph.graph

private def ffOp (conj : Bool) (p q : V) : V :=
  if conj then Code.and p q else Code.eqn p q

private def ffTag (conj : Bool) : Nat := if conj then 2 else 0

private def ffStd {n : Nat} (conj : Bool) : ClosedSemiterm ℒₒᵣ n :=
  if conj then twoStd else ↑(0:Nat)

private def ffChild (conj : Bool) : Semisentence ℒₒᵣ 2 :=
  if conj then NativeSentenceBounded.cell else “!termGraph #1 #0 #1”

private def ffChildF (conj : Bool) (x p : V) : F V 0 :=
  if conj then cellTargetF x p else termF p x p

private theorem ffChild_read (conj : Bool) (x p : V) :
    Semiformula.Evalbm V ![x,p] (ffChild conj) ↔
      if conj then replace x 0 p = p else replaceTerm x 0 p = p := by
  cases conj
  · change Semiformula.Eval (standardModel V) ![x,p] Empty.elim
        (termGraph ⇜ ![(#1 : ClosedSemiterm ℒₒᵣ 2),#0,#1]) ↔ _
    rw [Semiformula.eval_substs]
    have h : (fun i => Semiterm.val (standardModel V) ![x,p] Empty.elim
        (![(#1 : ClosedSemiterm ℒₒᵣ 2),#0,#1] i)) = ![p,x,p] := by
      funext i; fin_cases i <;> rfl
    rw [h]
    simp only [Bool.false_eq_true,if_false,termGraph_read,eq_comm]
  · exact NativeSentenceBounded.cell_eval x p

private theorem ffChild_literal (conj : Bool) (x p : V) :
    ((⌜ffChild conj⌝ : F V 2).subst ![SNum x,SNum p]) = ffChildF conj x p := by
  cases conj
  · change (⌜termGraph ⇜ ![(#1 : ClosedSemiterm ℒₒᵣ 2),#0,#1]⌝ : F V 2).subst
      ![SNum x,SNum p] = termF p x p
    exact subst_closed_slots termGraph ![(#1 : ClosedSemiterm ℒₒᵣ 2),#0,#1]
      ![SNum x,SNum p] ![SNum p,SNum x,SNum p] (by intro i; fin_cases i <;> simp)
  · rfl

private theorem ffOp_affine (conj : Bool) (p q : V) :
    ffOp conj p q = ⟪p,q⟫*4+(ffTag conj:V) := by
  cases conj <;> simp [ffOp,ffTag,Code.and,eqn]

private theorem ffOp_fixed (conj : Bool) (x p q : V)
    (hp : if conj then replace x 0 p=p else replaceTerm x 0 p=p)
    (hq : if conj then replace x 0 q=q else replaceTerm x 0 q=q) :
    replace x 0 (ffOp conj p q) = ffOp conj p q := by
  cases conj <;> simp_all [ffOp]

private def ffM (conj : Bool) : Semisentence ℒₒᵣ 5 :=
  “!(ffChild conj) #4 #3 → !(ffChild conj) #4 #2 → !PG #1 #3 #2 →
    !TG #0 #1 !!fourStd !!(ffStd conj) → !(NativeSentenceBounded.cell) #4 #0”

private theorem ffPA (conj : Bool) : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' ∀' ∀' ffM conj) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [ffM,models_iff]
  intro x p q a f hp hq ha hf
  have h₀ : (fun i => Semiterm.val (standardModel M) ![f,a,q,p,x] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 5),#3] i)) = ![x,p] := by
    funext i; fin_cases i <;> rfl
  have h₁ : (fun i => Semiterm.val (standardModel M) ![f,a,q,p,x] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 5),#2] i)) = ![x,q] := by
    funext i; fin_cases i <;> rfl
  have h₂ : (fun i => Semiterm.val (standardModel M) ![f,a,q,p,x] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 5),#3,#2] i)) = ![a,p,q] := by
    funext i; fin_cases i <;> rfl
  have h₃ : (fun i => Semiterm.val (standardModel M) ![f,a,q,p,x] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 5),#1,fourStd,ffStd conj] i)) = ![f,a,4,(ffTag conj:M)] := by
    funext i
    fin_cases i <;> cases conj <;> simp [ffStd,ffTag,fourStd,twoStd,stdS,standardModel]
    all_goals first | exact_mod_cast (by decide : (1:Nat)+1+1+1=4) | exact_mod_cast (by decide : (1:Nat)+1=2)
  have h₄ : (fun i => Semiterm.val (standardModel M) ![f,a,q,p,x] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 5),#0] i)) = ![x,f] := by
    funext i; fin_cases i <;> rfl
  rw [h₀] at hp
  rw [h₁] at hq
  rw [h₂] at ha
  rw [h₃] at hf
  rw [h₄]
  have hA : a = ⟪p,q⟫ := pair_defined.iff.mp ((normalFormula_eval _ _).mp ha)
  have hF : f = ffOp conj p q := by
    rw [(NativeLiteralMulAddGraph.graph_read f a 4 (ffTag conj:M)).mp hf,hA,ffOp_affine]
  apply (NativeSentenceBounded.cell_eval x f).mpr
  rw [hF]
  exact ffOp_fixed conj x p q ((ffChild_read conj x p).mp hp) ((ffChild_read conj x q).mp hq)

private theorem ffStd_literal {n : Nat} (conj : Bool)
    (w : Bootstrapping.SemitermVec V ℒₒᵣ n 0) :
    (⌜(Rew.emb (ffStd conj (n:=n)) : SyntacticSemiterm ℒₒᵣ n)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ n).subst w = SNum (ffTag conj:V) := by
  cases conj
  · rw [←FirstOrder.Semiterm.empty_typed_quote_def (V:=V) (ffStd (n:=n) false)]
    simp [ffStd,ffTag,zeroSemiterm]
  · exact (tags_literal w).1

private def ffProg (conj : Bool) (p q : Program) : Program :=
  if conj then Program.conj p q else Program.eqn p q

private theorem ffProg_eval (conj : Bool) (p q : Program) (e : V) :
    (ffProg conj p q).eval e = ffOp conj (p.eval e) (q.eval e) := by
  cases conj <;> simp [ffProg,ffOp]

private def ffSeed (conj : Bool) : Program :=
  let x := Program.fst .arg
  let p := Program.fst (.snd .arg)
  let q := Program.snd (.snd .arg)
  .call (binderFold 5) (.pair (.pair (.constant ⌜(ffPA conj).get⌝)
    (.constant ⌜(∀' ∀' ∀' ∀' ∀' ffM conj : Sentence ℒₒᵣ)⌝))
    (five x p q (.pair p q) (ffProg conj p q)))

def ffState (conj : Bool) : Program :=
  let x := Program.fst .arg
  let p := Program.fst (.snd .arg)
  let q := Program.fst (.snd (.snd .arg))
  let d := Program.fst (.snd (.snd (.snd .arg)))
  let e := Program.snd (.snd (.snd (.snd .arg)))
  let pq := .pair p q
  let s₁ := .call mpState (.pair (.call (ffSeed conj) (.pair x (.pair p q))) d)
  let s₂ := .call mpState (.pair s₁ e)
  let s₃ := .call mpState (.pair s₂ (.call NativeLiteralPairProof.pairProof pq))
  .call mpState (.pair s₃ (.call NativeLiteralMulAddGraph.mulAddProof
    (.pair pq (.pair (.constant 4) (.constant (ffTag conj))))))

theorem ffState_primrec (conj : Bool) : Primrec (Native.run (ffState conj)) := Native.run_primrec _

private theorem ffLiteral (conj : Bool) (x p q : V) :
    let z := ffOp conj p q
    ((⌜ffM conj⌝ : F V 5).subst ![SNum z,SNum ⟪p,q⟫,SNum q,SNum p,SNum x]) =
      (ffChildF conj x p ➝ ffChildF conj x q ➝ NativeLiteralPairProof.targetF p q ➝
       NativeLiteralMulAddGraph.targetF ⟪p,q⟫ 4 (ffTag conj:V) ➝ cellTargetF x z) := by
  dsimp only
  simp [ffM,cellTargetF,NativeLiteralPairProof.targetF,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 5 0 :=
     ![SNum (ffOp conj p q),SNum ⟪p,q⟫,SNum q,SNum p,SNum x]
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (subst_closed_slots (ffChild conj) ![(#4 : ClosedSemiterm ℒₒᵣ 5),#3] w
      ![SNum x,SNum p] (by intro i; fin_cases i <;> simp [w])).trans (ffChild_literal conj x p)
  · exact (subst_closed_slots (ffChild conj) ![(#4 : ClosedSemiterm ℒₒᵣ 5),#2] w
      ![SNum x,SNum q] (by intro i; fin_cases i <;> simp [w])).trans (ffChild_literal conj x q)
  · exact subst_closed_slots PG ![(#1 : ClosedSemiterm ℒₒᵣ 5),#3,#2] w
       ![SNum ⟪p,q⟫,SNum p,SNum q] (by intro i; fin_cases i <;> simp [w])
  · unfold NativeLiteralMulAddGraph.targetF
    rw [←ffOp_affine]
    exact subst_closed_slots TG ![(#0 : ClosedSemiterm ℒₒᵣ 5),#1,fourStd,ffStd conj] w
      ![SNum (ffOp conj p q),SNum ⟪p,q⟫,SNum (4:V),SNum (ffTag conj:V)]
        (by intro i; fin_cases i
            · simp [w]
            · simp [w]
            · exact (tags_literal w).2
            · exact ffStd_literal conj w)
  · exact subst_closed_slots NativeSentenceBounded.cell ![(#4 : ClosedSemiterm ℒₒᵣ 5),#0] w
       ![SNum x,SNum (ffOp conj p q)] (by intro i; fin_cases i <;> simp [w])
private theorem ffQuote (conj : Bool) :
    ((⌜(∀' ∀' ∀' ∀' ∀' ffM conj : Sentence ℒₒᵣ)⌝ : Nat):V) =
      (∀' ∀' ∀' ∀' ∀' (⌜ffM conj⌝ : F V 5)).val := by
  have h := FirstOrder.Sentence.coe_quote_eq_quote (V:=V)
    (∀' ∀' ∀' ∀' ∀' ffM conj : Sentence ℒₒᵣ)
  exact h.trans (by simp [FirstOrder.Sentence.quote_eq])

private theorem ffSeed_checked (conj : Bool) (x t u : V) :
    let s := (ffSeed conj).eval ⟪x,t,u⟫
    Proof 0 (π₁ s) (π₂ s) ∧
      π₂ s = ((⌜ffM conj⌝ : F V 5).subst ![SNum (ffOp conj t u),SNum ⟪t,u⟫,SNum u,SNum t,SNum x]).val := by
  have hD : Proof 0 ((⌜(ffPA conj).get⌝ : Nat):V) (∀' ∀' ∀' ∀' ∀' (⌜ffM conj⌝ : F V 5)).val := by
    rw [proof_empty,←ffQuote,
      FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' ∀' ∀' ffM conj : Sentence ℒₒᵣ),
      coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
    exact proof_of_quote_proof (V:=V) (ffPA conj).get
  have hP : Prefix 5 (∀' ∀' ∀' ∀' ∀' (⌜ffM conj⌝ : F V 5)).val :=
    .succ (.succ (.succ (.succ (.succ (.zero (⌜ffM conj⌝ : F V 5).isSemiformula.isUFormula)))))
  simp only [ffSeed,five,A,Program.eval_call,Program.eval_pair,Program.eval_constant,
    Program.eval_fst,Program.eval_snd,Program.eval_plus,Program.eval_one,Program.eval_zero,
    Program.eval_arg,pi₁_pair,pi₂_pair,←adjoin_def,ffQuote,ffProg_eval]
  exact ⟨binderFold_checked (0:V) 5 _ _ _ hP hD,binderFold_five_target _ _ _ _ _ _ _⟩

theorem ffState_checked (conj : Bool) (x t u d e : V) (ht : Proof 0 d (ffChildF conj x t).val)
    (hu : Proof 0 e (ffChildF conj x u).val) :
    let z := ffOp conj t u
    Proof 0 (π₁ ((ffState conj).eval ⟪x,t,u,d,e⟫)) (cellTargetF x z).val ∧
      π₂ ((ffState conj).eval ⟪x,t,u,d,e⟫) = (cellTargetF x z).val := by
  let a : F V 0 := ffChildF conj x t
  let b : F V 0 := ffChildF conj x u
  let c : F V 0 := NativeLiteralPairProof.targetF t u
  let f : F V 0 := NativeLiteralMulAddGraph.targetF ⟪t,u⟫ 4 (ffTag conj:V)
  let g : F V 0 := cellTargetF x (ffOp conj t u)
  have hs := ffSeed_checked conj x t u
  dsimp only at hs
  have he : π₂ ((ffSeed conj).eval ⟪x,t,u⟫) = (a ➝ b ➝ c ➝ f ➝ g).val :=
    hs.2.trans (congrArg (fun z : F V 0 => z.val) (ffLiteral conj x t u))
  have h₁ := checkedState (p:=a) (q:=b ➝ c ➝ f ➝ g) hs.1 he ht
  have h₂ := checkedNext (p:=b) (q:=c ➝ f ➝ g) h₁ hu
  have h₃ := checkedNext (p:=c) (q:=f ➝ g) h₂ (NativeLiteralPairProof.pairProof_checked t u)
  have hh := checkedNext (p:=f) (q:=g) h₃
    (NativeLiteralMulAddGraph.mulAddProof_checked ⟪t,u⟫ 4 (ffTag conj:V))
  have EX : (ffState conj).eval ⟪x,t,u,d,e⟫ = mpState.eval
      ⟪mpState.eval ⟪mpState.eval ⟪mpState.eval ⟪(ffSeed conj).eval ⟪x,t,u⟫,d⟫,e⟫,
        NativeLiteralPairProof.pairProof.eval ⟪t,u⟫⟫,
          NativeLiteralMulAddGraph.mulAddProof.eval ⟪⟪t,u⟫,4,(ffTag conj:V)⟫⟫ := by
    simp only [ffState,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
      Program.eval_arg,Program.eval_constant,pi₁_pair,pi₂_pair,Nat.cast_ofNat]
  dsimp only
  rw [EX]
  exact hh


theorem eqnState_checked (x p q d e : V) (hp : Proof 0 d (termF p x p).val)
    (hq : Proof 0 e (termF q x q).val) :
    Proof 0 (π₁ ((ffState false).eval ⟪x,p,q,d,e⟫)) (cellTargetF x (Code.eqn p q)).val :=
  (ffState_checked false x p q d e hp hq).1

theorem andState_checked (x p q d e : V) (hp : Proof 0 d (cellTargetF x p).val)
    (hq : Proof 0 e (cellTargetF x q).val) :
    Proof 0 (π₁ ((ffState true).eval ⟪x,p,q,d,e⟫)) (cellTargetF x (Code.and p q)).val :=
  (ffState_checked true x p q d e hp hq).1

#print axioms eqnState_checked
#print axioms andState_checked
#print axioms ffState_primrec


private def crossM : Semisentence ℒₒᵣ 5 :=
  “#4 ≠ #3 → !(NativeSentenceBounded.cell) #4 #2 → !PG #1 #3 #2 →
    !TG #0 #1 !!fourStd !!threeStd → !(NativeSentenceBounded.cell) #4 #0”

private theorem crossPA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' ∀' ∀' crossM) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [crossM,models_iff]
  intro x y p a f hn hp ha hf
  have h₁ : (fun i => Semiterm.val (standardModel M) ![f,a,p,y,x] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 5),#2] i)) = ![x,p] := by
    funext i; fin_cases i <;> rfl
  have h₂ : (fun i => Semiterm.val (standardModel M) ![f,a,p,y,x] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 5),#3,#2] i)) = ![a,y,p] := by
    funext i; fin_cases i <;> rfl
  have h₃ : (fun i => Semiterm.val (standardModel M) ![f,a,p,y,x] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 5),#1,fourStd,threeStd] i)) = ![f,a,4,3] := by
    funext i
    fin_cases i <;> simp [fourStd,twoStd,threeStd,stdS,standardModel]
    all_goals first | exact_mod_cast (by decide : (1:Nat)+1+1+1=4) | exact_mod_cast (by decide : (1:Nat)+1+1=3)
  have h₄ : (fun i => Semiterm.val (standardModel M) ![f,a,p,y,x] Empty.elim
      (![ (#4 : ClosedSemiterm ℒₒᵣ 5),#0] i)) = ![x,f] := by
    funext i; fin_cases i <;> rfl
  rw [h₁] at hp
  rw [h₂] at ha
  rw [h₃] at hf
  rw [h₄]
  have hA : a = ⟪y,p⟫ := pair_defined.iff.mp ((normalFormula_eval _ _).mp ha)
  have hF : f = allQ y p := by
    rw [(NativeLiteralMulAddGraph.graph_read f a 4 3).mp hf,hA,allQ]
  have hb := (NativeSentenceBounded.cell_eval x p).mp hp
  apply (NativeSentenceBounded.cell_eval x f).mpr
  rw [hF,Code.sub_allQ,if_neg (fun e => hn e.symm),hb]

private def crossSeed : Program :=
  let x := Program.fst .arg
  let y := Program.fst (.snd .arg)
  let p := Program.snd (.snd .arg)
  .call (binderFold 5) (.pair (.pair (.constant ⌜crossPA.get⌝)
    (.constant ⌜(∀' ∀' ∀' ∀' ∀' crossM : Sentence ℒₒᵣ)⌝))
    (five x y p (.pair y p) (.allQ y p)))

def crossState : Program :=
  let x := Program.fst .arg
  let y := Program.fst (.snd .arg)
  let p := Program.fst (.snd (.snd .arg))
  let d := Program.snd (.snd (.snd .arg))
  let yp := .pair y p
  let s₁ := .call mpState (.pair (.call crossSeed (.pair x yp)) (.call neqProof (.pair x y)))
  let s₂ := .call mpState (.pair s₁ d)
  let s₃ := .call mpState (.pair s₂ (.call NativeLiteralPairProof.pairProof yp))
  .call mpState (.pair s₃ (.call NativeLiteralMulAddGraph.mulAddProof
    (.pair yp (.pair (.constant 4) (.constant 3)))))

theorem crossState_primrec : Primrec (Native.run crossState) := Native.run_primrec _

private theorem crossLiteral (x y p : V) :
    ((⌜crossM⌝ : F V 5).subst ![SNum (allQ y p),SNum ⟪y,p⟫,SNum p,SNum y,SNum x]) =
      (neqF x y ➝ cellTargetF x p ➝ NativeLiteralPairProof.targetF y p ➝
       NativeLiteralMulAddGraph.targetF ⟪y,p⟫ 4 3 ➝ cellTargetF x (allQ y p)) := by
  simp [crossM,neqF,cellTargetF,NativeLiteralPairProof.targetF,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 5 0 :=
     ![SNum (allQ y p),SNum ⟪y,p⟫,SNum p,SNum y,SNum x]
  refine ⟨?_,?_,?_,?_⟩
  · exact subst_closed_slots NativeSentenceBounded.cell ![(#4 : ClosedSemiterm ℒₒᵣ 5),#2] w
      ![SNum x,SNum p] (by intro i; fin_cases i <;> simp [w])
  · exact subst_closed_slots PG ![(#1 : ClosedSemiterm ℒₒᵣ 5),#3,#2] w
       ![SNum ⟪y,p⟫,SNum y,SNum p] (by intro i; fin_cases i <;> simp [w])
  · unfold NativeLiteralMulAddGraph.targetF
    exact subst_closed_slots TG ![(#0 : ClosedSemiterm ℒₒᵣ 5),#1,fourStd,threeStd] w
      ![SNum (allQ y p),SNum ⟪y,p⟫,SNum (4:V),SNum (3:V)]
        (by intro i; fin_cases i
            · simp [w]
            · simp [w]
            · exact (tags_literal w).2
            · exact threeTag_literal w)
  · exact subst_closed_slots NativeSentenceBounded.cell ![(#4 : ClosedSemiterm ℒₒᵣ 5),#0] w
       ![SNum x,SNum (allQ y p)] (by intro i; fin_cases i <;> simp [w])

private theorem crossQuote :
    ((⌜(∀' ∀' ∀' ∀' ∀' crossM : Sentence ℒₒᵣ)⌝ : Nat):V) =
      (∀' ∀' ∀' ∀' ∀' (⌜crossM⌝ : F V 5)).val := by
  have h := FirstOrder.Sentence.coe_quote_eq_quote (V:=V)
    (∀' ∀' ∀' ∀' ∀' crossM : Sentence ℒₒᵣ)
  exact h.trans (by simp [FirstOrder.Sentence.quote_eq])

private theorem crossSeed_checked (x y p : V) :
    let s := crossSeed.eval ⟪x,y,p⟫
    Proof 0 (π₁ s) (π₂ s) ∧
      π₂ s = ((⌜crossM⌝ : F V 5).subst ![SNum (allQ y p),SNum ⟪y,p⟫,SNum p,SNum y,SNum x]).val := by
  have hD : Proof 0 ((⌜crossPA.get⌝ : Nat):V) (∀' ∀' ∀' ∀' ∀' (⌜crossM⌝ : F V 5)).val := by
    rw [proof_empty,←crossQuote,
      FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' ∀' ∀' crossM : Sentence ℒₒᵣ),
      coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
    exact proof_of_quote_proof (V:=V) crossPA.get
  have hP : Prefix 5 (∀' ∀' ∀' ∀' ∀' (⌜crossM⌝ : F V 5)).val :=
    .succ (.succ (.succ (.succ (.succ (.zero (⌜crossM⌝ : F V 5).isSemiformula.isUFormula)))))
  simp only [crossSeed,five,A,Program.eval_call,Program.eval_pair,Program.eval_constant,
    Program.eval_fst,Program.eval_snd,Program.eval_plus,Program.eval_one,Program.eval_zero,
    Program.eval_arg,pi₁_pair,pi₂_pair,←adjoin_def,crossQuote,allQCode_exact]
  exact ⟨binderFold_checked (0:V) 5 _ _ _ hP hD,binderFold_five_target _ _ _ _ _ _ _⟩

theorem crossState_checked (x y p d : V) (h : x≠y)
    (hp : Proof 0 d (cellTargetF x p).val) :
    Proof 0 (π₁ (crossState.eval ⟪x,y,p,d⟫)) (cellTargetF x (allQ y p)).val := by
  let a : F V 0 := neqF x y
  let b : F V 0 := cellTargetF x p
  let c : F V 0 := NativeLiteralPairProof.targetF y p
  let f : F V 0 := NativeLiteralMulAddGraph.targetF ⟪y,p⟫ 4 3
  let g : F V 0 := cellTargetF x (allQ y p)
  have hs := crossSeed_checked x y p
  dsimp only at hs
  have he : π₂ (crossSeed.eval ⟪x,y,p⟫) = (a ➝ b ➝ c ➝ f ➝ g).val :=
    hs.2.trans (congrArg (fun z : F V 0 => z.val) (crossLiteral x y p))
  have h₁ := checkedState (p:=a) (q:=b ➝ c ➝ f ➝ g) hs.1 he (neqProof_checked x y h)
  have h₂ := checkedNext (p:=b) (q:=c ➝ f ➝ g) h₁ hp
  have h₃ := checkedNext (p:=c) (q:=f ➝ g) h₂ (NativeLiteralPairProof.pairProof_checked y p)
  have hh := checkedNext (p:=f) (q:=g) h₃ (NativeLiteralMulAddGraph.mulAddProof_checked ⟪y,p⟫ 4 3)
  have EX : crossState.eval ⟪x,y,p,d⟫ = mpState.eval
      ⟪mpState.eval ⟪mpState.eval ⟪mpState.eval ⟪crossSeed.eval ⟪x,y,p⟫,neqProof.eval ⟪x,y⟫⟫,d⟫,
        NativeLiteralPairProof.pairProof.eval ⟪y,p⟫⟫,
          NativeLiteralMulAddGraph.mulAddProof.eval ⟪⟪y,p⟫,4,3⟫⟫ := by
    simp only [crossState,Program.eval_call,Program.eval_pair,Program.eval_fst,Program.eval_snd,
      Program.eval_arg,Program.eval_constant,pi₁_pair,pi₂_pair,Nat.cast_ofNat]
  rw [EX]
  exact hh.1

#print axioms crossState_checked
#print axioms crossState_primrec


private def completeRow : Program :=
  let k := Program.k
  let x := Program.par
  let p := Program.quot k (.constant 4)
  let r := Program.modulo k (.constant 4)
  let u := Program.fst p
  let v := Program.snd p
  let read (s : Program) := Program.fst (.entry Program.acc s)
  let a := .call fixedTermProof (.pair x u)
  let b := .call fixedTermProof (.pair x v)
  let eqnIn := .pair x (.pair u (.pair v (.pair a b)))
  let andIn := .pair x (.pair u (.pair v (.pair (read u) (read v))))
  .condEq r .zero (.call (ffState false) eqnIn)
    (.condEq r .one (.call negateState (.pair x (.pair p (read p))))
      (.condEq r (.constant 2) (.call (ffState true) andIn)
        (.condEq u x (.call boundState (.pair x v))
          (.call crossState (.pair x (.pair u (.pair v (read v))))))))

def completeState : Program := Program.byCode completeRow (.snd .arg) (.fst .arg)
def completeCellProof : Program := .fst completeState

theorem completeCellProof_primrec : Primrec (Native.run completeCellProof) := Native.run_primrec _

private theorem completeRow_eq (x f : V) :
    completeState.eval ⟪x,f⟫ = completeRow.eval ⟪f,⟪Program.tab completeRow f x,x⟫⟫ := by
  unfold completeState
  simp only [Program.eval_below,Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]

private theorem completeRow_read (x f p : V) (h : p<f) :
    (Program.tab completeRow f x).[p] = completeState.eval ⟪x,p⟫ := by
  rw [Program.tab_entry _ _ _ _ h,completeRow_eq]

private theorem completeState_eqn (x p q : V) :
    completeState.eval ⟪x,eqn p q⟫ =
      (ffState false).eval ⟪x,p,q,fixedTermProof.eval ⟪x,p⟫,fixedTermProof.eval ⟪x,q⟫⟫ := by
  rw [completeRow_eq]
  have hd : eqn p q / 4 = ⟪p,q⟫ := by simp [eqn]
  have hm : eqn p q % 4 = (0:V) := by simp [eqn]
  simp [completeRow,Program.k,Program.par,hd,hm]

private theorem completeState_neg (x p : V) :
    completeState.eval ⟪x,Code.neg p⟫ = negateState.eval ⟪x,p,π₁ (completeState.eval ⟪x,p⟫)⟫ := by
  have hlt : p < Code.neg p := by simpa [Code.neg] using tag_lt p 1 (by decide)
  have hread := completeRow_read x (Code.neg p) p hlt
  rw [completeRow_eq]
  generalize Program.tab completeRow (Code.neg p) x = H at hread ⊢
  have hd : Code.neg p / 4 = p := by simpa [Code.neg] using tag_div p 1 (by decide)
  have hm : Code.neg p % 4 = (1:V) := by simp [Code.neg]
  simp [completeRow,Program.k,Program.par,Program.acc,hd,hm,hread]

private theorem andChildren_lt (p q : V) : p < Code.and p q ∧ q < Code.and p q := by
  have hl : ⟪p,q⟫ < Code.and p q := by simpa [Code.and] using tag_lt ⟪p,q⟫ 2 (by decide)
  exact ⟨(le_pair_left _ _).trans_lt hl,(le_pair_right _ _).trans_lt hl⟩

private theorem completeState_and (x p q : V) :
    completeState.eval ⟪x,Code.and p q⟫ =
      (ffState true).eval ⟪x,p,q,π₁ (completeState.eval ⟪x,p⟫),π₁ (completeState.eval ⟪x,q⟫)⟫ := by
  have hs := andChildren_lt p q
  have h₁ := completeRow_read x (Code.and p q) p hs.1
  have h₂ := completeRow_read x (Code.and p q) q hs.2
  rw [completeRow_eq]
  generalize Program.tab completeRow (Code.and p q) x = H at h₁ h₂ ⊢
  have hd : Code.and p q / 4 = ⟪p,q⟫ := by simpa [Code.and] using tag_div ⟪p,q⟫ 2 (by decide)
  have hm : Code.and p q % 4 = (2:V) := by simpa [Code.and] using tag_mod ⟪p,q⟫ 2 (by decide)
  simp [completeRow,Program.k,Program.par,Program.acc,hd,hm,h₁,h₂]

private theorem allChild_lt (v p : V) : p < allQ v p := by
  have hl : ⟪v,p⟫ < allQ v p := by simpa [allQ] using tag_lt ⟪v,p⟫ 3 (by decide)
  exact (le_pair_right _ _).trans_lt hl

private theorem completeState_all (x y p : V) :
    completeState.eval ⟪x,allQ y p⟫ =
      if y=x then boundState.eval ⟪x,p⟫
      else crossState.eval ⟪x,y,p,π₁ (completeState.eval ⟪x,p⟫)⟫ := by
  have hr := completeRow_read x (allQ y p) p (allChild_lt y p)
  rw [completeRow_eq]
  generalize Program.tab completeRow (allQ y p) x = H at hr ⊢
  have hd : allQ y p / 4 = ⟪y,p⟫ := by simpa [allQ] using tag_div ⟪y,p⟫ 3 (by decide)
  have hm : allQ y p % 4 = (3:V) := by simpa [allQ] using tag_mod ⟪y,p⟫ 3 (by decide)
  by_cases hy : y = x
  · subst y
    simp [completeRow,Program.k,Program.par,hd,hm]
  · simp [completeRow,Program.k,Program.par,Program.acc,hd,hm,hy,hr]

private theorem cancel_ff (conj : Bool) {a b c d : V} (h : ffOp conj a b = ffOp conj c d) :
    a=c ∧ b=d := by
  rw [ffOp_affine,ffOp_affine] at h
  have h₄ : (4:V) ≠ 0 := by exact_mod_cast (by decide : (4:Nat) ≠ 0)
  have hp := (mul_left_inj' h₄).mp (add_right_cancel h)
  exact ⟨by simpa only [pi₁_pair] using congrArg (fun z => π₁ z) hp,
    by simpa only [pi₂_pair] using congrArg (fun z => π₂ z) hp⟩

private theorem cancel_neg {a b : V} (h : Code.neg a = Code.neg b) : a=b := by
  have h₄ : (4:V) ≠ 0 := by exact_mod_cast (by decide : (4:Nat) ≠ 0)
  exact (mul_left_inj' h₄).mp (add_right_cancel h)

private theorem cancel_all (y : V) {a b : V} (h : allQ y a = allQ y b) : a=b := by
  have h₄ : (4:V) ≠ 0 := by exact_mod_cast (by decide : (4:Nat) ≠ 0)
  have hp := (mul_left_inj' h₄).mp (add_right_cancel h)
  simpa only [pi₂_pair] using congrArg (fun z => π₂ z) hp

/-- All arithmetic fixed replacements, with arbitrary internally coded
old formulas and no standard-depth or layout restriction. -/
theorem completeCell_checked (x f : V) (h : replace x 0 f = f) :
    Proof 0 (completeCellProof.eval ⟪x,f⟫) (cellTargetF x f).val := by
  suffices H : ∀ u : V, replace x 0 u = u →
      (𝗣𝗔 : ArithmeticTheory).Proof (completeCellProof.eval ⟪x,u⟫) (cellTargetProgram.eval ⟪x,u⟫) by
    have hh := H f h
    rw [cellTarget_exact] at hh
    exact (proof_empty _ _).mpr hh
  apply paStrong
  · haveI : FirstOrder.Language.DefinableRel ℒₒᵣ
       ((𝗣𝗔 : ArithmeticTheory).Proof (V:=V)) := fromSigma
    unfold Code.replace
    arith_def
  intro u ih he
  rw [cellTarget_exact,←proof_empty]
  change Proof 0 (π₁ (completeState.eval ⟪x,u⟫)) (cellTargetF x u).val
  rcases formulaCases u with ⟨p,q,rfl⟩ | ⟨p,rfl⟩ | ⟨p,q,rfl⟩ | ⟨y,p,rfl⟩
  · rw [completeState_eqn]
    have hE : ffOp false (replaceTerm x 0 p) (replaceTerm x 0 q) = ffOp false p q := by
      rw [sub_eqn] at he
      exact he
    have hf := cancel_ff false hE
    exact eqnState_checked x p q _ _ (fixedTermProof_checked x p hf.1) (fixedTermProof_checked x q hf.2)
  · rw [completeState_neg]
    rw [Code.sub_neg] at he
    have hf := cancel_neg he
    have hlt : p < Code.neg p := by simpa [Code.neg] using tag_lt p 1 (by decide)
    have hh := ih p hlt hf
    rw [cellTarget_exact] at hh
    have hi : Proof 0 (π₁ (completeState.eval ⟪x,p⟫)) (cellTargetF x p).val := (proof_empty _ _).mpr hh
    exact (negateState_checked x p _ hi).1
  · rw [completeState_and]
    have hE : ffOp true (replace x 0 p) (replace x 0 q) = ffOp true p q := by
      rw [sub_and] at he
      exact he
    have hF := cancel_ff true hE
    have hlt := andChildren_lt p q
    have hp := ih p hlt.1 hF.1
    have hq := ih q hlt.2 hF.2
    rw [cellTarget_exact] at hp hq
    exact andState_checked x p q _ _ ((proof_empty _ _).mpr hp) ((proof_empty _ _).mpr hq)
  · rw [completeState_all]
    by_cases hy : y=x
    · subst y
      rw [if_pos rfl]
      exact (boundState_checked x p).1
    · rw [if_neg hy]
      rw [Code.sub_allQ,if_neg hy] at he
      have hp := ih p (allChild_lt y p) (cancel_all y he)
      rw [cellTarget_exact] at hp
      exact crossState_checked x y p _ (fun e => hy e.symm) ((proof_empty _ _).mpr hp)

#print axioms completeCellProof_primrec
#print axioms completeCell_checked


def absoluteSentProof : Program := NativeSentenceProofFold.sentProof completeCellProof
def absoluteSentTarget : Program := NativeSentenceProofFold.sentTarget completeCellProof

theorem absoluteSentProof_primrec : Primrec (Native.run absoluteSentProof) := Native.run_primrec _

theorem absoluteSent_checked (f : V) (h : Code.Sent f) :
    Proof 0 (absoluteSentProof.eval f) (NativeSentenceProofFold.sentF f).val ∧
      absoluteSentTarget.eval f = (NativeSentenceProofFold.sentF f).val := by
  have hs := NativeSentenceProofFold.sentProof_checked completeCellProof f
    (fun x _ => completeCell_checked x f (h x 0))
  exact hs

def absoluteSentVerification : Sentence ℒₒᵣ :=
  “∀ f, !(normalFormula sentenceDef) f →
    ∃ d t, !absoluteSentProof.graph d f ∧ !absoluteSentTarget.graph t f ∧
      !((𝗣𝗔 : ArithmeticTheory).proof).sigma d t”

theorem paVerifiesAbsoluteSent : (𝗣𝗔 : ArithmeticTheory) ⊢ absoluteSentVerification := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have he (f : M) (hf : Code.Sent f) :
      (𝗣𝗔 : ArithmeticTheory).Proof (absoluteSentProof.eval f) (absoluteSentTarget.eval f) := by
    have h := absoluteSent_checked f hf
    rw [h.2]
    exact (proof_empty _ _).mp h.1
  simpa [absoluteSentVerification,models_iff,normalFormula_eval,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using he

#print axioms absoluteSentProof_primrec
#print axioms absoluteSent_checked
#print axioms paVerifiesAbsoluteSent

end
end PropSnd.NumeralRule.NativeReplaceFormula