import PropSnd.NumeralRule.NativeLiteralAdjoinProof
import PropSnd.NumeralRule.NativeSixBinderSpecialize

namespace PropSnd.NumeralRule.NativeLiteralConcatProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeProofNumeralSpecialize FinitePAProof NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def graph : Semisentence ℒₒᵣ 3 := normalFormula concatDef.val

local notation "AG" => NativeLiteralAdjoinProof.graph

private theorem graph_eval (z a b : V) :
    Semiformula.Evalbm V ![z,a,b] graph ↔ z = concat a b :=
  (normalFormula_eval _ _).trans concat_defined.iff

private theorem AE (z a b : V) :
    Semiformula.Evalbm V ![z,a,b] AG ↔ z = a ∷ b :=
  (normalFormula_eval _ _).trans adjoin_defined.iff

private def baseFor (g : Semisentence ℒₒᵣ 3) : Semisentence ℒₒᵣ 3 :=
  “!AG #0 #1 0 → !g #0 0 #1”
private def base : Semisentence ℒₒᵣ 3 := baseFor graph

-- x, t, z, s, u, r are the bound values from outermost to innermost.
private def stepFor (g : Semisentence ℒₒᵣ 3) : Semisentence ℒₒᵣ 6 :=
  “!AG #2 #5 #4 → !g #1 #4 #3 → !AG #0 #5 #1 → !g #0 #2 #3”
private def step : Semisentence ℒₒᵣ 6 := stepFor graph

private theorem base_PA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' base) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [base,baseFor,models_iff]
  intro t z r h
  have he := (AE r z 0).mp h
  have hv : (fun i => FirstOrder.Semiterm.val (standardModel M) ![r,z,t] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 3), ↑(0:Nat), #1] i)) = ![r,0,z] := by
    funext i; fin_cases i <;> simp [standardModel]
  rw [hv]
  apply (graph_eval r 0 z).mpr
  simpa using he

private theorem step_PA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' ∀' ∀' ∀' step) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [step,stepFor,models_iff]
  intro x t z s u r hs hu hr
  have h₁ := (AE s x t).mp hs
  have hv₁ : (fun i => FirstOrder.Semiterm.val (standardModel M) ![r,u,s,z,t,x] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 6), #4, #3] i)) = ![u,t,z] := by
    funext i; fin_cases i <;> rfl
  rw [hv₁] at hu
  have h₂ := (graph_eval u t z).mp hu
  have h₃ := (AE r x u).mp hr
  have hv₂ : (fun i => FirstOrder.Semiterm.val (standardModel M) ![r,u,s,z,t,x] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 6), #2, #3] i)) = ![r,s,z] := by
    funext i; fin_cases i <;> rfl
  rw [hv₂]
  apply (graph_eval r s z).mpr
  rw [h₁,concat_adjoin,←h₂]
  exact h₃

private def A (h t : Program) : Program := .plus (.pair h t) .one
private def arr (xs : List Program) : Program := xs.foldr A .zero
private def B (n : Nat) (φ : Sentence ℒₒᵣ) (d : (𝗣𝗔 : ArithmeticTheory) ⊢ φ)
    (xs : List Program) : Program :=
  .call (binderFold n) (.pair (.pair (.constant ⌜d.get⌝) (.constant ⌜φ⌝)) (arr xs))

private def MP (s d : Program) : Program := .call mpState (.pair s d)

private def baseSeed : Program := B 3 _ base_PA [.zero,.arg,A .arg .zero]

private def baseCode : Program :=
  MP baseSeed (.call NativeLiteralAdjoinProof.adjoinProof (.pair .arg .zero))

private def liftedCode : Program :=
  let x := Program.fst .arg
  let t := Program.fst (.snd .arg)
  let z := Program.snd (.snd .arg)
  let s := A x t
  let u := Program.snoc t z
  let r := A x u
  B 6 _ step_PA [x,t,z,s,u,r]

private def row : Program :=
  let x := Program.fst (.minus Program.k .one)
  let t := Program.snd (.minus Program.k .one)
  let z := Program.par
  let u := Program.snoc t z
  let q₀ := .call liftedCode (.pair x (.pair t z))
  let q₁ := MP q₀ (.call NativeLiteralAdjoinProof.adjoinProof (.pair x t))
  let q₂ := MP q₁ (.fst (.entry Program.acc t))
  let q₃ := MP q₂ (.call NativeLiteralAdjoinProof.adjoinProof (.pair x u))
  .condEq Program.k .zero (.call baseCode z) q₃

/-- Native checked-proof state of the literal closed concat graph, input ⟪s,z⟫. -/
def concatState : Program := Program.byCode row (.fst .arg) (.snd .arg)
def concatProof : Program := .fst concatState
def concatTarget : Program := .snd concatState

def targetF (s z : V) : F V 0 :=
  (⌜graph⌝ : F V 3).subst ![SNum (concat s z), SNum s,SNum z]

theorem concatProof_primrec : Primrec (Native.run concatProof) := Native.run_primrec _

private theorem row_eq (s z : V) :
    concatState.eval ⟪s,z⟫ = row.eval ⟪s, ⟪Program.tab row s z,z⟫⟫ := by
  unfold concatState
  simp only [Program.eval_below,Program.eval_fst,Program.eval_snd,Program.eval_arg,pi₁_pair,pi₂_pair]

private theorem previous (s t z : V) (h : t < s) :
    (Program.tab row s z).[t] = concatState.eval ⟪t,z⟫ := by
  rw [Program.tab_entry _ _ _ _ h,row_eq]

private theorem zeroState (z : V) : concatState.eval ⟪0,z⟫ = baseCode.eval z := by
  rw [row_eq]
  simp [row,Program.k,Program.par]

private theorem adjoinState_eq (x t z : V) :
    concatState.eval ⟪x∷t,z⟫ =
      mpState.eval ⟪mpState.eval ⟪mpState.eval ⟪liftedCode.eval ⟪x,t,z⟫,
        NativeLiteralAdjoinProof.adjoinProof.eval ⟪x,t⟫⟫,π₁ (concatState.eval ⟪t,z⟫)⟫,
        NativeLiteralAdjoinProof.adjoinProof.eval ⟪x,concat t z⟫⟫ := by
  have hh := previous (x∷t) t z (lt_adjoin' x t)
  rw [row_eq]
  generalize Program.tab row (x∷t) z = H at hh ⊢
  simp [row,MP,Program.k,Program.par,Program.acc,adjoin_def,hh]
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


private theorem seedProof {f : Sentence ℒₒᵣ} (d : (𝗣𝗔 : ArithmeticTheory) ⊢ f) :
   Proof 0 ((⌜d.get⌝ : Nat):V) ((⌜f⌝ : Nat):V) := by
  rw [proof_empty]
  have h : ((⌜f⌝ : Nat) : V) = (⌜f⌝ : V) := FirstOrder.Sentence.coe_quote_eq_quote (V:=V) f
  rw [h,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
  exact proof_of_quote_proof (V:=V) d.get

private theorem base_quote :
    ((⌜(∀' ∀' ∀' base : Sentence ℒₒᵣ)⌝ : Nat):V) = (∀' ∀' ∀' (⌜base⌝ : F V 3)).val := by
  have h := FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' base : Sentence ℒₒᵣ)
  exact h.trans (by simp [FirstOrder.Sentence.quote_eq])

private theorem base_seed (z : V) :
    let s := (binderFold 3).eval
      ⟪⟪((⌜base_PA.get⌝ : Nat):V),((⌜(∀' ∀' ∀' base : Sentence ℒₒᵣ)⌝ : Nat):V)⟫,?[0,z,z∷0]⟫
    Proof 0 (π₁ s) (π₂ s) ∧ π₂ s = ((⌜base⌝ : F V 3).subst ![SNum (z∷0),SNum (z),SNum (0)]).val := by
  have hp : Prefix 3 (∀' ∀' ∀' (⌜base⌝ : F V 3)).val := .succ (.succ (.succ (.zero (⌜base⌝ : F V 3).isSemiformula.isUFormula)))
  have hd := seedProof (V:=V) base_PA
  rw [base_quote] at hd
  dsimp only
  rw [base_quote]
  exact ⟨binderFold_checked (0:V) 3 _ _ _ hp hd, binderFold_three_target _ _ _ _ _⟩

private theorem step_quote :
    ((⌜(∀' ∀' ∀' ∀' ∀' ∀' step : Sentence ℒₒᵣ)⌝ : Nat):V) = (∀' ∀' ∀' ∀' ∀' ∀' (⌜step⌝ : F V 6)).val := by
  have h := FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' ∀' ∀' ∀' step : Sentence ℒₒᵣ)
  exact h.trans (by simp [FirstOrder.Sentence.quote_eq])

private theorem step_seed (x t z : V) :
    let s := (binderFold 6).eval
      ⟪⟪((⌜step_PA.get⌝ : Nat):V),((⌜(∀' ∀' ∀' ∀' ∀' ∀' step : Sentence ℒₒᵣ)⌝ : Nat):V)⟫,?[x,t,z,x∷t,concat t z,x∷concat t z]⟫
    Proof 0 (π₁ s) (π₂ s) ∧ π₂ s = ((⌜step⌝ : F V 6).subst ![SNum (x∷concat t z),SNum (concat t z),SNum (x∷t),SNum (z),SNum (t),SNum (x)]).val := by
  have hp : Prefix 6 (∀' ∀' ∀' ∀' ∀' ∀' (⌜step⌝ : F V 6)).val := .succ (.succ (.succ (.succ (.succ (.succ (.zero (⌜step⌝ : F V 6).isSemiformula.isUFormula))))))
  have hd := seedProof (V:=V) step_PA
  rw [step_quote] at hd
  dsimp only
  rw [step_quote]
  exact ⟨binderFold_checked (0:V) 6 _ _ _ hp hd, binderFold_six_target _ _ _ _ _ _ _ _⟩

private theorem zero_literal : (⌜(#0 : SyntacticSemiterm ℒₒᵣ 1)⌝ :
    Bootstrapping.Semiterm V ℒₒᵣ 1).val = ^#(0:V) := rfl

private theorem zeroSemiterm :
    (𝕹 (0:V) : Bootstrapping.Semiterm V ℒₒᵣ 0) = SNum (0:V) := by
  apply Bootstrapping.Semiterm.ext
  simp [SNum,PropSnd.Definability.successorNumeral_zero]

private theorem base_literal_for (g : Semisentence ℒₒᵣ 3) (z : V) :
    ((⌜baseFor g⌝ : F V 3).subst ![SNum (z∷0),SNum z,SNum (0:V)]) =
       (NativeLiteralAdjoinProof.targetF z 0 ➝ ((⌜g⌝ : F V 3).subst ![SNum (z∷0),SNum (0:V),SNum z])) := by
  simp [baseFor,NativeLiteralAdjoinProof.targetF,Semiformula.imp_def]
  constructor
  · exact subst_quote_slots AG (![ #0,#1,↑(0:Nat)] : Fin 3 → SyntacticSemiterm ℒₒᵣ 3)
      ![SNum (z∷0),SNum z,SNum (0:V)] ![SNum (z∷0),SNum z,SNum (0:V)]
      (by intro j; fin_cases j <;> simp [zeroSemiterm])
  · exact subst_closed_slots g (![ #0,↑(0:Nat),#1] : Fin 3 → ClosedSemiterm ℒₒᵣ 3)
      ![SNum (z∷0),SNum z,SNum (0:V)] ![SNum (z∷0),SNum (0:V),SNum z]
      (by intro j; fin_cases j <;> simp [zeroSemiterm])

private theorem step_literal_for (g : Semisentence ℒₒᵣ 3) (x t z : V) :
    ((⌜stepFor g⌝ : F V 6).subst ![SNum (x∷concat t z),SNum (concat t z),SNum (x∷t),SNum z,SNum t,SNum x]) =
       (NativeLiteralAdjoinProof.targetF x t ➝ ((⌜g⌝ : F V 3).subst ![SNum (concat t z),SNum t,SNum z]) ➝
        NativeLiteralAdjoinProof.targetF x (concat t z) ➝ ((⌜g⌝ : F V 3).subst ![SNum (x∷concat t z),SNum (x∷t),SNum z])) := by
  simp [stepFor,NativeLiteralAdjoinProof.targetF,Semiformula.imp_def]
  let w : Bootstrapping.SemitermVec V ℒₒᵣ 6 0 :=
    ![SNum (x∷concat t z),SNum (concat t z),SNum (x∷t),SNum z,SNum t,SNum x]
  refine ⟨?_,?_,?_,?_⟩
  · exact subst_quote_slots AG (![ #2,#5,#4] : Fin 3 → SyntacticSemiterm ℒₒᵣ 6)
      w ![SNum (x∷t),SNum x,SNum t] (by intro j; fin_cases j <;> simp [w])
  · exact subst_closed_slots g (![ #1,#4,#3] : Fin 3 → ClosedSemiterm ℒₒᵣ 6)
      w ![SNum (concat t z),SNum t,SNum z] (by intro j; fin_cases j <;> simp [w])
  · exact subst_quote_slots AG (![ #0,#5,#1] : Fin 3 → SyntacticSemiterm ℒₒᵣ 6)
      w ![SNum (x∷concat t z),SNum x,SNum (concat t z)] (by intro j; fin_cases j <;> simp [w])
  · exact subst_closed_slots g (![ #0,#2,#3] : Fin 3 → ClosedSemiterm ℒₒᵣ 6)
      w ![SNum (x∷concat t z),SNum (x∷t),SNum z] (by intro j; fin_cases j <;> simp [w])


private theorem baseSeed_eval (z : V) :
    baseSeed.eval z = (binderFold 3).eval
      ⟪⟪((⌜base_PA.get⌝ : Nat):V),((⌜(∀' ∀' ∀' base : Sentence ℒₒᵣ)⌝ : Nat):V)⟫,?[0,z,z∷0]⟫ := by
  simp only [baseSeed,B,arr,List.foldr_cons,List.foldr_nil,A,Program.eval_zero,
    Program.eval_one,Program.eval_plus,Program.eval_pair,Program.eval_call,Program.eval_arg,
    Program.eval_constant,←adjoin_def]

private theorem liftedCode_eval (x t z : V) :
    liftedCode.eval ⟪x,t,z⟫ = (binderFold 6).eval
      ⟪⟪((⌜step_PA.get⌝ : Nat):V),((⌜(∀' ∀' ∀' ∀' ∀' ∀' step : Sentence ℒₒᵣ)⌝ : Nat):V)⟫,
        ?[x,t,z,x∷t,concat t z,x∷concat t z]⟫ := by
  simp only [liftedCode,B,arr,List.foldr_cons,List.foldr_nil,A,Program.eval_zero,Program.eval_one,
    Program.eval_plus,Program.eval_pair,Program.eval_call,Program.eval_arg,Program.eval_constant,
    Program.eval_snoc,Program.eval_fst,Program.eval_snd,pi₁_pair,pi₂_pair,←adjoin_def]
  
private theorem zero_checked (z : V) :
    Proof 0 (π₁ (concatState.eval ⟪0,z⟫)) (targetF 0 z).val ∧
      π₂ (concatState.eval ⟪0,z⟫) = (targetF 0 z).val := by
  rw [zeroState]
  have hb := baseSeed_eval z
  let d : V := baseSeed.eval z
  let p : F V 0 := NativeLiteralAdjoinProof.targetF z 0
  let q : F V 0 := targetF 0 z
  have h : Proof 0 (π₁ d) (π₂ d) ∧
      π₂ d = ((⌜base⌝ : F V 3).subst ![SNum (z∷0),SNum z,SNum (0:V)]).val := by
    change Proof 0 (π₁ (baseSeed.eval z)) (π₂ (baseSeed.eval z)) ∧
      π₂ (baseSeed.eval z) = ((⌜base⌝ : F V 3).subst ![SNum (z∷0),SNum z,SNum (0:V)]).val
    rw [hb]
    exact base_seed z
  have hx : ((⌜base⌝ : F V 3).subst ![SNum (z∷0),SNum z,SNum (0:V)]) = (p ➝ q) :=
    by simpa only [base,p,q,targetF,concat_nil] using base_literal_for graph z
  have hm := useMP_checked (p:=p) (q:=q) h.1 (h.2.trans (congrArg (fun f : F V 0 => f.val) hx))
    (NativeLiteralAdjoinProof.adjoinProof_checked z 0)
  have hcode : baseCode.eval z = mpState.eval ⟪d, NativeLiteralAdjoinProof.adjoinProof.eval ⟪z,0⟫⟫ := by
    simp only [baseCode,MP,Program.eval_call,Program.eval_pair,Program.eval_arg,Program.eval_zero,d]
  rw [hcode]
  exact hm

private theorem step_checked (x t z : V)
    (ih : Proof 0 (π₁ (concatState.eval ⟪t,z⟫)) (targetF t z).val) :
    Proof 0 (π₁ (concatState.eval ⟪x∷t,z⟫)) (targetF (x∷t) z).val ∧
      π₂ (concatState.eval ⟪x∷t,z⟫) = (targetF (x∷t) z).val := by
  rw [adjoinState_eq]
  let d : V := liftedCode.eval ⟪x,t,z⟫
  let p : F V 0 := NativeLiteralAdjoinProof.targetF x t
  let q : F V 0 := targetF t z
  let r : F V 0 := NativeLiteralAdjoinProof.targetF x (concat t z)
  let f : F V 0 := targetF (x∷t) z
  let v : Bootstrapping.SemitermVec V ℒₒᵣ 6 0 :=
    ![SNum (x∷concat t z),SNum (concat t z),SNum (x∷t),SNum z,SNum t,SNum x]
  have h : Proof 0 (π₁ d) (π₂ d) ∧ π₂ d = ((⌜step⌝ : F V 6).subst v).val := by
    dsimp only [d,v]
    rw [liftedCode_eval]
    exact step_seed x t z
  have hx : ((⌜step⌝ : F V 6).subst v) = (p ➝ q ➝ r ➝ f) :=
    by simpa only [step,v,p,q,r,f,targetF,concat_adjoin] using step_literal_for graph x t z
  have h₁ := useMP_checked (p:=p) (q:=q ➝ r ➝ f) h.1
    (h.2.trans (congrArg (fun φ : F V 0 => φ.val) hx))
    (NativeLiteralAdjoinProof.adjoinProof_checked x t)
  have h₂ := useMP_next (p:=q) (q:=r ➝ f) h₁ ih
  exact useMP_next (p:=r) (q:=f) h₂
    (NativeLiteralAdjoinProof.adjoinProof_checked x (concat t z))

private def targetProgram : Program :=
  let s := Program.fst .arg
  let z := Program.snd .arg
  let f : Sentence ℒₒᵣ := ∀' ∀' ∀' graph
  .snd (.call (binderFold 3) (.pair (.pair .zero (.constant ⌜f⌝))
    (arr [z,s,.snoc s z])))

private theorem targetProgram_exact (s z : V) :
    targetProgram.eval ⟪s,z⟫ = (targetF s z).val := by
  have h : ((⌜(∀' ∀' ∀' graph : Sentence ℒₒᵣ)⌝ : Nat):V) =
      (∀' ∀' ∀' (⌜graph⌝ : F V 3)).val :=
    (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' graph : Sentence ℒₒᵣ)).trans
      (by simp [FirstOrder.Sentence.quote_eq])
  simp only [targetProgram,arr,List.foldr_cons,List.foldr_nil,A,Program.eval_zero,Program.eval_one,
    Program.eval_plus,Program.eval_pair,Program.eval_call,Program.eval_arg,Program.eval_constant,
    Program.eval_snoc,Program.eval_fst,Program.eval_snd,pi₁_pair,pi₂_pair,←adjoin_def,h]
  exact binderFold_three_target _ _ _ _ _

private theorem complete (s z : V) :
    Proof 0 (concatProof.eval ⟪s,z⟫) (targetF s z).val ∧
      concatTarget.eval ⟪s,z⟫ = (targetF s z).val := by
  suffices h : ∀ b : V, ∀ s < b,
      (𝗣𝗔 : ArithmeticTheory).Proof (concatProof.eval ⟪s,z⟫) (targetProgram.eval ⟪s,z⟫) ∧
      concatTarget.eval ⟪s,z⟫ = targetProgram.eval ⟪s,z⟫ by
    have hh := h (s+1) s (lt_add_one s)
    rw [targetProgram_exact] at hh
    exact ⟨(proof_empty _ _).mpr hh.1, hh.2⟩
  apply paInd
  · haveI : FirstOrder.Language.DefinableRel ℒₒᵣ
       ((𝗣𝗔 : ArithmeticTheory).Proof (V:=V)) := fromSigma
    arith_def
  · intro s hs
    exact (not_lt_of_ge (zero_le s) hs).elim
  · intro b ih s hs
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hs) with lt | rfl
    · exact ih _ lt
    rw [targetProgram_exact]
    rcases adjoin_cases s with rfl | ⟨x,t,rfl⟩
    · exact ⟨(proof_empty _ _).mp (zero_checked z).1,(zero_checked z).2⟩
    · have hh := ih t (lt_adjoin' x t)
      rw [targetProgram_exact] at hh
      have ht : Proof 0 (π₁ (concatState.eval ⟪t,z⟫)) (targetF t z).val :=
        (proof_empty _ _).mpr hh.1
      exact ⟨(proof_empty _ _).mp (step_checked x t z ht).1,(step_checked x t z ht).2⟩

theorem concatProof_checked (s z : V) :
    Proof 0 (concatProof.eval ⟪s,z⟫) (targetF s z).val := (complete s z).1

theorem concatTarget_exact (s z : V) :
    concatTarget.eval ⟪s,z⟫ = (targetF s z).val := (complete s z).2

#print axioms concatProof_primrec
#print axioms concatProof_checked
#print axioms concatTarget_exact

end
end PropSnd.NumeralRule.NativeLiteralConcatProof