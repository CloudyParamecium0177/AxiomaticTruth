import PropSnd.NumeralRule.NativeSentenceBounded
import PropSnd.NumeralRule.NativeLiteralAddProof
import PropSnd.NumeralRule.NativeMPState

namespace PropSnd.NumeralRule.NativeSentenceProofFold
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeProofNumeralSpecialize FinitePAProof NativeFixedNormalize
open NativeSentenceBounded
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

private def initM : Semisentence ℒₒᵣ 3 := “!scan 0 #0”
private def stepM : Semisentence ℒₒᵣ 3 :=
  “!scan #2 #1 → !cell #2 #1 → #2+(0+1)=#0 → !scan #0 #1”
private def closeM : Semisentence ℒₒᵣ 3 :=
  “!scan #0 #0 → !(normalFormula sentenceDef) #0”


private theorem initPA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' initM) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [initM,models_iff]
  intro a b f
  have henv : (fun i => Semiterm.val (standardModel M) ![f,b,a] Empty.elim
      (![(↑(0:Nat) : ClosedSemiterm ℒₒᵣ 3),#0] i)) = ![0,f] := by
    funext i; fin_cases i <;> simp [standardModel]
  rw [henv]
  exact (scan_eval _ _).mpr (fun x hx => (not_lt_of_ge (zero_le x) hx).elim)

private theorem stepPA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' stepM) := paScanNext

private theorem closePA : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' closeM) := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [closeM,models_iff,normalFormula_eval]
  intro a b f h
  have henv : (fun i => Semiterm.val (standardModel M) ![f,b,a] Empty.elim
      (![(#0 : ClosedSemiterm ℒₒᵣ 3),#0] i)) = ![f,f] := by
    funext i; fin_cases i <;> rfl
  rw [henv] at h
  exact (bounded_sent f).mp ((scan_eval f f).mp h)

private def oneSeed (p : Semisentence ℒₒᵣ 3) (d : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' p)) : Program :=
  .call (binderFold 3) (.pair (.pair (.constant ⌜d.get⌝) (.constant ⌜(∀' ∀' ∀' p : Sentence ℒₒᵣ)⌝)) .arg)

private def A (a b : Program) : Program := .plus (.pair a b) .one
private def triple (a b c : Program) : Program := A a (A b (A c .zero))
private def MP (s d : Program) : Program := .call mpState (.pair s d)

private def initP : Program := .call (oneSeed initM initPA) (triple .zero .zero .arg)
private def closeP : Program := .call (oneSeed closeM closePA) (triple .zero .zero .arg)

private def stepP : Program :=
  let k := Program.fst .arg
  let f := Program.snd .arg
  .call (oneSeed stepM stepPA) (triple k f (.plus k .one))

private def row (cellP : Program) : Program :=
  let k := Program.k
  let f := Program.par
  let sk := Program.acc
  let s := .call stepP (.pair k f)
  let d := .call cellP (.pair k f)
  let a := .call NativeLiteralAddProof.addProof (.pair .one k)
  MP (MP (MP s (.fst sk)) d) a

/-- Input ⟪n,f⟫. At each internal index x reads the proof code returned by
cellP on ⟪x,f⟫ and extends the certified scan by one genuine native PA step. -/
def scanState (cellP : Program) : Program := .recN initP (row cellP)

/-- Input f. The final state targets the exact original normalized sentenceDef
instance; caller supplies the arbitrary-code replacement graph producer. -/
def sentState (cellP : Program) : Program :=
  MP (.call closeP .arg) (.fst (.call (scanState cellP) (.pair .arg .arg)))

def sentProof (cellP : Program) : Program := .fst (sentState cellP)
def sentTarget (cellP : Program) : Program := .snd (sentState cellP)

theorem sentProof_primrec (cellP : Program) : Primrec (Native.run (sentProof cellP)) := Native.run_primrec _

private def literalF (p : Semisentence ℒₒᵣ 2) (n f : V) : F V 0 :=
  (⌜p⌝ : F V 2).subst ![SNum n,SNum f]

def scanF (n f : V) : F V 0 := literalF scan n f
def cellF (n f : V) : F V 0 := literalF cell n f
def sentF (f : V) : F V 0 := (⌜normalFormula sentenceDef⌝ : F V 1).subst ![SNum f]
private def addF (n : V) : F V 0 := SNum n + SNum (1:V) ≐ SNum (n+1)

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



private theorem quotation (p : Semisentence ℒₒᵣ 3) :
    ((⌜(∀' ∀' ∀' p : Sentence ℒₒᵣ)⌝ : Nat):V) = (∀' ∀' ∀' (⌜p⌝ : F V 3)).val := by
  have h := FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' p : Sentence ℒₒᵣ)
  exact h.trans (by simp [FirstOrder.Sentence.quote_eq])

private theorem seeded (p : Semisentence ℒₒᵣ 3)
    (d : (𝗣𝗔 : ArithmeticTheory) ⊢ (∀' ∀' ∀' p)) (a b c : V) :
    let s := (oneSeed p d).eval (?[a,b,c]:V)
    Proof 0 (π₁ s) (π₂ s) ∧ π₂ s = ((⌜p⌝ : F V 3).subst ![SNum c,SNum b,SNum a]).val := by
  have hp : Prefix 3 (∀' ∀' ∀' (⌜p⌝ : F V 3)).val :=
    .succ (.succ (.succ (.zero (⌜p⌝ : F V 3).isSemiformula.isUFormula)))
  have hd : Proof 0 ((⌜d.get⌝ : Nat):V) (∀' ∀' ∀' (⌜p⌝ : F V 3)).val := by
    rw [proof_empty,←quotation p]
    have he := FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' p : Sentence ℒₒᵣ)
    rw [he,coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ)]
    exact proof_of_quote_proof (V:=V) d.get
  simp only [oneSeed,Program.eval_call,Program.eval_pair,Program.eval_constant,Program.eval_arg,quotation]
  exact ⟨binderFold_checked (0:V) 3 _ _ _ hp hd,binderFold_three_target _ _ _ _ _⟩

private theorem zeroSemiterm :
    (𝕹 (0:V) : Bootstrapping.Semiterm V ℒₒᵣ 0) = SNum (0:V) := by
  apply Bootstrapping.Semiterm.ext
  simp [SNum,PropSnd.Definability.successorNumeral_zero]

private theorem oneSemiterm :
    (𝕹 (0:V) + 𝕹 (1:V) : Bootstrapping.Semiterm V ℒₒᵣ 0) = SNum (1:V) := by
  apply Bootstrapping.Semiterm.ext
  simp [SNum]
  calc
    _ = PropSnd.Definability.successorNumeral ((0:V)+1) := by
      rw [PropSnd.Definability.successorNumeral_succ,PropSnd.Definability.successorNumeral_zero]
    _ = _ := by rw [zero_add]

private theorem init_literal (f : V) :
    ((⌜initM⌝ : F V 3).subst ![SNum f,SNum (0:V),SNum 0]) = scanF 0 f := by
  unfold initM scanF literalF
  exact subst_closed_slots scan (![(↑(0:Nat) : ClosedSemiterm ℒₒᵣ 3),#0])
    ![SNum f,SNum (0:V),SNum 0] ![SNum (0:V),SNum f]
    (by intro i; fin_cases i <;> simp [zeroSemiterm])

private theorem close_literal (f : V) :
    ((⌜closeM⌝ : F V 3).subst ![SNum f,SNum (0:V),SNum 0]) = (scanF f f ➝ sentF f) := by
  simp [closeM,scanF,literalF,sentF,Semiformula.imp_def]
  constructor
  · exact subst_closed_slots scan ![(#0 : ClosedSemiterm ℒₒᵣ 3),#0]
      ![SNum f,SNum (0:V),SNum 0] ![SNum f,SNum f] (by intro i; fin_cases i <;> simp)
  · exact subst_closed_slots (normalFormula sentenceDef) ![(#0 : ClosedSemiterm ℒₒᵣ 3)]
      ![SNum f,SNum (0:V),SNum 0] ![SNum f] (by intro i; fin_cases i; simp)

private theorem step_literal (n f : V) :
    ((⌜stepM⌝ : F V 3).subst ![SNum (n+1),SNum f,SNum n]) =
      (scanF n f ➝ cellF n f ➝ addF n ➝ scanF (n+1) f) := by
  simp [stepM,scanF,cellF,literalF,addF,Semiformula.imp_def,oneSemiterm]
  refine ⟨?_,?_,?_⟩
  · exact subst_closed_slots scan ![(#2 : ClosedSemiterm ℒₒᵣ 3),#1]
      ![SNum (n+1),SNum f,SNum n] ![SNum n,SNum f] (by intro i; fin_cases i <;> simp)
  · exact subst_closed_slots cell ![(#2 : ClosedSemiterm ℒₒᵣ 3),#1]
      ![SNum (n+1),SNum f,SNum n] ![SNum n,SNum f] (by intro i; fin_cases i <;> simp)
  · exact subst_closed_slots scan ![(#0 : ClosedSemiterm ℒₒᵣ 3),#1]
      ![SNum (n+1),SNum f,SNum n] ![SNum (n+1),SNum f] (by intro i; fin_cases i <;> simp)
private theorem checkedState {p q : F V 0} {d t : V}
    (hd : Proof 0 (π₁ d) (π₂ d)) (hf : π₂ d = (p ➝ q).val) (ht : Proof 0 t p.val) :
    Proof 0 (π₁ (mpState.eval ⟪d,t⟫)) q.val ∧ π₂ (mpState.eval ⟪d,t⟫) = q.val := by
  rw [Bootstrapping.Semiformula.imp_def p q] at hf
  exact (mpState_checked p.isSemiformula q.isSemiformula hf hd ht).symm

private theorem checkedNext {p q : F V 0} {d t : V}
    (hd : Proof 0 (π₁ d) (p ➝ q).val ∧ π₂ d = (p ➝ q).val)
    (ht : Proof 0 t p.val) :
    Proof 0 (π₁ (mpState.eval ⟪d,t⟫)) q.val ∧ π₂ (mpState.eval ⟪d,t⟫) = q.val :=
  checkedState (hd.2 ▸ hd.1) hd.2 ht

private theorem initP_eval (f : V) : initP.eval f = (oneSeed initM initPA).eval (?[0,0,f]:V) := by
  simp only [initP,triple,A,Program.eval_call,Program.eval_plus,Program.eval_pair,Program.eval_one,
    Program.eval_zero,Program.eval_arg,←adjoin_def]

private theorem stepP_eval (n f : V) :
    stepP.eval ⟪n,f⟫ = (oneSeed stepM stepPA).eval (?[n,f,n+1]:V) := by
  simp only [stepP,triple,A,Program.eval_call,Program.eval_plus,Program.eval_pair,Program.eval_one,
    Program.eval_zero,Program.eval_arg,Program.eval_snd,Program.eval_fst,pi₁_pair,pi₂_pair,←adjoin_def]

private theorem closeP_eval (f : V) : closeP.eval f = (oneSeed closeM closePA).eval (?[0,0,f]:V) := by
  simp only [closeP,triple,A,Program.eval_call,Program.eval_plus,Program.eval_pair,Program.eval_one,
    Program.eval_zero,Program.eval_arg,←adjoin_def]

private theorem init_checked (f : V) :
    Proof 0 (π₁ (initP.eval f)) (scanF 0 f).val ∧ π₂ (initP.eval f) = (scanF 0 f).val := by
  rw [initP_eval]
  have h := seeded initM initPA (0:V) 0 f
  dsimp only at h
  have he := h.2.trans (congrArg (fun a : F V 0 => a.val) (init_literal f))
  refine ⟨?_,he⟩
  change _ = (scanF 0 f).val at he
  rw [←he]
  exact h.1

private theorem step_checked (cellP : Program) (n f : V) {s : V}
    (prev : Proof 0 (π₁ s) (scanF n f).val)
    (new : Proof 0 (cellP.eval ⟪n,f⟫) (cellF n f).val) :
    Proof 0 (π₁ ((row cellP).eval ⟪n,⟪s,f⟫⟫)) (scanF (n+1) f).val ∧
      π₂ ((row cellP).eval ⟪n,⟪s,f⟫⟫) = (scanF (n+1) f).val := by
  let d : V := stepP.eval ⟪n,f⟫
  let p : F V 0 := scanF n f
  let q : F V 0 := cellF n f
  let a : F V 0 := addF n
  let b : F V 0 := scanF (n+1) f
  have hs : Proof 0 (π₁ d) (π₂ d) ∧
      π₂ d = ((⌜stepM⌝ : F V 3).subst ![SNum (n+1),SNum f,SNum n]).val := by
    dsimp only [d]
    rw [stepP_eval]
    exact seeded stepM stepPA n f (n+1)
  have eq := hs.2.trans (congrArg (fun z : F V 0 => z.val) (step_literal n f))
  have hr := (checkedState (p:=p) (q:=q ➝ a ➝ b) hs.1 eq prev)
  have ht := checkedNext (p:=q) (q:=a ➝ b) hr new
  have ha : Proof 0 (NativeLiteralAddProof.addProof.eval ⟪(1:V),n⟫) a.val :=
    NativeLiteralAddProof.addProof_checked n 1
  have hh := checkedNext (p:=a) (q:=b) ht ha
  simpa only [row,MP,Program.k,Program.acc,Program.par,Program.eval_call,Program.eval_pair,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_one,pi₁_pair,pi₂_pair,d,b] using hh

private theorem close_checked (f : V) {s : V} (h : Proof 0 (π₁ s) (scanF f f).val) :
    Proof 0 (π₁ (mpState.eval ⟪closeP.eval f,π₁ s⟫)) (sentF f).val ∧
    π₂ (mpState.eval ⟪closeP.eval f,π₁ s⟫) = (sentF f).val := by
  let d : V := closeP.eval f
  have hs : Proof 0 (π₁ d) (π₂ d) ∧
      π₂ d = ((⌜closeM⌝ : F V 3).subst ![SNum f,SNum (0:V),SNum 0]).val := by
    dsimp only [d]
    rw [closeP_eval]
    exact seeded closeM closePA (0:V) 0 f
  exact checkedState (p:=scanF f f) (q:=sentF f) hs.1
    (hs.2.trans (congrArg (fun z : F V 0 => z.val) (close_literal f))) h

private def rawTarget (φ : Sentence ℒₒᵣ) (argv : Program) : Program :=
  .snd (.call (binderFold 3) (.pair (.pair .zero (.constant ⌜φ⌝)) argv))

private def rawFormulaTarget (p : Semisentence ℒₒᵣ 2) : Program :=
  rawTarget (∀' ∀' ∀' (“!p #1 #0” : Semisentence ℒₒᵣ 3))
    (triple .zero (.fst .arg) (.snd .arg))

private abbrev scanTargetProgram : Program := rawFormulaTarget scan
private abbrev cellTargetProgram : Program := rawFormulaTarget cell

private theorem literal_target (p : Semisentence ℒₒᵣ 2) (x y : V) :
    (rawFormulaTarget p).eval ⟪x,y⟫ = (literalF p x y).val := by
  simp only [rawFormulaTarget,literalF,rawTarget,triple,A,Program.eval_call,Program.eval_plus,Program.eval_pair,
    Program.eval_fst,Program.eval_snd,Program.eval_arg,Program.eval_one,Program.eval_zero,
    Program.eval_constant,pi₁_pair,pi₂_pair,←adjoin_def,quotation,binderFold_three_target]
  exact congrArg (fun z : F V 0 => z.val)
    (subst_closed_slots p ![(#1 : ClosedSemiterm ℒₒᵣ 3),#0]
      ![SNum y,SNum x,SNum (0:V)] ![SNum x,SNum y] (by intro i; fin_cases i <;> simp))

private theorem fold_core (cellP s cellT scanT : Program) (f : V)
    (hz : (𝗣𝗔 : ArithmeticTheory).Proof (π₁ (s.eval ⟪0,f⟫)) (scanT.eval ⟪0,f⟫) ∧
      π₂ (s.eval ⟪0,f⟫) = scanT.eval ⟪0,f⟫)
    (hs : ∀ k : V,
       (𝗣𝗔 : ArithmeticTheory).Proof (π₁ (s.eval ⟪k,f⟫)) (scanT.eval ⟪k,f⟫) →
       (𝗣𝗔 : ArithmeticTheory).Proof (cellP.eval ⟪k,f⟫) (cellT.eval ⟪k,f⟫) →
       (𝗣𝗔 : ArithmeticTheory).Proof (π₁ (s.eval ⟪k+1,f⟫)) (scanT.eval ⟪k+1,f⟫) ∧
         π₂ (s.eval ⟪k+1,f⟫) = scanT.eval ⟪k+1,f⟫) :
    ∀ k : V,
      (∀ j<k, (𝗣𝗔 : ArithmeticTheory).Proof (cellP.eval ⟪j,f⟫) (cellT.eval ⟪j,f⟫)) →
      (𝗣𝗔 : ArithmeticTheory).Proof (π₁ (s.eval ⟪k,f⟫)) (scanT.eval ⟪k,f⟫) ∧
        π₂ (s.eval ⟪k,f⟫) = scanT.eval ⟪k,f⟫ := by
  apply paInd
  · haveI : FirstOrder.Language.DefinableRel ℒₒᵣ
       ((𝗣𝗔 : ArithmeticTheory).Proof (V:=V)) := fromSigma
    arith_def
  · intro _; exact hz
  · intro k ih h
    exact hs k (ih (fun j hj => h j (hj.trans (lt_add_one k)))).1 (h k (lt_add_one k))

private theorem row_eq (cellP : Program) (k f : V) :
    (scanState cellP).eval ⟪k+1,f⟫ =
       (row cellP).eval ⟪k,⟪(scanState cellP).eval ⟪k,f⟫,f⟫⟫ := by
  unfold scanState
  rw [Program.eval_rec_succ]

/-- Checked on every internal n, under the explicit interface of an actual
native PA proof code for each replacement cell below n. -/
theorem scanState_checked (cellP : Program) (n f : V)
    (h : ∀ x<n, Proof 0 (cellP.eval ⟪x,f⟫) (cellF x f).val) :
    Proof 0 (π₁ ((scanState cellP).eval ⟪n,f⟫)) (scanF n f).val ∧
      π₂ ((scanState cellP).eval ⟪n,f⟫) = (scanF n f).val := by
  let c := rawFormulaTarget cell
  let t := rawFormulaTarget scan
  have tc (j : V) : c.eval ⟪j,f⟫ = (cellF j f).val := literal_target cell j f
  have ts (j : V) : t.eval ⟪j,f⟫ = (scanF j f).val := literal_target scan j f
  have hz : (𝗣𝗔 : ArithmeticTheory).Proof (π₁ ((scanState cellP).eval ⟪0,f⟫)) (t.eval ⟪0,f⟫) ∧
      π₂ ((scanState cellP).eval ⟪0,f⟫) = t.eval ⟪0,f⟫ := by
    rw [ts,show (scanState cellP).eval ⟪(0:V),f⟫ = initP.eval f by simp [scanState]]
    exact ⟨(proof_empty _ _).mp (init_checked f).1,(init_checked f).2⟩
  have hs (k : V)
      (hp : (𝗣𝗔 : ArithmeticTheory).Proof (π₁ ((scanState cellP).eval ⟪k,f⟫)) (t.eval ⟪k,f⟫))
      (hq : (𝗣𝗔 : ArithmeticTheory).Proof (cellP.eval ⟪k,f⟫) (c.eval ⟪k,f⟫)) :
      (𝗣𝗔 : ArithmeticTheory).Proof (π₁ ((scanState cellP).eval ⟪k+1,f⟫)) (t.eval ⟪k+1,f⟫) ∧
        π₂ ((scanState cellP).eval ⟪k+1,f⟫) = t.eval ⟪k+1,f⟫ := by
    rw [ts] at hp
    rw [tc] at hq
    have hnext := step_checked cellP k f (s:=(scanState cellP).eval ⟪k,f⟫)
      ((proof_empty _ _).mpr hp) ((proof_empty _ _).mpr hq)
    rw [ts,row_eq]
    exact ⟨(proof_empty _ _).mp hnext.1,hnext.2⟩
  have hh := fold_core cellP (scanState cellP) c t f hz hs n (fun x hx => (tc x).symm ▸ (proof_empty _ _).mp (h x hx))
  rw [ts] at hh
  exact ⟨(proof_empty _ _).mpr hh.1,hh.2⟩

/-- Actual uniform proof producer for the exact old normalized sentenceDef.
The remaining hypothesis is a callable, PA-checkable cell proof source. -/
theorem sentProof_checked (cellP : Program) (f : V)
    (h : ∀ x<f, Proof 0 (cellP.eval ⟪x,f⟫) (cellF x f).val) :
    Proof 0 ((sentProof cellP).eval f) (sentF f).val ∧
      (sentTarget cellP).eval f = (sentF f).val := by
  have hs := close_checked f ((scanState_checked cellP f f h).1)
  simpa only [sentProof,sentTarget,sentState,MP,Program.eval_call,Program.eval_fst,Program.eval_snd,
    Program.eval_pair,Program.eval_arg] using hs


/-- A PA theorem about the code compiler, not merely a model truth
readout: an arithmetic checker certificate of every required cell
is sufficient for a checker certificate of the exact Sent instance. -/
def verification (cellP : Program) : Sentence ℒₒᵣ :=
  “∀ f, (∀ j < f, ∃ d t, !(binaryApp cellP) d j f ∧
       !(binaryApp cellTargetProgram) t j f ∧ !((𝗣𝗔 : ArithmeticTheory).proof).sigma d t) →
    ∃ d t, !(sentProof cellP).graph d f ∧ !(sentTarget cellP).graph t f ∧
       !((𝗣𝗔 : ArithmeticTheory).proof).sigma d t”

theorem paVerifies (cellP : Program) : (𝗣𝗔 : ArithmeticTheory) ⊢ verification cellP := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  have H (f : M)
      (h : ∀ j<f, (𝗣𝗔 : ArithmeticTheory).Proof (cellP.eval ⟪j,f⟫) (cellTargetProgram.eval ⟪j,f⟫)) :
      (𝗣𝗔 : ArithmeticTheory).Proof ((sentProof cellP).eval f) ((sentTarget cellP).eval f) := by
    have tc (j : M) := literal_target cell j f
    have hh := sentProof_checked cellP f (fun j hj => (tc j) ▸ (proof_empty _ _).mpr (h j hj))
    rw [hh.2]
    exact (proof_empty _ _).mp hh.1
  simpa [verification,models_iff,(Program.impl _).spec.iff,
    (Theory.Proof.defined (V:=M) (L:=ℒₒᵣ) (T:=𝗣𝗔)).iff] using H

#print axioms paVerifies

#print axioms sentProof_primrec
#print axioms scanState_checked
#print axioms sentProof_checked

end
end PropSnd.NumeralRule.NativeSentenceProofFold