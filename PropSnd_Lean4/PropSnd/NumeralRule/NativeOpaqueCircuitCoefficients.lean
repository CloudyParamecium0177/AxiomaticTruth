import PropSnd.NumeralRule.NativeOpaqueCircuitArithmetic

namespace PropSnd.NumeralRule.NativeOpaqueCircuit
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Definability NativeFixedNormalize NativeLiteralVectorImp
open NativeProofNumeralSpecialize (binderFold binderFold_checked binderFold_five_target Prefix)
open FinitePAProof
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 550000
set_option maxRecDepth 3500

private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : Nat) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

def pairCoeff (p q : Circuit) : Semisentence ℒₒᵣ 5 :=
  “z y x b a. !(p.graph) x a b → !(q.graph) y a b →
        !NativeLiteralPairProof.graph z x y → !((Circuit.pair p q).graph) z a b”

def tagCoeff (k : Nat) (p : Circuit) : Semisentence ℒₒᵣ 5 :=
  “z x b a e. !(p.graph) x a b →
        !NativeLiteralMulAddGraph.graph z x !!(tagNumeral 4) !!(tagNumeral k) →
          !((Circuit.tag k p).graph) z a b”

def numCoeff (p : Circuit) : Semisentence ℒₒᵣ 5 :=
  “z x b a e. !(p.graph) x a b →
        !NativeOldNumeralGraph.G z x → !((Circuit.num p).graph) z a b”

open private graph_eval from PropSnd.NumeralRule.NativeLiteralPairProof
open private lit_eval from PropSnd.NumeralRule.NativeLiteralVectorImpArithmetic


attribute [local irreducible] Circuit.graph NativeOldNumeralGraph.G NativeLiteralPairProof.graph NativeLiteralMulAddGraph.graph

theorem pa_pairCoeff (p q : Circuit) : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' ∀' pairCoeff p q := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,pairCoeff]
  intro a b x y z hp hq hpq
  have h1 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,y,x,b,a] Empty.elim (![#2,#4,#3] i)) = ![x,a,b] := by
    funext i; fin_cases i <;> simp
  have h2 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,y,x,b,a] Empty.elim (![#1,#4,#3] i)) = ![y,a,b] := by
    funext i; fin_cases i <;> simp
  have h3 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,y,x,b,a] Empty.elim (![#0,#2,#1] i)) = ![z,x,y] := by
    funext i; fin_cases i <;> simp
  have h4 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,y,x,b,a] Empty.elim (![#0,#4,#3] i)) = ![z,a,b] := by
    funext i; fin_cases i <;> simp
  rw [h1] at hp
  rw [h2] at hq
  rw [h3] at hpq
  rw [h4]
  exact ((Circuit.pair p q).graph_exact z a b).mpr (by
    rw [graph_eval] at hpq
    rw [hpq,(p.graph_exact x a b).mp hp,(q.graph_exact y a b).mp hq]
    simp [Circuit.program])

theorem pa_tagCoeff (k : Nat) (p : Circuit) : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' ∀' tagCoeff k p := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,tagCoeff]
  intro e a b x z hp ht
  have h1 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,x,b,a,e] Empty.elim (![#1,#3,#2] i)) = ![x,a,b] := by
    funext i; fin_cases i <;> simp
  have h2 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,x,b,a,e] Empty.elim
      (![#0,#1,tagNumeral 4,tagNumeral k] i)) = ![z,x,4,(k:M)] := by
    funext i; fin_cases i <;> simp [lit_eval,Nat.cast_ofNat]
  have h3 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,x,b,a,e] Empty.elim (![#0,#3,#2] i)) = ![z,a,b] := by
    funext i; fin_cases i <;> simp
  rw [h1] at hp
  rw [h2] at ht
  rw [h3]
  exact ((Circuit.tag k p).graph_exact z a b).mpr (by
    rw [NativeLiteralMulAddGraph.graph_read] at ht
    rw [ht,(p.graph_exact x a b).mp hp]
    simp [Circuit.program,Program.tag])

theorem pa_numCoeff (p : Circuit) : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' ∀' numCoeff p := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [models_iff,numCoeff]
  intro e a b x z hp ht
  have h1 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,x,b,a,e] Empty.elim (![#1,#3,#2] i)) = ![x,a,b] := by
    funext i; fin_cases i <;> simp
  have h2 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,x,b,a,e] Empty.elim
      (![#0,#1] i)) = ![z,x] := by
    funext i; fin_cases i <;> simp
  have h3 : (fun i => FirstOrder.Semiterm.val (standardModel M) ![z,x,b,a,e] Empty.elim (![#0,#3,#2] i)) = ![z,a,b] := by
    funext i; fin_cases i <;> simp
  rw [h1] at hp
  rw [h2] at ht
  rw [h3]
  exact ((Circuit.num p).graph_exact z a b).mpr (by
    rw [NativeOldNumeralGraph.G_eval] at ht
    rw [ht,(p.graph_exact x a b).mp hp]
    rfl)

open private arr adj st st_checked from PropSnd.NumeralRule.NativeLiteralPairProof

def seedFive (φ : Semisentence ℒₒᵣ 5) (d : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' ∀' φ)
    (values : List Program) : Program :=
  .call (binderFold 5) (.pair (st _ d) (arr values))

theorem seedFive_checked (φ : Semisentence ℒₒᵣ 5) (d : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' ∀' φ)
    (input : V) (a b c e f : Program) :
    let s := (seedFive φ d [a,b,c,e,f]).eval input
    Proof 0 (π₁ s) (π₂ s) ∧ π₂ s = ((⌜φ⌝ : F V 5).subst
      ![SNum (f.eval input),SNum (e.eval input),SNum (c.eval input),
        SNum (b.eval input),SNum (a.eval input)]).val := by
  let A : F V 5 := ⌜φ⌝
  let C : F V 0 := ∀' ∀' ∀' ∀' ∀' A
  have hq : ((⌜(∀' ∀' ∀' ∀' ∀' φ : Sentence ℒₒᵣ)⌝ : Nat):V) = C.val :=
    (FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' ∀' ∀' φ : Sentence ℒₒᵣ)).trans (by simp [C,A,FirstOrder.Sentence.quote_eq])
  have hp : Prefix 5 C.val := .succ (.succ (.succ (.succ (.succ (.zero A.isSemiformula.isUFormula)))))
  let k : Nat := ⌜d.get⌝
  let xs : V := ?[a.eval input,b.eval input,c.eval input,e.eval input,f.eval input]
  have hh : Proof (0:V) (↑k : V) C.val := by
    rw [proof_empty,←hq,
      FirstOrder.Sentence.coe_quote_eq_quote (V:=V) (∀' ∀' ∀' ∀' ∀' φ : Sentence ℒₒᵣ),
      show (↑k : V) = ⌜d.get⌝ from coe_quote_proof_eq (V:=V) (L:=ℒₒᵣ) _]
    exact proof_of_quote_proof (V:=V) d.get
  have eq : (seedFive φ d [a,b,c,e,f]).eval input =
      (binderFold 5).eval ⟪⟪(↑k : V),C.val⟫,xs⟫ := by
    simp only [seedFive,Program.eval_call,Program.eval_pair,arr,List.foldr_cons,List.foldr_nil,
      adj,Program.eval_plus,Program.eval_one,Program.eval_zero,←adjoin_def,st,Program.eval_constant,hq]
    dsimp only [k,xs]
  dsimp only
  rw [eq]
  refine ⟨binderFold_checked (0:V) 5 (↑k : V) C.val xs hp hh, ?_⟩
  dsimp only [C,xs,A]
  have ht := binderFold_five_target (↑k : V) (a.eval input) (b.eval input) (c.eval input)
    (e.eval input) (f.eval input) (⌜φ⌝ : F V 5)
  have hNum (x : V) : NativeProofNumeralSpecialize.SNum x = SNum x := rfl
  rw [ht]
  simp only [hNum]


end
end PropSnd.NumeralRule.NativeOpaqueCircuit
