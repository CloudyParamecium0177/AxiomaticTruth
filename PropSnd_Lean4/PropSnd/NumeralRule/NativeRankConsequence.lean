import PropSnd.NumeralRule.NativeNegativeBase
import PropSnd.NumeralRule.NativeConstantMatrix
import PropSnd.NumeralRule.FiniteConjunctionProofCode
import Foundation.Meta.ClProver

/-! Ordinary consequence for the exact named ordinary checker, and its
single-rule lift at the semantic stage interface. The latter is used only
for external standard stages here; no uniform higher-rank compiler is
identified with this semantic statement. -/
namespace PropSnd.NumeralRule.NativeRankConsequence
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

abbrev NPr (K w : V) : Prop := Semiformula.Evalbm V ![K,w] namedProvability

private theorem encode_imp_native (p q : V) :
    encodeFormula (imp p q) = neg ℒₒᵣ (encodeFormula p) ^⋎ encodeFormula q := by
  rw [encode_imp,(encode_signed p).2.2]

theorem named_mp {K p q : V} (hpq : NPr K (imp p q)) (hp : NPr K p) : NPr K q := by
  obtain ⟨d,hd⟩ := (namedProvability_exact _).mp hpq
  obtain ⟨s,hs⟩ := (namedProvability_exact _).mp hp
  change FinitePAProof.Proof (encodePremises K) d (encodeFormula (imp p q)) at hd
  rw [encode_imp_native] at hd
  exact (namedProvability_exact _).mpr
    ⟨_,FinitePAProof.mpProofCode_ok (encode_signed p).1 (encode_signed q).1 hd hs⟩

private theorem native_compose (a p q : V) :
    (𝗣𝗔 : ArithmeticTheory).Provable
      (encodeFormula (imp (imp a p) (imp (imp p q) (imp a q)))) := by
  let A : Bootstrapping.Formula V ℒₒᵣ := ⟨encodeFormula a,(encode_signed a).1⟩
  let P : Bootstrapping.Formula V ℒₒᵣ := ⟨encodeFormula p,(encode_signed p).1⟩
  let Q : Bootstrapping.Formula V ℒₒᵣ := ⟨encodeFormula q,(encode_signed q).1⟩
  have ht : (𝗣𝗔 : ArithmeticTheory).internalize V ⊢ (A ➝ P) ➝ (P ➝ Q) ➝ (A ➝ Q) := by
    classical
    cl_prover
  have h := (tprovable_iff_provable (L:=ℒₒᵣ) (V:=V) (T:=𝗣𝗔)).mp ht
  have hA := (encode_signed a).1.isUFormula
  have hP := (encode_signed p).1.isUFormula
  have hQ := (encode_signed q).1.isUFormula
  simpa [Bootstrapping.Semiformula.imp_def,encode_imp_native,A,P,Q,hA,hP,hQ] using h

theorem named_postcompose {K a p q : V} (h₁ : NPr K (imp a p)) (h₂ : NPr K (imp p q)) :
    NPr K (imp a q) := by
  have ht : NPr K (imp (imp a p) (imp (imp p q) (imp a q))) := by
    obtain ⟨d,hd⟩ := native_compose (V:=V) a p q
    exact (namedProvability_exact _).mpr ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩
  exact named_mp (named_mp ht h₁) h₂

theorem pureLast (n : ℕ) (K p : V) (hp : Sent p) :
    Level NPr (n+1) K p ↔ ∃ m, Sent (allQ 0 m) ∧
      (∀ x, Level NPr n K (replace 0 (num x) m)) ∧ NPr K (imp (allQ 0 m) p) := by
  change (Level NPr n K p ∨ Sent p ∧ (∃ m, _)) ↔ _
  constructor
  · rintro (h | ⟨_,m,hm,hi,ht⟩)
    · exact ⟨p,sent_all (fun x r _ => hp x r),fun x => (hp 0 (num x)).symm ▸ h,
        NativeConstantMatrix.named_constant_terminal K hp⟩
    · exact ⟨m,hm,hi,ht⟩
  · exact fun h => Or.inr ⟨hp,h⟩

theorem level_consequence (n : ℕ) {K p q : V} (hp : Sent p) (hq : Sent q)
    (h : NPr K (imp p q)) (hpN : Level NPr n K p) : Level NPr n K q := by
  cases n with
  | zero => exact ⟨hq,named_mp h hpN.2⟩
  | succ i =>
    obtain ⟨m,hm,hi,ht⟩ := (pureLast i K p hp).mp hpN
    exact (pureLast i K q hq).mpr ⟨m,hm,hi,named_postcompose ht h⟩

def consequenceTemplate (n : ℕ) : Sentence ℒₒᵣ :=
  “∀ K p q, !sentenceDef p ∧ !sentenceDef q ∧ !(stage namedProvability n) K p ∧
    (∃ c, !((Program.imp (.fst .arg) (.snd .arg)) |> binaryApp) c p q ∧ !namedProvability K c) →
      !(stage namedProvability n) K q”

theorem paConsequenceTemplate (n : ℕ) : (𝗣𝗔 : ArithmeticTheory) ⊢ consequenceTemplate n := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  simp [consequenceTemplate,models_iff]
  intro K p q hp hq hP hC
  have va {n : ℕ} (v : Fin n → M) (i j : Fin n) :
      (fun r => FirstOrder.Semiterm.val (standardModel M) v Empty.elim
        (![ (#i : ClosedSemiterm ℒₒᵣ n), #j] r)) = ![v i,v j] := by
    funext r
    cases r using Fin.cases with
    | zero => rfl
    | succ r => exact Fin.cases rfl (fun r => r.elim0) r
  rw [va] at hP hC ⊢
  exact (eval_stage namedProvability n K q).mpr
    (level_consequence n hp hq hC ((eval_stage namedProvability n K p).mp hP))

end
end PropSnd.NumeralRule.NativeRankConsequence
