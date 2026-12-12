import PropSnd.NumeralRule.PositiveHistoryD3WitnessArithmetic

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.WitnessVectorBase PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def d3GroundTransfer : Sentence ℒₒᵣ :=
  “∀ i K m n x u q v c, !d3WitnessGraph n i K m → !instanceGraph u m x →
    !d3AtGraph q i K u → !instanceGraph v n x → !vectorImpGraph c q v →
    (!sentenceDef v ∧ !vectorNamedProvability K c)”

private theorem d3GroundTransfer_model (i K m x : V) :
    let P := Internal.template vectorNamedProvability i K
    let B := positiveInstanceMatrix m P
    let n := rejectReabstract B
    let u := replace 0 (num x) m
    let q := Internal.atCode vectorNamedProvability i K u
    let v := replace 0 (num x) n
    Sent v ∧ VBase K (imp q v) := by
  let P := Internal.template vectorNamedProvability i K
  let B := positiveInstanceMatrix m P
  let n := rejectReabstract B
  let u := replace 0 (num x) m
  let q := Internal.atCode vectorNamedProvability i K u
  let v := replace 0 (num x) n
  have hP : Only 0 P := Internal.only_template _ _ _
  have hB : Only 1 B := positiveInstanceMatrix_only hP m
  have hq : Sent q := Internal.sent_atCode _ _ _ _
  have hg : VBase K (imp q (replace 1 (num x) B)) := by
    obtain ⟨d,hd⟩ := positiveGround_native m x P hP
    exact (vector_base_iff _ _).mpr ⟨d,FinitePAProof.native_PA_proof_in_extension hd⟩
  exact ⟨sentInstance (positiveInstanceMatrix_wrapped hP m) x,
    vector_base_postcompose hq hg (vector_reabstract_ground hB x)⟩

set_option maxHeartbeats 1600000 in
theorem pa_d3GroundTransfer : (𝗣𝗔 : ArithmeticTheory) ⊢ d3GroundTransfer := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ _
  change Semiformula.Evalbm M ![] d3GroundTransfer
  simp [d3GroundTransfer]
  intro i K m n x u q v c hN hU hQ hV hC
  have eN : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,v,q,u,x,n,m,K,i] Empty.elim
      (![ (#5 : ClosedSemiterm ℒₒᵣ 9),#8,#7,#6] j)) = ![n,i,K,m] := by
    funext j; fin_cases j <;> rfl
  have eU : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,v,q,u,x,n,m,K,i] Empty.elim
      (![ (#3 : ClosedSemiterm ℒₒᵣ 9),#6,#4] j)) = ![u,m,x] := by
    funext j; fin_cases j <;> rfl
  have eQ : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,v,q,u,x,n,m,K,i] Empty.elim
      (![ (#2 : ClosedSemiterm ℒₒᵣ 9),#8,#7,#3] j)) = ![q,i,K,u] := by
    funext j; fin_cases j <;> rfl
  have eV : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,v,q,u,x,n,m,K,i] Empty.elim
      (![ (#1 : ClosedSemiterm ℒₒᵣ 9),#5,#4] j)) = ![v,n,x] := by
    funext j; fin_cases j <;> rfl
  have eC : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,v,q,u,x,n,m,K,i] Empty.elim
      (![ (#0 : ClosedSemiterm ℒₒᵣ 9),#2,#1] j)) = ![c,q,v] := by
    funext j; fin_cases j <;> rfl
  have eO : (fun j => FirstOrder.Semiterm.val (standardModel M) ![c,v,q,u,x,n,m,K,i] Empty.elim
      (![ (#7 : ClosedSemiterm ℒₒᵣ 9),#0] j)) = ![K,c] := by
    funext j; fin_cases j <;> rfl
  rw [eN,d3WitnessGraph_read] at hN
  rw [eQ,d3AtGraph_read] at hQ
  rw [eC,vectorImpGraph_read] at hC
  rw [eO]
  have hu : u = replace 0 (num x) m := by simpa [instanceGraph,eU] using hU
  have hv : v = replace 0 (num x) n := by simpa [instanceGraph,eV] using hV
  change n = _ at hN
  change q = _ at hQ
  change c = _ at hC
  rw [hC,hv,hN,hQ,hu]
  exact d3GroundTransfer_model i K m x

end
end PropSnd.NumeralRule.PositiveHistory
