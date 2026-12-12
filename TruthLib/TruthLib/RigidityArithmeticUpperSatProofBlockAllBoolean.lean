import TruthLib.RigidityArithmeticUpperSatProofBlockDisj

/-! Universal Boolean scope moves by literal native duality. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 450000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem provable_iff_of_dual {a b : M} (ha : IsSemiformula ℒₒᵣ 0 a)
    (hb : IsSemiformula ℒₒᵣ 0 b)
    (h : Provable (𝗣𝗔 : ArithmeticTheory) (iff ℒₒᵣ (neg ℒₒᵣ a) (neg ℒₒᵣ b))) :
    Provable (𝗣𝗔 : ArithmeticTheory) (iff ℒₒᵣ a b) := by
  let A : Formula M ℒₒᵣ := ⟨a,ha⟩
  let B : Formula M ℒₒᵣ := ⟨b,hb⟩
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ ∼A 🡘 ∼B := tprovable_iff_provable.mpr h
  have hh : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ A 🡘 B := by
    generalize A = X at h' ⊢
    generalize B = Y at h' ⊢
    cl_prover [h']
  exact tprovable_iff_provable.mp hh

theorem provable_conj_qqAlls {k p q : M}
    (hp : IsSemiformula ℒₒᵣ 0 p) (hq : IsSemiformula ℒₒᵣ k q) :
    Provable (𝗣𝗔 : ArithmeticTheory) (iff ℒₒᵣ (p ^⋏ qqAlls q k) (qqAlls (p ^⋏ q) k)) := by
  have hq0 : IsSemiformula ℒₒᵣ 0 (qqAlls q k) :=
    IsSemiformula.qqAlls (by simpa using hq)
  have hk : IsSemiformula ℒₒᵣ k p := hp.weaken (by simp)
  have hK : IsSemiformula ℒₒᵣ k (p ^⋏ q) := by simp [hk,hq]
  apply provable_iff_of_dual (by simp [hp,hq0]) (IsSemiformula.qqAlls (by simpa using hK))
  rw [neg_and hp.isUFormula hq0.isUFormula,neg_qqAlls hq.isUFormula k,neg_qqAlls hK.isUFormula k,
    neg_and hp.isUFormula hq.isUFormula]
  exact provable_disj_qqExss hp.neg hq.neg

theorem provable_disj_qqAlls {k p q : M}
    (hp : IsSemiformula ℒₒᵣ 0 p) (hq : IsSemiformula ℒₒᵣ k q) :
    Provable (𝗣𝗔 : ArithmeticTheory) (iff ℒₒᵣ (p ^⋎ qqAlls q k) (qqAlls (p ^⋎ q) k)) := by
  have hq0 : IsSemiformula ℒₒᵣ 0 (qqAlls q k) :=
    IsSemiformula.qqAlls (by simpa using hq)
  have hk : IsSemiformula ℒₒᵣ k p := hp.weaken (by simp)
  have hK : IsSemiformula ℒₒᵣ k (p ^⋎ q) := by simp [hk,hq]
  apply provable_iff_of_dual (by simp [hp,hq0]) (IsSemiformula.qqAlls (by simpa using hK))
  rw [neg_or hp.isUFormula hq0.isUFormula,neg_qqAlls hq.isUFormula k,neg_qqAlls hK.isUFormula k,
    neg_or hp.isUFormula hq.isUFormula]
  exact provable_conj_qqExss hp.neg hq.neg

end TruthLib.RigidityArithmeticUpper.SatBlock
