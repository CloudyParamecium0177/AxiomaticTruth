import TruthLib.RigidityArithmeticUpperRelative

namespace TruthLib.RigidityArithmeticUpper
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (T : Theory L) [T.Δ₁]

set_option maxHeartbeats 1800000 in
/-- Retract an exact native relative proof to one sufficient guard. The
certificate need not be short and its extra leaves are not enumerated. -/
theorem relative_deduction_single_guard {f g q : M} (hg : L.IsSentence g)
    (hSent : ∀ p ∈ f, L.IsSentence p)
    (hGuard : ∀ p ∈ f, Provable T (imp L g p))
    (h : RelativeProvable T (· ∈ f) q) : Provable T (imp L g q) := by
  let a : M := {neg L g}
  have ha : IsFormulaSet L a := by simp [a,hg.1]
  have hsa : setShift L a = a := by
    apply mem_ext
    intro p
    simp [a,mem_setShift_iff,shift_neg hg.1,hg.shift_eq]
  obtain ⟨d,hd,hproof⟩ := h
  have hEx (p : M) (hp : p ∈ f) : Derivable T (({p} : M) ∪ a) := by
    let G : Bootstrapping.Formula M L := ⟨g,hg.1⟩
    let P : Bootstrapping.Formula M L := ⟨p,(hSent p hp).1⟩
    have h' : Derivable T (insert (G 🡒 P).val (∅ : M)) := by
      change Derivable T (insert (imp L g p) (∅ : M))
      simpa using (hGuard p hp).toDerivable
    exact (Derivable.insert_neg_of_imp h').ofSetEq (by
      intro x
      simp [G,P,a,or_comm])
  have hh := relative_deduction_aux T ha hsa hEx hproof
  rw [hd] at hh
  apply Derivable.toProvable
  exact Derivable.or (s := (∅ : M)) (p := neg L g) (q := q) <|
    hh.ofSetEq (by intro x; simp [a,or_comm])

end TruthLib.RigidityArithmeticUpper
