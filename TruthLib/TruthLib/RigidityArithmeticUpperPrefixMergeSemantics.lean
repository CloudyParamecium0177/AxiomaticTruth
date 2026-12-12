import TruthLib.RigidityArithmeticUpperPrefixMergeSuffix
import TruthLib.RigidityArithmeticUpperRelativeReadout

/-! One backwards step in the exact interleaving game, using actual
Henkin truth and arbitrary internally coded assignments. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def quant (b : M) (f : M → Prop) : Prop := by
  classical exact if b=0 then ∃ a, f a else ∀ a, f a

def connective (d : Bool) (P Q : Prop) : Prop := if d then P ∧ Q else P ∨ Q

theorem quant_left (d : Bool) (b : M) (f : M → Prop) (Q : Prop) :
    quant b (fun a => connective d (f a) Q) ↔ connective d (quant b f) Q := by
  by_cases h : b = 0 <;> cases d <;> by_cases hQ : Q <;>
    simp [quant,connective,h,hQ]

theorem quant_right (d : Bool) (b : M) (P : Prop) (f : M → Prop) :
    quant b (fun a => connective d P (f a)) ↔ connective d P (quant b f) := by
  by_cases h : b = 0 <;> cases d <;> by_cases hP : P <;>
    simp [quant,connective,h,hP]

theorem quant_congr {b : M} {f g : M → Prop} (h : ∀ a, f a ↔ g a) :
    quant b f ↔ quant b g := by
  by_cases hb : b=0
  · simpa [quant,hb] using exists_congr h
  · simpa [quant,hb] using forall_congr' h

section Relative
open TruthLib.RigidityArithmeticUpper TruthLib.RigidityArithmeticUpper.RelativeHenkin
variable (T : Theory ℒₒᵣ) [T.Δ₁]
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hT : ∀ q ∈ T.Δ₁Class (V := M), (ℒₒᵣ).IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → (ℒₒᵣ).IsSentence q)
variable (h0 : RelativeConsistent (M := M) T (fun p : M => oracle.Evalb ![p]))

local notation "Sat" => RelativeHenkinSatisfies T ι hι ind oracle

include hT hA h0 in
theorem remaining_sat_step {v p n i s : M} (hi : i < len v)
    (hp : IsSemiformula ℒₒᵣ (n+len v) p) :
    Sat (remaining v p i) (n+i) s ↔
      quant v.[i] (fun u => Sat (remaining v p (i+1)) (n+(i+1)) (ppair u s)) := by
  have hn : n+(i+1) = (n+i)+1 := by ac_rfl
  have hh := remaining_wellFormed (lt_iff_succ_le.mp hi) hp
  rw [hn] at hh ⊢
  rw [remaining_step hi]
  by_cases h : v.[i] = 0
  · simpa only [h,ite_true,quant] using
      relativeHenkinSatisfies_exs_iff T ι hι ind oracle hT hA h0 hh s
  · simpa only [h,ite_false,quant] using
      relativeHenkinSatisfies_all_iff T ι hι ind oracle hT hA h0 hh s

def StageSat (d : Bool) (v w p q body n k : M) : Prop :=
  let i := left (stage v w k)
  let j := right (stage v w k)
  ∀ s l r, Agree v w n k s l r →
    (Sat (remaining (tags (schedule v w)) body k) (n+k) s ↔
      connective d (Sat (remaining v p i) (n+i) l) (Sat (remaining w q j) (n+j) r))

include hT hA h0 in
theorem stageSat_back (d : Bool) {v w p q body n k : M}
    (hk : k < len v+len w)
    (hp : IsSemiformula ℒₒᵣ (n+len v) p) (hq : IsSemiformula ℒₒᵣ (n+len w) q)
    (hBody : IsSemiformula ℒₒᵣ (n+(len v+len w)) body)
    (hnext : StageSat T ι hι ind oracle d v w p q body n (k+1)) :
    StageSat T ι hι ind oracle d v w p q body n k := by
  unfold StageSat at hnext ⊢
  dsimp only at hnext ⊢
  intro s l r ha
  have hk' : k < len (tags (schedule v w)) := by simpa only [tags_len,schedule_len]
  rw [remaining_sat_step T ι hι ind oracle hT hA h0 hk'
    (by simpa only [tags_len,schedule_len] using hBody)]
  rw [tags_nth (by simpa [schedule_len] using hk)]
  rcases stage_next v w k hk with ⟨hi,hi',hj',he⟩ | ⟨hj,hi',hj',he⟩
  · rw [he,tag_entry,remaining_sat_step T ι hι ind oracle hT hA h0 hi hp,
      ←quant_left]
    apply quant_congr
    intro u
    have hstep := hnext (ppair u s) (ppair u l) r (agree_left_step hk hi' hj' he ha u)
    simpa only [hi',hj'] using hstep
  · rw [he,tag_entry,remaining_sat_step T ι hι ind oracle hT hA h0 hj hq,
      ←quant_right]
    apply quant_congr
    intro u
    have hstep := hnext (ppair u s) l (ppair u r) (agree_right_step hk hi' hj' he ha u)
    simpa only [hi',hj'] using hstep

end Relative
end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
