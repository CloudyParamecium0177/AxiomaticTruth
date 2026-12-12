import TruthLib.RigidityArithmeticUpperNormalizerInvariantData

/-! Each polarized result state is read through the original full
relative Cut satisfaction class. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper TruthLib.RigidityArithmeticUpper.RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

variable (T : Theory CutLanguage.L) [T.Δ₁]
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hT : ∀ q ∈ T.Δ₁Class (V := M), CutLanguage.L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → CutLanguage.L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) T (fun p : M => oracle.Evalb ![p]))
local notation "Sat" => RelativeHenkinSatisfies T ι hι ind oracle

include hT hA h0 in
theorem dual_satisfaction {a n s : M} (ha : View n a) :
    Sat (viewCode (dual a)) n s ↔ ¬ Sat (viewCode a) n s := by
  simpa only [dual,dualData,viewCode,pi₁_pair,pi₂_pair] using
    cut_flip_satisfaction T ι hι ind oracle hT hA h0 (s := s) ha.2.2

include hT hA h0 in
theorem sigJoin_satisfaction (d : Bool) {a b n s : M} (ha : View n a) (hb : View n b) :
    Sat (viewCode (sigJoin d n a b)) n s ↔
      connective d (Sat (viewCode a) n s) (Sat (viewCode b) n s) := by
  simpa only [sigJoin,joinData,viewCode,pi₁_pair,pi₂_pair] using
    CutReadout.merged_satisfaction T ι hι ind oracle hT hA h0 d (s := s)
      (by simpa only [add_comm n] using ha.2.2) (by simpa only [add_comm n] using hb.2.2)

include hT hA h0 in
theorem piJoin_satisfaction (d : Bool) {a b n s : M} (ha : View n a) (hb : View n b) :
    Sat (viewCode (piJoin d n a b)) n s ↔
      connective d (Sat (viewCode a) n s) (Sat (viewCode b) n s) := by
  unfold piJoin
  rw [dual_satisfaction T ι hι ind oracle hT hA h0 (sigJoin_view (!d) (dual_view ha) (dual_view hb)),
      sigJoin_satisfaction T ι hι ind oracle hT hA h0 (!d) (dual_view ha) (dual_view hb),
      dual_satisfaction T ι hι ind oracle hT hA h0 ha,
      dual_satisfaction T ι hι ind oracle hT hA h0 hb]
  cases d
  · simp [connective]; tauto
  · simp [connective]

include hT hA h0 in
theorem canon_satisfaction {a n s : M} (ha : View n a) :
    Sat (viewCode (canon n a)) n s ↔ Sat (viewCode a) n s := by
  simpa only [canon,canonData,joinData,viewCode,pi₁_pair,pi₂_pair,canonicalize,mergedAnd,mergeBody,
    Bool.true_eq,ite_true] using
    canonicalize_satisfaction T ι hι ind oracle hT hA h0 (s := s)
      (by simpa only [add_comm n] using ha.2.2)

include hT hA h0 in
theorem prepend_satisfaction {a n s : M} (b : M) (ha : View (n+1) a) :
    Sat (viewCode (prepend b a)) n s ↔ quant b (fun u => Sat (viewCode a) (n+1) (ppair u s)) := by
  have hc := CutLanguage.old_semiformula (viewCode_wellFormed ha)
  simp only [prepend,viewCode,pi₁_pair,pi₂_pair,wrap_adjoin]
  by_cases hb : b=0
  · simpa only [viewCode,hb,quant,ite_true] using relativeHenkinSatisfies_exs_iff T ι hι ind oracle hT hA h0 hc s
  · simpa only [viewCode,hb,quant,ite_false] using relativeHenkinSatisfies_all_iff T ι hι ind oracle hT hA h0 hc s

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
