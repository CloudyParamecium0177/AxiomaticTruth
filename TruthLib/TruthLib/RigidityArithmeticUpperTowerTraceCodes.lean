import TruthLib.PortableReading
import TruthLib.RigidityArithmeticUpperTowerChosen

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

namespace Trace
open ATPortableBounded
set_option maxHeartbeats 1350000
set_option maxRecDepth 2600
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

theorem pair_eq (x y : M) : GroundTrace.pair x y = ⟪x,y⟫ := by
  unfold GroundTrace.pair Arithmetic.pair
  split <;> simp_all

theorem node_eq (j x : M) : GroundTrace.node j x = ⟪j,x⟫+1 := by
  rw [GroundTrace.node,pair_eq]

theorem vec_eq (x y : M) : GroundTrace.vec x y = ?[x,y] := by
  simp only [GroundTrace.vec,node_eq,adjoin_def]

theorem bv_eq (x : M) : GroundTrace.bv x = ^#x := node_eq _ _

theorem zero_code : GroundTrace.cst (0:M) = (𝟎:M) := by
  rw [qqZero_eq_qqFunc]
  change _ = ^func 0 ((0:ℕ):M) 0
  simp only [GroundTrace.cst,node_eq,pair_eq,qqFunc,one_add_one_eq_two,Nat.cast_zero]

theorem one_code : GroundTrace.cst (1:M) = (𝟏:M) := by
  rw [qqOne_eq_qqFunc]
  change _ = ^func 0 ((1:ℕ):M) 0
  simp only [GroundTrace.cst,node_eq,pair_eq,qqFunc,one_add_one_eq_two,Nat.cast_one]

theorem add_code (x y : M) : GroundTrace.bin 0 x y = qqAdd x y := by
  change _ = ^func 2 ((0:ℕ):M) ?[x,y]
  simp only [GroundTrace.bin,node_eq,pair_eq,vec_eq,qqFunc,one_add_one_eq_two,Nat.cast_zero]

theorem mul_code (x y : M) : GroundTrace.bin 1 x y = qqMul x y := by
  change _ = ^func 2 ((1:ℕ):M) ?[x,y]
  simp only [GroundTrace.bin,node_eq,pair_eq,vec_eq,qqFunc,one_add_one_eq_two,Nat.cast_one]

theorem rel_code (j x y : M) : GroundTrace.atom 0 j x y = ^rel 2 j ?[x,y] := by
  simp only [GroundTrace.atom,node_eq,pair_eq,vec_eq,qqRel,one_add_one_eq_two]

theorem nrel_code (j x y : M) : GroundTrace.atom 1 j x y = ^nrel 2 j ?[x,y] := by
  simp only [GroundTrace.atom,node_eq,pair_eq,vec_eq,qqNRel,one_add_one_eq_two]

theorem eq_code (x y : M) : GroundTrace.atom 0 0 x y = qqEQ x y := by
  change _ = ^rel 2 ((0:ℕ):M) ?[x,y]
  rw [Nat.cast_zero,rel_code]

theorem rel_bit {j : M} (h : GroundTrace.bit j) : (ℒₒᵣ).IsRel (2:M) j := by
  rw [isRel_iff_LOR]
  simpa [GroundTrace.bit,show (⌜(Language.Eq.eq : (ℒₒᵣ).Rel 2)⌝ : M) = 0 by change (((0 : ℕ) : M) = _); simp,
    show (⌜(Language.LT.lt : (ℒₒᵣ).Rel 2)⌝ : M) = 1 by change (((1 : ℕ) : M) = _); simp]
    using h

theorem top_code : GroundTrace.prop (0:M) = ^⊤ := by
  rw [GroundTrace.prop,node_eq,qqVerum]; norm_num

theorem bot_code : GroundTrace.prop (1:M) = ^⊥ := by
  rw [GroundTrace.prop,node_eq,qqFalsum]; norm_num

theorem and_code (x y : M) : GroundTrace.bool 0 x y = x ^⋏ y := by
  rw [GroundTrace.bool,node_eq,pair_eq,qqAnd]; norm_num

theorem or_code (x y : M) : GroundTrace.bool 1 x y = x ^⋎ y := by
  rw [GroundTrace.bool,node_eq,pair_eq,qqOr]; norm_num

theorem all_code (p : M) : GroundTrace.quant 0 p = ^∀ p := by
  rw [GroundTrace.quant,node_eq,qqAll]; norm_num

theorem ex_code (p : M) : GroundTrace.quant 1 p = ^∃ p := by
  rw [GroundTrace.quant,node_eq,qqExs]; norm_num
end Trace

end TruthLib.RigidityArithmeticUpper.Tower
