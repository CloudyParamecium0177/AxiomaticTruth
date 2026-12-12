import PropSnd.NumeralRule.PortableGroundTrace
import PropSnd.NumeralRule.NativeGroundReadout
import PropSnd.NumeralRule.NativeOpenFormulaProgram
import PropSnd.Reflection.FoundationTruthChart

namespace PropSnd.NumeralRule.NativeTrace
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Reflection
open ATPortableBounded.GroundTrace
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

theorem pair_code (x y : V) : ATPortableBounded.GroundTrace.pair x y = ⟪x,y⟫ := by
  unfold ATPortableBounded.GroundTrace.pair LO.FirstOrder.Arithmetic.pair
  split_ifs <;> rfl

theorem node_code (x y : V) : node x y = ⟪x,y⟫+1 := by rw [node,pair_code]
theorem vec_code (x y : V) : vec x y = (?[x,y] : V) := by
  rw [vec,node_code,node_code]; rfl

theorem bv_code (x : V) : bv x = ^#x := by rw [ATPortableBounded.GroundTrace.bv,node_code]; rfl

theorem cst_code (f : V) : cst f = ^func 0 f 0 := by
  rw [cst,node_code,pair_code,pair_code,one_add_one_eq_two]; rfl

theorem bin_code (f x y : V) : bin f x y = ^func 2 f (?[x,y]) := by
  rw [bin,node_code,pair_code,pair_code,vec_code,one_add_one_eq_two]; rfl

theorem atom_pos (j x y : V) : atom 0 j x y = ^rel 2 j (?[x,y]) := by
  rw [atom,node_code,pair_code,pair_code,vec_code,one_add_one_eq_two]; rfl

theorem atom_neg (j x y : V) : atom 1 j x y = ^nrel 2 j (?[x,y]) := by
  rw [atom,node_code,pair_code,pair_code,vec_code,one_add_one_eq_two]; rfl

theorem prop_pos : prop (0:V) = ^⊤ := by rw [ATPortableBounded.GroundTrace.prop,node_code,add_zero,one_add_one_eq_two]; rfl
theorem prop_neg : prop (1:V) = ^⊥ := by
  rw [ATPortableBounded.GroundTrace.prop,node_code,show (1:V)+1+1=3 by norm_num]; rfl

theorem bool_pos (p q : V) : bool 0 p q = (p ^⋏ q) := by
  rw [ATPortableBounded.GroundTrace.bool,node_code,pair_code,add_zero,show (1:V)+1+(1+1)=4 by norm_num]; rfl
theorem bool_neg (p q : V) : bool 1 p q = (p ^⋎ q) := by
  rw [ATPortableBounded.GroundTrace.bool,node_code,pair_code,show (1:V)+1+(1+1)+1=5 by norm_num]; rfl

theorem quant_pos (p : V) : quant 0 p = ^∀ p := by
  rw [ATPortableBounded.GroundTrace.quant,node_code,add_zero,show (1:V)+1+(1+1)+(1+1)=6 by norm_num]; rfl
theorem quant_neg (p : V) : quant 1 p = ^∃ p := by
  rw [ATPortableBounded.GroundTrace.quant,node_code,show (1:V)+1+(1+1)+(1+1)+1=7 by norm_num]; rfl

theorem seen_iff (R : Table V) (k x y : V) :
    R.seen k x y ↔ ⟪k,x⟫ < R.bound ∧ Entry R.c R.d ⟪k,x⟫ (y+1) := by
  simp only [Table.seen,pair_code,Entry,lt_succ_iff_le]

open Classical in
theorem make_table (P : V → V → Prop) [Language.DefinableRel ℒₒᵣ P]
    (f : V → V → V) [Language.DefinableFunction₂ ℒₒᵣ f] (B : V) :
    ∃ T : Table V, ∀ k t v, T.seen k t v ↔ t+k ≤ B ∧ P k t ∧ v = f k t := by
  let g := fun i : V => if π₂ i + π₁ i ≤ B ∧ P (π₁ i) (π₂ i) then f (π₁ i) (π₂ i) + 1 else 0
  haveI : Language.DefinableFunction₁ ℒₒᵣ g := by
    have hd : Language.DefinableRel ℒₒᵣ (fun z i : V =>
        ((π₂ i + π₁ i ≤ B ∧ P (π₁ i) (π₂ i)) ∧ z = f (π₁ i) (π₂ i) + 1) ∨
        (¬ (π₂ i + π₁ i ≤ B ∧ P (π₁ i) (π₂ i)) ∧ z = 0)) := by arith_def
    apply hd.of_iff
    intro v
    change v 0 = g (v 1) ↔ _
    unfold g
    split_ifs with h <;> simp [h]
  obtain ⟨s,hs,hget⟩ := definable_rows g (⟪B,B⟫+1)
  obtain ⟨c,d,hcd⟩ := beta_table s s (fun i _ => nth_le s i)
  refine ⟨⟨⟪B,B⟫+1,c,d⟩,fun k t v => ?_⟩
  rw [seen_iff]
  change (⟪k,t⟫ < ⟪B,B⟫+1 ∧ Entry c d ⟪k,t⟫ (v+1)) ↔ _
  have get (h : ⟪k,t⟫ < ⟪B,B⟫ + 1) :
      Entry c d ⟪k,t⟫ (if t+k ≤ B ∧ P k t then f k t + 1 else 0) := by
    have h₀ := hcd _ (hs.symm ▸ h)
    rw [hget _ h] at h₀
    simpa only [g,pi₁_pair,pi₂_pair] using h₀
  constructor
  · rintro ⟨h,hv⟩
    have e := entry_unique hv (get h)
    split_ifs at e with he
    · exact ⟨he.1,he.2,add_right_cancel e⟩
    · exact ((lt_succ_iff_le.mpr (show (0:V) ≤ v by simp)).ne e.symm).elim
  · rintro ⟨hb,hP,rfl⟩
    have h := lt_succ_iff_le.mpr (pair_le_pair (le_add_self.trans hb) (le_self_add.trans hb))
    exact ⟨h,by simpa only [if_pos (And.intro hb hP)] using get h⟩

end
end PropSnd.NumeralRule.NativeTrace
