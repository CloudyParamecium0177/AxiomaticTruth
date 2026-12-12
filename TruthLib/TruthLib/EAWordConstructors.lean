import TruthLib.EABitFieldRoundTrip
import TruthLib.EAWordScan

/-! Total word constructors for the literal named prefix syntax. -/
namespace TruthLib.EAWordConstructors
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EAStrings EAFieldLexer

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def nameWidth (n : V) : V := if n=0 then 0 else log n+1

theorem nameWidth_lt (n : V) : n < Exp.exp (nameWidth n) := by
  by_cases h : n=0
  · subst n; simp [nameWidth]
  · rw [nameWidth,ite_eq_right h]
    exact code_lt (pos_iff_ne_zero.mpr h)

theorem nameWidth_canonical (n : V) :
    nameWidth n=0 ∨ nameWidth n-1 ∈ n := by
  by_cases h : n=0
  · left; simp [nameWidth,h]
  · right
    rw [nameWidth,ite_eq_right h,add_tsub_cancel_right]
    exact EA.log_mem_of_pos (pos_iff_ne_zero.mpr h)

noncomputable def fixedToken (tag : V) : V := block 4 tag

noncomputable def variableToken (tag name : V) : V := namedToken tag (nameWidth name) name

theorem fixedToken_pos (t : V) : 0 < fixedToken t := block_pos _ _
theorem variableToken_pos (t n : V) : 0 < variableToken t n := append_pos _ _
theorem fixedToken_width {tag : V} (ht : tag < Exp.exp 4) :
    log (fixedToken tag) = 4 := log_block ht

theorem variableToken_width {tag name : V} (ht : tag < Exp.exp 4) :
    log (variableToken tag name) = 4+nameWidth name+1+nameWidth name := by
  change log (append (append (append (block 4 tag) (block (nameWidth name) (EA.under (nameWidth name))))
    (block 1 0)) (block (nameWidth name) name)) = _
  rw [log_append (append_pos ..) (block_pos ..),log_block (nameWidth_lt name),
    log_append (append_pos ..) (block_pos ..),log_block (by simp : (0:V) < Exp.exp 1),
    log_append (block_pos ..) (block_pos ..),log_block ht,
    log_block (show EA.under (nameWidth name) < Exp.exp (nameWidth name) from pred_lt_self_of_pos (EA.exp_pos _))]

theorem scan_variableToken {pre tail tag name : V}
    (hp : 0 < pre) (ht : 0 < tail) (h₁ : tag ≤ 10)
    (h₂ : tag < Exp.exp 4) (h₃ : nameTag tag) :
    let s := append (append pre (variableToken tag name)) tail
    lexStep s (log s) (log pre) =
      ⟪log pre + log (variableToken tag name),⟪tag,name⟫⟫ := by
  dsimp only
  rw [variableToken_width h₂]
  simpa only [variableToken,add_assoc] using
    lex_named_token hp ht h₁ h₂ h₃ (nameWidth_lt name) (nameWidth_canonical name)

end TruthLib.EAWordConstructors
