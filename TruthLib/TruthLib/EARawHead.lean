import TruthLib.EARawTypedConstructors
import TruthLib.EALexicalSlice

namespace TruthLib.EATypedPrefix
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAFieldLexer TruthLib.EAStrings TruthLib.EALiteralSubstitution
open TruthLib.EAPaperLeafChildGraph

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- A literal one-row substring, including any variable/binder payload,
re-lexes as exactly one token with its original arity and tag. -/
theorem tokenWord_head_name {s n i : V} (h : RawComplete s n) (hi : i < n) :
    let w := tokenWord s (log s) n i
    let src := tokenize s (log s) n
    HeadPacket w (arity src i) (tag src i) ∧ name (tokenize w (log w) 1) 0 = name src i := by
  let j := n-1-i
  have hj : j < n := lt_of_le_of_lt tsub_le_self (pred_lt_self_of_pos (zero_le.trans_lt hi))
  have hStart : boundary s n j = beginToken s (log s) j := by
    rcases eq_zero_or_pos j with hx | hj0
    · simp [hx,boundary_zero,beginToken]
    · obtain ⟨k,hk⟩ := eq_succ_of_pos hj0
      rw [hk] at hj ⊢
      rw [boundary_succ ((lt_add_one k).trans hj),beginToken,
        ite_eq_right (zero_le.trans_lt (lt_add_one k)).ne',add_tsub_cancel_right]
      rfl
  have hNext : boundary s n (j+1) = cursor s (log s) j := boundary_succ hj
  have cut := cutRows h (lt_add_one j) (lt_iff_succ_le.mp hj)
  dsimp only at cut
  rw [hStart,hNext,show j+1-j = 1 by rw [add_comm,add_tsub_cancel_right]] at cut
  let w := tokenWord s (log s) n i
  change RawComplete w 1 ∧ _ at cut
  let src := tokenize s (log s) n
  let dst := tokenize w (log w) 1
  have hSrc : EA.Seq src ∧ EA.lh src = n := tokenize_table _ _ _
  have hDst : EA.Seq dst ∧ EA.lh dst = 1 := tokenize_table _ _ _
  have ht0 : EA.znth dst 0 = EA.znth src i := by
    unfold dst src
    rw [tokenize_entry (by simp : (0:V)<1),tokenize_entry hi]
    have hcmp := cut.2 0 (by simp)
    change lexRow s (log s) (j+0) = ⟪beginToken s (log s) j+π₁ (lexRow w (log w) 0),
      π₂ (lexRow w (log w) 0)⟫ at hcmp
    rw [add_zero] at hcmp
    change π₂ (lexRow w (log w) (1-1-0)) = π₂ (lexRow s (log s) j)
    rw [show (1:V)-1-0 = 0 by simp,hcmp,pi₂_pair]
  have ht : tag dst 0 = tag src i := by unfold tag; rw [ht0]
  have hn : name dst 0 = name src i := by unfold name; rw [ht0]
  have har : arity dst 0 = arity src i := by
    unfold arity
    simp [hSrc.1,hDst.1,hDst.2,hSrc.2,hi.not_ge,ht,hn]
  exact ⟨⟨cut.1,har,ht⟩,hn⟩

theorem tokenWord_head {s n i : V} (h : RawComplete s n) (hi : i < n) :
    let w := tokenWord s (log s) n i
    let src := tokenize s (log s) n
    HeadPacket w (arity src i) (tag src i) :=
  (tokenWord_head_name h hi).1

end TruthLib.EATypedPrefix
