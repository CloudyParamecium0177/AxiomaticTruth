import TruthLib.EALexicalSlice
import TruthLib.EARawHead

namespace TruthLib.EAPaperLeafChildGraph
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAFieldLexer TruthLib.EAStrings TruthLib.EALiteralSubstitution

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem boundary_eq_begin {s n j : V} (hj : j < n) :
    boundary s n j = beginToken s (log s) j := by
  rcases eq_zero_or_pos j with rfl | hj0
  · simp [boundary_zero,beginToken]
  · obtain ⟨k,rfl⟩ := eq_succ_of_pos hj0
    rw [boundary_succ ((lt_add_one k).trans hj),beginToken,
      ite_eq_right (zero_le.trans_lt (lt_add_one k)).ne',add_tsub_cancel_right]
    rfl

/-- Not merely equal decoded tokens: a raw lexical cut preserves the
entire original token word, in the corresponding right-based row. -/
theorem cut_tokenWord {s n p q : V} (hs : RawComplete s n) (hpq : p < q) (hqn : q ≤ n)
    {i : V} (hi : i < q-p) :
    let z := cutWord s (log s) (boundary s n p) (boundary s n q-boundary s n p)
    tokenWord s (log s) n ((n-q)+i) = tokenWord z (log z) (q-p) i := by
  let a := boundary s n p
  let b := boundary s n q
  let z := cutWord s (log s) a (b-a)
  let c := q-p
  let d := n-q
  let j := c-1-i
  have hdn : d+q=n := sub_add_self_of_le hqn
  have hpc : p+c=q := add_tsub_self_of_le hpq.le
  have hj : j < c := lt_of_le_of_lt tsub_le_self (pred_lt_self_of_pos (zero_le.trans_lt hi))
  have hjS : p+j < n := (add_lt_add_right hj p).trans_le (hpc.symm ▸ hqn)
  have hforward : n-1-(d+i) = p+j := by
    calc
      _ = q-(1+i) := by
        rw [tsub_tsub,show (1:V)+(d+i) = d+(1+i) from by ring,←hdn,add_tsub_add_eq_tsub_left]
      _ = p+(c-(1+i)) := by
        rw [←hpc,add_tsub_assoc_of_le (by rw [add_comm]; exact lt_iff_succ_le.mp hi)]
      _ = _ := congrArg (fun k : V => p+k) (tsub_tsub c 1 i).symm
  obtain ⟨hz,hr⟩ := cutRows hs hpq hqn
  change RawComplete z c at hz
  change ∀ i<c, lexRow s (log s) (p+i) =
    ⟪a+π₁ (lexRow z (log z) i),π₂ (lexRow z (log z) i)⟫ at hr
  have hEnd : cursor s (log s) (p+j) = a+cursor z (log z) j := by unfold cursor; rw [hr j hj,pi₁_pair]
  have hStart : beginToken s (log s) (p+j) = a+beginToken z (log z) j := by
    rw [← boundary_eq_begin hjS,← boundary_eq_begin hj]
    rcases eq_zero_or_pos j with he | hj0
    · rw [he,boundary_zero,add_zero,add_zero]
    · obtain ⟨k,he⟩ := eq_succ_of_pos hj0
      rw [he] at hj ⊢
      have hk := (lt_add_one k).trans hj
      rw [← add_assoc,boundary_succ ((add_lt_add_right hk p).trans_le (hpc.symm ▸ hqn)),
        boundary_succ hk,hr k hk,pi₁_pair]
  have hba : a ≤ b := boundary_mono hs hpq.le hqn
  have hBound : a+(b-a) ≤ log s := by rw [add_tsub_self_of_le hba]; exact boundary_le_width hs hqn
  let k := cursor z (log z) j - beginToken z (log z) j
  have hl : log z = b-a := log_block (frontField_lt _ _ _ _)
  have hc : beginToken z (log z) j+k ≤ b-a := by
    have hcu := cursor_bounds (hz.2.1 j hj)
    rw [show beginToken z (log z) j+k=cursor z (log z) j from add_tsub_self_of_le hcu.1.le,← hl]
    exact hcu.2
  have hf := (cutWord_embedding (s := s) hBound).2 (beginToken z (log z) j) k hc
  change frontField s (log s) (a+beginToken z (log z) j) k = frontField z (b-a) (beginToken z (log z) j) k at hf
  rw [← hl] at hf
  unfold tokenWord
  dsimp only
  rw [show n-q=d from rfl,hforward,hStart,hEnd,add_tsub_add_eq_tsub_left]
  change block k (frontField s (log s) (a+beginToken z (log z) j) k) = block k (frontField z (log z) (beginToken z (log z) j) k)
  rw [hf]

end TruthLib.EAPaperLeafChildGraph
