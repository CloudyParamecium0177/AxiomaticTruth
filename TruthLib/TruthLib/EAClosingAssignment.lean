import TruthLib.EACanonicalRank
import TruthLib.EASuccessorNumeral
import TruthLib.EAWordIntervals
import TruthLib.EALiteralSubstitution

/-! Actual simultaneous numeral closing on raw packets. In particular
canonical restriction really preserves the resulting bit string even
when the numerical bound used by the internal scan changes. -/
namespace TruthLib.EAClosingAssignment
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EATypedPrefix EAFieldLexer EASuccessorNumeral EALiteralSubstitution
open EAStrings EAWordScan EACanonicalRank
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

noncomputable def replacement (e i : V) : V := numeralWord (EA.znth e i)
theorem replacement_local (e : V) : LocallyDelta0Function₁ (replacement e) :=
  numeralWord_local.comp₁ (LocallyDelta0Function.znth.comp₂ (.const e) (.var 0))

noncomputable def words (s n e : V) := selected (rawTokens s) (n-1)
  (tokenWord s (log s) n) (replacement e)
theorem words_local (s n e : V) : LocallyDelta0Function₁ (words s n e) :=
  selected_local _ _ (tokenWord_local ..) (replacement_local e)

noncomputable def width (s e : V) := (log s+1)+(4*(e+1)+1)
noncomputable def close (s n e : V) : V :=
  scanPrefix (width s e) (words s n e) (words_local s n e) n

theorem words_admissible {s n : V} (hs : RawComplete s n) (e : V) {i : V} (hi : i<n) :
    0 < words s n e i ∧ words s n e i ≤ Exp.exp (width s e) := by
  unfold words selected
  split
  · refine ⟨numeralWord_pos _, (numeralWord_bound _).le.trans (EA.exp_monotone_le.mpr ?_)⟩
    exact (add_le_add_left (Arithmetic.mul_le_mul_left (a:=4)
      (add_le_add_left (EA.znth_le e _) 1)) 1).trans le_add_self
  · obtain ⟨hp,hb⟩ := tokenWord_bound hs.2 hi
    exact ⟨hp, hb.trans (EA.exp_monotone_le.mpr le_self_add)⟩

/-- Pointwise equality on the *actual* free names, not equality
of the dense sequences or of their numerical bounds, determines the
literal closing result. -/
theorem close_eq_on_free {s n : V} (hs : RawComplete s n) {e f : V}
    (values : ∀ x, FreeSlot (rawTokens s) (n-1) x → EA.znth e x = EA.znth f x) :
    close s n e = close s n f := by
  have hrow (i : V) : words s n e i = words s n f i := by
    unfold words selected replacement
    by_cases ho : FreeOcc (rawTokens s) (n-1) i (name (rawTokens s) i)
    · rw [values _ ⟨i,ho.1.1,ho⟩]
    · simp [ho]
  let l := scanPrefix (width s e) (words s n e) (words_local s n e)
  let r := scanPrefix (width s f) (words s n f) (words_local s n f)
  have hp : LocallyDelta0Pred (fun k : V => k ≤ n → l k = r k) :=
    (LocallyDelta0.le (.var 0) (.const n)).imp (LocallyDelta0.eq
      (prefix_local _ _ (words_local s n e)) (prefix_local _ _ (words_local s n f)))
  have step : ∀ k, k ≤ n → l k = r k := by
    apply LocallyDelta0Pred.succ_induction hp
    · simp [l,r,prefix_zero]
    · intro k ih hk
      have hkn := (lt_add_one k).trans_le hk
      unfold l r
      rw [prefix_succ,prefix_succ,
        show norm (words s n e k) _ = words s n e k from ite_eq_left (words_admissible hs e hkn),
        show norm (words s n f k) _ = words s n f k from ite_eq_left (words_admissible hs f hkn),
        hrow]
      exact congrArg _ (ih hkn.le)
  exact step n le_rfl

/-- The canonical list of values, restricted to precisely FV and then
inflated back, gives byte-for-byte the same closed formula. -/
theorem close_restrict_inflate {s n : V} (hs : RawComplete s n) (e : V) :
    ∃ mask a : V,
      (∀ x, x ∈ mask ↔ FreeSlot (rawTokens s) (n-1) x) ∧
      EA.Seq a ∧ EA.lh a = rankBefore mask (rawTokens s+1) ∧
      (∀ x < rawTokens s+1, x ∈ mask →
        EA.znth a (rankBefore mask x) = EA.znth e x) ∧
      close s n (inflate mask (rawTokens s+1) a) = close s n e := by
  obtain ⟨m,hm,_⟩ := actual_free_domain (rawTokens s) (n-1)
  obtain ⟨a,ha,_⟩ := restrict_assignment m (rawTokens s+1) e
  refine ⟨m,a,hm.2,ha.1,ha.2.1,ha.2.2,close_eq_on_free hs ?_⟩
  intro x hx
  have hb : x < rawTokens s + 1 := lt_succ_iff_le.mpr (freeSlot_le hx)
  rw [inflate_lookup hb,ite_eq_left ((hm.2 x).2 hx),ha.2.2 x hb ((hm.2 x).2 hx)]

end TruthLib.EAClosingAssignment
