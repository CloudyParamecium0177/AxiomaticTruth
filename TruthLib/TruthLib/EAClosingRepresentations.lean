import TruthLib.EAClosingAssignment
import TruthLib.EAPaperInstanceGraphClosing

namespace TruthLib.EAClosingRepresentations
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open EATypedPrefix EAFieldLexer EASuccessorNumeral EALiteralSubstitution
open EAStrings EAWordScan EACanonicalRank
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem same_scan {p q : V → V} (hp : LocallyDelta0Function₁ p)
    (hq : LocallyDelta0Function₁ q) {w v n : V}
    (rows : ∀ i<n, p i=q i)
    (bp : ∀ i<n, 0<p i ∧ p i≤Exp.exp w)
    (bq : ∀ i<n, 0<q i ∧ q i≤Exp.exp v) :
    scanPrefix w p hp n=scanPrefix v q hq n := by
  have pred : LocallyDelta0Pred (fun k : V => k≤n → scanPrefix w p hp k=scanPrefix v q hq k) :=
    (LocallyDelta0.le (.var 0) (.const n)).imp
      (LocallyDelta0.eq (prefix_local w p hp) (prefix_local v q hq))
  have eq : ∀ k : V, k≤n → scanPrefix w p hp k=scanPrefix v q hq k := by
    apply LocallyDelta0Pred.succ_induction pred
    · simp [prefix_zero]
    · intro k ih hk
      have kl := (lt_add_one k).trans_le hk
      rw [prefix_succ,prefix_succ,show norm (p k) _=p k from ite_eq_left (bp k kl),
        show norm (q k) _=q k from ite_eq_left (bq k kl),rows k kl,ih kl.le]
  exact eq n le_rfl

theorem canonical_eq_dense {s a i e : V} (hc : EAPaperInstanceGraphClosing.Legal s a i)
    (lookup : ∀ x, FreeSlot (rawTokens s) i x →
      EA.znth a (rankBefore (EAPaperInstanceGraphClosing.maskOf (rawTokens s) i) x)=EA.znth e x) :
    EAPaperInstanceGraphClosing.close s a i=EAClosingAssignment.close s (EA.lh (rawTokens s)) e := by
  let t := rawTokens s
  let n := EA.lh t
  let m := EAPaperInstanceGraphClosing.maskOf t i
  have hn : i+1=n := hc.1
  have hpos : 0<n := hn ▸ zero_le.trans_lt (lt_add_one i)
  have hr := EAPaperInstanceGraph.complete_of_nonempty (s:=s) hpos
  have hi : n-1=i := by rw [←hn]; simp
  have row (k : V) (_ : k<n) : EAPaperInstanceGraphClosing.piece s n i m a k=EAClosingAssignment.words s n e k := by
    change selected t i _ (EAPaperInstanceGraphClosing.replacements m a) k = selected t (n-1) _ (EAClosingAssignment.replacement e) k
    rw [hi]
    by_cases ho : FreeOcc t i k (name t k)
    · simp [selected,EAPaperInstanceGraphClosing.replacements,EAClosingAssignment.replacement,numeralWord_pos,ho,lookup _ ⟨k,ho.1.1,ho⟩,m,t]
    · simp [selected,ho]
  have step := same_scan (EAPaperInstanceGraphClosing.piece_local s n i m a) (EAClosingAssignment.words_local s n e) row
    (fun _ h => EAPaperInstanceGraphClosing.piece_bounds hr i m a h) (fun _ h => EAClosingAssignment.words_admissible hr e h)
  rw [←EAPaperInstanceGraphClosing.out_is_close hc.2.2.1]
  change EAPaperInstanceGraphClosing.out s n i m a i=_
  change _ = EAClosingAssignment.close s n e
  change _ = scanPrefix (EAClosingAssignment.width s e) _ _ n
  rw [←step]
  simp [scanPrefix,show n≠0 from hpos.ne.symm,hi,EAPaperInstanceGraphClosing.out]

theorem canonical_eq_inflated {s a i : V} (hc : EAPaperInstanceGraphClosing.Legal s a i) :
    EAPaperInstanceGraphClosing.close s a i = EAClosingAssignment.close s (EA.lh (rawTokens s))
      (inflate (EAPaperInstanceGraphClosing.maskOf (rawTokens s) i) (rawTokens s+1) a) := by
  apply canonical_eq_dense hc
  intro x hx
  rw [inflate_lookup (lt_succ_iff_le.mpr (freeSlot_le hx)),
    ite_eq_left ((EAPaperInstanceGraphClosing.maskOf_iff _ _ _).2 hx)]

end TruthLib.EAClosingRepresentations
