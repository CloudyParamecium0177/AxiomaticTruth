import PropSnd.NumeralRule.PositiveHistoryInduction
import PropSnd.Hilbert.Object

/-! A bounded truth table for the unrestricted original predicate, obtained
from one instance of its actual bounded induction scheme. All CRT
witnesses and the fixed bound are arithmetic; no truth-language
induction is used on an unbounded existence formula. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object
open scoped LO.FirstOrder.Arithmetic
open private crt crt_expand from PropSnd.Hilbert.Beta

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def modQ (d i : V) := (i+1)*d+1

private theorem mod_pos (d i : V) : 0 < modQ d i := modulus_pos d i

private theorem mod_one_lt (d i : V) (hd : 0 < d) : 1 < modQ d i := by
  unfold modQ
  have h : 0 < (i+1)*d := mul_pos (by simp) hd
  simpa using h

private theorem fit_true_bit (c d i : V) (hd : 0 < d) :
    (∃ q ≤ c, c = q*modQ d i+1) ↔ c % modQ d i = 1 := by
  have e : Entry c d i 1 ↔ ∃ q ≤ c, c = q*modQ d i+1 :=
    and_iff_right (mod_one_lt d i hd)
  exact e.symm.trans ((entry_iff c d i 1).trans eq_comm)

/-- Arithmetic local correction at exactly one new position while the
previous remainders are retained. A fixed externally supplied common multiple
serves as bound for all choices made by the truth-induction instance. -/
private theorem repair (m d Q c k e : V) (hd : 0 < d) (hQ : 0 < Q)
    (hmult : ∀ i < m, modQ d i ∣ Q)
    (hdiv : ∀ δ, 0 < δ → δ < m → δ ∣ d)
    (hk : k < m) (he : e < modQ d k) :
    ∃ c' < Q, (∀ i < k, c' % modQ d i = c % modQ d i) ∧ c' % modQ d k = e := by
  obtain ⟨_,A,_,kill,inv⟩ := crt (0:V) m d hd hdiv
    (fun i _ => by simp) k hk.le
  obtain ⟨w,hw⟩ := inv k hk le_rfl
  let μ := modQ d k
  have pos : 0 < μ := mod_pos d k
  let r := e + μ - c % μ
  have hr : c % μ+r = e+μ :=
    add_tsub_cancel_of_le ((mod_lt c pos).le.trans le_add_self)
  let n := c + w*r*A
  have ngood (i : V) (hi : i < k) : n % modQ d i = c % modQ d i := by
    have hA : modQ d i ∣ A := mod_eq_zero_iff_dvd.mp (kill i hi)
    exact mod_add_remove_right_of_dvd (hA.mul_left _) (mod_pos d i)
  have nnow : n % μ = e := by
    have h1 : c = μ * (c / μ) + c % μ := (div_add_mod c μ).symm
    have h2 : w*A = μ*(w*A/μ)+1 := by
      have h := div_add_mod (w*A) μ
      change w * A % μ = 1 at hw
      rw [hw] at h
      exact h.symm
    have eq : n = (c / μ + r * (w*A/μ) + 1)*μ+e :=
      crt_expand c μ r w A e h1 h2 hr
    rw [eq,mod_mul_add_of_lt _ _ he]
  have shrink (i : V) (hi : i < m) : (n%Q)%modQ d i = n%modQ d i :=
    by
      have dQ : modQ d i ∣ Q * (n / Q) := (hmult i hi).mul_right _
      calc
        (n%Q)%modQ d i = (n%Q + Q*(n/Q))%modQ d i :=
          (mod_add_remove_right_of_dvd dQ (mod_pos d i)).symm
        _ = n%modQ d i := by rw [add_comm, div_add_mod]
  exact ⟨n%Q, mod_lt _ hQ, fun i hi => (shrink i (hi.trans hk)).trans (ngood i hi),
    (shrink k hk).trans nnow⟩

private def bIff (p q : BFormula n) : BFormula n := .conj (bImp p q) (bImp q p)

/-- Free variable order [k,d,Q,m]. Under the three binders, order is
[q,i,c,k,d,Q,m], and the truth atom applies to i, unrestricted. -/
def sourceCodingB : BFormula 4 :=
  .exLt (.var 2)
    (bAllLt (.var 1)
      (bImp (.less (.var 0) (.var 5))
        (bIff (.truth (.var 0))
          (.exLt (.succ (.var 1))
            (.eqt (.var 2)
              (.succ (.mul (.var 0) (.succ (.mul (.succ (.var 1)) (.var 4))))))))))

private def prefixRead (U : V → Prop) (m d c k : V) : Prop :=
  ∀ i < k, i < m → (U i ↔ c % modQ d i = 1)

private theorem readImp (U : V → Prop) (p q : BFormula n) (e : V) :
    (bImp p q).holdsRaw U e ↔ (p.holdsRaw U e → q.holdsRaw U e) := by
  classical
  simp [bImp,BFormula.holdsRaw]

private theorem readIff (U : V → Prop) (p q : BFormula n) (e : V) :
    (bIff p q).holdsRaw U e ↔ (p.holdsRaw U e ↔ q.holdsRaw U e) := by
  simp only [bIff,BFormula.holdsRaw,readImp]
  exact iff_def.symm

private theorem readAll (U : V → Prop) (t : BTerm n) (p : BFormula (n+1)) (e : V) :
    (bAllLt t p).holdsRaw U e ↔ ∀ i < t.val e, p.holdsRaw U (adjoin i e) := by
  classical
  simp [bAllLt,BFormula.holdsRaw]

theorem sourceCodingB_read (U : V → Prop) (d Q m k : V) (hd : 0 < d) :
    sourceCodingB.holdsRaw U (adjoin k (packV ![d,Q,m])) ↔
      ∃ c < Q, prefixRead U m d c k := by
  rw [show packV ![d,Q,m] = adjoin d (adjoin Q (adjoin m 0)) from rfl]
  have c06 : ((↑(0 : Fin 6) : ℕ) : V) = (0 : V) := by
    change (((0 : ℕ) : V)) = (0 : V)
    exact Nat.cast_zero
  have c07 : ((↑(0 : Fin 7) : ℕ) : V) = (0 : V) := by
    change (((0 : ℕ) : V)) = (0 : V)
    exact Nat.cast_zero
  have c15 : ((↑(1 : Fin 5) : ℕ) : V) = (1 : V) := by
    change (((1 : ℕ) : V)) = (1 : V)
    exact Nat.cast_one
  have c16 : ((↑(1 : Fin 6) : ℕ) : V) = (1 : V) := by
    change (((1 : ℕ) : V)) = (1 : V)
    exact Nat.cast_one
  have c17 : ((↑(1 : Fin 7) : ℕ) : V) = (1 : V) := by
    change (((1 : ℕ) : V)) = (1 : V)
    exact Nat.cast_one
  have c24 : ((↑(2 : Fin 4) : ℕ) : V) = (2 : V) := by
    change (((2 : ℕ) : V)) = (2 : V)
    exact Nat.cast_ofNat
  have c27 : ((↑(2 : Fin 7) : ℕ) : V) = (2 : V) := by
    change (((2 : ℕ) : V)) = (2 : V)
    exact Nat.cast_ofNat
  have c47 : ((↑(4 : Fin 7) : ℕ) : V) = (4 : V) := by
    change (((4 : ℕ) : V)) = (4 : V)
    exact Nat.cast_ofNat
  have c56 : ((↑(5 : Fin 6) : ℕ) : V) = (5 : V) := by
    change (((5 : ℕ) : V)) = (5 : V)
    exact Nat.cast_ofNat
  simp only [sourceCodingB,readImp,readIff,readAll,BFormula.holdsRaw,BTerm.val,BTerm.compile,
    Program.eval_constant,Program.eval_arg,Program.eval_entry,Program.eval_one,
    Program.eval_plus,Program.eval_times,c06,c07,c15,c16,c17,c24,c27,c47,c56,
    nth_adjoin_zero,nth_adjoin_one,nth_adjoin_ofNat]
  simp only [Nat.reduceSub,Nat.cast_one,Nat.cast_ofNat,nth_adjoin_zero,nth_adjoin_one,nth_adjoin_ofNat]
  change (∃ c < Q, ∀ i < k, i < m → (U i ↔ ∃ q < c+1, c = q*modQ d i+1)) ↔ _
  simp only [prefixRead,lt_succ_iff_le,fit_true_bit _ _ _ hd]

/-- Cut off all the tests at m. The parameters d and Q are held fixed
through the entire truth-induction argument, including for nonstandard m. -/
theorem sourceBoundedRemainders {U : V → Prop}
    (ind : (expanded U).toStruc ⊧ inductionSentenceRaw sourceCodingB) (m : V) :
    ∃ c d : V, ∀ i < m, U i ↔ c % modQ d i = 1 := by
  classical
  let d := factorial (m+1)
  have hd : 0 < d := factorial_pos _
  let Q := factorial (modQ d m)
  have hQ : 0 < Q := factorial_pos _
  have hdiv : ∀ δ, 0 < δ → δ < m → δ ∣ d := by
    intro δ hp hm
    exact factorial_multiple _ _ hp (hm.le.trans (le_of_lt (lt_add_one _)))
  have hmul : ∀ i < m, modQ d i ∣ Q := by
    intro i hi
    apply factorial_multiple _ _ (mod_pos _ _)
    unfold modQ
    exact add_le_add_right (mul_le_mul_right' (add_le_add_right hi.le 1) _) 1
  have main := (models_inductionSentenceRaw U sourceCodingB).mp ind ![d,Q,m]
  have c := main ((sourceCodingB_read U d Q m 0 hd).mpr
    ⟨0,hQ,fun i hi => False.elim ((not_lt_of_ge (zero_le i)) hi)⟩) (by
      intro k old
      obtain ⟨c,hc,hread⟩ := (sourceCodingB_read U d Q m k hd).mp old
      apply (sourceCodingB_read U d Q m (k+1) hd).mpr
      by_cases hk : k < m
      · let e := if U k then (1:V) else 0
        have he : e < modQ d k := by
          unfold e
          split
          · exact mod_one_lt d k hd
          · exact mod_pos d k
        obtain ⟨c',hc',pr,last⟩ := repair m d Q c k e hd hQ hmul hdiv hk he
        refine ⟨c',hc',?_⟩
        intro i hi hm
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h|rfl
        · rw [pr i h]
          exact hread i h hm
        · rw [last]
          by_cases h : U i <;> simp [e,h]
      · refine ⟨c,hc,fun i _ hm => hread i (hm.trans_le (le_of_not_gt hk)) hm⟩) m
  obtain ⟨c,_,hr⟩ := (sourceCodingB_read U d Q m m hd).mp c
  exact ⟨c,d,fun i hi => hr i hi hi⟩

/-- The source table used by the cofinal-stage merge. Obtained from
the source's actual IΔ₀(U) instance, not from Θ. -/
theorem raw_bounded_truth_table {U : V → Prop}
    (ind : (expanded U).toStruc ⊧ inductionSentenceRaw sourceCodingB) :
    ∀ B : V, ∃ v, ∀ e ≤ B, U e ↔ nth v e = 1 := by
  intro B
  obtain ⟨c,d,h⟩ := sourceBoundedRemainders (V := V) ind (B+1)
  let r : Program := .modulo (.fst Program.par)
    (.plus (.times (.plus Program.k .one) (.snd Program.par)) .one)
  refine ⟨Program.tab r (B+1) ⟪c,d⟫,fun e he => ?_⟩
  rw [Program.tab_entry _ _ _ _ (lt_succ_iff_le.mpr he)]
  simpa [r,Program.par,Program.k,modQ] using h e (lt_succ_iff_le.mpr he)

theorem raw_bounded_truth_table_CT0 {U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0) :
    ∀ B : V, ∃ v, ∀ e ≤ B, U e ↔ nth v e = 1 :=
  raw_bounded_truth_table (ct.models_set (Or.inr ⟨⟨3,sourceCodingB⟩,rfl⟩))

/-- The merge now needs only the original CT0 model, sentence sign tables,
and the required agreement away from sentence codes. -/
theorem theta_history_merge_CT0 {S U : V → Prop}
    (ct : (expanded U).toStruc ⊧* CT0)
    (stable : ∀ e, ¬ Code.Sent e → (S e ↔ U e))
    (signs : ∀ B : V, ∃ v, ∀ e ≤ B, Code.Sent e → (S e ↔ WitnessTable.bit v e = 1)) :
    ThetaInduction S :=
  theta_with_unchanged_other stable (raw_bounded_truth_table_CT0 ct) signs

end PropSnd.NumeralRule.PositiveHistory
