import PropSnd.Hilbert.IteratedSelectorSyntax
import PropSnd.Witness.ContextSelector

namespace PropSnd.Hilbert.IteratedSelector
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert.Progression
open PropSnd.Witness PropSnd.Witness.ContextIteration PropSnd.Witness.ContextSelector
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

open private rowProg prm row_inst matrix_subst matrix_only matrix_truth from PropSnd.Hilbert.IteratedSelectorMatrix

open private orbitValues orbitValues_nth selector_eval selector_legal from PropSnd.Hilbert.IteratedSelectorSyntax

theorem selector_accuracy {T : V → Prop} (cl : TermClauses T) (ps : SndH T)
    {C u d s : V} (hC : OnlyVariable 0 C) (hu : ClosedTerm u) (hs : SentSeq s) (hb : len s ≤ d)
    (ends : value (iter 0 C d u) ≠ value (iter 0 C (d+factorial d) u))
    (good : ∀ i < d, GoodAt T (value (iter 0 C i u))) :
    T (selectorP.eval ⟪⟪C,⟪u,d⟫⟫,s⟫) ↔ ∃ i < len s, T (nth s i) := by
  rw [selector_eval C u d s]
  by_cases hz : len s = 0
  · rw [if_pos hz]
    simp [hz, cl.neg _ sentZeroEq, cl.toAtomBool.atomTrue]
  · rw [if_neg hz]
    let e := orbitValues C u (len s)
    let mat := MatrixFold.matrix (rowProg false) (prm C u d 0 s) (len s)
    have hOnly : Only 0 (Code.and (memberGuard (variableTerm 0) e (len s)) mat) := by
      intro v r hv
      rw [sub_and, memberGuard_only _ _ v r hv, matrix_only C u d s hC hu hs v r hv]
    let wc := witnessClass_term (V := V)
    let wcT := (wclauses_term_iff T).mpr cl
    rw [WClauses.truth_exQ wcT wc (sent_ex hOnly)]
    have iffCore (t : V) (ht : ClosedTerm t) :
        T (replace 0 t (Code.and (memberGuard (variableTerm 0) e (len s)) mat)) ↔
          ∃ i < len s, value t = value (iter 0 C i u) ∧ T (nth s i) := by
      have hmatrix := MatrixFold.matrixSent (rowProg true) (prm C u d t s) (len s)
        (fun j _ => by rw [row_inst]; exact sentAnd _ _ (row_closed _ _ _ _ _ hC hu ht) (sentEntry hs j))
        (len s) le_rfl
      rw [sub_and, memberGuard_subst, matrix_subst C u d t s hs,
        cl.and _ _ (memberGuard_closed ht e _) hmatrix, memberGuard_truth wc wcT ht]
      constructor
      · rintro ⟨⟨i, hi, hv⟩,hm⟩
        rw [show nth e i = _ from orbitValues_nth C u (len s) i hi] at hv
        exact ⟨i,hi,hv,(matrix_truth cl.toAtomBool ps hC hu hs ht ends hi hb (good i (hi.trans_le hb)) hv).mp hm⟩
      · rintro ⟨i,hi,hv,hm⟩
        exact ⟨⟨i,hi,hv.trans (orbitValues_nth _ _ _ _ hi).symm⟩,
          (matrix_truth cl.toAtomBool ps hC hu hs ht ends hi hb (good i (hi.trans_le hb)) hv).mpr hm⟩
    constructor
    · rintro ⟨t,ht,hm⟩
      obtain ⟨i,hi,_,hp⟩ := (iffCore t ht).mp hm
      exact ⟨i,hi,hp⟩
    · rintro ⟨i,hi,hp⟩
      have ht := closed_iter _ _ _ hC hu i
      exact ⟨_,ht,(iffCore _ ht).mpr ⟨i,hi,rfl,hp⟩⟩

/-- The general iterate-context variant at the end of §5.3. The data may vary
with the internally chosen bound d; it need not be a parameter-free choice. -/
theorem propRef_of_iterateRegularity {T : V → Prop} (cl : TermClauses T) (ps : SndH T)
    (data : ∀ d > 0, ∃ C u : V, OnlyVariable 0 C ∧ ClosedTerm u ∧
      value (iter 0 C d u) ≠ value (iter 0 C (d+factorial d) u) ∧
      ∀ i < d, GoodAt T (value (iter 0 C i u))) : PropRefH T := by
  intro Γ f _ prem _ ⟨p,hp⟩
  obtain ⟨C,u,hC,hu,ends,good⟩ := data (len p+1) (by simp)
  exact proof_sound_bounded selectorP ⟪C,⟪u,len p+1⟫⟫ (len p+1) ⟨cl.neg,cl.and⟩ ps
    (fun _ hs _ => selector_legal hC hu hs)
    (fun _ hs hb => selector_accuracy cl ps hC hu hs hb ends good)
    hp (le_of_lt (lt_succ_iff_le.mpr le_rfl)) prem

/-- In particular, good values at all internal powers of two suffice. -/
theorem propRef_of_powerRegularity {T : V → Prop} (cl : TermClauses T) (ps : SndH T)
    (good : PowerRegularity T) : PropRefH T := by
  apply propRef_of_iterateRegularity cl ps
  intro d _
  refine ⟨doublingContext,num 1,doubling_only,num_closed _,doubling_endpoints d,?_⟩
  intro i _
  change GoodAt T (value (doublingCode i))
  rw [doublingCode_value]
  exact good i

end PropSnd.Hilbert.IteratedSelector
