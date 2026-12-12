import PropSnd.NumeralRule.NamedSuccessorTerminal
import PropSnd.NumeralRule.WitnessTable

namespace PropSnd.NumeralRule.WitnessVectorBase
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert
open PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
noncomputable section
local instance : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def copyRow : Program :=
  .ins (.pair Program.k (.entry Program.par Program.k)) Program.acc

private noncomputable def copyPrefix (k n : V) : V :=
  (Program.recN .zero copyRow).eval ⟪n,k⟫

private theorem copyPrefix_zero (k : V) : copyPrefix k 0 = 0 := by simp [copyPrefix]

private theorem copyPrefix_succ (k n : V) :
    copyPrefix k (n+1) = insert ⟪n,nth k n⟫ (copyPrefix k n) := by
  rw [copyPrefix,Program.eval_rec_succ]
  simp [copyPrefix,copyRow,Program.k,Program.par,Program.acc]

theorem copyPrefix_exact (k : V) :
    ∀ n, Seq (copyPrefix k n) ∧ lh (copyPrefix k n) = n ∧
      ∀ i < n, znth (copyPrefix k n) i = nth k i := by
  apply paInd
  · unfold copyPrefix
    arith_def
  · have h0 : Seq (0:V) ∧ lh (0:V)=0 := by
      simpa only [emptyset_def] using (And.intro (seq_empty (V:=V)) (lh_empty (V:=V)))
    exact ⟨(copyPrefix_zero k).symm ▸ h0.1,by rw [copyPrefix_zero]; exact h0.2,
      fun i hi => False.elim ((not_lt_of_ge (zero_le i)) hi)⟩
  · intro n ih
    have H : copyPrefix k (n+1) = copyPrefix k n ⁀' nth k n := by
      rw [copyPrefix_succ,seqCons,ih.2.1]
    rw [H]
    have hS := ih.1.seqCons (nth k n)
    refine ⟨hS,by simp [ih.1,ih.2.1],?_⟩
    intro i hi
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | h
    · have h0 := ih.1.znth (ih.2.1.symm ▸ h)
      exact (hS.znth_eq_of_mem (Seq.subset_seqCons _ _ h0)).trans (ih.2.2 i h)
    · subst i
      exact hS.znth_eq_of_mem (by simpa only [ih.2.1] using Seq.mem_seqCons (copyPrefix k n) (nth k n))

def vectorToSeqP : Program := .loop (.length .arg) .arg .zero copyRow

def vectorToSeq (k : V) : V := vectorToSeqP.eval k

private theorem vectorToSeq_eq (k : V) : vectorToSeq k = copyPrefix k (len k) := by
  simp [vectorToSeq,vectorToSeqP,copyPrefix,Program.loop]

theorem vectorToSeq_spec (k : V) :
    Seq (vectorToSeq k) ∧ lh (vectorToSeq k) = len k ∧
      ∀ i < len k, znth (vectorToSeq k) i = nth k i := by
  rw [vectorToSeq_eq]
  exact copyPrefix_exact k _

theorem vectorToSeq_append (k v : V) :
    vectorToSeq (concat k v) = vectorToSeq k ⁀' v := by
  let J := vectorToSeq k
  let J' := vectorToSeq (concat k v)
  have hs := (vectorToSeq_spec k).1
  have hS := (vectorToSeq_spec (concat k v)).1
  have hlen := (vectorToSeq_spec k).2.1
  have hlen' := (vectorToSeq_spec (concat k v)).2.1
  have hE : lh J' = lh (J ⁀' v) := by simp [J',J,hlen,hlen',hs]
  refine Seq.lh_ext hS (hs.seqCons v) hE ?_
  intro i x y hx hy
  have hi := hS.lt_lh_of_mem hx
  change i < lh J' at hi
  simp only [J',hlen',len_concat] at hi
  rw [← hS.znth_eq_of_mem hx,← (hs.seqCons v).znth_eq_of_mem hy,
    (vectorToSeq_spec _).2.2 i (by simpa using hi)]
  rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | h
  · rw [concat_nth_lt _ _ h]
    have e := hs.znth (hlen.symm ▸ h)
    have hM := Seq.subset_seqCons J v e
    exact (((hs.seqCons v).znth_eq_of_mem hM).trans ((vectorToSeq_spec k).2.2 i h)).symm
  · subst i
    rw [concat_nth_len]
    have hn : lh J = len k := hlen
    have H : (⟪len k,v⟫ : V) ∈ J ⁀' v := hn ▸ Seq.mem_seqCons J v
    exact ((hs.seqCons v).znth_eq_of_mem H).symm

/-- The existing native PA checker receives a separately compiled list
before checking any proof codes. -/
def vectorNamedProvability : Semisentence ℒₒᵣ 2 :=
  “K w. ∃ J, !vectorToSeqP.graph J K ∧ !namedProvability J w”

theorem vectorNamedProvability_exact (v : Fin 2 → V) :
    Semiformula.Evalbm V v vectorNamedProvability ↔
      FinitePAProof.Provable (encodePremises (vectorToSeq (v 0))) (encodeFormula (v 1)) := by
  simp [vectorNamedProvability,vectorToSeq,(vectorToSeqP.impl (V:=V)).spec.iff,namedProvability_exact]

end
end PropSnd.NumeralRule.WitnessVectorBase
