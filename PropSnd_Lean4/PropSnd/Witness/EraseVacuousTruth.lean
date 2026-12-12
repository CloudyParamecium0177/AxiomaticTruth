import PropSnd.Witness.EraseVacuous
import PropSnd.Witness.Predicate

/-! Paper II, Appendix A. The replacement predicate, including its value outside the
sentence codes. -/
namespace PropSnd.Witness.EraseVacuous
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness Code

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- On illegal inputs the program returns the negation of the true equation 0=0. -/
def sentenceProg : Program :=
  .condEq .sentenceTest .one eraseProg (.neg (.eqn .zero .zero))

noncomputable def truth (T : V → Prop) (p : V) := T (sentenceProg.eval p)

theorem truth_sent (T : V → Prop) {p : V} (hp : Sent p) :
    truth T p ↔ T (erase p) := by
  simp [truth, sentenceProg, (Program.sentencePass p).2 hp, erase]

theorem typing {T : V → Prop} (cl : AtomBool T) {p : V} (h : truth T p) : Sent p := by
  by_contra hn
  have hd := mt (Program.sentencePass p).1 hn
  have hf : T (Code.neg (zeroEq : V)) := by simpa [truth, sentenceProg, hd, zeroEq] using h
  exact (cl.neg _ sentZeroEq).mp hf cl.atomTrue

theorem atomBool {T : V → Prop} (cl : AtomBool T) : AtomBool (truth T) where
  atom a b ha hb := by
    have hs : Sent (eqn a b) := fun x r => by rw [sub_eqn, ha x r, hb x r]
    simpa only [truth_sent T hs, erase_eqn] using cl.atom a b ha hb
  neg p hp := by
    rw [truth_sent T (sentNeg p hp), erase_neg, truth_sent T hp, cl.neg _ ((sent_erase p).mpr hp)]
  and p q hp hq := by
    rw [truth_sent T (sentAnd p q hp hq), erase_and, truth_sent T hp, truth_sent T hq,
      cl.and _ _ ((sent_erase p).mpr hp) ((sent_erase q).mpr hq)]

private theorem fullQuant {W T : V → Prop} (wc : WitnessClass W)
    (Q : ∀ v p, Sent (allQ v p) → FreeIn v p →
      (T (allQ v p) ↔ ∀ t, W t → T (replace v t p)))
    (v p : V) (hs : Sent (allQ v p)) :
    truth T (allQ v p) ↔ ∀ t, W t → truth T (replace v t p) := by
  rw [truth_sent T hs, erase_allQ]
  by_cases hv : FreeIn v p
  · have H : Sent (allQ v (erase p)) := by
      simpa only [erase_allQ, if_pos hv] using (sent_erase _).mpr hs
    rw [if_pos hv, Q v _ H ((freeIn_erase v p).mpr hv)]
    exact forall_congr' fun t => imp_congr_right fun hw => by
      rw [truth_sent T (Subst.sentInstanceTerm hs (wc.closed t hw)), erase_replace _ (wc.closed t hw)]
  · have eqSub (t : V) : replace v t p = p := not_not.mp (fun hn => hv ⟨t,hn⟩)
    obtain ⟨t, ht, -⟩ := wc.cover 0
    have hp : Sent p := eqSub t ▸ Subst.sentInstanceTerm hs (wc.closed _ ht)
    simp only [if_neg hv, eqSub, truth_sent T hp]
    exact ⟨fun h _ _ => h, fun h => h t ht⟩

theorem numeralClauses {T : V → Prop} (cl : NVClauses T) : Clauses (truth T) := by
  apply (wclauses_num_iff _).mp
  refine ⟨atomBool cl.toAtomBool, fullQuant witnessClass_num ?_⟩
  intro v p hs hv
  exact (cl.allQ v p hs hv).trans
    ⟨fun H t ⟨a, h⟩ => h ▸ H a, fun H a => H _ ⟨a,rfl⟩⟩

theorem termClauses {T : V → Prop} (cl : TermClausesNV T) : TermClauses (truth T) :=
  ⟨atomBool cl.toAtomBool, fullQuant witnessClass_term cl.allQ⟩

theorem regular {T : V → Prop} (h : Reg T) : Reg (truth T) := by
  intro p xs ts us dist lt lu terms hs hu
  have ct : ClosedUpTo (len xs) ts := fun i hi => (terms i hi).1
  have cu : ClosedUpTo (len xs) us := fun i hi => (terms i hi).2.1
  rw [truth_sent T hs, truth_sent T hu, erase_simul _ _ _ ct, erase_simul _ _ _ cu]
  exact h _ _ _ _ dist lt lu terms
    (erase_simul xs ts p ct ▸ (sent_erase _).mpr hs)
    (erase_simul xs us p cu ▸ (sent_erase _).mpr hu)

/-- A singleton simultaneous substitution is exactly the corresponding single substitution. -/
private theorem simul_one (v t p : V) : simul (concat 0 v) (concat 0 t) p = replace v t p := by
  unfold simul
  rw [len_concat, Tree.simulUpTo_concat rfl rfl]
  simp

/-- With full REG every closed-term universal clause is a numeral clause for the same predicate. -/
theorem numeralOfTerm {T : V → Prop} (cl : TermClauses T) (reg : Reg T) : Clauses T := by
  refine ⟨cl.toAtomBool, fun v p hs => (cl.allQ v p hs).trans ⟨fun h a => h _ (num_closed a), ?_⟩⟩
  intro h t ht
  let u := num (value t)
  have hu : Code.ClosedTerm u := num_closed _
  have hd : DistinctUpTo (len (concat 0 v)) (concat 0 v) := by
    intro i hi j hj _
    simp only [len_concat, len_nil, zero_add, lt_one_iff_eq_zero] at hi hj
    exact hi.trans hj.symm
  have he := reg p (concat 0 v) (concat 0 t) (concat 0 u) hd (by simp) (by simp) (by
    intro i hi
    simp only [len_concat, len_nil, zero_add, lt_one_iff_eq_zero] at hi
    subst i
    rw [concat_nth_len' _ _ (len_nil (V := V)), concat_nth_len' _ _ (len_nil (V := V))]
    exact ⟨ht, hu, (val_num _).symm⟩)
  simp only [simul_one] at he
  exact (he (Subst.sentInstanceTerm hs ht) (Subst.sentInstanceTerm hs hu)).mpr (h _)

theorem termNVToNumeral {T : V → Prop} (cl : TermClausesNV T) (reg : Reg T) :
    Clauses (truth T) := numeralOfTerm (termClauses cl) (regular reg)

theorem boundedInduction {T : V → Prop} (ind : IDelta0 T) : IDelta0 (truth T) :=
  idelta0_transfer sentenceProg.eval (fun _ => Iff.rfl) ind

end PropSnd.Witness.EraseVacuous
