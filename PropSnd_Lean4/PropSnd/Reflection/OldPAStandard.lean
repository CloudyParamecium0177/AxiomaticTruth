import PropSnd.Reflection.OldKernelBoolean
import PropSnd.Reflection.FoundationQuantDualStep
import PropSnd.Reflection.FoundationExactAtoms
import PropSnd.Definability.TemplateTermQuote

namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open PropSnd.Definability
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

/-- The literal finite-list recognizer has no extra nonstandard axioms. -/
private theorem finite_recognizer_iff {l : List (Sentence ℒₒᵣ)} {p : V} :
    Semiformula.Evalbm V ![p] (Theory.Δ₁.ofList l).ch.val ↔
      ∃ φ ∈ l, p = (⌜φ⌝ : V) := by
  induction l with
  | nil => simp [Theory.Δ₁.ofList, Theory.Δ₁.ofEq, Theory.Δ₁.empty]
  | cons φ l ih =>
    let U : Theory ℒₒᵣ := {ψ | ψ ∈ l}
    letI : U.Δ₁ := Theory.Δ₁.ofList l
    have h : p ∈ U.Δ₁Class ↔ ∃ ψ ∈ l, p = (⌜ψ⌝ : V) := ih
    simp [Theory.Δ₁.ofList, Theory.Δ₁.ofEq, Theory.Δ₁.add, Theory.Δ₁.singleton, h,
      FirstOrder.Sentence.quote_eq_encode, numeral_eq_natCast, U]

theorem paMinus_recognizer_iff {p : V} :
    Semiformula.Evalbm V ![p]
      (Theory.Δ₁.ofFinite (𝗣𝗔⁻ : ArithmeticTheory) PeanoMinus.finite).ch.val ↔
      ∃ φ ∈ (𝗣𝗔⁻ : ArithmeticTheory), p = (⌜φ⌝ : V) := by
  unfold Theory.Δ₁.ofFinite
  change Semiformula.Evalbm V ![p]
    (Theory.Δ₁.ofList PeanoMinus.finite.toFinset.toList).ch.val ↔ _
  rw [finite_recognizer_iff]
  simp



open private finalNamedSlots_tempFixed from PropSnd.Reflection.FoundationQuantDualStep

private noncomputable def sourceQuote {n} (φ : Semisentence ℒₒᵣ n) : V := ⌜φ⌝

private def Ready {n} (d w e f : V) (u : Fin n → V) : Prop :=
  len w = n ∧
  (∀ i < len w, ∃ x, d ≤ x ∧ x % 4 = 0 ∧ x ≠ 0 ∧ w.[i] = Code.variableTerm x) ∧
  (∀ i < (n : V), tvalE e w.[i] = (matrixToVec u).[i]) ∧
  (∀ i, lookupE e (i*2+1) = f.[i])

private theorem Ready.bound {n} {d d' w e f : V} {u : Fin n → V}
    (h : Ready d w e f u) (hle : d' ≤ d) : Ready d' w e f u := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro i hi
  obtain ⟨x,hx,hxmod,hxz,he⟩ := h.2.1 i hi
  exact ⟨x,hle.trans hx,hxmod,hxz,he⟩

private theorem Ready.finalSlots {n} {d w e f : V} {u : Fin n → V}
    (h : Ready d w e f u) : FinalNamedSlots w := by
  intro i hi
  obtain ⟨x,_,hxmod,_,he⟩ := h.2.1 i hi
  exact ⟨x,hxmod,he⟩

private theorem Ready.guard {n} {d w e f : V} {u : Fin n → V}
    (h : Ready d w e f u) : ∀ i < (n : V), Code.replaceTerm 0 0 w.[i] = w.[i] := by
  intro i hi
  obtain ⟨x,_,_,hxz,he⟩ := h.2.1 i (h.1.symm ▸ hi)
  simp [he,hxz]

private theorem Ready.push {n} {d x w e f : V} {u : Fin n → V}
    (h : Ready d w e f u) (hx : x < d) (hm : x % 4 = 0) (hn : x ≠ 0) (a : V) :
    Ready x (Code.variableTerm x ∷ w) (concat e ⟪x,a⟫) f (a :> u) := by
  refine ⟨by simp [h.1,Nat.cast_succ], ?_,?_,?_⟩
  · intro i hi
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · exact ⟨x,le_rfl,hm,hn,by simp⟩
    · obtain ⟨y,hy,hm,hn,he⟩ := h.2.1 j (by simpa using hi)
      exact ⟨y,hx.le.trans hy,hm,hn,by simpa using he⟩
  · intro i hi
    rcases zero_or_succ i with rfl | ⟨j,rfl⟩
    · simp [matrixToVec_succ, tvalE_var, lookupE_concat]
    · have hj : j < (n : V) := by simpa [Nat.cast_succ] using hi
      obtain ⟨y,hy,_,_,he⟩ := h.2.1 j (h.1.symm ▸ hj)
      have hv := h.2.2.1 j hj
      rw [he, tvalE_var] at hv
      simp [matrixToVec_succ, he, tvalE_var, lookupE_concat, ne_of_lt (hx.trans_le hy), hv]

  · intro i
    have hne : x ≠ i*2+1 := by
      intro he
      have hi := congrArg (fun y : V => y % 2) he
      have hx : x % 2 = 0 := by
        have hdiv : (2 : V) ∣ 4 := ⟨2, by exact_mod_cast (by decide : (4:ℕ) = 2*2)⟩
        exact mod_eq_zero_iff_dvd.mpr (dvd_trans hdiv (mod_eq_zero_iff_dvd.mp hm))
      simp [hx, mod_mul_add] at hi
    rw [lookupE_concat, if_neg hne, h.2.2.2]

private theorem quote_term_eval {n} (u : Fin n → V) (e : V) (t : ClosedSemiterm ℒₒᵣ n) :
    PropSnd.Definability.CanonicalTermValue.value (matrixToVec u) e (⌜t⌝ : V) =
      FirstOrder.Semiterm.val (standardModel V) u Empty.elim t :=
  value_quote _ _ _ (matrixToVec_nth _) _



private theorem read_quote_atom {D : V → V → Prop} (cs : CSClauses D)
    {n k} (R : (ℒₒᵣ).Rel k) (v : Fin k → ClosedSemiterm ℒₒᵣ n)
    {d w e f : V} {u : Fin n → V} (h : Ready d w e f u) :
    Dx D (foundationEnvFormula w (sourceQuote (.rel R v))) e ↔
      FirstOrder.Semiformula.Evalbm V u (.rel R v) := by
  simp only [sourceQuote, FirstOrder.Sentence.quote_def, Rewriting.emb, FirstOrder.Semiformula.rew_rel,
    FirstOrder.Semiformula.quote_rel]
  have hR := codeIn_rel_quote (L := ℒₒᵣ) (V := V) R
  let vec := fun i => (⌜(Rew.emb : Rew ℒₒᵣ Empty n ℕ n) (v i)⌝ : Bootstrapping.Semiterm V ℒₒᵣ n)
  have hw := SemitermVec.isSemitermVec (L := ℒₒᵣ) vec
  change Dx D (foundationEnvFormula w (^rel (k : V) (⌜R⌝ : V) (SemitermVec.val vec))) e ↔ _
  rw [foundationEnvFormula_atom_truth cs hR hw h.2.2.1 h.2.2.2 h.guard]
  cases R with
  | eq =>
    change ((if (⌜Language.ORing.Rel.eq⌝ : V) = 0 then
      _ else _)) ↔ (FirstOrder.Semiterm.val (standardModel V) u Empty.elim (v 0) =
      FirstOrder.Semiterm.val (standardModel V) u Empty.elim (v 1))
    have hq : (⌜Language.ORing.Rel.eq⌝ : V) = 0 := by rfl
    rw [hq, if_pos rfl]
    rw [show (SemitermVec.val vec).[0] = (⌜v 0⌝ : V) from by
      simpa [vec] using (SemitermVec.val_nth_eq vec 0),
      show (SemitermVec.val vec).[1] = (⌜v 1⌝ : V) from by
        simpa [vec] using (SemitermVec.val_nth_eq vec 1)]
    change (PropSnd.Definability.CanonicalTermValue.value (matrixToVec u) f (⌜v 0⌝ : V) =
      PropSnd.Definability.CanonicalTermValue.value (matrixToVec u) f (⌜v 1⌝ : V)) ↔ _
    rw [quote_term_eval, quote_term_eval]
  | lt =>
    change ((if (⌜Language.ORing.Rel.lt⌝ : V) = 0 then
      _ else _)) ↔ (FirstOrder.Semiterm.val (standardModel V) u Empty.elim (v 0) <
      FirstOrder.Semiterm.val (standardModel V) u Empty.elim (v 1))
    have hq : (⌜Language.ORing.Rel.lt⌝ : V) = 1 := by
      calc
        _ = ((1 : ℕ) : V) := rfl
        _ = 1 := by simp
    rw [hq, if_neg (by simp)]
    rw [show (SemitermVec.val vec).[0] = (⌜v 0⌝ : V) from by
      simpa [vec] using (SemitermVec.val_nth_eq vec 0),
      show (SemitermVec.val vec).[1] = (⌜v 1⌝ : V) from by
        simpa [vec] using (SemitermVec.val_nth_eq vec 1)]
    change (PropSnd.Definability.CanonicalTermValue.value (matrixToVec u) f (⌜v 0⌝ : V) <
      PropSnd.Definability.CanonicalTermValue.value (matrixToVec u) f (⌜v 1⌝ : V)) ↔ _
    rw [quote_term_eval, quote_term_eval]

private theorem read_quote_natom {D : V → V → Prop} (cs : CSClauses D)
    {n k} (R : (ℒₒᵣ).Rel k) (v : Fin k → ClosedSemiterm ℒₒᵣ n)
    {d w e f : V} {u : Fin n → V} (h : Ready d w e f u) :
    Dx D (foundationEnvFormula w (sourceQuote (.nrel R v))) e ↔
      FirstOrder.Semiformula.Evalbm V u (.nrel R v) := by
  simp only [sourceQuote, FirstOrder.Sentence.quote_def, Rewriting.emb, FirstOrder.Semiformula.rew_nrel,
    FirstOrder.Semiformula.quote_nrel]
  have hR := codeIn_rel_quote (L := ℒₒᵣ) (V := V) R
  let vec := fun i => (⌜(Rew.emb : Rew ℒₒᵣ Empty n ℕ n) (v i)⌝ : Bootstrapping.Semiterm V ℒₒᵣ n)
  have hw := SemitermVec.isSemitermVec (L := ℒₒᵣ) vec
  change Dx D (foundationEnvFormula w (^nrel (k : V) (⌜R⌝ : V) (SemitermVec.val vec))) e ↔ _
  rw [foundationEnvFormula_natom_truth cs hR hw h.2.2.1 h.2.2.2 h.guard]
  cases R with
  | eq =>
    change (¬ (if (⌜Language.ORing.Rel.eq⌝ : V) = 0 then
      _ else _)) ↔ ¬ (FirstOrder.Semiterm.val (standardModel V) u Empty.elim (v 0) =
      FirstOrder.Semiterm.val (standardModel V) u Empty.elim (v 1))
    have hq : (⌜Language.ORing.Rel.eq⌝ : V) = 0 := by rfl
    rw [hq, if_pos rfl]
    rw [show (SemitermVec.val vec).[0] = (⌜v 0⌝ : V) from by
      simpa [vec] using (SemitermVec.val_nth_eq vec 0),
      show (SemitermVec.val vec).[1] = (⌜v 1⌝ : V) from by
        simpa [vec] using (SemitermVec.val_nth_eq vec 1)]
    change ¬ (PropSnd.Definability.CanonicalTermValue.value (matrixToVec u) f (⌜v 0⌝ : V) =
      PropSnd.Definability.CanonicalTermValue.value (matrixToVec u) f (⌜v 1⌝ : V)) ↔ _
    rw [quote_term_eval, quote_term_eval]
  | lt =>
    change (¬ (if (⌜Language.ORing.Rel.lt⌝ : V) = 0 then
      _ else _)) ↔ ¬ (FirstOrder.Semiterm.val (standardModel V) u Empty.elim (v 0) <
      FirstOrder.Semiterm.val (standardModel V) u Empty.elim (v 1))
    have hq : (⌜Language.ORing.Rel.lt⌝ : V) = 1 := by
      calc
        _ = ((1 : ℕ) : V) := rfl
        _ = 1 := by simp
    rw [hq, if_neg (by simp)]
    rw [show (SemitermVec.val vec).[0] = (⌜v 0⌝ : V) from by
      simpa [vec] using (SemitermVec.val_nth_eq vec 0),
      show (SemitermVec.val vec).[1] = (⌜v 1⌝ : V) from by
        simpa [vec] using (SemitermVec.val_nth_eq vec 1)]
    change ¬ (PropSnd.Definability.CanonicalTermValue.value (matrixToVec u) f (⌜v 0⌝ : V) <
      PropSnd.Definability.CanonicalTermValue.value (matrixToVec u) f (⌜v 1⌝ : V)) ↔ _
    rw [quote_term_eval, quote_term_eval]



private theorem quote_legal {n} (p : Semisentence ℒₒᵣ n) :
    IsSemiformula ℒₒᵣ (n : V) (sourceQuote p) := FirstOrder.Sentence.quote_isSemiformula p

/-- Standard arithmetic templates disquote under the actual named decoder.
Values supplied to the fixed standard template can be nonstandard. -/
private theorem standard_readout {D : V → V → Prop} (cs : CSClauses D)
    {n} (p : Semisentence ℒₒᵣ n) :
    ∀ {w e f : V} {u : Fin n → V},
      Ready (foundationEnvBinder (sourceQuote p)) w e f u →
      (Dx D (foundationEnvFormula w (sourceQuote p)) e ↔ FirstOrder.Semiformula.Evalbm V u p) := by
  induction p using FirstOrder.Semiformula.rec' with
  | hrel R v => intro w e f u h; exact read_quote_atom cs R v h
  | hnrel R v => intro w e f u h; exact read_quote_natom cs R v h
  | hverum => intro w e f u h; simp [sourceQuote, FirstOrder.Sentence.quote_def,
      Rewriting.emb, FirstOrder.Semiformula.Evalbm, FirstOrder.Semiformula.Evalb, Dx_eqn cs]
  | hfalsum => intro w e f u h; simp [sourceQuote, FirstOrder.Sentence.quote_def,
      Rewriting.emb, FirstOrder.Semiformula.Evalbm, FirstOrder.Semiformula.Evalb, Dx_neg cs, Dx_eqn cs]
  | hand p q ihp ihq =>
    intro w e f u h
    have hp := (quote_legal (V := V) p).isUFormula
    have hq := (quote_legal (V := V) q).isUFormula
    change Ready (foundationEnvBinder ((sourceQuote p : V) ^⋏ sourceQuote q)) w e f u at h
    have le₁ : foundationEnvBinder (sourceQuote p : V) ≤
        foundationEnvBinder (sourceQuote p ^⋏ sourceQuote q) := by
      unfold foundationEnvBinder
      rw [formulaComplexity_and hp hq]
      exact mul_le_mul_of_nonneg_right (add_le_add_right ((le_max_left _ _).trans le_self_add) _) (zero_le _)
    have le₂ : foundationEnvBinder (sourceQuote q : V) ≤
        foundationEnvBinder (sourceQuote p ^⋏ sourceQuote q) := by
      unfold foundationEnvBinder
      rw [formulaComplexity_and hp hq]
      exact mul_le_mul_of_nonneg_right (add_le_add_right ((le_max_right _ _).trans le_self_add) _) (zero_le _)
    change Dx D (foundationEnvFormula w ((sourceQuote p : V) ^⋏ sourceQuote q)) e ↔
      FirstOrder.Semiformula.Evalbm V u p ∧ FirstOrder.Semiformula.Evalbm V u q
    rw [foundationEnvFormula_and _ hp hq, Dx_and cs, ihp (h.bound le₁), ihq (h.bound le₂)]
  | hor p q ihp ihq =>
    intro w e f u h
    have hp := (quote_legal (V := V) p).isUFormula
    have hq := (quote_legal (V := V) q).isUFormula
    change Ready (foundationEnvBinder ((sourceQuote p : V) ^⋎ sourceQuote q)) w e f u at h
    have le₁ : foundationEnvBinder (sourceQuote p : V) ≤
        foundationEnvBinder (sourceQuote p ^⋎ sourceQuote q) := by
      unfold foundationEnvBinder
      rw [formulaComplexity_or hp hq]
      exact mul_le_mul_of_nonneg_right (add_le_add_right ((le_max_left _ _).trans le_self_add) _) (zero_le _)
    have le₂ : foundationEnvBinder (sourceQuote q : V) ≤
        foundationEnvBinder (sourceQuote p ^⋎ sourceQuote q) := by
      unfold foundationEnvBinder
      rw [formulaComplexity_or hp hq]
      exact mul_le_mul_of_nonneg_right (add_le_add_right ((le_max_right _ _).trans le_self_add) _) (zero_le _)
    change Dx D (foundationEnvFormula w ((sourceQuote p : V) ^⋎ sourceQuote q)) e ↔
      FirstOrder.Semiformula.Evalbm V u p ∨ FirstOrder.Semiformula.Evalbm V u q
    rw [foundationEnvFormula_or _ hp hq, Dx_or cs, ihp (h.bound le₁), ihq (h.bound le₂)]
  | hall p ih =>
    intro w e f u h
    have hp := quote_legal (V := V) p
    rw [Nat.cast_succ] at hp
    have hq : sourceQuote (∀' p) = (^∀ (sourceQuote p : V)) := by
      simp [sourceQuote, FirstOrder.Sentence.quote_def, Rewriting.emb]
    rw [hq] at h ⊢
    have hl : foundationEnvBinder (sourceQuote p : V) < foundationEnvBinder (^∀ sourceQuote p) := by
      unfold foundationEnvBinder
      rw [formulaComplexity_all hp.isUFormula]
      exact mul_lt_mul_of_pos_right (by simp) (by simp)
    change Dx D (foundationEnvFormula w (^∀ (sourceQuote p : V))) e ↔
      ∀ a, FirstOrder.Semiformula.Evalbm V (a :> u) p
    rw [foundationEnvFormula_all _ hp.isUFormula,
      foundationEnvFormula_rename_final hp h.1 (fun i hi => finalNamedSlots_tempFixed h.finalSlots _ i (h.1.symm ▸ hi)),
      Dx_allQ cs]
    apply forall_congr'
    intro a
    exact ih (h.push hl (foundationEnvBinder_mod _) (by simp [foundationEnvBinder]) a)
  | hex p ih =>
    intro w e f u h
    have hp := quote_legal (V := V) p
    rw [Nat.cast_succ] at hp
    have hq : sourceQuote (∃' p) = (^∃ (sourceQuote p : V)) := by
      simp [sourceQuote, FirstOrder.Sentence.quote_def, Rewriting.emb]
    rw [hq] at h ⊢
    have hl : foundationEnvBinder (sourceQuote p : V) < foundationEnvBinder (^∃ sourceQuote p) := by
      unfold foundationEnvBinder
      rw [formulaComplexity_ex hp.isUFormula]
      exact mul_lt_mul_of_pos_right (by simp) (by simp)
    change Dx D (foundationEnvFormula w (^∃ (sourceQuote p : V))) e ↔
      ∃ a, FirstOrder.Semiformula.Evalbm V (a :> u) p
    rw [foundationEnvFormula_ex _ hp.isUFormula,
      foundationEnvFormula_rename_final hp h.1 (fun i hi => finalNamedSlots_tempFixed h.finalSlots _ i (h.1.symm ▸ hi)),
      Dx_exQ cs]
    apply exists_congr
    intro a
    exact ih (h.push hl (foundationEnvBinder_mod _) (by simp [foundationEnvBinder]) a)

theorem standard_vector_disquotation {T : V → Prop} (cl : Clauses T)
    (φ : Sentence ℒₒᵣ) (e : V) : VectorRead T (⌜φ⌝ : V) e ↔ V ⊧ₘ φ := by
  let cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  have h : Ready (foundationEnvBinder (sourceQuote φ : V)) 0 (foundationOddEnv e) e ![] :=
    ⟨by simp, by simp, by simp, foundationOddEnv_lookup e⟩
  simpa [VectorRead, kernelDecoder, sourceQuote, models_iff] using standard_readout cs φ h

theorem paMinus_vector_valid {T : V → Prop} (cl : Clauses T) {p : V}
    (hp : Semiformula.Evalbm V ![p]
      (Theory.Δ₁.ofFinite (𝗣𝗔⁻ : ArithmeticTheory) PeanoMinus.finite).ch.val) :
    ∀ e, VectorRead T p e := by
  obtain ⟨φ,hφ,rfl⟩ := paMinus_recognizer_iff.mp hp
  intro e
  apply (standard_vector_disquotation cl φ e).mpr
  exact ModelsTheory.models V hφ

end PropSnd.Reflection.OldKernel
