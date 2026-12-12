import PropSnd.NumeralRule.NativeBindStackFormula
import PropSnd.NumeralRule.NamedPremiseEncode

namespace PropSnd.NumeralRule.NamedEncode
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic NativeAbstraction PropSnd.Definability
open scoped LO.FirstOrder.Arithmetic
set_option maxHeartbeats 2000000
noncomputable section
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def encodeComplementGraph : 𝚺₁.Semisentence 2 :=
  .mkSigma “y p. ∃ t r, !tableGraph t p ∧ !rowGraph r p t ∧ !pi₂Def y r”

private instance encodeComplement_defined : 𝚺₁-Function₁ (encodeComplement : V → V) via encodeComplementGraph :=
  .mk fun v => by simp [encodeComplementGraph,encodeComplement,formulaPair,row_defined.iff,table_defined.iff]

private instance encodeComplement_definable : 𝚺₁-Function₁ (encodeComplement : V → V) :=
  encodeComplement_defined.to_definable

private theorem atomInst (x r t u : V) :
    subst ℒₒᵣ (?[encodeTerm r]) (abstractFree 0 x (encodeFormula (Code.eqn t u))) =
      encodeFormula (Code.replace x (r) (Code.eqn t u)) := by
  have ht := encodeTerm_arity (0:V) t
  have hu := encodeTerm_arity (0:V) u
  have hv : IsSemitermVec ℒₒᵣ (2:V) 0 (?[encodeTerm t,encodeTerm u]) := by simp [ht,hu]
  have hv' := absTerms_arity x hv
  simp only [encodeFormula,Code.sub_eqn,formulaPair_eqn,pi₁_pair,qqEQ]
  rw [abstractFree_rel _ _ LOR_rel_eqIndex hv.isUTerm,substs_rel LOR_rel_eqIndex hv'.isUTerm]
  congr 1
  apply nth_ext' (2:V) (len_termSubstVec hv'.isUTerm) (by simp [one_add_one_eq_two])
  intro i hi
  rw [nth_termSubstVec hv'.isUTerm hi,absTerms_nth _ _ hv.isUTerm hi]
  have hs : (?[encodeTerm r] : V).[0] = encodeTerm (r) := by simp
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · simpa using instantiate_encodeTerm 0 x (r) (?[encodeTerm r]) t hs
  · have hi : i+1 < (1:V)+1 := by rwa [one_add_one_eq_two]
    have : i = 0 := by simpa using hi
    subst i
    simpa using instantiate_encodeTerm 0 x (r) (?[encodeTerm r]) u hs

private theorem atomNegInst (x r t u : V) :
    subst ℒₒᵣ (?[encodeTerm r]) (abstractFree 0 x (encodeComplement (Code.eqn t u))) =
      encodeComplement (Code.replace x (r) (Code.eqn t u)) := by
  have ht := encodeTerm_arity (0:V) t
  have hu := encodeTerm_arity (0:V) u
  have hv : IsSemitermVec ℒₒᵣ (2:V) 0 (?[encodeTerm t,encodeTerm u]) := by simp [ht,hu]
  have hv' := absTerms_arity x hv
  simp only [encodeComplement,Code.sub_eqn,formulaPair_eqn,pi₂_pair,qqNEQ]
  rw [abstractFree_nrel _ _ LOR_rel_eqIndex hv.isUTerm,substs_nrel LOR_rel_eqIndex hv'.isUTerm]
  congr 1
  apply nth_ext' (2:V) (len_termSubstVec hv'.isUTerm) (by simp [one_add_one_eq_two])
  intro i hi
  rw [nth_termSubstVec hv'.isUTerm hi,absTerms_nth _ _ hv.isUTerm hi]
  have hs : (?[encodeTerm r] : V).[0] = encodeTerm (r) := by simp
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · simpa using instantiate_encodeTerm 0 x (r) (?[encodeTerm r]) t hs
  · have hi : i+1 < (1:V)+1 := by rwa [one_add_one_eq_two]
    have : i = 0 := by simpa using hi
    subst i
    simpa using instantiate_encodeTerm 0 x (r) (?[encodeTerm r]) u hs

/-- Exact syntactic correspondence for the actual old numeral-substitution
operation; the target uses the literal successor numeral, not the alternate
native default numeral. -/
theorem instantiate_encodeFormula_signed (x r p : V) (hs : termBShift ℒₒᵣ (encodeTerm r) = encodeTerm r)
    (hfresh : ∀ y < p, ∀ d, absTerm d y (encodeTerm r) = encodeTerm r) :
    subst ℒₒᵣ (?[encodeTerm r]) (abstractFree 0 x (encodeFormula p)) =
      encodeFormula (Code.replace x (r) p) ∧
    subst ℒₒᵣ (?[encodeTerm r]) (abstractFree 0 x (encodeComplement p)) =
      encodeComplement (Code.replace x (r) p) := by
  let W : V := ?[encodeTerm r]
  let P := fun p : V => (∀ y < p, ∀ d, absTerm d y (encodeTerm r) = encodeTerm r) →
    subst ℒₒᵣ W (abstractFree 0 x (encodeFormula p)) = encodeFormula (Code.replace x (r) p) ∧
    subst ℒₒᵣ W (abstractFree 0 x (encodeComplement p)) = encodeComplement (Code.replace x (r) p)
  suffices h : ∀ b : V, ∀ p < b, P p from h (p+1) p (lt_add_one p) hfresh
  apply paInd
  · unfold P Code.replace
    arith_def
  · intro p hp; exact (not_lt_of_ge (zero_le p) hp).elim
  · intro b ih p hp hfresh
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hp) with h | he
    · exact ih p h hfresh
    subst p
    rcases Code.formulaCases b with ⟨t,u,e⟩ | ⟨p,e⟩ | ⟨p,q,e⟩ | ⟨y,p,e⟩
    · subst b; exact ⟨atomInst x r t u, atomNegInst x r t u⟩
    · subst b
      have hb : p < Code.neg p := by simpa [Code.neg] using Code.tag_lt p 1 (by decide)
      have hz := ih p hb (fun y hy => hfresh y (hy.trans hb))
      simp only [Code.sub_neg] at hz ⊢
      have eq₁ (p : V) : encodeFormula (Code.neg p) = encodeComplement p := by
        simp [encodeFormula,encodeComplement,formulaPair_neg]
      have eq₂ (p : V) : encodeComplement (Code.neg p) = encodeFormula p := by
        simp [encodeFormula,encodeComplement,formulaPair_neg]
      simp [eq₁,eq₂,hz]
    · subst b
      have hb : ⟪p,q⟫ < Code.and p q := Code.tag_lt ⟪p,q⟫ 2 (by decide)
      have hp' := (le_pair_left _ _).trans_lt hb
      have hq' := (le_pair_right _ _).trans_lt hb
      have ep := ih p hp' (fun y hy => hfresh y (hy.trans hp'))
      have eq := ih q hq' (fun y hy => hfresh y (hy.trans hq'))
      have hpf := (encode_signed p).1
      have hpc := (encode_signed p).2.1
      have hqf := (encode_signed q).1
      have hqc := (encode_signed q).2.1
      have eq₁ (p q : V) : encodeFormula (Code.and p q) = qqAnd (encodeFormula p) (encodeFormula q) := by
        simp [encodeFormula,formulaPair_and]
      have eq₂ (p q : V) : encodeComplement (Code.and p q) = qqOr (encodeComplement p) (encodeComplement q) := by
        simp [encodeComplement,formulaPair_and]
      simp only [Code.sub_and,eq₁,eq₂]
      rw [abstractFree_and _ _ hpf.isUFormula hqf.isUFormula,
        substs_and (abstractFree_arity x hpf).isUFormula (abstractFree_arity x hqf).isUFormula,
        abstractFree_or _ _ hpc.isUFormula hqc.isUFormula,
        substs_or (abstractFree_arity x hpc).isUFormula (abstractFree_arity x hqc).isUFormula]
      exact ⟨congrArg₂ qqAnd ep.1 eq.1,congrArg₂ qqOr ep.2 eq.2⟩
    · subst b
      have hb : ⟪y,p⟫ < Code.allQ y p := Code.tag_lt ⟪y,p⟫ 3 (by decide)
      have hp' := (le_pair_right _ _).trans_lt hb
      have hy' := (le_pair_left _ _).trans_lt hb
      have ep := ih p hp' (fun z hz => hfresh z (hz.trans hp'))
      have hpf := (encode_signed p).1
      have hpc := (encode_signed p).2.1
      have hw := stack₀ (encodeTerm r) (encodeTerm_arity 0 r)
      have hu := hw.qVec hs
      have f₁ (p y : V) :
          encodeFormula (Code.allQ y p) = qqAll (abstractFree 0 y (encodeFormula p)) := by
        simp [encodeFormula,formulaPair_allQ]
      have f₂ (p y : V) :
          encodeComplement (Code.allQ y p) = qqEx (abstractFree 0 y (encodeComplement p)) := by
        simp [encodeComplement,formulaPair_allQ]
      simp only [Code.sub_allQ,f₁,f₂]
      rw [abstractFree_all _ _ (abstractFree_arity y hpf).isUFormula,
        substs_all (abstractFree_arity x (abstractFree_arity y hpf)).isUFormula,
        abstractFree_ex _ _ (abstractFree_arity y hpc).isUFormula,
        substs_ex (abstractFree_arity x (abstractFree_arity y hpc)).isUFormula,
        swapStackFormula x y hw hu hs (hfresh y hy') hpf,
        swapStackFormula x y hw hu hs (hfresh y hy') hpc]
      by_cases h : y=x
      · subst y; simp [f₁,f₂]
      · have h' : x ≠ y := Ne.symm h
        dsimp [W] at ep
        simp [h,h',f₁,f₂,ep.1,ep.2]

theorem instantiate_encodeFormula (x a p : V) :
    substs1 ℒₒᵣ (successorNumeral a) (abstractFree 0 x (encodeFormula p)) =
      encodeFormula (Code.replace x (Code.num a) p) := by
  have h := instantiate_encodeFormula_signed x (Code.num a) p (by simp [encode_numeral])
    (fun y _ d => by simp [encode_numeral,abstraction_successorNumeral])
  simpa [substs1,encode_numeral] using h.1

/-- A name at least as large as the old matrix code cannot be captured
by any of its internal bound names. -/
theorem instantiate_encodeFormula_freshName (x z p : V) (hz : p ≤ z) :
    substs1 ℒₒᵣ (^&z) (abstractFree 0 x (encodeFormula p)) =
      encodeFormula (Code.replace x (Code.variableTerm z) p) := by
  have h := instantiate_encodeFormula_signed x (Code.variableTerm z) p (by simp)
    (fun y hy d => by simp [ne_of_gt (hy.trans_le hz)])
  simpa [substs1] using h.1

end
end PropSnd.NumeralRule.NamedEncode
