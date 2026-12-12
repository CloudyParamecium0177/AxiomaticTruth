import PropSnd.Reflection.OldUniversalPrefix
import PropSnd.Reflection.FoundationShiftFixedScope
import PropSnd.Reflection.OldKernelMatrixClosure
import PropSnd.Reflection.FoundationRecognizedMatrix
import PropSnd.Reflection.OldKernelBoolean

namespace PropSnd.Reflection.OldKernel
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Hilbert.Simul PropSnd.Witness
open PropSnd.Hilbert.PAInductionRecognizer
open scoped LO.FirstOrder.Arithmetic

open private oddNames oddNames_nth oddNames_len odd_distinct from PropSnd.Reflection.FoundationOddEnvironment
open private namedAssignmentBound from PropSnd.Reflection.OldUniversalPrefix
open private even_ne_odd from PropSnd.Reflection.FoundationShiftFixedScope

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def keyRow : Program :=
  let m := Program.fst Program.par
  let c := Program.snd Program.par
  .condEq (Program.testLt Program.k m) .one
    (.times (.plus (.plus c Program.k) .one) (.constant 4))
    (.plus (.times (.minus Program.k m) (.constant 2)) .one)

private noncomputable def evenOddKeys (c m g : V) : V := Program.tab keyRow (m+g) ⟪m,c⟫

@[simp] private theorem evenOddKeys_len (c m g : V) : len (evenOddKeys c m g) = m+g := by
  simp [evenOddKeys]

private theorem evenOddKeys_nth {c m g i : V} (hi : i < m+g) :
    (evenOddKeys c m g).[i] = if i < m then (c+i+1)*4 else (i-m)*2+1 := by
  unfold evenOddKeys
  rw [Program.tab_entry _ _ _ _ hi]
  simp [keyRow, Program.k, Program.par]

private theorem evenKey_ne_odd {c i j : V} : (c+i+1)*4 ≠ j*2+1 := by
  apply even_ne_odd
  have h4 : (4 : V) = 2*2 := by exact_mod_cast (by decide : (4:ℕ) = 2*2)
  rw [h4, ← mul_assoc, mod_mul_self_left]

private theorem distinct_evenOdd (c m g : V) : DistinctUpTo (len (evenOddKeys c m g)) (evenOddKeys c m g) := by
  intro i hi j hj h
  rw [evenOddKeys_len] at hi hj
  rw [evenOddKeys_nth hi,evenOddKeys_nth hj] at h
  by_cases hI : i < m <;> by_cases hJ : j < m <;> simp only [hI,hJ,if_true,if_false] at h
  · exact add_left_cancel (add_right_cancel (mul_right_cancel₀ (by simp : (4:V) ≠ 0) h))
  · exact (evenKey_ne_odd h).elim
  · exact (evenKey_ne_odd h.symm).elim
  · have he := mul_right_cancel₀ (by simp : (2:V) ≠ 0) (add_right_cancel h)
    exact (add_tsub_cancel_of_le (le_of_not_gt hI)).symm.trans <|
      (congrArg (fun x : V => m+x) he).trans (add_tsub_cancel_of_le (le_of_not_gt hJ))

private theorem safe_evenOdd (c m g : V) : SafeMatrixKeys c (evenOddKeys c m g) := by
  intro i hi
  rw [evenOddKeys_len] at hi
  rw [evenOddKeys_nth hi]
  by_cases h : i < m
  · rw [if_pos h]
    apply Or.inr
    exact mul_lt_mul_of_pos_right (lt_succ_iff_le.mpr le_self_add) (by simp)
  · rw [if_neg h]
    exact Or.inl ⟨i-m,rfl⟩

private def valueRow : Program :=
  let m := Program.fst Program.par
  let f := Program.snd Program.par
  .entry f (.condEq (Program.testLt Program.k m) .one Program.k (.minus Program.k m))

private noncomputable def evenOddValues (m g f : V) : V := Program.tab valueRow (m+g) ⟪m,f⟫

@[simp] private theorem evenOddValues_len (m g f : V) : len (evenOddValues m g f) = m+g := by
  simp [evenOddValues]

private theorem evenOddValues_nth {m g f i : V} (hi : i < m+g) :
    (evenOddValues m g f).[i] = if i < m then f.[i] else f.[i-m] := by
  unfold evenOddValues
  rw [Program.tab_entry _ _ _ _ hi]
  by_cases he : i < m <;> simp [valueRow, Program.k, Program.par,he]

private def evenValueRow : Program :=
  let c := Program.fst Program.par
  let e := Program.snd Program.par
  let name := Program.times (.plus (.plus c Program.k) .one) (.constant 4)
  .call lookupP (.pair e name)

private noncomputable def evenValues (c m e : V) : V := Program.tab evenValueRow m ⟪c,e⟫

@[simp] private theorem evenValues_len (c m e : V) : len (evenValues c m e) = m := by
  simp [evenValues]

private theorem evenValues_nth {c m e i : V} (hi : i < m) :
    (evenValues c m e).[i] = lookupE e ((c+i+1)*4) := by
  unfold evenValues
  rw [Program.tab_entry _ _ _ _ hi]
  simp [evenValueRow, Program.k, Program.par,lookupP,lookupE,lookupUpTo]


private theorem prefixBody_free_slot {p m x : V} (hp : IsSemiformula ℒₒᵣ m p)
    (hS : Bootstrapping.shift ℒₒᵣ p = p)
    (hx : FreeIn x (foundationEnvFormula (prefixSlots (formulaComplexity ℒₒᵣ p) m m) p)) :
    ∃ i < m, (formulaComplexity ℒₒᵣ p+i+1)*4 = x := by
  classical
  by_contra h
  push_neg at h
  let c := formulaComplexity ℒₒᵣ p
  let w := prefixSlots c m m
  have hw (j : V) : Code.replaceTerm x 0 w.[j] = w.[j] := by
    by_cases hj : j < m
    · unfold w
      rw [prefixSlots_nth_full c _ hj]
      simp [c,h j hj]
    · rw [nth_lt_len (by simpa [w] using le_of_not_gt hj)]
      simp
  apply (freeIn_iff_zero _ _).mp hx
  by_cases ho : ∃ i, x = i*2+1
  · obtain ⟨i,rfl⟩ := ho
    have hf : FinalBoundEnv m w := by
      intro j hj y r hy
      obtain ⟨t,ht,he⟩ := prefixSlots_final c m m j (by simpa [w] using hj)
      have hn : t ≠ y := by
        intro h
        rw [h,hy] at ht
        exact (by simp : (2:V) ≠ 0) ht
      change Code.replaceTerm y r (prefixSlots c m m).[j] = _
      simp [he,hn,w]
    exact foundationEnvFormula_shiftFixed_noOdd p m w i hp hS (prefixSlots_len _ _ _) hf (fun j _ => hw j)
  · exact foundationEnvFormula_nonfree p hp.isUFormula w x (fun i hi => ho ⟨i,hi⟩) hw

private theorem prefixSlots_finalBound {c m : V} : FinalBoundEnv m (prefixSlots c m m) := by
  intro i hi x r hx
  obtain ⟨y,hy,he⟩ := prefixSlots_final c m m i (by simpa using hi)
  have hn : y ≠ x := by
    intro h
    rw [h,hx] at hy
    exact (by simp : (2:V) ≠ 0) hy
  simp [he,hn]

/-- A matrix decoded in the actual final names of its source prefix has
the same closed numeral instance as the recognized opened matrix, under
an arithmetically extracted assignment to the reopened odd names. -/
theorem prefix_readout_reopen {T : V → Prop} {p m : V} (hp : IsSemiformula ℒₒᵣ m p)
    (hS : Bootstrapping.shift ℒₒᵣ p = p) (e : V) :
    Dx (Dof T) (foundationEnvFormula (prefixSlots (formulaComplexity ℒₒᵣ p) m m) p) e ↔
      Dx (Dof T) (foundationEnvFormula 0 (subst ℒₒᵣ (fvarVec m) p))
        (foundationOddEnv (evenValues (formulaComplexity ℒₒᵣ p) m e)) := by
  let c := formulaComplexity ℒₒᵣ p
  let f := evenValues c m e
  let eo := foundationOddEnv f
  let q := subst ℒₒᵣ (fvarVec m) p
  let b := (q+1)*4
  let g := b + m + p + 1
  have hgm : m ≤ g := le_trans le_add_self (le_trans le_self_add le_self_add)
  have hgp : p ≤ g := le_trans le_add_self le_self_add
  have hgb : b ≤ g := le_trans le_self_add (le_trans le_self_add le_self_add)
  let xs := evenOddKeys c m g
  let α := evenOddValues m g f
  let ys := oddNames g
  let β := Witness.restr eo ys
  let A := foundationEnvFormula (prefixSlots c m m) p
  let B := foundationEnvFormula (reopenedSlots m) p
  have hsA : ∀ x, FreeIn x A → ∃ i < len xs, xs.[i] = x := by
    intro x hx
    obtain ⟨i,hi,he⟩ := prefixBody_free_slot hp hS hx
    have hit : i < m+g := hi.trans_le le_self_add
    exact ⟨i,by simpa [xs] using hit,by simpa [xs,evenOddKeys_nth hit,hi,c] using he⟩
  have hvec : IsSemitermVec ℒₒᵣ m 0 (fvarVec m) := by
    apply (IsSemitermVec.iff (L := ℒₒᵣ)).mpr
    refine ⟨fvarVec_len_internal _, ?_⟩
    intro i hi
    rw [fvarVec_nth_internal _ _ hi]
    simp
  have hB : foundationEnvFormula 0 q = B := foundation_fvarVec_literal hp
  have hsB : ∀ x, FreeIn x B → ∃ i < len ys, ys.[i] = x := by
    intro x hx
    rw [← hB] at hx
    obtain ⟨i,rfl⟩ := foundationEnvFormula_nil_free_odd (hp.subst hvec).isUFormula hx
    have hlt : i*2+1 < b := lt_of_not_ge fun hge =>
      (freeIn_iff_zero _ _).mp hx (foundationEnvFormula_scope (hp.subst hvec).isUFormula le_rfl _ _ hge)
    have hit : i < g := (lt_of_le_of_lt
      (le_add_right (le_mul_of_one_le_right (zero_le _) (by simp))) hlt).trans_le hgb
    exact ⟨i,by simpa [ys] using hit,oddNames_nth hit⟩
  have hAx : Dx (Dof T) A (zipEnv xs α) ↔ Dx (Dof T) A e := by
    apply Dx_congr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := prefixBody_free_slot hp hS hx
    have hit : i < m+g := hi.trans_le le_self_add
    have hi' : i < len xs := by simpa [xs] using hit
    have hh : nth xs i = (c+i+1)*4 := by simp [xs,evenOddKeys_nth hit,hi]
    rw [← hh,lookup_zip (distinct_evenOdd c m g) hi',hh]
    simp [α,evenOddValues_nth hit,hi,f,evenValues_nth hi]
  have hBy : Dx (Dof T) B (zipEnv ys β) ↔ Dx (Dof T) B eo := by
    apply Dx_congr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := hsB x hx
    rw [lookup_zip (odd_distinct g) hi,nth_restr hi]
  have hclA := simul_restr (f := A) (α := α) (distinct_evenOdd c m g) (by simp [α]) hsA
  have hclB := simul_restr (f := B) (α := β) (odd_distinct g) (by simp [β,ys]) hsB
  have hsx : SafeMatrixKeys c xs := safe_evenOdd c m g
  have hsy : SafeMatrixKeys c ys := by
    intro i hi
    have hit : i < g := by simpa [ys] using hi
    exact Or.inl ⟨i,oddNames_nth hit⟩
  have hclosedA : ClosedUpTo (len xs) (numList α) := by
    rw [show len xs = len α by simp [xs,α]]
    exact numList_closed _
  have hclosedB : ClosedUpTo (len ys) (numList β) := by
    rw [show len ys = len β by simp [β]]
    exact numList_closed _
  have ha (i : V) (hi : i < m) :
      simulTerm xs (numList α) (Code.variableTerm ((c+i+1)*4)) = Code.num f.[i] := by
    have hit : i < m+g := hi.trans_le le_self_add
    have hi' : i < len xs := by simpa [xs] using hit
    have hkey : xs.[i] = (c+i+1)*4 := by simp [xs,evenOddKeys_nth hit,hi]
    unfold simulTerm
    have hil : i < len α := by simpa [α] using hit
    rw [← hkey,simulTerm_var_hit xs _ _ (distinct_evenOdd c m g) hclosedA i hi',
      nth_numList hil,evenOddValues_nth hit,if_pos hi]
  have ha' (i : V) (hi : i < g) :
      simulTerm xs (numList α) (Code.variableTerm (i*2+1)) = Code.num f.[i] := by
    have hit : m+i < m+g := add_lt_add_left hi _
    have hmi : ¬ m+i < m := not_lt_of_ge le_self_add
    have hi' : m+i < len xs := by simpa [xs] using hit
    have hkey : xs.[m+i] = i*2+1 := by simp [xs,evenOddKeys_nth hit,hmi]
    unfold simulTerm
    have hil : m+i < len α := by simpa [α] using hit
    rw [← hkey,simulTerm_var_hit xs _ _ (distinct_evenOdd c m g) hclosedA (m+i) hi',
      nth_numList hil,evenOddValues_nth hit,if_neg hmi]
    simp
  have hb (i : V) (hi : i < g) :
      simulTerm ys (numList β) (Code.variableTerm (i*2+1)) = Code.num f.[i] := by
    have hi' : i < len ys := by simpa [ys] using hi
    unfold simulTerm
    have hil : i < len β := by simpa [β] using hi'
    have hkey : ys.[i] = i*2+1 := oddNames_nth hi
    rw [← hkey,simulTerm_var_hit ys _ _ (odd_distinct g) hclosedB i hi',
      nth_numList hil, nth_restr hi',hkey,foundationOddEnv_lookup]
  have eqv : simul ys (numList β) B = simul xs (numList α) A := by
    have him : SameImages g xs (numList α) ys (numList β) :=
      fun i hi => (hb i hi).trans (ha' i hi).symm
    have hbd : SameBound xs (numList α) ys (numList β) m (prefixSlots c m m) (reopenedSlots m) := by
      intro i hi
      rw [prefixSlots_nth_full _ _ hi,reopenedSlots_nth hi,ha i hi,hb i (hi.trans_le hgm)]
    exact foundationEnvFormula_same_source xs (numList α) ys (numList β) g c hsx hsy him
      p m _ _ hp (prefixSlots_len _ _ _) (reopenedSlots_len _) prefixSlots_finalBound
        (reopenedSlots_tempStable _) hbd hgp le_rfl
  rw [hB]
  refine hAx.symm.trans ?_
  refine Iff.trans ?_ hBy
  simp only [Dx,Dof,legal_restr,true_and]
  rw [← hclA,← hclB,eqv]


/-- Every induction axiom accepted by the actual PA recognizer reads true,
including arbitrary internal matrix codes and arbitrary internal prefix depths. -/
theorem recognizes_vector_valid {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    {p : V} (hp : Recognizes p) (e : V) : VectorRead T p e := by
  obtain ⟨m,_,b,_,rfl,hU,hS,hB,k,_,hk,he⟩ := hp
  have hb : IsSemiformula ℒₒᵣ m b := ⟨hU,hB.le⟩
  apply universalPrefix_readout cl ind hb hS
  intro e'
  apply (prefix_readout_reopen hb hS e').mpr
  rw [he]
  exact foundationIndBody_truth cl ind hk _

end PropSnd.Reflection.OldKernel
