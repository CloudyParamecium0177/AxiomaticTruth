import PropSnd.NumeralRule.FinitePAProofSound
import PropSnd.NumeralRule.FinitePremiseReverse
import PropSnd.Arithmetic.PrimitiveRecursive

/-! Literal primitive-recursive single-premise discharge for the same
Foundation PA+K proof checker. The input includes a candidate code for the
complement of the discharged sentence; the verification identifies it with
the actual native complement. -/
namespace PropSnd.NumeralRule.FinitePAProof
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic Program
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private def tuple3 (a b c : Program) : Program := .pair a (.pair b c)
private def tuple4 (a b c d : Program) : Program := .pair a (tuple3 b c d)
private def tuple5 (a b c d e : Program) : Program := .pair a (tuple4 b c d e)
private def tuple6 (a b c d e f : Program) : Program := .pair a (tuple5 b c d e f)
private def mk3 (s : Program) (i : Nat) (p : Program) : Program := .plus (tuple3 s (.constant i) p) .one
private def mk4 (s : Program) (i : Nat) (p q : Program) : Program := .plus (tuple4 s (.constant i) p q) .one
private def mk5 (s : Program) (i : Nat) (p q r : Program) : Program := .plus (tuple5 s (.constant i) p q r) .one
private def mk6 (s : Program) (i : Nat) (p q r t : Program) : Program := .plus (tuple6 s (.constant i) p q r t) .one

private def dischargeAt : Program :=
  let b := .minus Program.k .one
  let s := .ins (.fst Program.par) (.fst b)
  let i := .fst (.snd b)
  let data := .snd (.snd b)
  let p := .fst data
  let q := .fst (.snd data)
  let child := fun d => Program.entry Program.acc d
  let dispatch := fun j output more => Program.condEq i (.constant j) output more
  dispatch 0 (mk3 s 0 data)
  (dispatch 1 (mk3 s 1 .zero)
  (dispatch 2 (mk6 s 2 p q (child (.fst (.snd (.snd data)))) (child (.snd (.snd (.snd data)))))
  (dispatch 3 (mk5 s 3 p q (child (.snd (.snd data))))
  (dispatch 4 (mk4 s 4 p (child (.snd data)))
  (dispatch 5 (mk5 s 5 p q (child (.snd (.snd data))))
  (dispatch 6 (mk3 s 6 (child data))
  (dispatch 7 (mk3 s 7 (child data))
  (dispatch 8 (mk5 s 8 p (child q) (child (.snd (.snd data))))
    (.condEq data (.snd Program.par) (mk3 s 0 data) (mk3 s 9 data))))))))))

/-- Inputs: ⟪actual proof code, complement code, discharged sentence code⟫. -/
def dischargeProgram : Program := byCode dischargeAt (.fst .arg) (.snd .arg)

def dischargeCode (a v d : V) : V := dischargeProgram.eval ⟪d,a,v⟫

theorem dischargeProgram_primrec : Primrec (Native.run dischargeProgram) := Native.run_primrec _

private theorem prevDischarge (a v n i : V) (h : i<n) :
    nth (tab dischargeAt n ⟪a,v⟫) i = dischargeCode a v i := by
  rw [tab_entry _ _ _ _ h]
  unfold dischargeCode dischargeProgram
  rw [eval_below]
  simp

private theorem discharge_eq (a v n : V) :
    dischargeCode a v n = dischargeAt.eval ⟪n,⟪tab dischargeAt n ⟪a,v⟫,⟪a,v⟫⟫⟫ := by
  unfold dischargeCode dischargeProgram
  rw [eval_below]
  simp

private theorem code_axL (a v s p : V) :
    dischargeCode a v (axL s p) = axL (insert a s) p := by
  rw [discharge_eq]
  simp [dischargeAt,axL,tuple3,mk3,Program.k,Program.par]

private theorem code_verum (a v s : V) :
    dischargeCode a v (verumIntro s) = verumIntro (insert a s) := by
  rw [discharge_eq]
  simp [dischargeAt,verumIntro,tuple3,mk3,Program.k,Program.par]

private theorem code_and (a v s p q dp dq : V) :
    dischargeCode a v (andIntro s p q dp dq) =
      andIntro (insert a s) p q (dischargeCode a v dp) (dischargeCode a v dq) := by
  have hp : dp < andIntro s p q dp dq := by simp
  have hq : dq < andIntro s p q dp dq := by simp
  have hdp := prevDischarge a v _ dp hp
  have hdq := prevDischarge a v _ dq hq
  rw [discharge_eq]
  generalize tab dischargeAt (andIntro s p q dp dq) ⟪a,v⟫ = H at hdp hdq ⊢
  simp [dischargeAt,andIntro,tuple3,tuple4,tuple5,tuple6,mk3,mk6,Program.k,Program.acc,Program.par, hdp,hdq]

private theorem code_or (a v s p q dp : V) :
    dischargeCode a v (orIntro s p q dp) = orIntro (insert a s) p q (dischargeCode a v dp) := by
  have hp : dp < orIntro s p q dp := by simp
  have hdp := prevDischarge a v _ dp hp
  rw [discharge_eq]
  generalize tab dischargeAt (orIntro s p q dp) ⟪a,v⟫ = H at hdp ⊢
  simp [dischargeAt,orIntro,tuple3,tuple4,tuple5,mk3,mk5,Program.k,Program.acc,Program.par, hdp]

private theorem code_all (a v s p dp : V) :
    dischargeCode a v (allIntro s p dp) = allIntro (insert a s) p (dischargeCode a v dp) := by
  have hp : dp < allIntro s p dp := by simp
  have hdp := prevDischarge a v _ dp hp
  rw [discharge_eq]
  generalize tab dischargeAt (allIntro s p dp) ⟪a,v⟫ = H at hdp ⊢
  simp [dischargeAt,allIntro,tuple3,tuple4,mk3,mk4,Program.k,Program.acc,Program.par, hdp]

private theorem code_ex (a v s p t dp : V) :
    dischargeCode a v (exIntro s p t dp) = exIntro (insert a s) p t (dischargeCode a v dp) := by
  have hp : dp < exIntro s p t dp := by simp
  have hdp := prevDischarge a v _ dp hp
  rw [discharge_eq]
  generalize tab dischargeAt (exIntro s p t dp) ⟪a,v⟫ = H at hdp ⊢
  simp [dischargeAt,exIntro,tuple3,tuple4,tuple5,mk3,mk5,Program.k,Program.acc,Program.par, hdp]

private theorem code_wk (a v s dp : V) :
    dischargeCode a v (wkRule s dp) = wkRule (insert a s) (dischargeCode a v dp) := by
  have hp : dp < wkRule s dp := by simp
  have hdp := prevDischarge a v _ dp hp
  rw [discharge_eq]
  generalize tab dischargeAt (wkRule s dp) ⟪a,v⟫ = H at hdp ⊢
  simp [dischargeAt,wkRule,mk3,tuple3,Program.k,Program.acc,Program.par, hdp]

private theorem code_shift (a v s dp : V) :
    dischargeCode a v (shiftRule s dp) = shiftRule (insert a s) (dischargeCode a v dp) := by
  have hp : dp < shiftRule s dp := by simp
  have hdp := prevDischarge a v _ dp hp
  rw [discharge_eq]
  generalize tab dischargeAt (shiftRule s dp) ⟪a,v⟫ = H at hdp ⊢
  simp [dischargeAt,shiftRule,mk3,tuple3,Program.k,Program.acc,Program.par, hdp]

private theorem code_cut (a v s p l r : V) :
    dischargeCode a v (cutRule s p l r) = cutRule (insert a s) p (dischargeCode a v l) (dischargeCode a v r) := by
  have hl : l < cutRule s p l r := by simp
  have hr : r < cutRule s p l r := by simp
  have hl := prevDischarge a v _ l hl
  have hr := prevDischarge a v _ r hr
  rw [discharge_eq]
  generalize tab dischargeAt (cutRule s p l r) ⟪a,v⟫ = H at hl hr ⊢
  simp [dischargeAt,cutRule,tuple3,tuple4,tuple5,mk3,mk5,Program.k,Program.acc,Program.par, hl,hr]

private theorem code_axiom (a v s p : V) :
    dischargeCode a v (axm s p) = if p=v then axL (insert a s) p else axm (insert a s) p := by
  rw [discharge_eq]
  simp [dischargeAt,axL,axm,mk3,tuple3,Program.k,Program.acc,Program.par]

private theorem old_listed {K v p : V} (hk : Seq K) (hn : p ≠ v)
    (h : Listed (K ⁀' v) p) : Listed K p := by
  obtain ⟨hl,i,hi,he⟩ := h
  have hmem : ⟪i,p⟫ ∈ K ⁀' v := by rw [he]; exact hl.znth hi
  rcases mem_seqCons_iff.mp hmem with y | y
  · exact (hn y.2).elim
  · exact ⟨hk,i,hk.lt_lh_of_mem y,(hk.znth_eq_of_mem y).symm⟩

private theorem insert_commute (a p s : V) : insert a (insert p s) = insert p (insert a s) :=
  mem_ext (by intro x; simp [or_left_comm])

private theorem discharge_step {K v a d : V}
    (hk : Seq K) (ha : a = neg ℒₒᵣ v) (hf : IsFormula ℒₒᵣ a)
    (hsf : shift ℒₒᵣ a = a) (hd : Derivation (K ⁀' v) d)
    (ih : ∀ e < d, Derivation (K ⁀' v) e →
      fstIdx (dischargeCode a v e) = insert a (fstIdx e) ∧ Derivation K (dischargeCode a v e)) :
    fstIdx (dischargeCode a v d) = insert a (fstIdx d) ∧ Derivation K (dischargeCode a v d) := by
  obtain ⟨hs,h⟩ := (derivation_cases _ _).mp hd
  have m {x s : V} (hx : x∈s) : x∈insert a s := by simp [hx]
  rcases h with (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,ht⟩ |
      ⟨s,p,q,dp,dq,rfl,hpq,hp,hq⟩ | ⟨s,p,q,dpq,rfl,hpq,hp⟩ |
      ⟨s,p,dp,rfl,hpa,hp⟩ | ⟨s,p,t,dp,rfl,hpa,ht,hp⟩ |
      ⟨s,d',rfl,hsub,hp⟩ | ⟨s,d',rfl,hshift',hp⟩ |
      ⟨s,p,d₁,d₂,rfl,h₁,h₂⟩ | ⟨s,p,rfl,hp,hax⟩)
  · rw [code_axL]
    refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa [hf] using hs,?_⟩⟩
    exact .inl ⟨_,_,rfl,m hp,m hn⟩
  · rw [code_verum]
    refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa [hf] using hs,?_⟩⟩
    exact .inr (.inl ⟨_,rfl,m ht⟩)
  · obtain ⟨el,hl⟩ := ih dp (by simp) hp.2
    obtain ⟨er,hr⟩ := ih dq (by simp) hq.2
    rw [hp.1,insert_commute] at el
    rw [hq.1,insert_commute] at er
    rw [code_and]
    refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa [hf] using hs,?_⟩⟩
    exact .inr (.inr (.inl ⟨_,_,_,_,_,rfl,m hpq,⟨el,hl⟩,⟨er,hr⟩⟩))
  · obtain ⟨e,h⟩ := ih dpq (by simp) hp.2
    rw [hp.1,insert_commute a p,insert_commute a q] at e
    rw [code_or]
    refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa [hf] using hs,?_⟩⟩
    exact .inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,m hpq,e,h⟩)))
  · obtain ⟨e,h⟩ := ih dp (by simp) hp.2
    have ef : setShift ℒₒᵣ (insert a s) = insert a (setShift ℒₒᵣ s) := by
      rw [mem_setShift_insert (L:=ℒₒᵣ),hsf]
    rw [hp.1,insert_commute,←ef] at e
    rw [code_all]
    refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa [hf] using hs,?_⟩⟩
    exact .inr (.inr (.inr (.inr (.inl ⟨_,_,_,rfl,m hpa,e,h⟩))))
  · obtain ⟨e,h⟩ := ih dp (by simp) hp.2
    rw [hp.1,insert_commute] at e
    rw [code_ex]
    refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa [hf] using hs,?_⟩⟩
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,m hpa,ht,e,h⟩)))))
  · obtain ⟨e,h⟩ := ih d' (by simp) hp
    rw [code_wk]
    refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa [hf] using hs,?_⟩⟩
    have hsub' : fstIdx (dischargeCode a v d') ⊆ insert a s := by
      intro x hx
      rw [e] at hx
      have hi : x=a ∨ x∈fstIdx d' := by simpa using hx
      exact (by simpa using hi.imp id (fun b => hsub b))
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,hsub',h⟩))))))
  · obtain ⟨e,h⟩ := ih d' (by simp) hp
    rw [code_shift]
    refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa [hf] using hs,?_⟩⟩
    have hEq : insert a s = setShift ℒₒᵣ (fstIdx (dischargeCode a v d')) := by
      rw [e,mem_setShift_insert (L:=ℒₒᵣ),hsf,←hshift']
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,hEq,h⟩)))))))
  · obtain ⟨el,hl⟩ := ih d₁ (by simp) h₁.2
    obtain ⟨er,hr⟩ := ih d₂ (by simp) h₂.2
    rw [h₁.1,insert_commute] at el
    rw [h₂.1,insert_commute] at er
    rw [code_cut]
    refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa [hf] using hs,?_⟩⟩
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,⟨el,hl⟩,⟨er,hr⟩⟩))))))))
  · rw [code_axiom]
    by_cases e : p=v
    · subst p
      simp only [if_true]
      refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa [hf] using hs,?_⟩⟩
      exact .inl ⟨_,_,rfl,m hp,by simp [←ha]⟩
    · simp only [e,if_false]
      refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simpa [hf] using hs,?_⟩⟩
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,_,rfl,m hp,
        hax.imp id (old_listed hk e)⟩))))))))

/-- Arithmetic verification of the actual output code for every internal
derivation, not just existence of a different derivation. -/
theorem dischargeCode_ok {K v a d : V} (hk : Seq K) (ha : a = neg ℒₒᵣ v)
    (hf : IsFormula ℒₒᵣ a) (hfix : shift ℒₒᵣ a = a) (hd : Derivation (K ⁀' v) d) :
    fstIdx (dischargeCode a v d) = insert a (fstIdx d) ∧ Derivation K (dischargeCode a v d) := by
  suffices h : ∀ n : V, ∀ e < n, Derivation (K ⁀' v) e →
      fstIdx (dischargeCode a v e) = insert a (fstIdx e) ∧ Derivation K (dischargeCode a v e) from
    h (d+1) d (lt_add_one d) hd
  apply paInd
  · have hK : 𝚺₁-Predicate (Derivation K) := .of_deltaOne (definable_derivation K)
    have hKv : 𝚺₁-Predicate (Derivation (K ⁀' v)) := .of_deltaOne (definable_derivation (K ⁀' v))
    letI : 𝚺₁-Predicate (Derivation K) := hK
    letI : 𝚺₁-Predicate (Derivation (K ⁀' v)) := hKv
    unfold dischargeCode
    arith_def
  · intro e he; exact (not_lt_of_ge (zero_le e) he).elim
  · intro n ih e he h
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp he) with hh | ee
    · exact ih e hh h
    · subst e; exact discharge_step hk ha hf hfix h ih

/-- The final or-introduction is included in the PR transformation. Inputs
are ⟪d, a, v, w⟫, with a the code of the native complement of v. -/
def singleDeductionProgram : Program :=
  let d := .fst .arg
  let a := .fst (.snd .arg)
  let v := .fst (.snd (.snd .arg))
  let w := .snd (.snd (.snd .arg))
  let c := .plus (tuple3 (.constant 5) a w) .one
  let S := .ins c .zero
  let R := .ins a (.ins w S)
  let old := .call dischargeProgram (tuple3 d a v)
  mk5 S 3 a w (mk3 R 6 old)

def singleDeductionCode (a v w d : V) : V :=
  singleDeductionProgram.eval ⟪d,a,v,w⟫

theorem singleDeductionProgram_primrec : Primrec (Native.run singleDeductionProgram) :=
  Native.run_primrec _

private theorem singleDeductionCode_eq (a v w d : V) :
    singleDeductionCode a v w d =
      orIntro {a ^⋎ w} a w
        (wkRule (insert a (insert w {a ^⋎ w})) (dischargeCode a v d)) := by
  simp [singleDeductionCode,singleDeductionProgram,dischargeCode,qqOr,orIntro,wkRule,
    tuple3,tuple4,tuple5,mk5,mk3,singleton_eq_insert,emptyset_def]

/-- Level-zero deduction, by direct verification of a fixed PR transformation
on an arbitrary internally coded native PA proof with the appended premise. -/
theorem singleDeductionCode_ok {K a v w d : V} (hk : Seq K)
    (ha : a = neg ℒₒᵣ v) (haf : IsFormula ℒₒᵣ a) (hw : IsFormula ℒₒᵣ w)
    (hfix : shift ℒₒᵣ a = a) (hd : Proof (K ⁀' v) d w) :
    Proof K (singleDeductionCode a v w d) (a ^⋎ w) := by
  obtain ⟨e,h⟩ := dischargeCode_ok hk ha haf hfix hd.2
  rw [hd.1] at e
  rw [singleDeductionCode_eq]
  refine ⟨by simp,(derivation_cases _ _).mpr ⟨by simp [haf,hw],?_⟩⟩
  exact .inr (.inr (.inr (.inl ⟨_,_,_,_,rfl,by simp, by simp,
    (derivation_cases _ _).mpr ⟨by simp [haf,hw], .inr (.inr (.inr (.inr (.inr (.inr (.inl
       ⟨_,_,rfl,by intro p hp; rw [e] at hp; rcases (show p=a ∨ p=w by simpa using hp) with h|h <;> simp [h], h⟩))))))⟩⟩)))

end
end PropSnd.NumeralRule.FinitePAProof
