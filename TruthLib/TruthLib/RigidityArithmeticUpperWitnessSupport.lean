import TruthLib.RigidityArithmeticUpperRelativeHenkin

/-! Close the witness consistency step for the actual source-relative
proof calculus by discharging and reinstalling an internally finite
set of closed oracle axioms. -/
namespace TruthLib.RigidityArithmeticUpper.RelativeHenkin
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (T : Theory L) [T.Δ₁]

theorem finite_support {A : M → Prop} (hA : LocallyCoded A) {s : M}
    (h : RelativeDerivable T A s) :
    ∃ f : M, (∀ q ∈ f, A q) ∧ RelativeDerivable T (fun q => q ∈ f) s := by
  obtain ⟨d,hd,hp⟩ := h
  obtain ⟨b,hb⟩ := hA d
  let P : M → Prop := fun q => q < d ∧ q ∈ b
  have hP : 𝚺ᴬ₁-Predicate P := by unfold P; definability
  obtain ⟨f,hf,hmem⟩ := finset_comprehension₁ (Γ := 𝚺) hP d
  have ht : ∀ q ∈ f, q < d := fun q hq => exp_monotone.mp ((exp_le_of_mem hq).trans_lt hf)
  refine ⟨f,fun q hq => (hb q (ht q hq)).mp ((hmem q (ht q hq)).mp hq).2,
    d,hd,(relativeDerivation_congr T ?_).mp hp⟩
  intro q hq
  exact (hb q hq).symm.trans ⟨fun hm => (hmem q hq).mpr ⟨hq,hm⟩,
    fun hm => ((hmem q hq).mp hm).2⟩

theorem relativeDerivable_mono {A B : M → Prop} {s : M}
    (hAB : ∀ p, A p → B p) (h : RelativeDerivable T A s) :
    RelativeDerivable T B s := by
  obtain ⟨d,hd,b,hdb,hb⟩ := h
  refine ⟨d,hd,b,hdb,?_⟩
  intro e he
  obtain ⟨hed,hstep⟩ := hb e he
  refine ⟨hed,?_⟩
  rcases hstep with h | ⟨s,p,rfl,hs,hp,hA⟩
  · exact Or.inl h
  · exact Or.inr ⟨s,p,rfl,hs,hp,hAB p hA⟩

theorem relativeDerivable_of_native {A : M → Prop} {s : M}
    (h : Derivable T s) : RelativeDerivable T A s := by
  obtain ⟨d,hd,hp⟩ := h
  have hEq : ∀ q : M, q ∈ T.Δ₁Class ↔ q ∈ T.Δ₁Class ∨ False := fun _ => by simp
  have hh := (relativeDerivation_iff_native T hEq).mpr hp
  exact relativeDerivable_mono T (A := fun _ => False) (fun _ hx => hx.elim) ⟨d,hd,hh⟩

theorem relativeDerivable_extra {A : M → Prop} {s p : M}
    (hs : IsFormulaSet L s) (hp : p ∈ s) (hA : A p) :
    RelativeDerivable T A s := by
  let d := axm s p
  refine ⟨d,by simp [d],({d} : M),by simp,?_⟩
  intro e he
  obtain rfl := mem_singleton_iff.mp he
  exact ⟨le_rfl,Or.inr ⟨s,p,rfl,hs,hp,hA⟩⟩

/-- Coded negative side assumptions in the exact native syntax. -/
noncomputable def negatives (f : M) : M := hfsImage (neg L) f

theorem mem_negatives {f q : M} :
    q ∈ negatives (L := L) f ↔ ∃ p ∈ f, q = neg L p := mem_hfsImage_iff

private noncomputable def finiteProofFormula : ArithmeticSemisentence 2 :=
  “f s. ∃ d b, !fstIdxDef s d ∧ d ∈ b ∧ ∀ e, e ∈ b →
    e ≤ d ∧ (!(cutRuleEval T) b e ∨ ∃ p, !(extraRuleEval L) e p ∧ p ∈ f)”

private theorem eval_finiteProofFormula (f s : M) :
    (M ⊧/![f,s] (finiteProofFormula T)) ↔ RelativeDerivable T (fun p => p ∈ f) s := by
  simp [finiteProofFormula,RelativeDerivable,RelativeDerivation,relativePhi,
    eval_cutRuleEval,eval_extraRuleEval,_root_.eq_comm]
  grind

private def Remaining (f k r : M) : Prop :=
  ∀ q, q ∈ r ↔ ∃ p ∈ f, k ≤ p ∧ q = neg L p

private noncomputable def remainingFormula : ArithmeticSemisentence 3 :=
  “k f r. ∀ q, q ∈ r ↔ ∃ p, p ∈ f ∧ k ≤ p ∧ !(negGraph L) q p”

private theorem eval_remainingFormula (k f r : M) :
    (M ⊧/![k,f,r] (remainingFormula (L := L))) ↔ Remaining (L := L) f k r := by
  simp [remainingFormula,Remaining]

private noncomputable def reinstallFormula : ArithmeticSemisentence 3 :=
  “k f s. ∃ r, !(remainingFormula (L := L)) k f r ∧ ∃ u,
    (∀ x, x ∈ u ↔ x ∈ s ∨ x ∈ r) ∧ !(finiteProofFormula T) f u”

private theorem eval_reinstallFormula (k f s : M) :
    (M ⊧/![k,f,s] (reinstallFormula T)) ↔
      ∃ r, Remaining (L := L) f k r ∧ RelativeDerivable T (fun p => p ∈ f) (s ∪ r) := by
  have he (r u : M) : (∀ x, x ∈ u ↔ x ∈ s ∨ x ∈ r) ↔ u = s ∪ r := by
    constructor
    · intro h
      exact mem_ext fun x => (h x).trans mem_cup_iff.symm
    · rintro rfl x
      exact mem_cup_iff
  simp [reinstallFormula,eval_remainingFormula,eval_finiteProofFormula,he]

private theorem pa_induct_with_two (F : ArithmeticSemisentence 3) (f s : M) :
    (M ⊧/![0,f,s] F) →
      (∀ k : M, (M ⊧/![k,f,s] F) → (M ⊧/![k+1,f,s] F)) →
      ∀ k : M, M ⊧/![k,f,s] F := by
  let φ : ArithmeticSemiformula ℕ 1 := Rew.embSubsts ![#0,&0,&1] ▹ F
  let e : ℕ → M := fun i => if i = 0 then f else s
  have hp : (succInd φ).univCl ∈ InductionScheme ℒₒᵣ (fun _ => True) := ⟨φ,trivial,rfl⟩
  have hI : M↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ => True) :=
    Semantics.ModelsSet.union_iff.mp (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗣𝗔) |>.2
  have h := models_theory_iff.mp hI _ hp
  have h' : ∀ v : ℕ → M, φ.Eval ![0] v → (∀ x, φ.Eval ![x] v → φ.Eval ![x+1] v) →
      ∀ x, φ.Eval ![x] v := by
    simpa [models_iff,Semiformula.eval_univCl,succInd,Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using h
  have hx (k : M) : φ.Eval ![k] e ↔ M ⊧/![k,f,s] F := by
    dsimp only [φ]
    rw [Semiformula.eval_embSubsts]
    have he :
        FirstOrder.Semiterm.val (L := ℒₒᵣ) ![k] e ∘ ![#0,&0,&1] = ![k,f,s] := by
      apply funext
      simp [Fin.forall_fin_succ,e]
    rw [he]
  intro h0 hs k
  exact (hx k).mp (h' e ((hx 0).mpr h0) (fun j hj => (hx (j+1)).mpr (hs j ((hx j).mp hj))) k)

theorem relative_wk {A : M → Prop} {s t : M}
    (hs : IsFormulaSet L s) (hst : t ⊆ s) (h : RelativeDerivable T A t) :
    RelativeDerivable T A s := by
  obtain ⟨d,hd,b,hdb,hb⟩ := h
  let e := wkRule s d
  have hdlt : d < e := by simp [e]
  refine ⟨e,by simp [e],insert e b,by simp,?_⟩
  intro u hu
  rcases mem_bitInsert_iff.mp hu with rfl | hu
  · refine ⟨le_rfl,Or.inl ⟨by simpa [e] using hs,?_⟩⟩
    disj 7
    exact ⟨s,d,rfl,hd ▸ hst,⟨by simp [hdb],hdlt⟩⟩
  · obtain ⟨hle,hp⟩ := hb u hu
    have hm : {x | x ∈ b ∧ x < u} ⊆ {x | x ∈ insert e b ∧ x < u} := by
      rintro x ⟨hx,hu⟩
      exact ⟨by simp [hx],hu⟩
    exact ⟨hle.trans hdlt.le, relativePhi_weaken T hm hp⟩

private theorem neg_injective_in_support {f p q : M}
    (hF : ∀ p ∈ f, L.IsSentence p) (hp : p ∈ f) (hq : q ∈ f)
    (h : neg L p = neg L q) : p = q :=
  (neg_inj_iff (hF p hp).1.isUFormula (hF q hq).1.isUFormula).mp h

/-- Restore any internally finite set of closed oracle axioms, in the
literal sequent its discharged negations occur in. The iteration is
arithmetic induction on a checker with the bit code as a parameter. -/
theorem reinstall_finite_support {f s : M}
    (hF : ∀ p ∈ f, L.IsSentence p) (hs : IsFormulaSet L s)
    (h : Derivable T (s ∪ negatives (L := L) f)) :
    RelativeDerivable T (fun p => p ∈ f) s := by
  let A : M → Prop := fun p => p ∈ f
  have H (k : M) : ∃ r, Remaining (L := L) f k r ∧ RelativeDerivable T A (s ∪ r) := by
    apply (eval_reinstallFormula T k f s).mp
    apply pa_induct_with_two (reinstallFormula T) f s ?_ ?_ k
    · refine (eval_reinstallFormula T 0 f s).mpr ⟨negatives (L := L) f,?_ ,
        relativeDerivable_of_native T h⟩
      intro q
      simp [mem_negatives]
    · intro k hk
      obtain ⟨r,hr,hd⟩ := (eval_reinstallFormula T k f s).mp hk
      apply (eval_reinstallFormula T (k+1) f s).mpr
      by_cases hK : k ∈ f
      · let r' := bitRemove (neg L k) r
        have hr' : Remaining (L := L) f (k+1) r' := by
          intro q
          rw [show r' = bitRemove (neg L k) r from rfl,mem_bitRemove_iff,hr q]
          constructor
          · rintro ⟨hneq,p,hp,hkp,rfl⟩
            have hne : k ≠ p := fun h => hneq (by rw [h])
            exact ⟨p,hp,succ_le_iff_lt.mpr (lt_of_le_of_ne hkp hne),rfl⟩
          · rintro ⟨p,hp,hkp,rfl⟩
            refine ⟨fun he => ?_,p,hp,le_of_lt (succ_le_iff_lt.mp hkp),rfl⟩
            exact (ne_of_gt (succ_le_iff_lt.mp hkp)) (neg_injective_in_support hF hp hK he)
        have ht : r = insert (neg L k) r' := by
          apply mem_ext
          intro q
          rw [mem_bitInsert_iff, show r' = bitRemove (neg L k) r from rfl,mem_bitRemove_iff]
          have he := (hr (neg L k)).mpr ⟨k,hK,le_rfl,rfl⟩
          grind
        have hLeft : RelativeDerivable T A (insert k (s ∪ r')) := by
          apply relativeDerivable_extra T (p := k)
          · refine IsFormulaSet.insert_iff.mpr ⟨(hF k hK).1,?_⟩
            intro q hq
            rcases mem_cup_iff.mp hq with hq | hq
            · exact hs q hq
            · obtain ⟨p,hp,_,rfl⟩ := (hr' q).mp hq
              exact (hF p hp).1.neg
          · simp
          · exact hK
        have hRight : RelativeDerivable T A (insert (neg L k) (s ∪ r')) := by
          have he : s ∪ r = insert (neg L k) (s ∪ r') := by
            rw [ht]
            apply mem_ext
            intro q
            simp only [mem_cup_iff,mem_bitInsert_iff]
            tauto
          exact he ▸ hd
        exact ⟨r',hr',relativeDerivable_cut T hLeft hRight⟩
      · refine ⟨r,?_ ,hd⟩
        intro q
        rw [hr q]
        constructor
        · rintro ⟨p,hp,hkp,rfl⟩
          have hne : k ≠ p := fun h => hK (h ▸ hp)
          exact ⟨p,hp,succ_le_iff_lt.mpr (lt_of_le_of_ne hkp hne),rfl⟩
        · rintro ⟨p,hp,hkp,rfl⟩
          exact ⟨p,hp,le_of_lt (succ_le_iff_lt.mp hkp),rfl⟩
  obtain ⟨r,hr,hD⟩ := H f
  have hz : r = ∅ := by
    apply mem_ext
    intro q
    simp only [emptyset_def,not_mem_zero,iff_false]
    intro hq
    obtain ⟨p,hp,hf,_⟩ := (hr q).mp hq
    exact (not_le.mpr (lt_of_mem hp)) hf
  simpa [hz] using hD

private theorem negatives_closed {f : M} (hF : ∀ p ∈ f, L.IsSentence p) :
    ∀ q ∈ negatives (L := L) f, L.IsSentence q := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := mem_negatives.mp hq
  exact Language.IsSemisentence.neg_iff.mpr (hF p hp)

private theorem discharge_finite_support {f s : M}
    (hF : ∀ p ∈ f, L.IsSentence p)
    (h : RelativeDerivable T (fun p => p ∈ f) s) :
    Derivable T (s ∪ negatives (L := L) f) := by
  obtain ⟨d,hd,hD⟩ := h
  let a := negatives (L := L) f
  have hA : IsFormulaSet L a := fun q hq => (negatives_closed hF q hq).1
  have hShift : setShift L a = a := by
    apply mem_ext
    intro q
    rw [mem_setShift_iff]
    constructor
    · rintro ⟨p,hp,rfl⟩
      simpa [(negatives_closed hF p hp).shift_eq] using hp
    · intro hq
      exact ⟨q,hq,(negatives_closed hF q hq).shift_eq.symm⟩
  have hEx (p : M) (hp : p ∈ f) : Derivable T (({p} : M) ∪ a) := by
    apply Derivable.em (p := p)
    · simp [hA,(hF p hp).1]
    · simp
    · exact mem_cup_iff.mpr (Or.inr (mem_negatives.mpr ⟨p,hp,rfl⟩))
  exact hd ▸ relative_deduction_aux T hA hShift hEx hD

private theorem native_remove_witness
    (hT : ∀ q ∈ T.Δ₁Class (V := M), L.IsSentence q)
    {a s : M} (hClosed : ∀ q ∈ a, L.IsSentence q) (n : M)
    (h : Derivable T (insert (witnessNeg L n s) (s ∪ a))) :
    Derivable T (s ∪ a) := by
  unfold witnessNeg at h
  classical
  by_cases hn : IsFormula L n ∧ ∃ p < n, n = ^∃ p
  · obtain ⟨hn,α,hαn,rfl⟩ := hn
    have hα : IsSemiformula L 1 α := by simpa using hn
    have hβ : IsFormula L (substs1 L ^&((^∃ α) + s) α) := IsSemiformula.substs1 (by simp) hα
    rw [henkinFormula_exs hα,imp,neg_or hn.isUFormula.neg hβ.isUFormula,
      IsUFormula.neg_neg hn.isUFormula] at h
    have h₁ : Derivable T (insert (^∃ α) (s ∪ a)) := h.of_and (.inl rfl)
    have h₂ : Derivable T (insert (neg L (^∃ α)) (s ∪ a)) :=
      native_neg_exs_with_closed_side T hT le_add_self
        (hαn.le.trans le_self_add) hClosed hα (h.of_and (.inr rfl))
    exact h₁.cut _ h₂
  · rw [henkinFormula,ite_eq_right hn,neg_verum] at h
    have hs := (IsFormulaSet.insert_iff.mp h.isFormulaSet).2
    exact Derivable.cut ^⊤ (Derivable.verum (by simp [hs]) (by simp)) (by simpa using h)

theorem relative_remove_witness {A : M → Prop}
    (hLoc : LocallyCoded A)
    (hT : ∀ q ∈ T.Δ₁Class (V := M), L.IsSentence q)
    (hA : ∀ q : M, A q → L.IsSentence q) {s : M}
    (hs : IsFormulaSet L s) (n : M)
    (h : RelativeDerivable T A (insert (witnessNeg L n s) s)) :
    RelativeDerivable T A s := by
  obtain ⟨f,hf,hD⟩ := finite_support T hLoc h
  have hF (p : M) (hp : p ∈ f) : L.IsSentence p := hA p (hf p hp)
  have hn := discharge_finite_support T hF hD
  have he : insert (witnessNeg L n s) s ∪ negatives (L := L) f =
      insert (witnessNeg L n s) (s ∪ negatives (L := L) f) := by
    apply mem_ext
    intro p
    simp only [mem_cup_iff,mem_bitInsert_iff]
    tauto
  rw [he] at hn
  have hNative := native_remove_witness T hT (negatives_closed hF) n hn
  exact relativeDerivable_mono T hf (reinstall_finite_support T hF hs hNative)

theorem relative_step_preserves_consistency {A : M → Prop}
    (hLoc : LocallyCoded A)
    (hT : ∀ q ∈ T.Δ₁Class (V := M), L.IsSentence q)
    (hA : ∀ q : M, A q → L.IsSentence q) {s : M}
    (hs : IsFormulaSet L s) (n : M) (h : ¬ RelativeDerivable T A s) :
    ¬ RelativeDerivable T A (relativeHenkinStep T A n s) :=
  not_relativeDerivable_step T n s (fun h' => h (relative_remove_witness T hLoc hT hA hs n h'))

theorem relativeStep_formulaSet {A : M → Prop} {n s : M}
    (h : IsFormulaSet L s) : IsFormulaSet L (relativeHenkinStep T A n s) := by
  classical
  simp only [relativeHenkinStep]
  generalize hd : decide (RelativeDerivable T A (decisionBranch L false n s)) = b
  cases b <;> simp [decisionBranch,witnessNeg,h]

section ConsistentContext

variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)

private noncomputable def goodContextFormula : Semisentence K 1 :=
  ∃¹ ((relativeContextFormula T ι oracle)/[#0,#1] ⋏
    (Semiformula.lMap ι (isFormulaSet L).val)/[#0] ⋏
    ∼((relativeDerivableFormula T ι oracle)/[#0]))

include hι ind in
private theorem eval_goodContextFormula (n : M) :
    (goodContextFormula T ι oracle).Evalb ![n] ↔
      IsFormulaSet L (relativeHenkinContext T ι hι ind oracle n) ∧
        ¬ RelativeDerivable T (fun p => oracle.Evalb ![p])
          (relativeHenkinContext T ι hι ind oracle n) := by
  simp [goodContextFormula,Semiformula.eval_ex,Semiformula.eval_substs,
    eval_relativeContextFormula T ι hι ind oracle,eval_lift ι hι,
    eval_relativeDerivableFormula T ι hι]

/-- Every actual source-internal context is consistent. This uses the
proved relative witness elimination and the genuine expanded induction
scheme, not a separate contextual consistency hypothesis. -/
theorem relative_context_consistent
    (hT : ∀ q ∈ T.Δ₁Class (V := M), L.IsSentence q)
    (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
    (h0 : RelativeConsistent T (fun p : M => oracle.Evalb ![p])) (n : M) :
    IsFormulaSet L (relativeHenkinContext T ι hι ind oracle n) ∧
      ¬ RelativeDerivable T (fun p => oracle.Evalb ![p])
        (relativeHenkinContext T ι hι ind oracle n) := by
  let A : M → Prop := fun p => oracle.Evalb ![p]
  have hLoc : LocallyCoded A :=
    locallyCoded_of_inductionScheme oracle
      (Semiformula.lMap ι (“x y. x < y” : ArithmeticSemisentence 2))
      (Semiformula.lMap ι (“x y. x ∈ y” : ArithmeticSemisentence 2))
      (fun _ => Iff.rfl)
      (fun i j => (eval_lift ι hι _ ![i,j]).trans (by simp))
      (fun i j => (eval_lift ι hι _ ![i,j]).trans (by simp))
      ind
  apply (eval_goodContextFormula T ι hι ind oracle n).mp
  apply expandedInduct ind (goodContextFormula T ι oracle) ?_ ?_ n
  · apply (eval_goodContextFormula T ι hι ind oracle 0).mpr
    rw [relativeHenkinContext_zero]
    refine ⟨by simp,fun h => ?_⟩
    have hd := relative_wk T (s := ({^⊥} : M)) (by simp) (by simp) h
    exact h0 hd
  · intro k hk
    obtain ⟨hs,hc⟩ := (eval_goodContextFormula T ι hι ind oracle k).mp hk
    apply (eval_goodContextFormula T ι hι ind oracle (k+1)).mpr
    rw [relativeHenkinContext_succ]
    exact ⟨relativeStep_formulaSet T hs,
      relative_step_preserves_consistency T hLoc hT hA hs k hc⟩

end ConsistentContext

end TruthLib.RigidityArithmeticUpper.RelativeHenkin
