import TruthLib.RigidityArithmeticUpperRelative
import AlphaCentauri.Bootstrapping.Henkin

/-! The AlphaCentauri decision recursion in a source expansion with an
oracle. Its code lives in the source model. -/
namespace TruthLib.RigidityArithmeticUpper.RelativeHenkin
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (T : Theory L) [T.Δ₁]

def RelativeDerivable (A : M → Prop) (s : M) : Prop :=
  ∃ d, fstIdx d = s ∧ RelativeDerivation T A d

theorem relativePhi_weaken {A : M → Prop} {C D : Set M} {d : M}
    (h : C ⊆ D) : relativePhi T A C d → relativePhi T A D d := by
  rintro (hd | ha)
  · exact Or.inl ((Derivation.construction T).monotone h (v := ![]) hd)
  · exact Or.inr ha

theorem relativePhi_wellFormed {A : M → Prop} {C : Set M} {d : M}
    (h : relativePhi T A C d) : IsFormulaSet L (fstIdx d) := by
  rcases h with ⟨h,_⟩ | ⟨s,p,rfl,h,_,_⟩
  · exact h
  · simpa using h

/-- An actual relative cut certificate, obtained by adjoining the
native cut node to the internally coded union of both proof trees. -/
theorem relativeDerivable_cut {A : M → Prop} {s p : M}
    (left : RelativeDerivable T A (insert p s))
    (right : RelativeDerivable T A (insert (neg L p) s)) :
    RelativeDerivable T A s := by
  obtain ⟨dl,hl,bl,hbl,fl⟩ := left
  obtain ⟨dr,hr,br,hbr,fr⟩ := right
  let d := cutRule s p dl dr
  let b := insert d (bl ∪ br)
  have hdl : dl < d := by simp [d]
  have hdr : dr < d := by simp [d]
  have hs : IsFormulaSet L s := by
    have hh := relativePhi_wellFormed T (fl dl hbl).2
    rw [hl] at hh
    exact (IsFormulaSet.insert_iff.mp hh).2
  refine ⟨d,by simp [d],b,by simp [b],?_⟩
  intro e he
  rcases (show e = d ∨ e ∈ bl ∨ e ∈ br by simpa [b] using he) with rfl | hleft | hright
  · refine ⟨le_rfl,Or.inl ⟨by simpa [d] using hs,?_⟩⟩
    disj 9
    exact ⟨s,p,dl,dr,rfl,⟨hl,by simp [b,hbl],hdl⟩,⟨hr,by simp [b,hbr],hdr⟩⟩
  · obtain ⟨hle,hp⟩ := fl e hleft
    have hw : {x | x ∈ bl ∧ x < e} ⊆ {x | x ∈ b ∧ x < e} := by
      rintro x ⟨hx,hxe⟩
      exact ⟨by simp [b,hx],hxe⟩
    exact ⟨hle.trans hdl.le, relativePhi_weaken T hw hp⟩
  · obtain ⟨hle,hp⟩ := fr e hright
    have hw : {x | x ∈ br ∧ x < e} ⊆ {x | x ∈ b ∧ x < e} := by
      rintro x ⟨hx,hxe⟩
      exact ⟨by simp [b,hx],hxe⟩
    exact ⟨hle.trans hdr.le, relativePhi_weaken T hw hp⟩

private theorem relativeDerivable_exchange {A : M → Prop} {s p q : M} :
    RelativeDerivable T A (insert p (insert q s)) →
    RelativeDerivable T A (insert q (insert p s)) := by
  have h : insert p (insert q s) = insert q (insert p s) := by
    apply mem_ext
    intro x
    simp
    tauto
  rw [h]
  exact id

/-- The native existential-elimination proof can keep an arbitrary
internally coded closed side set. Its members may have high formula
codes; only the open context and matrix are required below the
eigenvariable bound. AlphaCentauri's exact structural freeness theorem
fixes the closed members under substitution. -/
theorem native_neg_exs_with_closed_side
    (hT : ∀ q ∈ T.Δ₁Class (V := M), L.IsSentence q)
    {a s p u : M} (hs : s ≤ u) (hp : p ≤ u)
    (hClosed : ∀ q ∈ a, L.IsSentence q)
    (hP : IsSemiformula L 1 p)
    (h : Derivable T (insert (neg L (substs1 L ^&u p)) (s ∪ a))) :
    Derivable T (insert (neg L (^∃ p)) (s ∪ a)) := by
  have hsF : IsFormulaSet L s := by
    intro q hq
    exact h.isFormulaSet q (mem_bitInsert_iff.mpr (Or.inr (mem_cup_iff.mpr (Or.inl hq))))
  have hS : fvSubstImage (L := L) (freshVec u) s = setShift L s :=
    fvSubstImage_eq_setShift (by simp) (fun _ hx => nth_freshVec_of_lt hx) hsF hs
  have hE : fvSubstImage (L := L) (freshVec u) (s ∪ a) = setShift L (s ∪ a) := by
    have hReader (e : M) : e ∈ fvSubstImage (L := L) (freshVec u) s ↔ e ∈ setShift L s :=
      by rw [hS]
    apply mem_ext
    intro e
    rw [mem_fvSubstImage_iff, mem_setShift_union,mem_cup_iff]
    constructor
    · rintro ⟨q,hq,rfl⟩
      rcases mem_cup_iff.mp hq with hq | hq
      · exact Or.inl ((hReader _).mp (mem_fvSubstImage_iff.mpr ⟨q,hq,rfl⟩))
      · rw [(hClosed q hq).fvSubst_eq_self]
        exact Or.inr (mem_setShift_iff.mpr ⟨q,hq,((hClosed q hq).shift_eq).symm⟩)
    · rintro (he | he)
      · obtain ⟨q,hq,he⟩ := mem_fvSubstImage_iff.mp ((hReader e).mpr he)
        exact ⟨q,mem_cup_iff.mpr (Or.inl hq),he⟩
      · obtain ⟨q,hq,he⟩ := mem_setShift_iff.mp he
        exact ⟨q,mem_cup_iff.mpr (Or.inr hq),by simpa [(hClosed q hq).shift_eq,
          (hClosed q hq).fvSubst_eq_self] using he⟩
  exact Derivable.neg_exs_of_free hT (isSemitermVec_freshVec u) (by simp) (by simp) hE
    (fvSubst_eq_shift (by simp) (fun _ hx => nth_freshVec_of_lt hx) hP hp) hP h

noncomputable def cutRuleEval : ArithmeticSemisentence 2 :=
  “b e. ∃ c, (∀ x, (x ∈ c) ↔ (x ∈ b ∧ x < e)) ∧ !(Derivation.blueprint T).core.val e c”

set_option maxHeartbeats 800000 in
theorem eval_cutRuleEval (b e : M) :
    (M ⊧/![b,e] (cutRuleEval T)) ↔ Derivation.Phi T {i | i ∈ b ∧ i < e} e := by
  have hφ (c : M) : (M ⊧/![e,c] (Derivation.blueprint T).core.val) ↔
      Derivation.Phi T {i | i ∈ c} e := (Derivation.Phi_definable (V := M) T).iff
  suffices (∃ c : M, (∀ i : M, i ∈ c ↔ i ∈ b ∧ i < e) ∧
      Derivation.Phi T {i | i ∈ c} e) ↔ Derivation.Phi T {i | i ∈ b ∧ i < e} e by
    simpa [cutRuleEval,hφ] using this
  constructor
  · rintro ⟨c,hc,hp⟩
    have he : {i : M | i ∈ c} = {i | i ∈ b ∧ i < e} := by
      ext i; exact hc i
    rwa [he] at hp
  · intro hp
    have hP : 𝚺ᴬ₁-Predicate (fun i : M => i ∈ b ∧ i < e) := by definability
    obtain ⟨c,hc⟩ := (finite_comprehension₁! (Γ := 𝚺) hP
      ⟨e,fun _ h => h.2⟩).exists
    have he : {i : M | i ∈ c} = {i | i ∈ b ∧ i < e} := by
      ext i; exact hc i
    exact ⟨c,hc,he ▸ hp⟩

noncomputable def extraRuleEval (L : Language) [L.Encodable] [L.LORDefinable] :
    ArithmeticSemisentence 2 :=
  “e p. ∃ s, !axmGraph e s p ∧ !(isFormulaSet L).val s ∧ p ∈ s”

theorem eval_extraRuleEval (e p : M) :
    (M ⊧/![e,p] (extraRuleEval L)) ↔ ∃ s, e = axm s p ∧ IsFormulaSet L s ∧ p ∈ s := by
  simp [extraRuleEval]

variable (L) in
noncomputable def witnessNeg (n s : M) : M :=
  neg L (henkinFormula L n (n+s))

variable (L) in
noncomputable def decisionBranch (positive : Bool) (n s : M) : M :=
  insert (witnessNeg L n s)
    (insert (if positive then neg L (formulaOfCode L n) else formulaOfCode L n) s)

open Classical in
noncomputable def relativeHenkinStep (A : M → Prop) (n s : M) : M :=
  decisionBranch L (decide (RelativeDerivable T A (decisionBranch L false n s))) n s

/-- The decision half of the Henkin step preserves consistency of the
already adjoined witness sequent. The distinct fresh-variable
conservativity argument is not assumed for the bare old context. -/
theorem not_relativeDerivable_step {A : M → Prop} (n s : M)
    (h : ¬ RelativeDerivable T A (insert (witnessNeg L n s) s)) :
    ¬ RelativeDerivable T A (relativeHenkinStep T A n s) := by
  classical
  by_cases hD : RelativeDerivable T A (decisionBranch L false n s)
  · intro hd
    have hl : RelativeDerivable T A (insert (formulaOfCode L n) (insert (witnessNeg L n s) s)) :=
      relativeDerivable_exchange T (by simpa [decisionBranch] using hD)
    have he : relativeHenkinStep T A n s = decisionBranch L true n s := by
      simp only [relativeHenkinStep,decide_eq_true_eq.mpr hD]
    rw [he] at hd
    have hr : RelativeDerivable T A
        (insert (neg L (formulaOfCode L n)) (insert (witnessNeg L n s) s)) :=
      relativeDerivable_exchange T (by simpa [decisionBranch] using hd)
    exact h (relativeDerivable_cut T hl hr)
  · simp [relativeHenkinStep,hD]

/-- Exact comparison with the pinned native algorithm in the overlap
where a genuine absolute numeration W exists. -/
theorem relativeStep_eq_native {W : Theory L} [W.Δ₁] {A : M → Prop}
    (hW : ∀ p : M, p ∈ W.Δ₁Class ↔ p ∈ T.Δ₁Class ∨ A p) (n s : M) :
    relativeHenkinStep T A n s = henkinStep W n s := by
  classical
  have hE (q : M) : RelativeDerivable T A q ↔ Derivable W q := by
    constructor <;> rintro ⟨d,hd,hp⟩
    · exact ⟨d,hd,(relativeDerivation_iff_native T hW).mp hp⟩
    · exact ⟨d,hd,(relativeDerivation_iff_native T hW).mpr hp⟩
  simp [relativeHenkinStep,hE,henkinStep,decisionBranch,witnessNeg]

private noncomputable def stepInputs (L : Language) [L.Encodable] [L.LORDefinable] :
    ArithmeticSemisentence 4 :=
  “yes no n s. ∃ u, u = n+s ∧ ∃ h, !(henkinFormulaGraph L) h n u ∧
    ∃ nh, !(negGraph L) nh h ∧ ∃ f, !(formulaOfCodeGraph L) f n ∧
    ∃ nf, !(negGraph L) nf f ∧ ∃ p, !insertDef p f s ∧ !insertDef no nh p ∧
    ∃ q, !insertDef q nf s ∧ !insertDef yes nh q”

private theorem eval_stepInputs (yes no n s : M) :
    (M ⊧/![yes,no,n,s] (stepInputs L)) ↔
      yes = decisionBranch L true n s ∧ no = decisionBranch L false n s := by
  simp [stepInputs,decisionBranch,witnessNeg]
  tauto

def RelativeHenkinSeq (A : M → Prop) (n y : M) : Prop :=
  Seq y ∧ lh y = n+1 ∧ znth y 0 = ∅ ∧
    ∀ i < n, znth y (i+1) = relativeHenkinStep T A i (znth y i)

section Expanded
variable {K : Language} [Tarski.Structure K M] (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))

include hι in
omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem eval_lift {n : ℕ} (φ : ArithmeticSemisentence n) (v : Fin n → M) :
    (Semiformula.lMap ι φ).Eval v Empty.elim ↔ φ.Evalb v := by
  exact (Semiformula.eval_lMap (Φ := ι) (φ := φ) (b := v) (f := Empty.elim)).trans
    (by rw [hι])

private noncomputable def axiomValid (oracle : Semisentence K 1) : Semisentence K 2 :=
  (Semiformula.lMap ι (cutRuleEval T))/[#0,#1] ⋎
    (∃¹ ((Semiformula.lMap ι (extraRuleEval L))/[#2,#0] ⋏ oracle/[#0]))

include hι in
private theorem eval_axiomValid (oracle : Semisentence K 1) (b e : M) :
    (axiomValid T ι oracle).Eval ![b,e] Empty.elim ↔
      relativePhi T (fun p => oracle.Evalb ![p]) {i | i ∈ b ∧ i < e} e := by
  simp [axiomValid,relativePhi,eval_lift ι hι,eval_cutRuleEval,eval_extraRuleEval,
    Semiformula.eval_substs,Semiformula.eval_ex]
  grind

noncomputable def relativeDerivableFormula (oracle : Semisentence K 1) : Semisentence K 1 :=
  let endpoint : Semisentence K 2 := Semiformula.lMap ι fstIdxDef.val
  let bit : Semisentence K 2 := Semiformula.lMap ι “x y. x ∈ y”
  let le : Semisentence K 2 := Semiformula.lMap ι “x y. x ≤ y”
  ∃¹ ∃¹ (endpoint/[#2,#1] ⋏ bit/[#1,#0] ⋏
    (∀¹ (bit/[#0,#1] 🡒 (le/[#0,#2] ⋏ (axiomValid T ι oracle)/[#1,#0]))))

include hι in
theorem eval_relativeDerivableFormula (oracle : Semisentence K 1) (s : M) :
    (relativeDerivableFormula T ι oracle).Eval ![s] Empty.elim ↔
      RelativeDerivable T (fun p => oracle.Evalb ![p]) s := by
  simp [relativeDerivableFormula,RelativeDerivable,RelativeDerivation,
    eval_lift ι hι,eval_axiomValid T ι hι,Semiformula.eval_ex,Semiformula.eval_all,
    Semiformula.eval_substs,LogicalConnective.Prop.arrow_eq,_root_.eq_comm]

noncomputable def relativeStepFormula (oracle : Semisentence K 1) : Semisentence K 3 :=
  let args := Semiformula.lMap ι (stepInputs L)
  let D := relativeDerivableFormula T ι oracle
  let equal := Semiformula.lMap ι (“x y. x = y” : ArithmeticSemisentence 2)
  ∃¹ ∃¹ (args/[#1,#0,#3,#4] ⋏
    ((D/[#0] ⋏ equal/[#2,#1]) ⋎ ((∼(D/[#0])) ⋏ equal/[#2,#0])))

include hι in
theorem eval_relativeStepFormula (oracle : Semisentence K 1) (y n s : M) :
    (relativeStepFormula T ι oracle).Eval ![y,n,s] Empty.elim ↔
      y = relativeHenkinStep T (fun p => oracle.Evalb ![p]) n s := by
  classical
  by_cases h : RelativeDerivable T (fun p => oracle.Evalb ![p]) (decisionBranch L false n s)
  · simp [relativeStepFormula,Semiformula.eval_ex,Semiformula.eval_substs,eval_lift ι hι,
      eval_relativeDerivableFormula T ι hι,eval_stepInputs,relativeHenkinStep,h]
  · simp [relativeStepFormula,Semiformula.eval_ex,Semiformula.eval_substs,eval_lift ι hι,
      eval_relativeDerivableFormula T ι hι,eval_stepInputs,relativeHenkinStep,h]

noncomputable def relativeSeqFormula (oracle : Semisentence K 1) : Semisentence K 2 :=
  let frame := Semiformula.lMap ι
    (“n s. !seqDef s ∧ !lhDef (n+1) s ∧ !znthDef 0 s 0” : ArithmeticSemisentence 2)
  let lt := Semiformula.lMap ι (“x y. x < y” : ArithmeticSemisentence 2)
  let next := Semiformula.lMap ι
    (“a b s i. !znthDef a s (i+1) ∧ !znthDef b s i” : ArithmeticSemisentence 4)
  frame/[#0,#1] ⋏ (∀¹ (lt/[#0,#1] 🡒
    (∃¹ ∃¹ (next/[#1,#0,#4,#2] ⋏ (relativeStepFormula T ι oracle)/[#1,#2,#0]))))

include hι in
theorem eval_relativeSeqFormula (oracle : Semisentence K 1) (n y : M) :
    (relativeSeqFormula T ι oracle).Eval ![n,y] Empty.elim ↔
      RelativeHenkinSeq T (fun p => oracle.Evalb ![p]) n y := by
  simp [relativeSeqFormula,eval_lift ι hι,eval_relativeStepFormula T ι hι,
    RelativeHenkinSeq,Semiformula.eval_substs,Semiformula.eval_ex,Semiformula.eval_all,
    LogicalConnective.Prop.arrow_eq,emptyset_def,_root_.eq_comm,and_assoc]

theorem expandedInduct [K.ORing] [Tarski.Structure.ORing K M]
    (ind : M↓[K] ⊧* InductionScheme K (fun _ => True)) (φ : Semisentence K 1) :
    φ.Evalb ![(0 : M)] → (∀ i : M, φ.Evalb ![i] → φ.Evalb ![i+1]) → ∀ i : M, φ.Evalb ![i] := by
  let ψ : Semiformula K ℕ 1 := Rew.rewriteMap Empty.elim ▹ φ
  have hax : (succInd ψ).univCl ∈ InductionScheme K (fun _ => True) := ⟨ψ,trivial,rfl⟩
  have h := models_theory_iff.mp ind _ hax
  have h' : ∀ v : ℕ → M, ψ.Eval ![0] v → (∀ x, ψ.Eval ![x] v → ψ.Eval ![x+1] v) →
      ∀ x, ψ.Eval ![x] v := by
    simpa [models_iff,Semiformula.eval_univCl,succInd,Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using h
  have hEmpty : (fun _ : Empty => (0 : M)) = Empty.elim := funext (fun x => x.elim)
  simpa [ψ,Semiformula.eval_rew,Function.comp_def,Semiformula.Evalb,
    Matrix.constant_eq_singleton,hEmpty] using h' (fun _ => 0)

include hι in
theorem exists_relativeHenkinSeq [K.ORing] [Tarski.Structure.ORing K M]
    (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
    (oracle : Semisentence K 1) (n : M) :
    ∃ y, RelativeHenkinSeq T (fun p => oracle.Evalb ![p]) n y := by
  let A : M → Prop := fun p => oracle.Evalb ![p]
  let φ : Semisentence K 1 := ∃¹ ((relativeSeqFormula T ι oracle)/[#1,#0])
  have he (k : M) : φ.Evalb ![k] ↔ ∃ y, RelativeHenkinSeq T A k y := by
    simp [φ,A,Semiformula.eval_ex,Semiformula.eval_substs,eval_relativeSeqFormula T ι hι]
  apply (he n).mp
  apply expandedInduct ind φ ?_ ?_ n
  · exact (he 0).mpr ⟨∅ ⁀' ∅, seq_empty.seqCons ∅, by simp,
      (seq_empty.seqCons ∅).znth_eq_of_mem (by simp), by simp⟩
  · intro k hk
    obtain ⟨y,hy,hlh,h0,hstep⟩ := (he k).mp hk
    let t := relativeHenkinStep T A k (znth y k)
    have hc := hy.seqCons t
    have hlt {i} (hi : i ≤ k) : znth (y ⁀' t) i = znth y i :=
      hc.znth_eq_of_mem (Seq.subset_seqCons _ _ (hy.znth (by rw [hlh]; exact lt_succ_iff_le.mpr hi)))
    have hlast : znth (y ⁀' t) (k+1) = t :=
      hc.znth_eq_of_mem (by simpa [hlh] using Seq.mem_seqCons y t)
    refine (he (k+1)).mpr ⟨y ⁀' t,hc,by simp [hy,hlh],by rw [hlt zero_le,h0],?_⟩
    intro i hi
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
    · rw [hlt (succ_le_iff_lt.mpr h),hlt h.le,hstep i h]
    · rw [hlast,hlt le_rfl]

theorem relativeHenkinSeq_coherent {A : M → Prop} {n m y z i : M}
    (hy : RelativeHenkinSeq T A n y) (hz : RelativeHenkinSeq T A m z)
    (hn : i ≤ n) (hm : i ≤ m) : znth y i = znth z i := by
  revert hn hm
  induction i using ISigma1.sigma1_succ_induction
  · definability
  case zero => intro _ _; rw [hy.2.2.1,hz.2.2.1]
  case succ i ih =>
    intro hn hm
    have hn' : i < n := succ_le_iff_lt.mp hn
    have hm' : i < m := succ_le_iff_lt.mp hm
    rw [hy.2.2.2 i hn',hz.2.2.2 i hm',ih hn'.le hm'.le]

section Context
variable [K.ORing] [Tarski.Structure.ORing K M]
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)

noncomputable def relativeHenkinContext (n : M) : M :=
  znth (Classical.choose (exists_relativeHenkinSeq T ι hι ind oracle n)) n

theorem relativeHenkinContext_eq {n y : M}
    (h : RelativeHenkinSeq T (fun p => oracle.Evalb ![p]) n y) :
    relativeHenkinContext T ι hι ind oracle n = znth y n := by
  unfold relativeHenkinContext
  exact relativeHenkinSeq_coherent T
    (Classical.choose_spec (exists_relativeHenkinSeq T ι hι ind oracle n)) h le_rfl le_rfl

theorem relativeHenkinContext_zero : relativeHenkinContext T ι hι ind oracle (0 : M) = ∅ := by
  obtain ⟨y,hy⟩ := exists_relativeHenkinSeq T ι hι ind oracle (0 : M)
  rw [relativeHenkinContext_eq T ι hι ind oracle hy,hy.2.2.1]

theorem relativeHenkinContext_succ (n : M) :
    relativeHenkinContext T ι hι ind oracle (n+1) =
      relativeHenkinStep T (fun p => oracle.Evalb ![p]) n
        (relativeHenkinContext T ι hι ind oracle n) := by
  obtain ⟨y,hy⟩ := exists_relativeHenkinSeq T ι hι ind oracle (n+1)
  obtain ⟨z,hz⟩ := exists_relativeHenkinSeq T ι hι ind oracle n
  rw [relativeHenkinContext_eq T ι hι ind oracle hy,relativeHenkinContext_eq T ι hι ind oracle hz,
    hy.2.2.2 n (lt_add_one n)]
  exact congrArg (relativeHenkinStep T _ n) (relativeHenkinSeq_coherent T hy hz le_self_add le_rfl)

noncomputable def relativeContextFormula : Semisentence K 2 :=
  let zn := Semiformula.lMap ι (“c y n. !znthDef c y n” : ArithmeticSemisentence 3)
  ∃¹ ((relativeSeqFormula T ι oracle)/[#2,#0] ⋏ zn/[#1,#0,#2])

theorem eval_relativeContextFormula (c n : M) :
    (relativeContextFormula T ι oracle).Eval ![c,n] Empty.elim ↔
      c = relativeHenkinContext T ι hι ind oracle n := by
  suffices (∃ y, RelativeHenkinSeq T (fun p => oracle.Evalb ![p]) n y ∧ c = znth y n) ↔
      c = relativeHenkinContext T ι hι ind oracle n by
    simpa [relativeContextFormula,Semiformula.eval_ex,Semiformula.eval_substs,eval_lift ι hι,
      eval_relativeSeqFormula T ι hι] using this
  constructor
  · rintro ⟨y,h,rfl⟩
    exact (relativeHenkinContext_eq T ι hι ind oracle h).symm
  · rintro rfl
    obtain ⟨y,h⟩ := exists_relativeHenkinSeq T ι hι ind oracle n
    exact ⟨y,h,relativeHenkinContext_eq T ι hι ind oracle h⟩

end Context
end Expanded
end TruthLib.RigidityArithmeticUpper.RelativeHenkin
