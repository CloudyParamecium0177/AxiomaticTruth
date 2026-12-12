import TruthLib.RigidityArithmeticUpperRelativeCutReadout
import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.PeanoMinus

/-! A literal predecessor disjunction from the old arithmetic language,
read in the expanded relative quotient. -/
namespace TruthLib.RigidityArithmeticUpper.CutLanguage
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic RelativeHenkin
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private noncomputable def eqAt (i : M) : Bootstrapping.Semiformula M L 1 :=
  Bootstrapping.Semiformula.equal (Bootstrapping.Semiterm.bvar 0)
    ((cutNumeral i).subst ![])

private noncomputable def oldDisj (b : M) : Bootstrapping.Semiformula M ℒₒᵣ 1 :=
  Bootstrapping.Semiformula.substItrDisj
    ![Bootstrapping.Semiterm.bvar 0]
    ((Bootstrapping.Semiterm.bvar 1 : Bootstrapping.Semiterm M ℒₒᵣ 2) ≐
      Bootstrapping.Semiterm.bvar 0) b

private noncomputable def oldDisjCode (b : M) : M :=
  qqDisj (substItr ((^#(0:M)) ∷ 0) ((^#(1:M)) ^= (^#(0:M))) b)

private theorem oldDisjCode_eq (b : M) : oldDisjCode b = (oldDisj b).val := by
  simp [oldDisjCode,oldDisj]

private theorem eqAt_val (i : M) : (eqAt i).val = (^#(0:M)) ^= numeral i := by
  have ht := termSubst_eq_self (w := (0:M)) (numeral_wellFormed i) (by simp)
  simp [eqAt,Bootstrapping.Semiformula.equal,quote_rel_def,cutNumeral,ht]
  rfl

private theorem oldDisjCode_zero : oldDisjCode (0 : M) = ^⊥ := by simp [oldDisjCode_eq,oldDisj]

private theorem oldDisjCode_succ (i : M) :
    oldDisjCode (i+1) = ((^#(0:M)) ^= numeral i) ^⋎ oldDisjCode i := by
  simp [oldDisjCode_eq,oldDisj]

private instance oldDisjCode_definable : 𝚺ᴬ₁-Function₁ (oldDisjCode : M → M) := by
  change 𝚺ᴬ₁-Function₁
    (fun b : M => qqDisj (substItr ((^#(0:M)) ∷ 0) ((^#(1:M)) ^= (^#(0:M))) b))
  definability

private theorem oldDisjCode_wellFormed (b : M) : IsSemiformula L 1 (oldDisjCode b) := by
  induction b using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp [oldDisjCode_zero]
  case succ b ih =>
    rw [oldDisjCode_succ, ← eqAt_val]
    exact IsSemiformula.or.mpr ⟨(eqAt b).isSemiformula_one,ih⟩

noncomputable def cutDisj (b : M) : Bootstrapping.Semiformula M L 1 :=
  ⟨oldDisjCode b, by simpa using oldDisjCode_wellFormed b⟩

theorem cutDisj_zero : cutDisj (0 : M) = ⊥ := by ext; simp [cutDisj,oldDisjCode_zero]

theorem cutDisj_succ (i : M) : cutDisj (i+1) = eqAt i ⋎ cutDisj i := by
  apply Bootstrapping.Semiformula.ext
  change oldDisjCode (i+1) = (eqAt i).val ^⋎ oldDisjCode i
  rw [oldDisjCode_succ,eqAt_val]

theorem cutDisj_literal (b : M) : (cutDisj b).val = (oldDisj b).val :=
  oldDisjCode_eq b

private noncomputable def oldDisjCodeGraph : ArithmeticSemisentence 2 :=
  “p b. ∃ x y w f s, !qqBvarDef x 0 ∧ !qqBvarDef y 1 ∧ !adjoinDef w x 0 ∧
    !qqEQDef f y x ∧ !substItrGraph s w f b ∧ !qqDisjGraph p s”

private theorem eval_oldDisjCodeGraph (p b : M) :
    oldDisjCodeGraph.Eval ![p,b] Empty.elim ↔ p = oldDisjCode b := by
  simp [oldDisjCodeGraph,oldDisjCode]

private noncomputable def disjInstanceGraph : ArithmeticSemisentence 3 :=
  “c x b. ∃ t p, !qqFvarDef t x ∧ !oldDisjCodeGraph p b ∧ !(substs1Graph L) c t p”

private theorem eval_disjInstanceGraph (c x b : M) :
    disjInstanceGraph.Eval ![c,x,b] Empty.elim ↔ c = substs1 L (^&x) (cutDisj b).val := by
  simp [disjInstanceGraph,cutDisj,eval_oldDisjCodeGraph]

private noncomputable def atomInstanceGraph : ArithmeticSemisentence 3 :=
  “c x b. ∃ t u, !qqFvarDef t x ∧ !numeralGraph u b ∧ !qqEQDef c t u”

private theorem eqAt_inst (x i : M) :
    substs1 L (^&x) (eqAt i).val =
      (Bootstrapping.Semiformula.equal (Bootstrapping.Semiterm.fvar x) (cutNumeral i) :
        Formula M L).val := by
  let t : Term M L := Bootstrapping.Semiterm.fvar x
  change ((eqAt i).subst ![t]).val = (Bootstrapping.Semiformula.equal t (cutNumeral i)).val
  simp [eqAt,Bootstrapping.Semiformula.equal,Bootstrapping.Semiterm.substs_substs]

private theorem eval_atomInstanceGraph (c x b : M) :
    atomInstanceGraph.Eval ![c,x,b] Empty.elim ↔ c = substs1 L (^&x) (eqAt b).val := by
  simp [atomInstanceGraph,eqAt_inst,cutNumeral,Bootstrapping.Semiformula.equal,quote_rel_def]
  rfl

variable (T : Theory L) [T.Δ₁] [𝗘𝗤 L ⪯ T]
variable {K : Language} [Tarski.Structure K M] [K.ORing] [Tarski.Structure.ORing K M]
variable (ι : (ℒₒᵣ) →ᵥ K)
variable (hι : (inferInstance : Tarski.Structure K M).lMap ι =
  (inferInstance : Tarski.Structure ℒₒᵣ M))
variable (ind : M↓[K] ⊧* InductionScheme K (fun _ => True))
variable (oracle : Semisentence K 1)
variable (hT : ∀ q ∈ T.Δ₁Class (V := M), L.IsSentence q)
variable (hA : ∀ q : M, oracle.Evalb ![q] → L.IsSentence q)
variable (h0 : RelativeConsistent (M := M) T (fun p : M => oracle.Evalb ![p]))
local notation "Hₕ" => RelativeHenkinSet T ι hι ind oracle

private noncomputable def instanceTruthFormula (graph : ArithmeticSemisentence 3) : Semisentence K 2 :=
  ∃¹ ((Semiformula.lMap ι graph) ⋏ (relativeHenkinSetFormula T ι oracle)/[#0])

include hι ind in
omit [𝗘𝗤 L ⪯ T] in
private theorem eval_instanceTruthFormula (graph : ArithmeticSemisentence 3) (x b p : M)
    (hr : ∀ c, graph.Eval ![c,x,b] Empty.elim ↔ c = p) :
    (instanceTruthFormula T ι oracle graph).Eval ![x,b] Empty.elim ↔ Hₕ p := by
  simp [instanceTruthFormula,Semiformula.eval_ex,Semiformula.eval_substs,eval_lift ι hι,
    hr,eval_relativeHenkinSetFormula T ι hι ind oracle,Semiformula.Evalb]

private noncomputable def cutIndFormula : Semisentence K 1 :=
  let lt := Semiformula.lMap ι (“x y. x < y” : ArithmeticSemisentence 2)
  ∀¹ ((instanceTruthFormula T ι oracle disjInstanceGraph) 🡘
    (∃¹ ((lt/[#0,#2]) ⋏ (instanceTruthFormula T ι oracle atomInstanceGraph)/[#1,#0])))

include hι ind in
omit [𝗘𝗤 L ⪯ T] in
private theorem eval_cutIndFormula (b : M) :
    (cutIndFormula T ι oracle).Evalb ![b] ↔
      ∀ x, Hₕ (substs1 L (^&x) (cutDisj b).val) ↔
        ∃ i < b, Hₕ (substs1 L (^&x) (eqAt i).val) := by
  simp [cutIndFormula,Semiformula.eval_all,Semiformula.eval_ex,eval_lift ι hι]
  apply forall_congr'
  intro x
  rw [eval_instanceTruthFormula T ι hι ind oracle disjInstanceGraph x b _
    (fun c => eval_disjInstanceGraph c x b)]
  simp only [eval_instanceTruthFormula T ι hι ind oracle atomInstanceGraph _ _ _
    (fun c => eval_atomInstanceGraph c _ _)]

include hT hA h0 in
omit [𝗘𝗤 L ⪯ T] in
theorem relative_cut_disj (b x : M) :
    Hₕ (substs1 L (^&x) (cutDisj b).val) ↔
      ∃ i < b, Hₕ (substs1 L (^&x) (eqAt i).val) := by
  apply (eval_cutIndFormula T ι hι ind oracle b).mp ?_ x
  apply expandedInduct ind (cutIndFormula T ι oracle) ?_ ?_ b
  · apply (eval_cutIndFormula T ι hι ind oracle 0).mpr
    intro x
    have hp : T.internalize M ⊢ (⊤ : Formula M L) := by simp
    have ht := relativeHenkinSet_of_internal_proof T ι hι ind oracle hT hA h0 hp
    have hf := (relativeHenkinSet_neg_iff T ι hι ind oracle hT hA h0
      (show IsFormula L (^⊥ : M) from by simp)).mp (by simpa using ht)
    simpa [cutDisj_zero,substs1] using hf
  · intro k hk
    apply (eval_cutIndFormula T ι hι ind oracle (k+1)).mpr
    intro y
    let a : Term M L := Bootstrapping.Semiterm.fvar y
    have hstep : Hₕ (substs1 L (^&y) (cutDisj (k+1)).val) ↔
        Hₕ (substs1 L (^&y) (eqAt k).val) ∨ Hₕ (substs1 L (^&y) (cutDisj k).val) := by
      rw [cutDisj_succ]
      change Hₕ (((eqAt k ⋎ cutDisj k).subst ![a]).val) ↔
        Hₕ (((eqAt k).subst ![a]).val) ∨ Hₕ (((cutDisj k).subst ![a]).val)
      rw [Bootstrapping.Semiformula.substs_or,relativeHenkinSet_or_iff T ι hι ind oracle hT hA h0]
    rw [hstep,(eval_cutIndFormula T ι hι ind oracle k).mp hk y]
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨k,lt_add_one k,h⟩
      · exact ⟨i,hi.trans (lt_add_one k),h⟩
    · rintro ⟨i,hi,h⟩
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | rfl
      · exact Or.inr ⟨i,hi,h⟩
      · exact Or.inl h

private noncomputable def ltAt (i : M) : Bootstrapping.Semiformula M L 1 :=
  Bootstrapping.Semiformula.rel cutOrder
    ![Bootstrapping.Semiterm.bvar 0,(cutNumeral i).subst ![]]

/-- Exact closed order-to-predecessors formula used from the old diagram.
The same formula has only one quantifier, but generally nonstandard
Boolean depth. -/
noncomputable def cutPredecessors (b : M) : Formula M L :=
  ∀¹ (ltAt b 🡒 cutDisj b)

/-- The precise old arithmetic syntax; no arithmetical or semantic
translation is used to place it in the new language. -/
noncomputable def oldCutPredecessors (b : M) : Formula M ℒₒᵣ :=
  ∀¹ (((Bootstrapping.Semiterm.bvar 0 : Bootstrapping.Semiterm M ℒₒᵣ 1) <' 𝕹 b)
    🡒 oldDisj b)

theorem cutPredecessors_literal (b : M) : (cutPredecessors b).val = (oldCutPredecessors b).val := by
  have hnum (w : M) : termSubst L w (numeral b) = numeral b :=
    termSubst_eq_self (numeral_wellFormed b) (by simp)
  have hL : (ltAt b).val = (^#(0:M)) ^< numeral b := by
    unfold ltAt
    rw [Bootstrapping.Semiformula.rel_val,quote_rel_def]
    simp [cutOrder,cutNumeral,hnum,qqLT]
    rfl
  have hr : L.IsRel 2 (1:M) := by
    simp [Language.IsRel, Language.isRel, Language.LORDefinable.rel]
  have hvs : IsUTermVec L (2:M) (?[(^#(0:M)),numeral b] : M) := by
    simp [(numeral_wellFormed b).isUTerm]
  have hd := cutDisj_literal b
  change qqAll (imp L (ltAt b).val (cutDisj b).val) =
    qqAll (imp ℒₒᵣ ((^#(0:M)) ^< numeral b) (oldDisj b).val)
  rw [hL,hd]
  have hIndex : (ltIndex : M) = 1 := by
    norm_num [ltIndex]
    rfl
  have hNeg : neg L ((^#(0:M)) ^< numeral b) = (^nrel (2:M) 1 ?[(^#(0:M)),numeral b]) := by
    rw [qqLT,hIndex]
    exact neg_rel (L := L) hr hvs
  have hNegOld : neg ℒₒᵣ ((^#(0:M)) ^< numeral b) = (^nrel (2:M) 1 ?[(^#(0:M)),numeral b]) := by
    have hw : IsUTerm ℒₒᵣ (numeral b) := (show IsTerm ℒₒᵣ (numeral b) from
      (show Term M ℒₒᵣ from 𝕹 b).isSemiterm).isUTerm
    rw [Bootstrapping.Arithmetic.neg_lt (by simp) hw,qqNLT,hIndex]
  simp only [imp,hNeg,hNegOld]

theorem oldCutPredecessors_tprovable (b : M) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ oldCutPredecessors b := by
  have hc := lt_iff_substItrDisj (𝗣𝗔 : ArithmeticTheory)
    (Bootstrapping.Semiterm.fvar 0 : Term M ℒₒᵣ) b
  apply TProof.all!
  simpa [oldDisj,Bootstrapping.Semiformula.free,Function.comp_def] using (K_left hc)

theorem oldCutPredecessors_sentence (b : M) : (ℒₒᵣ).IsSentence (oldCutPredecessors b).val := by
  apply Language.IsSemisentence.of_shift_eq (oldCutPredecessors b).isSemiformula_zero
  have he : (oldCutPredecessors b).shift = oldCutPredecessors b := by
    simp [oldCutPredecessors,oldDisj]
  exact congrArg (fun p : Formula M ℒₒᵣ => p.val) he

private theorem ltAt_inst (x i : M) :
    substs1 L (^&x) (ltAt i).val =
      (Bootstrapping.Semiformula.rel cutOrder ![Bootstrapping.Semiterm.fvar x,cutNumeral i] :
        Formula M L).val := by
  let t : Term M L := Bootstrapping.Semiterm.fvar x
  change ((ltAt i).subst ![t]).val =
    (Bootstrapping.Semiformula.rel cutOrder ![t,cutNumeral i]).val
  simp [ltAt,Bootstrapping.Semiterm.substs_substs]

local notation "Domₕ" => RelativeDomain T ι hι ind oracle
local notation "Nₕ" => relativeModelStructure T ι hι ind oracle hT hA h0
local notation "valₕ" => relativeTermValue T ι hι ind oracle hT hA h0

include hT hA h0 in
theorem relative_cut_point_initial (b : M) (r : Domₕ)
    (hPred : oracle.Evalb ![(cutPredecessors b).val])
    (hlt : @Tarski.Structure.rel L Domₕ Nₕ 2 cutOrder ![r,valₕ (cutNumeral b)]) :
    ∃ i < b, valₕ (cutNumeral i) = r := by
  let a : Term M L := Bootstrapping.Semiterm.fvar r.val
  have ha : valₕ a = r := relativeTermValue_fvar T ι hι ind oracle hT hA h0 r
  have hV : (valₕ ∘ ![a,cutNumeral b]) = ![r,valₕ (cutNumeral b)] := by
    apply funext; simp [Fin.forall_fin_succ,ha]
  have hlt' := (relative_ground_relation T ι hι ind oracle hT hA h0
    cutOrder ![a,cutNumeral b]).mpr (hV.symm ▸ hlt)
  have hPred' := relativeHenkinSet_oracle_axiom T ι hι ind oracle hT hA h0 hPred
  let I := ltAt b 🡒 cutDisj b
  have hall := (relativeHenkinSet_all_fvar_iff T ι hι ind oracle hT hA h0
    (show IsSemiformula L 1 I.val from I.isSemiformula_one)).mp hPred' r.val
  change Hₕ (I.subst ![a]).val at hall
  rw [Bootstrapping.Semiformula.substs_imp] at hall
  have hp : Hₕ ((ltAt b).subst ![a]).val := by
    change Hₕ (substs1 L (^&r.val) (ltAt b).val)
    simpa only [ltAt_inst] using hlt'
  have hd : Hₕ (substs1 L (^&r.val) (cutDisj b).val) :=
    relativeHenkinSet_modus_ponens T ι hι ind oracle hT hA h0 hp hall
  obtain ⟨i,hi,he⟩ := (relative_cut_disj T ι hι ind oracle hT hA h0 b r.val).mp hd
  rw [eqAt_inst] at he
  have hval := (relativeTermValue_eq_iff T ι hι ind oracle hT hA h0).mpr he
  exact ⟨i,hi,hval.symm.trans ha⟩

include hT hA h0 in
/-- Relative GR in the old source supplies the exact long premise
needed for initiality as soon as the actual old scope includes this
one-quantifier formula. -/
theorem relative_cut_point_initial_of_GR
    (scope : M → Prop) (S : M → M → Prop)
    (GR : ∀ p : M, (ℒₒᵣ).IsSentence p → scope p →
      RelativeProvable (𝗣𝗔 : ArithmeticTheory) (oldDiagram (L := ℒₒᵣ) scope S) p → S p 0)
    (oldAccepted : ∀ p, oldDiagram (L := ℒₒᵣ) scope S p → oracle.Evalb ![p])
    (b : M) (r : Domₕ) (hs : scope (oldCutPredecessors b).val)
    (hlt : @Tarski.Structure.rel L Domₕ Nₕ 2 cutOrder ![r,valₕ (cutNumeral b)]) :
    ∃ i < b, valₕ (cutNumeral i) = r := by
  have hpr := (internal_provable_iff_internal_derivable).mp
    (tprovable_iff_provable.mp (oldCutPredecessors_tprovable b))
  have hR : RelativeProvable (𝗣𝗔 : ArithmeticTheory) (oldDiagram (L := ℒₒᵣ) scope S)
      (oldCutPredecessors b).val :=
    relativeDerivable_of_native (𝗣𝗔 : ArithmeticTheory) (by rw [singleton_eq_insert]; exact hpr)
  have hsentence := oldCutPredecessors_sentence b
  have hok := GR _ hsentence hs hR
  have hacc := oldAccepted _ ⟨hsentence,hs,hok⟩
  apply relative_cut_point_initial T ι hι ind oracle hT hA h0 b r _ hlt
  rwa [cutPredecessors_literal]

end TruthLib.RigidityArithmeticUpper.CutLanguage
