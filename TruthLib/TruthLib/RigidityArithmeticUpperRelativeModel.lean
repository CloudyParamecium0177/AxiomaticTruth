import TruthLib.RigidityArithmeticUpperRelativeReadout

/-! Construct the relative Henkin term model on least equality
representatives in the genuinely expanded source. -/
namespace TruthLib.RigidityArithmeticUpper.RelativeHenkin
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable] [L.Eq]
variable (T : Theory L) [T.Δ₁]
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

def RelativeEq (a b : M) : Prop :=
  Hₕ (Semiformula.equal (Semiterm.fvar a) (Semiterm.fvar b) : Formula M L).val

local notation "Eqₕ" => RelativeEq T ι hι ind oracle

private noncomputable def eqCodeGraph (L : Language) [L.Encodable] [L.LORDefinable] [L.Eq] :
    ArithmeticSemisentence 3 :=
  “c x y. ∃ t u, !qqFvarDef t x ∧ !qqFvarDef u y ∧ ∃ v, !mkVec₂Def v t u ∧
    !qqRelDef c 2 ↑(Encodable.encode (Language.Eq.eq : L.Rel 2)) v”

private theorem eval_eqCodeGraph (c x y : M) :
    (M ⊧/![c,x,y] (eqCodeGraph L)) ↔
      c = (Semiformula.equal (Semiterm.fvar x) (Semiterm.fvar y) : Formula M L).val := by
  simp [eqCodeGraph,Semiformula.equal,quote_rel_def,numeral_eq_natCast]

noncomputable def relativeEqFormula : Semisentence K 2 :=
  ∃¹ ((Semiformula.lMap ι (eqCodeGraph L))/[#0,#1,#2] ⋏ (relativeHenkinSetFormula T ι oracle)/[#0])

include hι ind in
theorem eval_relativeEqFormula (a b : M) :
    (relativeEqFormula T ι oracle).Eval ![a,b] Empty.elim ↔ Eqₕ a b := by
  simp [relativeEqFormula,Semiformula.eval_ex,Semiformula.eval_substs,eval_lift ι hι,
    eval_eqCodeGraph,eval_relativeHenkinSetFormula T ι hι ind oracle,Semiformula.Evalb,RelativeEq]

variable [𝗘𝗤 L ⪯ T]
include hT hA h0

theorem relative_eq_refl (x : M) : Eqₕ x x :=
  relativeHenkinSet_of_internal_proof T ι hι ind oracle hT hA h0 (tprovable_equal_refl T _)

theorem relative_equal_symm {s t : Term M L} (h : Hₕ (Semiformula.equal s t).val) :
    Hₕ (Semiformula.equal t s).val :=
  relativeHenkinSet_of_internal_imp T ι hι ind oracle hT hA h0
    (tprovable_equal_symm_imp T s t) h

theorem relative_equal_trans {s t u : Term M L} (h₁ : Hₕ (Semiformula.equal s t).val)
    (h₂ : Hₕ (Semiformula.equal t u).val) : Hₕ (Semiformula.equal s u).val :=
  relativeHenkinSet_of_internal_imp T ι hι ind oracle hT hA h0
    (tprovable_equal_trans_imp T s t u)
    ((relativeHenkinSet_and_iff T ι hι ind oracle hT hA h0).mpr ⟨h₁,h₂⟩)

theorem relative_eq_symm {x y : M} (h : Eqₕ x y) : Eqₕ y x :=
  relative_equal_symm T ι hι ind oracle hT hA h0 h

theorem relative_eq_trans {x y z : M} (h₁ : Eqₕ x y) (h₂ : Eqₕ y z) : Eqₕ x z :=
  relative_equal_trans T ι hι ind oracle hT hA h0 h₁ h₂

include ind in
omit hT hA h0 in
private theorem expanded_induct_with_param (F : Semisentence K 2) (a : M) :
    F.Evalb ![(0 : M),a] →
      (∀ k : M, F.Evalb ![k,a] → F.Evalb ![k+1,a]) → ∀ k : M, F.Evalb ![k,a] := by
  let φ : Semiformula K ℕ 1 := Rew.embSubsts ![#0,&0] ▹ F
  have hp : (succInd φ).univCl ∈ InductionScheme K (fun _ => True) := ⟨φ,trivial,rfl⟩
  have hh := models_theory_iff.mp ind _ hp
  have h' : ∀ v : ℕ → M, φ.Eval ![0] v → (∀ k, φ.Eval ![k] v → φ.Eval ![k+1] v) →
      ∀ k, φ.Eval ![k] v := by
    simpa [models_iff,Semiformula.eval_univCl,succInd,Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using hh
  have hEq (k : M) : φ.Eval ![k] (fun _ => a) ↔ F.Evalb ![k,a] := by
    dsimp only [φ]
    rw [Semiformula.eval_embSubsts]
    have he : FirstOrder.Semiterm.val (L := K) ![k] (fun _ : ℕ => a) ∘ ![#0,&0] = ![k,a] := by
      apply funext
      simp [Fin.forall_fin_succ]
    rw [he]
  intro hb hs k
  exact (hEq k).mp (h' _ ((hEq 0).mpr hb) (fun j hj => (hEq (j+1)).mpr (hs j ((hEq j).mp hj))) k)

omit hT hA h0 in
def RelativeRepresentative (a : M) : Prop := ∀ y < a, ¬ Eqₕ y a

local notation "Repₕ" => RelativeRepresentative T ι hι ind oracle

theorem relative_exists_representative (u : M) : ∃ a, Repₕ a ∧ Eqₕ a u := by
  suffices ∃ a, Eqₕ a u ∧ ∀ y < a, ¬ Eqₕ y u by
    obtain ⟨a,ha,hm⟩ := this
    exact ⟨a,fun y hy hya => hm y hy (relative_eq_trans T ι hι ind oracle hT hA h0 hya ha),ha⟩
  by_contra! H
  let lt := Semiformula.lMap ι (“x y. x < y” : ArithmeticSemisentence 2)
  let F : Semisentence K 2 := ∀¹ (lt/[#0,#1] 🡒 ∼((relativeEqFormula T ι oracle)/[#0,#2]))
  have he (k : M) : F.Evalb ![k,u] ↔ ∀ y < k, ¬ Eqₕ y u := by
    simp [F,lt,Semiformula.eval_all,Semiformula.eval_substs,eval_lift ι hι,
      eval_relativeEqFormula T ι hι ind oracle,LogicalConnective.Prop.arrow_eq]
  have hAll : ∀ k : M, ∀ y < k, ¬ Eqₕ y u := by
    intro k
    apply (he k).mp
    apply expanded_induct_with_param ind F u ?_ ?_ k
    · exact (he 0).mpr (by simp)
    · intro j hj
      apply (he (j+1)).mpr
      intro z hz
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hz) with hz | rfl
      · exact (he j).mp hj z hz
      · intro hEq
        obtain ⟨y,hy,hyEq⟩ := H z hEq
        exact (he z).mp hj y hy hyEq
  exact hAll (u+1) u (lt_add_one u) (relative_eq_refl T ι hι ind oracle hT hA h0 u)

theorem relative_representative_eq {a b : M} (ha : Repₕ a) (hb : Repₕ b) (h : Eqₕ a b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (hb a hab h).elim
  · exact hab
  · exact (ha b hab (relative_eq_symm T ι hι ind oracle hT hA h0 h)).elim

theorem relative_term_has_representative (t : Term M L) :
    ∃! a : M, Repₕ a ∧ Hₕ (Semiformula.equal t (Semiterm.fvar a)).val := by
  have ht : T.internalize M ⊢ ∃¹ (Semiformula.equal t.bShift (Semiterm.bvar 0)) :=
    TProof.ex_intro! _ t <| by simpa [Semiformula.equal] using tprovable_equal_refl T t
  let p : Bootstrapping.Semiformula M L 1 := Semiformula.equal t.bShift (Semiterm.bvar 0)
  have hp : IsSemiformula L 1 p.val := Semiformula.isSemiformula_one p
  have hNative : Hₕ (^∃ p.val) := relativeHenkinSet_of_internal_proof T ι hι ind oracle hT hA h0 ht
  obtain ⟨u,hu⟩ := (relativeHenkinSet_exs_fvar_iff T ι hι ind oracle hT hA h0 hp).mp hNative
  have he : Hₕ (Semiformula.equal t (Semiterm.fvar u)).val := by
    rw [←Semiformula.val_subst_fvar] at hu
    simpa [p,Semiformula.equal] using hu
  obtain ⟨a,ha,hau⟩ := relative_exists_representative T ι hι ind oracle hT hA h0 u
  have hta : Hₕ (Semiformula.equal t (Semiterm.fvar a)).val :=
    relative_equal_trans T ι hι ind oracle hT hA h0 he
      (relative_eq_symm T ι hι ind oracle hT hA h0 hau)
  refine ⟨a,⟨ha,hta⟩,?_⟩
  intro b ⟨hb,htb⟩
  exact relative_representative_eq T ι hι ind oracle hT hA h0 hb ha
    (relative_equal_trans T ι hι ind oracle hT hA h0
      (relative_equal_symm T ι hι ind oracle hT hA h0 htb) hta)

omit hT hA h0 in
abbrev RelativeDomain := {a : M // Repₕ a}

local notation "Domₕ" => RelativeDomain T ι hι ind oracle

theorem relativeDomain_nonempty : Nonempty Domₕ := by
  obtain ⟨x,hx,_⟩ := relative_exists_representative T ι hι ind oracle hT hA h0 0
  exact ⟨⟨x,hx⟩⟩

noncomputable def relativeTermValue (t : Term M L) : Domₕ :=
  ⟨Classical.choose (relative_term_has_representative T ι hι ind oracle hT hA h0 t).exists,
    (Classical.choose_spec (relative_term_has_representative T ι hι ind oracle hT hA h0 t).exists).1⟩

local notation "valₕ" => relativeTermValue T ι hι ind oracle hT hA h0

theorem relativeTermValue_spec (t : Term M L) :
    Hₕ (Semiformula.equal t (Semiterm.fvar (valₕ t).val)).val :=
  (Classical.choose_spec (relative_term_has_representative T ι hι ind oracle hT hA h0 t).exists).2

theorem relativeTermValue_eq_iff {s t : Term M L} :
    valₕ s = valₕ t ↔ Hₕ (Semiformula.equal s t).val := by
  have hs := relativeTermValue_spec T ι hι ind oracle hT hA h0 s
  have ht := relativeTermValue_spec T ι hι ind oracle hT hA h0 t
  constructor
  · intro h
    rw [h] at hs
    exact relative_equal_trans T ι hι ind oracle hT hA h0 hs
      (relative_equal_symm T ι hι ind oracle hT hA h0 ht)
  · intro h
    apply Subtype.ext
    apply relative_representative_eq T ι hι ind oracle hT hA h0 (valₕ s).property (valₕ t).property
    exact relative_equal_trans T ι hι ind oracle hT hA h0
      (relative_equal_trans T ι hι ind oracle hT hA h0
        (relative_equal_symm T ι hι ind oracle hT hA h0 hs) h) ht

theorem relativeTermValue_fvar (a : Domₕ) : valₕ (Semiterm.fvar a.val) = a := by
  apply Subtype.ext
  exact relative_representative_eq T ι hι ind oracle hT hA h0
    (valₕ (Semiterm.fvar a.val)).property a.property <|
      relative_eq_symm T ι hι ind oracle hT hA h0
        (relativeTermValue_spec T ι hι ind oracle hT hA h0 (Semiterm.fvar a.val))

@[instance_reducible] noncomputable def relativeModelStructure : Tarski.Structure L Domₕ where
  func _ f v := valₕ (Semiterm.func f (fun i => Semiterm.fvar (v i).val) : Term M L)
  rel _ R v := Hₕ (Semiformula.rel R (fun i => Semiterm.fvar (v i).val) : Formula M L).val

theorem relativeModelStructure_eq :
    @Tarski.Structure.Eq L Domₕ (relativeModelStructure T ι hι ind oracle hT hA h0)
      inferInstance := by
  refine @Tarski.Structure.Eq.mk L Domₕ
    (relativeModelStructure T ι hι ind oracle hT hA h0) inferInstance ?_
  intro x y
  change Hₕ (Semiformula.rel (Language.Eq.eq : L.Rel 2)
    (fun i : Fin 2 => Semiterm.fvar (![x,y] i).val) : Formula M L).val ↔ x = y
  have he : (fun i : Fin 2 => (Semiterm.fvar (![x,y] i).val : Term M L)) =
      ![Bootstrapping.Semiterm.fvar x.val,Bootstrapping.Semiterm.fvar y.val] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => have hj : j = 0 := Subsingleton.elim _ _; subst j; rfl
  rw [he]
  change Eqₕ x.val y.val ↔ x = y
  constructor
  · intro he
    exact Subtype.ext (relative_representative_eq T ι hι ind oracle hT hA h0 x.property y.property he)
  · rintro rfl
    exact relative_eq_refl T ι hι ind oracle hT hA h0 x.val

omit hT hA h0 in
noncomputable def relativeRepresentativeFormula : Semisentence K 1 :=
  let lt := Semiformula.lMap ι (“x y. x < y” : ArithmeticSemisentence 2)
  ∀¹ (lt/[#0,#1] 🡒 ∼((relativeEqFormula T ι oracle)/[#0,#1]))

omit hT hA h0 [𝗘𝗤 L ⪯ T] in
theorem eval_relativeRepresentativeFormula (a : M) :
    (relativeRepresentativeFormula T ι oracle).Eval ![a] Empty.elim ↔ Repₕ a := by
  simp [relativeRepresentativeFormula,RelativeRepresentative,Semiformula.eval_all,
    Semiformula.eval_substs,eval_lift ι hι,eval_relativeEqFormula T ι hι ind oracle,
    LogicalConnective.Prop.arrow_eq]

private noncomputable def funcEquationCode {k : ℕ} (f : L.Func k) :
    ArithmeticSemisentence (k + 2) :=
  “c z. ∃ w, !lenDef ↑k w ∧
    (⋀ i, ∃ t, !nthDef t w ↑(i : Fin k).val ∧ !qqFvarDef t #i.succ.succ.succ.succ) ∧
    ∃ t, !qqFuncDef t ↑k ↑(Encodable.encode f) w ∧
    ∃ s, !qqFvarDef s z ∧ ∃ e, !mkVec₂Def e t s ∧
    !qqRelDef c 2 ↑(Encodable.encode (Language.Eq.eq : L.Rel 2)) e”

omit [K.ORing] [Tarski.Structure.ORing K M] hT hA h0 [𝗘𝗤 L ⪯ T] in
private theorem eval_funcEquationCode {k : ℕ} (f : L.Func k) (c z : M) (v : Fin k → M) :
    (funcEquationCode f).Eval (c :> z :> v) Empty.elim ↔
      c = (Semiformula.equal (Semiterm.func f (fun i => Semiterm.fvar (v i)))
        (Semiterm.fvar z) : Formula M L).val := by
  simp [funcEquationCode]
  simp only [numeral_eq_natCast,←and_assoc,←eq_matrixToVec_iff,exists_eq_left]
  rfl

private noncomputable def relationCode {k : ℕ} (R : L.Rel k) :
    ArithmeticSemisentence (k+1) :=
  “c. ∃ w, !lenDef ↑k w ∧
    (⋀ i, ∃ t, !nthDef t w ↑(i : Fin k).val ∧ !qqFvarDef t #i.succ.succ.succ) ∧
    !qqRelDef c ↑k ↑(Encodable.encode R) w”

omit [L.Eq] [K.ORing] [Tarski.Structure.ORing K M] hT hA h0 [𝗘𝗤 L ⪯ T] in
private theorem eval_relationCode {k : ℕ} (R : L.Rel k) (c : M) (v : Fin k → M) :
    (relationCode R).Eval (c :> v) Empty.elim ↔
      c = (Semiformula.rel R (fun i => Semiterm.fvar (v i)) : Formula M L).val := by
  simp [relationCode]
  simp only [numeral_eq_natCast,←and_assoc,←eq_matrixToVec_iff,exists_eq_left]
  rfl

omit hT hA h0 in
noncomputable def relativeFuncFormula {k : ℕ} (f : L.Func k) : Semisentence K (k+1) :=
  (relativeRepresentativeFormula T ι oracle)/[#0] ⋏
    (∃¹ ((Semiformula.lMap ι (funcEquationCode f)) ⋏
      (relativeHenkinSetFormula T ι oracle)/[#0]))

omit hT hA h0 in
noncomputable def relativeRelFormula {k : ℕ} (R : L.Rel k) : Semisentence K k :=
  ∃¹ ((Semiformula.lMap ι (relationCode R)) ⋏
    (relativeHenkinSetFormula T ι oracle)/[#0])

include hι ind in
omit hT hA h0 [𝗘𝗤 L ⪯ T] in
theorem eval_relativeFuncFormula {k : ℕ} (f : L.Func k) (z : M) (v : Fin k → M) :
    (relativeFuncFormula T ι oracle f).Eval (z :> v) Empty.elim ↔
      Repₕ z ∧ Hₕ (Semiformula.equal (Semiterm.func f (fun i => Semiterm.fvar (v i)))
        (Semiterm.fvar z) : Formula M L).val := by
  simp [relativeFuncFormula,Semiformula.eval_ex,Semiformula.eval_substs,eval_lift ι hι,
    eval_relativeRepresentativeFormula T ι hι ind oracle,eval_funcEquationCode,
    eval_relativeHenkinSetFormula T ι hι ind oracle,Semiformula.Evalb]

include hι ind in
omit [L.Eq] hT hA h0 [𝗘𝗤 L ⪯ T] in
theorem eval_relativeRelFormula {k : ℕ} (R : L.Rel k) (v : Fin k → M) :
    (relativeRelFormula T ι oracle R).Eval v Empty.elim ↔
      Hₕ (Semiformula.rel R (fun i => Semiterm.fvar (v i)) : Formula M L).val := by
  simp [relativeRelFormula,Semiformula.eval_ex,Semiformula.eval_substs,eval_lift ι hι,
    eval_relationCode,eval_relativeHenkinSetFormula T ι hι ind oracle,Semiformula.Evalb]

theorem relativeModel_function_definable {k : ℕ} (f : L.Func k) (z : Domₕ)
    (v : Fin k → Domₕ) :
    (relativeFuncFormula T ι oracle f).Eval (z.val :> fun i => (v i).val) Empty.elim ↔
      z = @Tarski.Structure.func L Domₕ (relativeModelStructure T ι hι ind oracle hT hA h0)
        k f v := by
  let t : Term M L := Semiterm.func f (fun i => Semiterm.fvar (v i).val)
  rw [eval_relativeFuncFormula T ι hι ind oracle]
  change Repₕ z.val ∧ Hₕ (Semiformula.equal t (Semiterm.fvar z.val)).val ↔ z = valₕ t
  constructor
  · rintro ⟨_,h⟩
    have he := (relativeTermValue_eq_iff T ι hι ind oracle hT hA h0).mpr h
    rwa [relativeTermValue_fvar T ι hι ind oracle hT hA h0 z,_root_.eq_comm] at he
  · rintro rfl
    exact ⟨(valₕ t).property,relativeTermValue_spec T ι hι ind oracle hT hA h0 t⟩

theorem relativeModel_relation_definable {k : ℕ} (R : L.Rel k) (v : Fin k → Domₕ) :
    (relativeRelFormula T ι oracle R).Eval (fun i => (v i).val) Empty.elim ↔
      @Tarski.Structure.rel L Domₕ (relativeModelStructure T ι hι ind oracle hT hA h0) k R v :=
  eval_relativeRelFormula T ι hι ind oracle R _

end TruthLib.RigidityArithmeticUpper.RelativeHenkin
