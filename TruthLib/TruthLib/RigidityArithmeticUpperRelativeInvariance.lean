import TruthLib.RigidityArithmeticUpperRelativeAtomic

/-! Equality replacement on internally coded assignment vectors of
arbitrary internal length, using induction in the actual source. -/
namespace TruthLib.RigidityArithmeticUpper.RelativeHenkin
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable] [L.Eq]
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
local notation "Eqₕ" => RelativeEq T ι hι ind oracle
local notation "Satₕ" => RelativeHenkinSatisfies T ι hι ind oracle
local notation "evalTermₕ" => relativeValuation T ι hι ind oracle hT hA h0
local notation "valₕ" => relativeTermValue T ι hι ind oracle hT hA h0
local notation "Domₕ" => RelativeDomain T ι hι ind oracle
local notation "Nₕ" => relativeModelStructure T ι hι ind oracle hT hA h0

include hι ind in
private theorem source_code_induct (P : Semisentence K 1)
    (step : ∀ x : M, (∀ y < x, P.Evalb ![y]) → P.Evalb ![x]) :
    ∀ x : M, P.Evalb ![x] := by
  let lt := Semiformula.lMap ι (“x y. x < y” : ArithmeticSemisentence 2)
  let F : Semisentence K 1 := ∀¹ (lt/[#0,#1] 🡒 P/[#0])
  have he (x : M) : F.Evalb ![x] ↔ ∀ y < x, P.Evalb ![y] := by
    simp [F,lt,Semiformula.eval_all,Semiformula.eval_substs,eval_lift ι hι,
      LogicalConnective.Prop.arrow_eq,Semiformula.Evalb]
  intro x
  apply step x
  intro y hy
  have hh : ∀ z : M, F.Evalb ![z] := by
    apply expandedInduct ind F
    · exact (he 0).mpr (by simp)
    · intro z hz
      apply (he (z+1)).mpr
      intro i hi
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with hi | rfl
      · exact (he z).mp hz i hi
      · exact step i ((he i).mp hz)
  exact (he x).mp (hh x) y hy

def SameNames (n s u : M) : Prop := ∀ i < n, Eqₕ (dec s).[i] (dec u).[i]

local notation "Sameₕ" => SameNames T ι hι ind oracle

private def twoNamesGraph : ArithmeticSemisentence 5 :=
  “a b i s u. ∃ d e, !decGraph d s ∧ !decGraph e u ∧ !nthDef a d i ∧ !nthDef b e i”

private theorem eval_twoNamesGraph (a b i s u : M) :
    twoNamesGraph.Eval ![a,b,i,s,u] Empty.elim ↔ a = (dec s).[i] ∧ b = (dec u).[i] := by
  simp [twoNamesGraph]

noncomputable def sameNamesFormula : Semisentence K 3 :=
  let lt := Semiformula.lMap ι (“x y. x < y” : ArithmeticSemisentence 2)
  ∀¹ (lt/[#0,#1] 🡒 (∃¹ ∃¹
    ((Semiformula.lMap ι twoNamesGraph)/[#1,#0,#2,#4,#5] ⋏
      (relativeEqFormula T ι oracle)/[#1,#0])))

include hι ind in
omit [𝗘𝗤 L ⪯ T] in
theorem eval_sameNamesFormula (n s u : M) :
    (sameNamesFormula T ι oracle).Eval ![n,s,u] Empty.elim ↔ Sameₕ n s u := by
  have hv (i a b : M) :
      (FirstOrder.Semiterm.val (L := K) ![b,a,i,n,s,u] Empty.elim ∘ ![#1,#0,#2,#4,#5]) =
        ![a,b,i,s,u] := by
    apply funext
    simp [Fin.forall_fin_succ]
  have he (i a b : M) :
      (FirstOrder.Semiterm.val (L := K) ![b,a,i,n,s,u] Empty.elim ∘ ![#1,#0]) = ![a,b] := by
    apply funext
    simp [Fin.forall_fin_succ]
  simp [sameNamesFormula,SameNames,Semiformula.eval_all,Semiformula.eval_ex,
    Semiformula.eval_substs,LogicalConnective.Prop.arrow_eq,eval_lift ι hι,
    hv,he,Semiformula.Evalb,eval_twoNamesGraph,eval_relativeEqFormula T ι hι ind oracle]

omit [𝗘𝗤 L ⪯ T] in
theorem sameNames_ppair {n s u : M} (h : Sameₕ n s u) {x y : M} (hxy : Eqₕ x y) :
    Sameₕ (n+1) (ppair x s) (ppair y u) := by
  intro i hi
  rcases zero_or_succ i with rfl | ⟨i,rfl⟩
  · simpa [dec_ppair] using hxy
  · simpa [dec_ppair] using h i (by simpa using hi)

private noncomputable def termPairEquationCode : ArithmeticSemisentence 5 :=
  “c t n s u. ∃ w w', !henkinFvarVecGraph w n s ∧ !henkinFvarVecGraph w' n u ∧
    ∃ v v', !(termSubstGraph L) v w t ∧ !(termSubstGraph L) v' w' t ∧
    ∃ d, !mkVec₂Def d v v' ∧ !qqRelDef c 2 ↑(Encodable.encode (Language.Eq.eq : L.Rel 2)) d”

private theorem eval_termPairEquationCode (c t n s u : M) :
    (termPairEquationCode (L := L)).Eval ![c,t,n,s,u] Empty.elim ↔
      c = qqRel 2 (⌜(Language.Eq.eq : L.Rel 2)⌝ : M)
        ?[termSubst L (henkinFvarVec n s) t, termSubst L (henkinFvarVec n u) t] := by
  simp [termPairEquationCode,quote_rel_def,numeral_eq_natCast]

private noncomputable def termPairEqFormula : Semisentence K 4 :=
  ∃¹ ((Semiformula.lMap ι (termPairEquationCode (L := L))) ⋏
    (relativeHenkinSetFormula T ι oracle)/[#0])

include hι ind in
omit [𝗘𝗤 L ⪯ T] in
private theorem eval_termPairEqFormula {n t : M} (ht : IsSemiterm L n t) (s u : M) :
    (termPairEqFormula T ι oracle).Eval ![t,n,s,u] Empty.elim ↔
      Hₕ (Semiformula.equal (termInstance ht s) (termInstance ht u)).val := by
  simp [termPairEqFormula,Semiformula.eval_ex,Semiformula.eval_substs,eval_lift ι hι,
    eval_termPairEquationCode,eval_relativeHenkinSetFormula T ι hι ind oracle,Semiformula.Evalb]
  rfl

private noncomputable def termInvarianceFormula : Semisentence K 1 :=
  let semit := Semiformula.lMap ι (“t n. !(isSemiterm L).sigma n t” : ArithmeticSemisentence 2)
  ∀¹ ∀¹ ∀¹ (((semit/[#3,#2]) ⋏ (sameNamesFormula T ι oracle)/[#2,#1,#0]) 🡒
    (termPairEqFormula T ι oracle)/[#3,#2,#1,#0])

include hT hA h0 in
private theorem eval_termInvarianceFormula (t : M) :
    (termInvarianceFormula T ι oracle).Evalb ![t] ↔
      ∀ n s u : M, ∀ ht : IsSemiterm L n t, Sameₕ n s u → evalTermₕ ht s = evalTermₕ ht u := by
  simp only [termInvarianceFormula,Semiformula.eval_all]
  simp [eval_lift ι hι,eval_sameNamesFormula T ι hι ind oracle,LogicalConnective.Prop.arrow_eq]
  constructor
  · intro h n s u ht hs
    apply (relativeTermValue_eq_iff T ι hι ind oracle hT hA h0).mpr
    exact (eval_termPairEqFormula T ι hι ind oracle ht s u).mp (h n s u ht hs)
  · intro h n s u ht hs
    exact (eval_termPairEqFormula T ι hι ind oracle ht s u).mpr
      ((relativeTermValue_eq_iff T ι hι ind oracle hT hA h0).mp (h n s u ht hs))

private theorem vector_of_standard_length {k : ℕ} {v : M} (hv : len v = (k : M)) :
    v = matrixToVec (fun i : Fin k => v.[(i.val : M)]) := by
  apply nth_ext' (k : M) hv (by simp)
  intro i hi
  obtain ⟨j,rfl⟩ := eq_nat_of_lt_nat hi
  have hj : j < k := by exact_mod_cast hi
  simpa using (matrixToVec_nth (fun i : Fin k => v.[(i.val : M)]) ⟨j,hj⟩).symm

include hT hA h0 in
theorem relative_term_assignment_invariant (std : L.SymbolsStandard M) {t n s u : M}
    (ht : IsSemiterm L n t) (h : Sameₕ n s u) : evalTermₕ ht s = evalTermₕ ht u := by
  suffices ∀ t : M, (termInvarianceFormula T ι oracle).Evalb ![t] from
    (eval_termInvarianceFormula T ι hι ind oracle hT hA h0 t).mp (this t) n s u ht h
  apply source_code_induct ι hι ind
  intro t ih
  apply (eval_termInvarianceFormula T ι hι ind oracle hT hA h0 t).mpr
  intro n s u ht h
  rcases ht.case with (⟨i,hi,rfl⟩ | ⟨x,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩)
  · rw [relative_valuation_bvar T ι hι ind oracle hT hA h0 hi s ht,
      relative_valuation_bvar T ι hι ind oracle hT hA h0 hi u ht]
    exact (relativeTermValue_eq_iff T ι hι ind oracle hT hA h0).mpr (h i hi)
  · rw [relative_valuation_fvar T ι hι ind oracle hT hA h0 n x s ht,
      relative_valuation_fvar T ι hι ind oracle hT hA h0 n x u ht]
  · obtain ⟨k',f',rfl,rfl⟩ := std.2 _ _ hf
    let v' : Fin k' → M := fun i => v.[(i.val : M)]
    have he : v = matrixToVec v' := vector_of_standard_length hv.lh
    have ht' (i : Fin k') : IsSemiterm L n (v' i) := hv.nth (by exact_mod_cast i.isLt)
    have H (i : Fin k') : evalTermₕ (ht' i) s = evalTermₕ (ht' i) u := by
      have hlt : v' i < ^func (k' : M) ⌜f'⌝ v :=
        nth_lt_qqFunc_of_lt (by rw [hv.lh]; exact_mod_cast i.isLt)
      exact (eval_termInvarianceFormula T ι hι ind oracle hT hA h0 _).mp
        (ih _ hlt) n s u (ht' i) h
    have htF : IsSemiterm L n (^func (k' : M) ⌜f'⌝ (matrixToVec v')) :=
      IsSemiterm.func.mpr ⟨by simp,isSemitermVec_matrixToVec ht'⟩
    have hVal (a : M) : evalTermₕ ht a = evalTermₕ htF a := by
      apply congrArg (relativeTermValue T ι hι ind oracle hT hA h0)
      apply Bootstrapping.Semiterm.ext
      exact congrArg (termSubst L (henkinFvarVec n a)) (congrArg (qqFunc (k' : M) ⌜f'⌝) he)
    calc
      evalTermₕ ht s = evalTermₕ htF s := hVal s
      _ = @Tarski.Structure.func L Domₕ Nₕ k' f' (fun i => evalTermₕ (ht' i) s) :=
        relative_valuation_func T ι hι ind oracle hT hA h0 f' ht' s htF
      _ = @Tarski.Structure.func L Domₕ Nₕ k' f' (fun i => evalTermₕ (ht' i) u) :=
        congrArg (@Tarski.Structure.func L Domₕ Nₕ k' f') (funext H)
      _ = evalTermₕ htF u :=
        (relative_valuation_func T ι hι ind oracle hT hA h0 f' ht' u htF).symm
      _ = evalTermₕ ht u := (hVal u).symm

private noncomputable def formulaInvarianceFormula : Semisentence K 1 :=
  let semf := Semiformula.lMap ι (“p n. !(isSemiformula L).sigma n p” : ArithmeticSemisentence 2)
  let S := relativeHenkinSatisfiesFormula T ι oracle
  ∀¹ ∀¹ ∀¹ (((semf/[#3,#2]) ⋏ (sameNamesFormula T ι oracle)/[#2,#1,#0]) 🡒
    ((S/[#3,#2,#1]) 🡘 (S/[#3,#2,#0])))

include hι ind in
omit [𝗘𝗤 L ⪯ T] in
private theorem eval_formulaInvarianceFormula (p : M) :
    (formulaInvarianceFormula T ι oracle).Evalb ![p] ↔
      ∀ n s u : M, IsSemiformula L n p → Sameₕ n s u → (Satₕ p n s ↔ Satₕ p n u) := by
  simp [formulaInvarianceFormula,Semiformula.eval_all,Semiformula.eval_substs,eval_lift ι hι,
    eval_sameNamesFormula T ι hι ind oracle,eval_relativeHenkinSatisfiesFormula T ι hι ind oracle,
    Semiformula.Evalb,LogicalConnective.Prop.arrow_eq,and_imp]

include hT hA h0 in
private theorem relative_satisfies_atomic_invariant (std : L.SymbolsStandard M)
    {n k r v s u : M} (hr : L.IsRel k r) (hv : IsSemitermVec L k n v)
    (h : Sameₕ n s u) : Satₕ (^rel k r v) n s ↔ Satₕ (^rel k r v) n u := by
  obtain ⟨k',R,rfl,rfl⟩ := std.1 _ _ hr
  let v' : Fin k' → M := fun i => v.[(i.val : M)]
  have he : v = matrixToVec v' := vector_of_standard_length hv.lh
  have ht (i : Fin k') : IsSemiterm L n (v' i) := hv.nth (by exact_mod_cast i.isLt)
  have hEq (i : Fin k') : evalTermₕ (ht i) s = evalTermₕ (ht i) u :=
    relative_term_assignment_invariant T ι hι ind oracle hT hA h0 std (ht i) h
  rw [he,relative_satisfies_atomic T ι hι ind oracle hT hA h0 R ht s,
    relative_satisfies_atomic T ι hι ind oracle hT hA h0 R ht u,funext hEq]

include hT hA h0 in
/-- Actual relative satisfaction does not distinguish pointwise
Henkin-equivalent internally coded vectors, at any internal arity. -/
theorem relative_satisfaction_assignment_invariant (std : L.SymbolsStandard M) {p n s u : M}
    (hp : IsSemiformula L n p) (h : Sameₕ n s u) : Satₕ p n s ↔ Satₕ p n u := by
  suffices ∀ p : M, (formulaInvarianceFormula T ι oracle).Evalb ![p] from
    (eval_formulaInvarianceFormula T ι hι ind oracle p).mp (this p) n s u hp h
  apply source_code_induct ι hι ind
  intro p ih
  apply (eval_formulaInvarianceFormula T ι hι ind oracle p).mpr
  intro n s u hformed h
  rcases IsSemiformula.case_iff.mp hformed with
    (⟨k,r,v,hr,hv,rfl⟩ | ⟨k,r,v,hr,hv,rfl⟩ | rfl | rfl |
     ⟨p,q,hp,hq,rfl⟩ | ⟨p,q,hp,hq,rfl⟩ | ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
  · exact relative_satisfies_atomic_invariant T ι hι ind oracle hT hA h0 std hr hv h
  · have hR : IsSemiformula L n (^rel k r v) := IsSemiformula.rel.mpr ⟨hr,hv⟩
    rw [←neg_rel hr hv.isUTerm,relativeHenkinSatisfies_neg_iff T ι hι ind oracle hT hA h0 hR,
      relativeHenkinSatisfies_neg_iff T ι hι ind oracle hT hA h0 hR]
    exact not_congr (relative_satisfies_atomic_invariant T ι hι ind oracle hT hA h0 std hr hv h)
  · simp [RelativeHenkinSatisfies]
  · simp [RelativeHenkinSatisfies]
  · rw [relativeHenkinSatisfies_and_iff T ι hι ind oracle hT hA h0 hp hq,
      relativeHenkinSatisfies_and_iff T ι hι ind oracle hT hA h0 hp hq]
    exact and_congr ((eval_formulaInvarianceFormula T ι hι ind oracle p).mp (ih p (by simp)) n s u hp h)
      ((eval_formulaInvarianceFormula T ι hι ind oracle q).mp (ih q (by simp)) n s u hq h)
  · rw [relativeHenkinSatisfies_or_iff T ι hι ind oracle hT hA h0 hp hq,
      relativeHenkinSatisfies_or_iff T ι hι ind oracle hT hA h0 hp hq]
    exact or_congr ((eval_formulaInvarianceFormula T ι hι ind oracle p).mp (ih p (by simp)) n s u hp h)
      ((eval_formulaInvarianceFormula T ι hι ind oracle q).mp (ih q (by simp)) n s u hq h)
  · rw [relativeHenkinSatisfies_all_iff T ι hι ind oracle hT hA h0 hp,
      relativeHenkinSatisfies_all_iff T ι hι ind oracle hT hA h0 hp]
    apply forall_congr'
    intro x
    exact (eval_formulaInvarianceFormula T ι hι ind oracle p).mp (ih p (by simp))
      (n+1) _ _ hp (sameNames_ppair T ι hι ind oracle h (relative_eq_refl T ι hι ind oracle hT hA h0 x))
  · rw [relativeHenkinSatisfies_exs_iff T ι hι ind oracle hT hA h0 hp,
      relativeHenkinSatisfies_exs_iff T ι hι ind oracle hT hA h0 hp]
    apply exists_congr
    intro x
    exact (eval_formulaInvarianceFormula T ι hι ind oracle p).mp (ih p (by simp))
      (n+1) _ _ hp (sameNames_ppair T ι hι ind oracle h (relative_eq_refl T ι hι ind oracle hT hA h0 x))

include hT hA h0 in
theorem relative_satisfies_exists_on_domain (std : L.SymbolsStandard M) {n p : M}
    (hp : IsSemiformula L (n+1) p) (s : M) :
    Satₕ (^∃ p) n s ↔ ∃ a : Domₕ, Satₕ p (n+1) (ppair a.val s) := by
  rw [relativeHenkinSatisfies_exs_iff T ι hι ind oracle hT hA h0 hp]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha,hex⟩ := relative_exists_representative T ι hι ind oracle hT hA h0 x
    have hSame : Sameₕ n s s := fun i _ => relative_eq_refl T ι hι ind oracle hT hA h0 _
    exact ⟨⟨a,ha⟩,
      (relative_satisfaction_assignment_invariant T ι hι ind oracle hT hA h0 std hp
        (sameNames_ppair T ι hι ind oracle hSame hex)).mpr hx⟩
  · rintro ⟨a,ha⟩
    exact ⟨a.val,ha⟩

include hT hA h0 in
theorem relative_satisfies_all_on_domain (std : L.SymbolsStandard M) {n p : M}
    (hp : IsSemiformula L (n+1) p) (s : M) :
    Satₕ (^∀ p) n s ↔ ∀ a : Domₕ, Satₕ p (n+1) (ppair a.val s) := by
  rw [relativeHenkinSatisfies_all_iff T ι hι ind oracle hT hA h0 hp]
  constructor
  · intro h a
    exact h a.val
  · intro h x
    obtain ⟨a,ha,hex⟩ := relative_exists_representative T ι hι ind oracle hT hA h0 x
    have hSame : Sameₕ n s s := fun i _ => relative_eq_refl T ι hι ind oracle hT hA h0 _
    exact (relative_satisfaction_assignment_invariant T ι hι ind oracle hT hA h0 std hp
      (sameNames_ppair T ι hι ind oracle hSame hex)).mp (h ⟨a,ha⟩)

end TruthLib.RigidityArithmeticUpper.RelativeHenkin
