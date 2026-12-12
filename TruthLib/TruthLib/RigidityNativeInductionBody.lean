import TruthLib.RigidityNativeFvarVecCertificate
import TruthLib.PAInductionTruth

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def nativeImpCertificate : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C p q r. ∃ u < r, !negCertificate C p u ∧ !qqOrDef r u q”

def nativeInductionArgs : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “B z s. !qqFuncDef z 0 0 0 ∧ ∃ t < B, ∃ o < B, ∃ v < B, ∃ w < B,
    !qqBvarDef t 0 ∧ !qqFuncDef o 0 1 0 ∧ !adjoinDef v t w ∧ !adjoinDef w o 0 ∧ !qqFuncDef s 2 0 v”

attribute [local irreducible] nativeInductionArgs nativeSingleTermSubst nativeImpCertificate

def nativeInductionBodyCertificate : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “B p y. ∃ z < B, ∃ s < B, !nativeInductionArgs B z s ∧
     ∃ a < B, ∃ c < B, ∃ A < B, ∃ E < B, ∃ F < B, ∃ H < B,
       !nativeSingleTermSubst A E z p a ∧ !nativeSingleTermSubst F H s p c ∧
     ∃ i < B, ∃ I < B, !nativeImpCertificate I p c i ∧
     ∃ u < B, ∃ v < B, !qqAllDef u i ∧ !qqAllDef v p ∧
     ∃ j < B, ∃ J < B, ∃ L < B, !nativeImpCertificate J u v j ∧ !nativeImpCertificate L a j y”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private theorem numer0 (v : Fin 0 → V) (x : Empty → V) :
    FirstOrder.Semiterm.val v x (Semiterm.Operator.numeral ℒₒᵣ 0).term = 0 := by rfl

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
private theorem numer1 (v : Fin 0 → V) (x : Empty → V) :
    FirstOrder.Semiterm.val v x (Semiterm.Operator.numeral ℒₒᵣ 1).term = 1 := by rfl

private theorem numer2 (v : Fin 0 → V) (x : Empty → V) :
    FirstOrder.Semiterm.val v x (Semiterm.Operator.numeral ℒₒᵣ 2).term = 2 := by
  change (1 : V) + 1 = 2
  exact one_add_one_eq_two

private theorem implicationCert_eval (C p q r : V) :
    (V ⊧/![C,p,q,r] nativeImpCertificate.val) ↔
      ∃ u < r, (V ⊧/![C,p,u] negCertificate.val) ∧ r = u ^⋎ q := by
  simp [nativeImpCertificate,Semiformula.Evalb]

theorem nativeImpCertificate_iff (p q r : V) (hp : IsUFormula ℒₒᵣ p) :
    (∃ C : V, V ⊧/![C,p,q,r] nativeImpCertificate.val) ↔ r = imp ℒₒᵣ p q := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨u,_,hu,e⟩ := (implicationCert_eval _ _ _ _).mp h
    rw [e,(negCertificate_iff p u hp).mp ⟨C,hu⟩]
    rfl
  · rintro rfl
    obtain ⟨C,hC⟩ := negCertificate_complete p hp
    exact ⟨C,(implicationCert_eval _ _ _ _).mpr ⟨_,by simp [imp],hC,rfl⟩⟩

private theorem fixedNums :
    numeral (0 : V) = ^func 0 0 0 ∧ numeral (1 : V) = ^func 0 1 0 ∧
      (addIndex : V) = 0 := by
  refine ⟨?_,?_,?_⟩
  · rw [numeral_zero,qqZero_eq_qqFunc]; rfl
  · rw [numeral_one,qqOne_eq_qqFunc]
    have e : (oneIndex : V) = 1 := by change (((1 : ℕ) : V) = 1); simp
    rw [e]
  · rfl

private theorem inductionArgs_eval (B z s : V) :
    (V ⊧/![B,z,s] nativeInductionArgs.val) ↔
    z = numeral 0 ∧ s = qqAdd (^#0) (numeral 1) ∧
     (^#(0 : V)) < B ∧ numeral (1 : V) < B ∧
      (?[ ^#(0:V),numeral 1 ] : V) < B ∧ (?[numeral (1:V)] : V) < B := by
  have h := fixedNums (V := V)
  simp [nativeInductionArgs,Semiformula.Evalb,Semiterm.Operator.val,numer0,numer1,numer2,
    Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def,qqAdd,h, and_assoc,
    and_comm,and_left_comm]

private theorem stepUterm : IsUTerm ℒₒᵣ (qqAdd (^#(0 : V)) (numeral 1)) := by
  have h : IsSemiterm ℒₒᵣ (1 : V) (qqAdd (^#(0 : V)) (numeral 1)) := by simp [qqAdd]
  exact h.isUTerm

private theorem unitTailBound (xs : List V) : ∃ B : V, ∀ x ∈ xs, x < B := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons t xs ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨max t B + 1,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | he
    · exact (le_max_left ..).trans_lt (lt_add_one _)
    · exact ((hB x he).le.trans (le_max_right ..)).trans_lt (lt_add_one _)

theorem nativeInductionBodyCertificate_iff (p y : V) (hP : IsSemiformula ℒₒᵣ 1 p) :
    (∃ B : V, V ⊧/![B,p,y] nativeInductionBodyCertificate.val) ↔ y = indBodyVal p := by
  have hp := hP.isUFormula
  have hStep : IsSemiterm ℒₒᵣ (1 : V) (qqAdd (^#(0 : V)) (numeral 1)) := by simp [qqAdd]
  have set0 : IsUFormula ℒₒᵣ (substs1 ℒₒᵣ (numeral (0 : V)) p) :=
    (IsSemiformula.substs1 (numeral_semiterm 0 0) hP).isUFormula
  have setS : IsUFormula ℒₒᵣ (substs1 ℒₒᵣ (qqAdd (^#(0 : V)) (numeral 1)) p) :=
    (IsSemiformula.substs1 hStep hP).isUFormula
  simp [nativeInductionBodyCertificate,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]
  rw [TruthLib.PAInductionTruth.indBodyVal_eq]
  change _ ↔ y = imp ℒₒᵣ (substs1 ℒₒᵣ (numeral 0) p)
    (imp ℒₒᵣ (^∀ (imp ℒₒᵣ p (substs1 ℒₒᵣ (qqAdd (^#0) (numeral 1)) p))) (^∀ p))
  constructor
  · rintro ⟨B,z,_,s,_,hargs,a,_,c,_,A,_,E,_,F,_,H,_,hza,hsc,i,_,I,_,hi,hu,hv,j,_,J,_,L,_,hj,hy⟩
    obtain ⟨rfl,rfl,_⟩ := (inductionArgs_eval _ _ _).mp hargs
    have ea := (nativeSingleTermSubst_exact _ _ _ (numeral_uterm 0) hp).mp ⟨A,E,hza⟩
    have ec := (nativeSingleTermSubst_exact _ _ _ stepUterm hp).mp ⟨F,H,hsc⟩
    subst a
    subst c
    have ei := (nativeImpCertificate_iff p _ i hp).mp ⟨I,hi⟩
    subst i
    have hc : IsUFormula ℒₒᵣ (substs1 ℒₒᵣ (qqAdd (^#(0 : V)) (numeral 1)) p) := by
      exact setS
    have hq : IsUFormula ℒₒᵣ (^∀ (imp ℒₒᵣ p (substs1 ℒₒᵣ (qqAdd (^#(0 : V)) (numeral 1)) p))) :=
      IsUFormula.all.mpr (IsUFormula.imp.mpr ⟨hp,hc⟩)
    have ej := (nativeImpCertificate_iff _ _ j hq).mp ⟨J,hj⟩
    subst j
    exact (nativeImpCertificate_iff _ _ y set0).mp ⟨L,hy⟩
  · rintro rfl
    let z : V := numeral 0
    let s : V := qqAdd (^#0) (numeral 1)
    let a := substs1 ℒₒᵣ z p
    let c := substs1 ℒₒᵣ s p
    let i := imp ℒₒᵣ p c
    let u := ^∀ i
    let v := ^∀ p
    let j := imp ℒₒᵣ u v
    obtain ⟨A,E,ha⟩ := (nativeSingleTermSubst_exact z p a (numeral_uterm 0) hp).mpr rfl
    obtain ⟨F,H,hc⟩ := (nativeSingleTermSubst_exact s p c stepUterm hp).mpr rfl
    obtain ⟨I,hi⟩ := (nativeImpCertificate_iff p c i hp).mpr rfl
    have hu : IsUFormula ℒₒᵣ u := IsUFormula.all.mpr (IsUFormula.imp.mpr ⟨hp,setS⟩)
    obtain ⟨J,hj⟩ := (nativeImpCertificate_iff u v j hu).mpr rfl
    obtain ⟨L,hl⟩ := (nativeImpCertificate_iff a j (imp ℒₒᵣ a j) set0).mpr rfl
    obtain ⟨B,hB⟩ := unitTailBound [z,s,a,c,A,E,F,H,i,I,u,v,j,J,L,^#0,numeral 1,
      ?[^#(0:V),numeral 1],?[numeral (1:V)]]
    have hargs := (inductionArgs_eval B z s).mpr
      ⟨rfl,rfl,hB _ (by simp),hB _ (by simp),hB _ (by simp),hB _ (by simp)⟩
    exact ⟨B,z,hB _ (by simp),s,hB _ (by simp),hargs,a,hB _ (by simp),c,hB _ (by simp),
      A,hB _ (by simp),E,hB _ (by simp),F,hB _ (by simp),H,hB _ (by simp),ha,hc,
      i,hB _ (by simp),I,hB _ (by simp),hi,hB u (by simp),hB v (by simp),j,hB _ (by simp),
      J,hB _ (by simp),L,hB _ (by simp),hj,hl⟩

#print axioms nativeInductionBodyCertificate_iff
end
end TruthLib.RigidityFullReflection
