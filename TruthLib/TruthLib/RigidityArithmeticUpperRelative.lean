import AlphaCentauri.ToFoundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
import TruthLib.RigidityArithmeticUpperTrace
import TruthLib.RigidityArithmeticUpperFold

/-! Relative native proof certificates in a fully inductive source. The
auxiliary bit code is bounded by the particular proof, not an arithmetic
definition of the old satisfaction class. -/
namespace TruthLib.RigidityArithmeticUpper
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (T : Theory L) [T.Δ₁]

/-- Sentential positive part of the old partial satisfaction class. No
arithmetic definability of either the scope or truth readout is assumed. -/
def oldDiagram (scope : M → Prop) (S : M → M → Prop) (p : M) : Prop :=
  L.IsSentence p ∧ scope p ∧ S p 0

/-- The actual Foundation proof operator, with one additional axiom-leaf
case checked against the source predicate. The native codes are retained. -/
def relativePhi (A : M → Prop) (C : Set M) (d : M) : Prop :=
  Derivation.Phi T C d ∨ ∃ s p, d = axm s p ∧
    IsFormulaSet L s ∧ p ∈ s ∧ A p

private theorem relativePhi_congr {A B : M → Prop} {d : M} {C : Set M}
    (h : ∀ p < d, A p ↔ B p) :
    relativePhi T A C d ↔ relativePhi T B C d := by
  constructor <;> rintro (hn | ⟨s,p,rfl,hs,hp,hpA⟩)
  · exact Or.inl hn
  · exact Or.inr ⟨s,p,rfl,hs,hp,(h p (by simp)).mp hpA⟩
  · exact Or.inl hn
  · exact Or.inr ⟨s,p,rfl,hs,hp,(h p (by simp)).mpr hpA⟩

/-- A certificate for the given derivation is an internal bit-set of
nodes up to the conclusion code. Each node satisfies the real local
proof rules, and each subderivation has a strictly smaller code. -/
def RelativeDerivation (A : M → Prop) (d : M) : Prop :=
  ∃ b : M, d ∈ b ∧ ∀ e ∈ b, e ≤ d ∧
    relativePhi T A {x | x ∈ b ∧ x < e} e

def RelativeProvable (A : M → Prop) (p : M) : Prop :=
  ∃ d, fstIdx d = ({p} : M) ∧ RelativeDerivation T A d

def RelativeConsistent (A : M → Prop) : Prop :=
  ¬ RelativeProvable T A (^⊥ : M)

theorem relativeDerivation_congr {A B : M → Prop} {d : M}
    (h : ∀ p < d, A p ↔ B p) :
    RelativeDerivation T A d ↔ RelativeDerivation T B d := by
  constructor <;> rintro ⟨b,hd,hb⟩ <;> refine ⟨b,hd,?_⟩
  · intro e he
    obtain ⟨he', hstep⟩ := hb e he
    exact ⟨he', (relativePhi_congr T (fun p hp => h p (hp.trans_le he'))).mp hstep⟩
  · intro e he
    obtain ⟨he', hstep⟩ := hb e he
    exact ⟨he', (relativePhi_congr T (fun p hp => h p (hp.trans_le he'))).mpr hstep⟩

private theorem relativePhi_mono {A B : M → Prop} {C : Set M} {d : M}
    (h : ∀ p, A p → B p) :
    relativePhi T A C d → relativePhi T B C d := by
  rintro (hc | ⟨s,p,rfl,hs,hp,hpA⟩)
  · exact Or.inl hc
  · exact Or.inr ⟨s,p,rfl,hs,hp,h p hpA⟩

section NativeComparison
variable {W : Theory L} [W.Δ₁]

/-- The certificate calculus agrees with the existing native checker
whenever the union of the two axiom predicates has a native numeration.
Crucially, we do not manufacture such a numeration for the old oracle. -/
theorem relativeDerivation_iff_native {A : M → Prop} {d : M}
    (hW : ∀ p : M, p ∈ W.Δ₁Class ↔ p ∈ T.Δ₁Class ∨ A p) :
    RelativeDerivation T A d ↔ Derivation W d := by
  constructor
  · rintro ⟨b,hdb,hb⟩
    suffices ∀ e, e ∈ b → Derivation W e from this d hdb
    apply ISigma1.sigma1_order_induction
    · definability
    intro e ih he
    have hc {x : M} (h : x ∈ {x | x ∈ b ∧ x < e}) : Derivation W x :=
      ih x h.2 h.1
    rcases (hb e he).2 with ⟨hs,h⟩ | ⟨s,p,rfl,hs,hp,hA⟩
    · apply Bootstrapping.Derivation.mk
      refine ⟨hs, ?_⟩
      rcases h with (h | h | ⟨s,p,q,x,y,h,hp,⟨ex,hx⟩,⟨ey,hy⟩⟩ |
        ⟨s,p,q,x,h,hp,ex,hx⟩ | ⟨s,p,x,h,hp,ex,hx⟩ |
        ⟨s,p,t,x,h,hp,ht,ex,hx⟩ | ⟨s,x,h,ex,hx⟩ |
        ⟨s,x,h,ex,hx⟩ | ⟨s,p,x,y,h,⟨ex,hx⟩,⟨ey,hy⟩⟩ |
        ⟨s,p,h,hp,hT⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · disj 3; exact ⟨s,p,q,x,y,h,hp,⟨ex,hc hx⟩,⟨ey,hc hy⟩⟩
      · disj 4; exact ⟨s,p,q,x,h,hp,ex,hc hx⟩
      · disj 5; exact ⟨s,p,x,h,hp,ex,hc hx⟩
      · disj 6; exact ⟨s,p,t,x,h,hp,ht,ex,hc hx⟩
      · disj 7; exact ⟨s,x,h,ex,hc hx⟩
      · disj 8; exact ⟨s,x,h,ex,hc hx⟩
      · disj 9; exact ⟨s,p,x,y,h,⟨ex,hc hx⟩,⟨ey,hc hy⟩⟩
      · disj 10; exact ⟨s,p,h,hp,(hW p).mpr (Or.inl hT)⟩
    · exact Derivation.axm hs hp ((hW p).mpr (Or.inr hA))
  · intro hd
    obtain ⟨b, hbound, hb⟩ := finset_comprehension₁ (Γ := 𝚺)
      (P := (Derivation W : M → Prop)) (by definability) (d+1)
    refine ⟨b,(hb d (lt_add_one d)).mpr hd,?_⟩
    intro e he
    have hed : e < d+1 := exp_monotone.mp ((exp_le_of_mem he).trans_lt hbound)
    have he' : Derivation W e := (hb e hed).mp he
    have hb' : {x | x ∈ b ∧ x < e} = {x | Derivation W x ∧ x < e} := by
      ext x
      constructor
      · intro hx
        exact ⟨(hb x (hx.2.trans hed)).mp hx.1,hx.2⟩
      · intro hx
        exact ⟨(hb x (hx.2.trans hed)).mpr hx.1,hx.2⟩
    refine ⟨lt_succ_iff_le.mp hed,?_⟩
    rw [hb']
    have hh : Derivation.Phi W {x | Derivation W x ∧ x < e} e :=
      Fixpoint.Construction.StrongFinite.strong_finite ((Derivation.construction W).case.mp he')
    rcases hh with ⟨hs,h⟩
    rcases h with (h | h | h | h | h | h | h | h | h | ⟨s,p,rfl,hp,hW'⟩)
    · exact Or.inl ⟨hs, by disj 1; exact h⟩
    · exact Or.inl ⟨hs, by disj 2; exact h⟩
    · exact Or.inl ⟨hs, by disj 3; exact h⟩
    · exact Or.inl ⟨hs, by disj 4; exact h⟩
    · exact Or.inl ⟨hs, by disj 5; exact h⟩
    · exact Or.inl ⟨hs, by disj 6; exact h⟩
    · exact Or.inl ⟨hs, by disj 7; exact h⟩
    · exact Or.inl ⟨hs, by disj 8; exact h⟩
    · exact Or.inl ⟨hs, by disj 9; exact h⟩
    · rcases (hW p).mp hW' with hT | hA
      · exact Or.inl ⟨hs, by disj 10; exact ⟨s,p,rfl,hp,hT⟩⟩
      · exact Or.inr ⟨s,p,rfl,by simpa using hs,hp,hA⟩

end NativeComparison

/-- The full relative checker reduces, proof by proof, to internally
finite fragments. This statement is about coded bit sets rather than
external Lean finite sets. -/
theorem relativeProvable_iff_finite {A : M → Prop} (hA : LocallyCoded A) (p : M) :
    RelativeProvable T A p ↔
      ∃ f : M, (∀ q ∈ f, A q) ∧ RelativeProvable T (fun q => q ∈ f) p := by
  constructor
  · rintro ⟨d, hd, hp⟩
    obtain ⟨b,hb⟩ := hA d
    let P : M → Prop := fun q => q < d ∧ q ∈ b
    have hP : 𝚺ᴬ₁-Predicate P := by unfold P; definability
    obtain ⟨f, hf, hmem⟩ := finset_comprehension₁ (Γ := 𝚺) hP d
    have ht : ∀ q ∈ f, q < d := fun q hq => exp_monotone.mp
      (lt_of_le_of_lt (exp_le_of_mem hq) hf)
    refine ⟨f, fun q hq => (hb q (ht q hq)).mp ((hmem q (ht q hq)).mp hq).2,
      d, hd, (relativeDerivation_congr T ?_).mp hp⟩
    intro q hq
    exact (hb q hq).symm.trans ⟨fun hm => (hmem q hq).mpr ⟨hq,hm⟩,
      fun hm => ((hmem q hq).mp hm).2⟩
  · rintro ⟨f, hf, d, hd, b, hdb, hb⟩
    exact ⟨d,hd,b,hdb,fun e he => ⟨(hb e he).1, relativePhi_mono T hf (hb e he).2⟩⟩

theorem relativeConsistent_iff_finite {A : M → Prop} (hA : LocallyCoded A) :
    RelativeConsistent T A ↔
      ∀ f : M, (∀ q ∈ f, A q) → RelativeConsistent T (fun q => q ∈ f) := by
  unfold RelativeConsistent
  rw [relativeProvable_iff_finite T hA]
  push Not
  rfl

section ExpandedInduction
variable {K : Language} [Tarski.Structure K M]

/-- The standard formula to which induction in the *expanded* language
is applied. Only its arithmetic symbols for order and bit membership
are supplied as templates. The old truth formula is an arbitrary
expanded-language formula. -/
def relativeCodeFormula (old : Semisentence K 1) (lt bit : Semisentence K 2) :
    Semisentence K 1 :=
  ∃¹ ∀¹ ((lt/[#0,#2]) 🡒 ((bit/[#0,#1]) 🡘 old/[#0]))

theorem locallyCoded_of_expanded_induction {A : M → Prop} (old : Semisentence K 1)
    (lt bit : Semisentence K 2)
    (hOld : ∀ i : M, old.Evalb ![i] ↔ A i)
    (hLt : ∀ i j : M, lt.Evalb ![i,j] ↔ i < j)
    (hBit : ∀ i j : M, bit.Evalb ![i,j] ↔ i ∈ j)
    (ind : ∀ φ : Semisentence K 1, φ.Evalb ![(0 : M)] →
      (∀ i : M, φ.Evalb ![i] → φ.Evalb ![i+1]) → ∀ i : M, φ.Evalb ![i]) :
    LocallyCoded A := by
  let φ := relativeCodeFormula old lt bit
  have he (n : M) : φ.Evalb ![n] ↔ ∃ b : M, ∀ i < n, i ∈ b ↔ A i := by
    simp [φ, relativeCodeFormula, Semiformula.eval_ex, Semiformula.eval_all,
      Semiformula.eval_substs,
      LogicalConnective.Prop.arrow_eq, hLt, hBit, hOld]
  intro n
  apply (he n).mp
  apply ind φ ?_ ?_ n
  · exact (he 0).mpr ⟨0, by simp⟩
  · intro i hi
    obtain ⟨b,hb⟩ := (he i).mp hi
    apply (he (i+1)).mpr
    by_cases hA : A i
    · refine ⟨insert i b, ?_⟩
      intro j hj
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with hj | rfl
      · simp [ne_of_lt hj, hb j hj]
      · simp [hA]
    · refine ⟨bitRemove i b, ?_⟩
      intro j hj
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hj) with hj | rfl
      · simp [ne_of_lt hj, hb j hj]
      · simp [hA]

/-- Use the actual expanded-language induction theory, not induction
for arbitrary metatheoretic predicates on a nonstandard model. -/
theorem locallyCoded_of_inductionScheme [K.ORing] [Tarski.Structure.ORing K M]
    {A : M → Prop} (old : Semisentence K 1) (lt bit : Semisentence K 2)
    (hOld : ∀ i : M, old.Evalb ![i] ↔ A i)
    (hLt : ∀ i j : M, lt.Evalb ![i,j] ↔ i < j)
    (hBit : ∀ i j : M, bit.Evalb ![i,j] ↔ i ∈ j)
    (ind : M↓[K] ⊧* InductionScheme K (fun _ => True)) :
    LocallyCoded A := by
  apply locallyCoded_of_expanded_induction old lt bit hOld hLt hBit
  intro φ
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

end ExpandedInduction

/-- The first (arithmetic) consistency step in §5.6 uses its relative
GR hypothesis directly at falsum. This neither defines the old
satisfaction predicate in arithmetic nor handles the second theory
with the fresh satisfaction symbol and cutoff. -/
theorem oldDiagram_consistent_of_GR (scope : M → Prop) (S : M → M → Prop)
    (hasBottom : scope (^⊥ : M)) (bottomFalse : ¬ S (^⊥ : M) 0)
    (GR : ∀ p : M, L.IsSentence p → scope p →
      RelativeProvable T (oldDiagram (L := L) scope S) p → S p 0) :
    RelativeConsistent T (oldDiagram (L := L) scope S) := by
  intro h
  exact bottomFalse (GR _ (Language.IsSemisentence.falsum 0) hasBottom h)

private theorem takeLast_formula {ps : M} (hps : ∀ i < len ps, IsFormula L ps.[i]) :
    ∀ k ≤ len ps, ∀ i < len (takeLast ps k), IsFormula L (takeLast ps k).[i] := by
  intro k
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    intro hk i hi
    have hkl : k < len ps := lt_iff_succ_le.mpr hk
    rw [takeLast_succ_of_lt hkl] at hi ⊢
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · simpa using hps (len ps - (k+1))
        (tsub_lt_self ((zero_le (a := k)).trans_lt hkl) (by simp))
    · simpa using ih hkl.le i (by simpa using hi)

private theorem conj_projection {ps : M} (hps : ∀ i < len ps, IsFormula L ps.[i]) :
    ∀ i < len ps, Derivable T (insert (neg L (qqConj ps)) ({ps.[i]} : M)) := by
  suffices ∀ k ≤ len ps, ∀ i < len (takeLast ps k),
    Derivable T (insert (neg L (qqConj (takeLast ps k))) ({(takeLast ps k).[i]} : M)) from
    fun i hi => by simpa using this (len ps) le_rfl i (by simpa using hi)
  intro k
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    intro hk i hi
    have hkl : k < len ps := lt_iff_succ_le.mpr hk
    let p := ps.[len ps - (k+1)]
    let tail := takeLast ps k
    have hp : IsFormula L p := hps _ (tsub_lt_self ((zero_le (a := k)).trans_lt hkl) (by simp))
    have ht : IsFormula L (qqConj tail) :=
      qqConj_semiformula.mpr (takeLast_formula hps k hkl.le)
    rw [takeLast_succ_of_lt hkl] at hi
    rw [takeLast_succ_of_lt hkl, qqConj_cons, neg_and hp.isUFormula ht.isUFormula]
    change i < len (p ∷ tail) at hi
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · rw [nth_adjoin_zero]
      apply Derivable.or
      exact Derivable.em (by simp [p, ht, show IsFormula L ps.[len ps - (k+1)] from hp])
        p (by simp [p]) (by simp)
    · rw [nth_adjoin_succ]
      apply Derivable.or
      have h := ih hkl.le i (show i < len tail by simpa using hi)
      apply h.wk
      · have hx := takeLast_formula hps k hkl.le i (by simpa [tail] using hi)
        exact IsFormulaSet.insert_iff.mpr ⟨hp.neg, IsFormulaSet.insert_iff.mpr
          ⟨ht.neg, by simpa using hx⟩⟩
      · intro x hx
        simp at hx ⊢
        tauto

theorem relative_deduction_aux {A : M → Prop} {d a : M}
    (ha : IsFormulaSet L a) (hsa : setShift L a = a)
    (hExtra : ∀ p, A p → Derivable T (({p} : M) ∪ a))
    (hd : RelativeDerivation T A d) : Derivable T (fstIdx d ∪ a) := by
  obtain ⟨b,hdb,hb⟩ := hd
  suffices ∀ e, e ∈ b → Derivable T (fstIdx e ∪ a) from this d hdb
  apply ISigma1.sigma1_order_induction
  · definability
  intro e ih he
  have td {u : M} (hu : u ∈ {x | x ∈ b ∧ x < e}) : Derivable T (fstIdx u ∪ a) :=
    ih u hu.2 hu.1
  have ins (x s : M) : insert x s ∪ a = insert x (s ∪ a) := by
    apply mem_ext
    intro z
    grind [mem_cup_iff, mem_bitInsert_iff]
  rcases (hb e he).2 with (⟨hs,H⟩ | ⟨s,p,rfl,hs,hp,hA⟩)
  · rcases H with (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,hv⟩ |
      ⟨s,p,q,dp,dq,rfl,hpq,⟨hp,hpT⟩,⟨hq,hqT⟩⟩ |
      ⟨s,p,q,d',rfl,hpq,he',hd'⟩ | ⟨s,p,d',rfl,hp,he',hd'⟩ |
      ⟨s,p,t,d',rfl,hp,ht,he',hd'⟩ | ⟨s,d',rfl,hsub,hd'⟩ |
      ⟨s,d',rfl,rfl,hd'⟩ | ⟨s,p,d₁,d₂,rfl,⟨h₁,hd₁⟩,⟨h₂,hd₂⟩⟩ |
      ⟨s,p,rfl,hp,hT⟩)
    · simpa using Derivable.em (T := T) (s := s ∪ a) (by simpa using And.intro hs ha) p
        (mem_cup_iff.mpr (Or.inl hp)) (mem_cup_iff.mpr (Or.inl hn))
    · simpa using Derivable.verum (T := T) (s := s ∪ a) (by simpa using And.intro hs ha)
        (mem_cup_iff.mpr (Or.inl hv))
    · have h₁ := td hpT
      have h₂ := td hqT
      rw [hp,ins] at h₁
      rw [hq,ins] at h₂
      simpa using Derivable.and_m (mem_cup_iff.mpr (Or.inl hpq)) h₁ h₂
    · have h := td hd'
      rw [he',ins,ins] at h
      simpa using Derivable.or_m (mem_cup_iff.mpr (Or.inl hpq)) h
    · have h := td hd'
      rw [he',ins,← hsa,← mem_setShift_union] at h
      simpa using Derivable.all_m (mem_cup_iff.mpr (Or.inl hp)) h
    · have h := td hd'
      rw [he',ins] at h
      simpa using Derivable.ex_m (mem_cup_iff.mpr (Or.inl hp)) ht h
    · rw [fstIdx_wkRule] at hs ⊢
      refine (td hd').wk (by simp [hs,ha]) ?_
      intro x hx
      exact mem_cup_iff.mpr ((mem_cup_iff.mp hx).imp_left (fun hx => hsub hx))
    · have h := (td hd').shift
      rwa [mem_setShift_union,hsa,← fstIdx_shiftRule (setShift L (fstIdx d')) d'] at h
    · have hh₁ := td hd₁
      have hh₂ := td hd₂
      rw [h₁,ins] at hh₁
      rw [h₂,ins] at hh₂
      simpa using Derivable.cut p hh₁ hh₂
    · simpa using Derivable.by_axm (T := T) (s := s ∪ a) (by simpa using And.intro hs ha) p
        (mem_cup_iff.mpr (Or.inl hp)) hT
  · rw [fstIdx_axm]
    refine (hExtra p hA).wk (by simp [hs,ha]) ?_
    intro x hx
    rcases mem_cup_iff.mp hx with hx | hx
    · simp [mem_singleton_iff.mp hx, hp]
    · exact mem_cup_iff.mpr (Or.inr hx)

/-- Real deduction to the literal internally long conjunction. Neither
the source proof nor its list of extra axioms is externally finite. -/
theorem relative_deduction_list {A : M → Prop} {ps q : M}
    (hps : ∀ i < len ps, L.IsSentence ps.[i]) 
    (hA : ∀ p, A p → p ∈ vecToSet ps)
    (h : RelativeProvable T A q) : Provable T (imp L (qqConj ps) q) := by
  have hf : IsFormula L (qqConj ps) := qqConj_semiformula.mpr (fun i hi => (hps i hi).1)
  have hs : L.IsSentence (qqConj ps) := by
    refine ⟨hf, (shift_eq_self_iff hf.isUFormula).mp ?_⟩
    suffices ∀ k ≤ len ps, shift L (qqConj (takeLast ps k)) = qqConj (takeLast ps k) from
      by simpa using this (len ps) le_rfl
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp
    case succ k ih =>
      intro hk
      have hkl : k < len ps := lt_iff_succ_le.mpr hk
      have hi := hps (len ps - (k+1))
        (tsub_lt_self ((zero_le (a := k)).trans_lt hkl) (by simp))
      have htail : IsFormula L (qqConj (takeLast ps k)) :=
        qqConj_semiformula.mpr (takeLast_formula (fun i hi => (hps i hi).1) k hkl.le)
      rw [takeLast_succ_of_lt hkl, qqConj_cons, shift_and hi.1.isUFormula htail.isUFormula,
        hi.shift_eq, ih hkl.le]
  let a : M := {neg L (qqConj ps)}
  have ha : IsFormulaSet L a := by simp [a,hf]
  have hsa : setShift L a = a := by
    apply mem_ext
    intro p
    simp [a,mem_setShift_iff,shift_neg hf,hs.shift_eq]
  obtain ⟨d,hd,hproof⟩ := h
  have hEx (p : M) (hp : A p) : Derivable T (({p} : M) ∪ a) := by
    obtain ⟨i,hi,rfl⟩ := mem_vecToSet_iff.mp (hA p hp)
    exact (conj_projection T (fun i hi => (hps i hi).1) i hi).ofSetEq (by
      intro x
      simp [a,or_comm])
  have hh := relative_deduction_aux T ha hsa hEx hproof
  rw [hd] at hh
  apply Derivable.toProvable
  exact Derivable.or (s := (∅ : M)) (p := neg L (qqConj ps)) (q := q) <|
    hh.ofSetEq (by intro x; simp [a,or_comm])


/-- Internally enumerate an entire finite bit set, with a simultaneous
choice of witness for each member. No external choice of an M-long
sequence is used. -/
theorem enumerate_with_witnesses {m : ℕ} [Fact (1 ≤ m)]
    [M↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺m] {R : M → M → Prop}
    (hR : 𝚺ᴬ_[m]-Relation R) (f : M)
    (wit : ∀ p ∈ f, ∃ x, R p x) :
    ∃ ps xs : M, vecToSet ps = f ∧ len ps = len xs ∧
      ∀ i < len ps, R ps.[i] xs.[i] := by
  suffices ∀ k : M, ∃ ps xs : M, (∀ p, p ∈ vecToSet ps ↔ p < k ∧ p ∈ f) ∧
      len ps = len xs ∧ ∀ i < len ps, R ps.[i] xs.[i] by
    obtain ⟨ps,xs,hps,hl,hall⟩ := this f
    exact ⟨ps,xs,mem_ext fun q => (hps q).trans (and_iff_right_of_imp lt_of_mem),hl,hall⟩
  refine InductionOnHierarchy.succ_induction_sigma 𝚺 m (P := fun k : M =>
    ∃ ps xs : M, (∀ p, p ∈ vecToSet ps ↔ p < k ∧ p ∈ f) ∧
      len ps = len xs ∧ ∀ i < len ps, R ps.[i] xs.[i]) ?_ ?_ ?_
  · have H0 : (1 : ℕ) ≤ m := Fact.out
    obtain ⟨m',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt (show 0 < m from H0))
    apply Bounding.HierarchySymbol.Definable.exs
    apply Bounding.HierarchySymbol.Definable.exs
    apply Bounding.HierarchySymbol.Definable.and
    · have hcut (k ps : M) : (∀ p, p ∈ vecToSet ps ↔ p < k ∧ p ∈ f) ↔
          (∀ p < k + vecToSet ps, p ∈ vecToSet ps ↔ p < k ∧ p ∈ f) := by
        refine ⟨fun h p _ => h p, fun h p => ?_⟩
        have h₁ : p ∈ vecToSet ps → p < k + vecToSet ps :=
          fun hp => (lt_of_mem hp).trans_le le_add_self
        have h₂ : p < k → p < k + vecToSet ps := fun hp => hp.trans_le le_self_add
        exact ⟨fun hp => (h p (h₁ hp)).mp hp, fun hp => (h p (h₂ hp.1)).mpr hp⟩
      apply Bounding.HierarchySymbol.Definable.of_iff
        (Q := fun v => ∀ p < v 2 + vecToSet (v 1),
            p ∈ vecToSet (v 1) ↔ p < v 2 ∧ p ∈ f)
        (by definability)
      intro v
      exact hcut (v 2) (v 1)
    · apply Bounding.HierarchySymbol.Definable.and (by definability)
      definability
  · exact ⟨0,0,by simp,by simp,by simp⟩
  · intro k hk
    obtain ⟨ps,xs,hps,hl,hall⟩ := hk
    by_cases hk : k ∈ f
    · obtain ⟨x,hx⟩ := wit k hk
      refine ⟨k ∷ ps,x ∷ xs,?_,by simp [hl],?_⟩
      · intro p
        simp only [vecToSet_adjoin, mem_bitInsert_iff, hps, lt_succ_iff_le, le_iff_lt_or_eq]
        grind
      · intro i hi
        rcases zero_or_succ i with rfl | ⟨i,rfl⟩
        · simpa using hx
        · simpa using hall i (by simpa using hi)
    · refine ⟨ps,xs,?_,hl,hall⟩
      intro p
      rw [hps,lt_succ_iff_le,le_iff_lt_or_eq]
      grind

section Reflected
variable {U : ArithmeticTheory} [U.Δ₁] [𝗜𝚺₁ ⪯ U]

omit [𝗜𝚺₁ ⪯ U] in
private theorem reflects_compiler_witness
    (reflects : M↓[ℒₒᵣ] ⊧* (𝗥𝗙𝗡[(fun {_} _ => True)] U))
    {G : ArithmeticSemisentence 1} {p x y : M} (hP : IsFormula ℒₒᵣ p)
    (hx : Provable U (Bootstrapping.iff ℒₒᵣ p (inst G x).val))
    (hy : Provable U (Bootstrapping.iff ℒₒᵣ p (inst G y).val))
    (ht : M ⊧/![x] G) : M ⊧/![y] G := by
  let ψ : ArithmeticSemisentence 2 := G/[#0] 🡒 G/[#1]
  have hψ : M ⊧/![] (U.uniformReflectionSchema ψ) :=
    models_iff.mp ((models_theory_iff.mp reflects) _ ⟨2,ψ,trivial,rfl⟩)
  let P : Bootstrapping.Formula M ℒₒᵣ := ⟨p,hP⟩
  have h₁ : U.internalize M ⊢ P 🡘 inst G x := tprovable_iff_provable.mpr hx
  have h₂ : U.internalize M ⊢ P 🡘 inst G y := tprovable_iff_provable.mpr hy
  have hxy : U.internalize M ⊢ inst G x 🡒 inst G y := by cl_prover [h₁,h₂]
  have hcode : Provable U (substNumerals (⌜ψ⌝ : M) ![x,y]) := by
    rw [substNumerals_eq_subst]
    have hev : (fun i : Fin 2 => (𝕹 (![x,y] i) : Term M ℒₒᵣ)) = ![𝕹 x,𝕹 y] := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => have ej : j = 0 := Subsingleton.elim _ _; subst j; rfl
    rw [hev]
    have hq : U.internalize M ⊢
        (⌜ψ⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 x,𝕹 y] := by
      simpa [ψ,inst,typed_quote_rew_subst,Semiformula.substs_substs,Matrix.vecHead,Matrix.vecTail]
        using hxy
    exact tprovable_iff_provable.mp hq
  have hr := (models_uniformReflectionSchema_iff U ψ).mp hψ ![x,y] hcode
  exact (show (M ⊧/![x] G) → (M ⊧/![y] G) by simpa [ψ,LogicalConnective.Prop.arrow_eq] using hr) ht

omit [𝗜𝚺₁ ⪯ U] in
private theorem fold_witness_definable (G : ArithmeticSemisentence 1) :
    𝚺ᴬ₁-Relation (fun p x : M => Provable U (Bootstrapping.iff ℒₒᵣ p (inst G x).val)) := by
  have hInst : (𝚺ᴬ₁).DefinableFunction (fun v : Fin 2 → M => (inst G (v 1)).val) :=
    Bounding.HierarchySymbol.DefinableFunction₁.comp
      (F := fun x : M => (inst G x).val) (hF := inst_definable G)
      (Bounding.HierarchySymbol.DefinableFunction.var 1)
  have hIff : (𝚺ᴬ₁).DefinableFunction
      (fun v : Fin 2 → M => Bootstrapping.iff ℒₒᵣ (v 0) (inst G (v 1)).val) :=
    Bounding.HierarchySymbol.DefinableFunction₂.comp
      (F := Bootstrapping.iff ℒₒᵣ) (hF := Bootstrapping.iff.definable (L := ℒₒᵣ))
      (Bounding.HierarchySymbol.DefinableFunction.var 0) hInst
  exact Bounding.HierarchySymbol.DefinablePred.comp (Provable.definable (T := U)) hIff

/-- Relative reflection for arbitrary native closed input formulas, once
a single exact arithmetic template for their meanings is available.
Unlike the original fold, the input here is a real relative proof,
not a separately assumed proof of a material implication. -/
theorem relative_reflected {A : M → Prop} {G Q : ArithmeticSemisentence 1} {p y : M}
    (reflects : M↓[ℒₒᵣ] ⊧* (𝗥𝗙𝗡[(fun {_} _ => True)] U))
    (hA : LocallyCoded A)
    (hSent : ∀ p, A p → (ℒₒᵣ).IsSentence p)
    (hCompile : ∀ p, A p → ∃ x : M, (M ⊧/![x] G) ∧
      Provable U (Bootstrapping.iff ℒₒᵣ p (inst G x).val))
    (hq : IsFormula ℒₒᵣ p)
    (hQ : Provable U (Bootstrapping.iff ℒₒᵣ p (inst Q y).val))
    (hp : RelativeProvable U A p) : M ⊧/![y] Q := by
  obtain ⟨f,hf,hp⟩ := (relativeProvable_iff_finite U hA p).mp hp
  have hU (q : M) (hq : q ∈ f) : ∃ x, Provable U (Bootstrapping.iff ℒₒᵣ q (inst G x).val) := by
    obtain ⟨x,_,hx⟩ := hCompile q (hf q hq)
    exact ⟨x,hx⟩
  have : Fact (1 ≤ (1 : ℕ)) := ⟨le_rfl⟩
  obtain ⟨ps,xs,he,hl,hs⟩ := enumerate_with_witnesses (m := 1)
    (fold_witness_definable (M := M) (U := U) G) f hU
  have hmem (i : M) (hi : i < len ps) : A ps.[i] := hf _ (he ▸ nth_mem_vecToSet hi)
  have hps (i : M) (hi : i < len ps) : (ℒₒᵣ).IsSentence ps.[i] := hSent _ (hmem i hi)
  have hded := relative_deduction_list U hps (fun q hq => he.symm ▸ hq) hp
  apply reflected_fold reflects hl (fun i hi => (hps i hi).1) hs hq hQ hded
  intro i hi
  have hi' : i < len ps := hl.symm ▸ hi
  obtain ⟨x,htrue,hx⟩ := hCompile _ (hmem i hi')
  exact reflects_compiler_witness reflects (hps i hi').1 hx (hs i hi') htrue

/-- In the reflected case the actual relative theory has no internal
contradiction proof, even with a nonstandard number of extra premises. -/
theorem relative_consistent_of_reflected {A : M → Prop} {G : ArithmeticSemisentence 1}
    (reflects : M↓[ℒₒᵣ] ⊧* (𝗥𝗙𝗡[(fun {_} _ => True)] U))
    (hA : LocallyCoded A) (hSent : ∀ p, A p → (ℒₒᵣ).IsSentence p)
    (hCompile : ∀ p, A p → ∃ x : M, (M ⊧/![x] G) ∧
      Provable U (Bootstrapping.iff ℒₒᵣ p (inst G x).val)) :
    RelativeConsistent U A := by
  intro h
  have hfalse : IsFormula ℒₒᵣ (^⊥ : M) := by simp
  have hQ : Provable U (Bootstrapping.iff ℒₒᵣ (^⊥ : M) (inst (⊥ : ArithmeticSemisentence 1) 0).val) := by
    have he : (inst (⊥ : ArithmeticSemisentence 1) (0 : M)).val = ^⊥ := by simp [inst]
    rw [he]
    have hh : U.internalize M ⊢
        (⊥ : Bootstrapping.Formula M ℒₒᵣ) 🡘 (⊥ : Bootstrapping.Formula M ℒₒᵣ) := by
      cl_prover
    exact tprovable_iff_provable.mp hh
  simpa using relative_reflected reflects hA hSent hCompile hfalse hQ h

end Reflected
end TruthLib.RigidityArithmeticUpper
