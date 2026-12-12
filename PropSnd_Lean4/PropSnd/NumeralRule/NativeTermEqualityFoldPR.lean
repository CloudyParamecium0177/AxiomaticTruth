import PropSnd.NumeralRule.NativeCongruenceUsePR
import PropSnd.NumeralRule.NativeTermEqualityLeafPR
import PropSnd.NumeralRule.NativeVectorSubstitutionTerm
import Foundation.FirstOrder.Bootstrapping.DerivabilityCondition.EquationalTheory

/-! Actual course-of-values arithmetic term congruence. The two input
vectors may differ anywhere syntactically, but each distinct slot must
be exactly the pair of terms whose equality negation is the guard. -/
namespace PropSnd.NumeralRule.NativeTermEqualityFoldPR
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic Program NativeVectorSubstitution NativeTermEqualityLeafPR NativeArithmeticCongruencePR
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
private abbrev PA := (𝗣𝗔 : ArithmeticTheory)

private def row : Program :=
  let ctx := Program.par
  let h := Program.fst ctx
  let l := Program.fst (.snd ctx)
  let r := Program.snd (.snd ctx)
  let atL := fun t => Program.call substTermP (.pair l t)
  let atR := fun t => Program.call substTermP (.pair r t)
  let a := Program.k
  let z := Program.minus a .one
  let tag := Program.fst z
  let data := Program.snd z
  let k := Program.fst data
  let f := Program.fst (.snd data)
  let v := Program.snd (.snd data)
  let x := Program.entry v .zero
  let y := Program.entry v .one
  let p := Program.entry Program.acc x
  let q := Program.entry Program.acc y
  let leaf := Program.call termEqualityLeafP (.pair h (.pair (atL a) (atR a)))
  let ctx₂ := Program.pair h (.pair (atL x) (.pair (atR x) (.pair (atL y) (.pair (atR y) (.pair p q)))))
  let bin := Program.condEq f (.constant addIndex)
    (.fst (.call (useCongruenceP .add) ctx₂)) (.fst (.call (useCongruenceP .mul) ctx₂))
  .condEq tag (.constant 2) (.condEq k (.constant 2) bin leaf) leaf

/-- Input (term, guard, left closed-term vector, right closed-term
vector). Output checked native arithmetic term-equality sequent. -/
def termEqualityFoldP : Program := byCode row (.fst .arg) (.snd .arg)

theorem termEqualityFoldP_primrec : Primrec (Native.run termEqualityFoldP) :=
  Native.run_primrec _

def termEqOut (a h l r : V) : V := termEqualityFoldP.eval ⟪a,h,l,r⟫

private theorem out_exact (a h l r : V) :
    termEqOut a h l r = row.eval ⟪a,tab row a ⟪h,l,r⟫,h,l,r⟫ := by
  unfold termEqOut termEqualityFoldP
  rw [eval_below]
  simp

private theorem prev_exact (a b h l r : V) (hb : b < a) :
    nth (tab row a ⟪h,l,r⟫) b = termEqOut b h l r := by
  rw [tab_entry _ _ _ _ hb,out_exact]

private theorem out_bvar (z h l r : V) :
    termEqOut (^#z) h l r =
      termEqualityLeafP.eval ⟪h,substTermOut l (^#z),substTermOut r (^#z)⟫ := by
  rw [out_exact]
  simp [row,Program.par,Program.k,qqBvar,substTermOut]

private theorem out_fvar (z h l r : V) :
    termEqOut (^&z) h l r =
      termEqualityLeafP.eval ⟪h,substTermOut l (^&z),substTermOut r (^&z)⟫ := by
  rw [out_exact]
  simp [row,Program.par,Program.k,qqFvar,substTermOut]

private theorem out_null (f v h l r : V) :
    termEqOut (^func 0 f v) h l r =
      termEqualityLeafP.eval ⟪h,substTermOut l (^func 0 f v),substTermOut r (^func 0 f v)⟫ := by
  rw [out_exact]
  simp [row,Program.par,Program.k,qqFunc,substTermOut]

private theorem out_bin (f v h l r : V) (hv : len v = 2) :
    termEqOut (^func 2 f v) h l r =
      π₁ ((useCongruenceP (if f = (↑addIndex : V) then .add else .mul)).eval
        ⟪h,substTermOut l v.[0],substTermOut r v.[0],substTermOut l v.[1],substTermOut r v.[1],
          termEqOut v.[0] h l r,termEqOut v.[1] h l r⟫) := by
  rw [out_exact]
  have h₀ : v.[0] < (^func 2 f v) := nth_lt_qqFunc_of_lt (by simp [hv])
  have h₁ : v.[1] < (^func 2 f v) := nth_lt_qqFunc_of_lt (by simp [hv])
  by_cases e : f = (↑addIndex : V) <;>
    simp [row,Program.par,Program.acc,Program.k,qqFunc,substTermOut,e,
      ←prev_exact (^func 2 f v) v.[0] h l r h₀,←prev_exact (^func 2 f v) v.[1] h l r h₁]

private theorem subst_binary_vec {n v w : V} (hv : IsSemitermVec ℒₒᵣ 2 n v) :
    termSubstVec ℒₒᵣ 2 w v = ?[termSubst ℒₒᵣ w v.[0],termSubst ℒₒᵣ w v.[1]] := by
  rw [←vec2_eq (len_termSubstVec hv.isUTerm),nth_termSubstVec hv.isUTerm (by simp),
    nth_termSubstVec hv.isUTerm (by simp)]

set_option maxHeartbeats 1700000 in
theorem termEqualityFoldP_checked {n a h l r : V}
    (ha : IsSemiterm ℒₒᵣ n a) (hh : IsFormula ℒₒᵣ h)
    (hl : IsSemitermVec ℒₒᵣ n 0 l) (hr : IsSemitermVec ℒₒᵣ n 0 r)
    (hg : ∀ i<n, l.[i] = r.[i] ∨ h = neg ℒₒᵣ (qqEQ l.[i] r.[i])) :
    PA.DerivationOf (termEqOut a h l r)
      (termEqualityContext h (termSubst ℒₒᵣ l a) (termSubst ℒₒᵣ r a)) := by
  suffices H : ∀ (b t : V), t<b → IsSemiterm ℒₒᵣ n t →
      PA.DerivationOf (termEqOut t h l r)
        (termEqualityContext h (termSubst ℒₒᵣ l t) (termSubst ℒₒᵣ r t)) by
    exact H (a+1) a (lt_add_one _) ha
  intro b
  induction b using paInd
  · letI : Language.DefinableFunction₄ ℒₒᵣ (termEqOut : V → V → V → V → V) := by
      unfold termEqOut; arith_def
    letI : Language.DefinableFunction₂ ℒₒᵣ (termSubst ℒₒᵣ : V → V → V) := fromSigma
    letI : Language.DefinableFunction₂ ℒₒᵣ (qqEQ : V → V → V) := by unfold qqEQ; arith_def
    letI : Language.DefinableFunction₃ ℒₒᵣ (termEqualityContext : V → V → V → V) := by
      unfold termEqualityContext; arith_def
    arith_def
  case z => intro t ht; exact (not_lt_of_ge (zero_le t) ht).elim
  case step b ih =>
    intro t ht hT
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp ht) with h | rfl
    · exact ih t h hT
    rcases hT.case with ⟨i,hi,rfl⟩ | ⟨i,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩
    · rw [out_bvar,substTermOut_exact _ _ hT.isUTerm,substTermOut_exact _ _ hT.isUTerm]
      simp only [termSubst_bvar]
      exact termEqualityLeafP_checked hh (hl.nth hi) (hr.nth hi) (hg i hi)
    · rw [out_fvar,substTermOut_exact _ _ hT.isUTerm,substTermOut_exact _ _ hT.isUTerm]
      simp only [termSubst_fvar]
      exact termEqualityLeafP_checked hh (by simp) (by simp) (.inl rfl)
    · rcases isFunc_iff_LOR.mp hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · rcases show v = 0 by simpa using hv
        have hh₀ : IsTerm ℒₒᵣ (termSubst ℒₒᵣ l (^func 0 (↑zeroIndex) (0:V))) := hl.termSubst hT
        have hh₁ : IsTerm ℒₒᵣ (termSubst ℒₒᵣ r (^func 0 (↑zeroIndex) (0:V))) := hr.termSubst hT
        rw [out_null,substTermOut_exact _ _ hT.isUTerm,substTermOut_exact _ _ hT.isUTerm]
        exact termEqualityLeafP_checked hh hh₀ hh₁ (.inl (by simp [termSubst_func hf hv.isUTerm]))
      · rcases show v = 0 by simpa using hv
        have hh₀ : IsTerm ℒₒᵣ (termSubst ℒₒᵣ l (^func 0 (↑oneIndex) (0:V))) := hl.termSubst hT
        have hh₁ : IsTerm ℒₒᵣ (termSubst ℒₒᵣ r (^func 0 (↑oneIndex) (0:V))) := hr.termSubst hT
        rw [out_null,substTermOut_exact _ _ hT.isUTerm,substTermOut_exact _ _ hT.isUTerm]
        exact termEqualityLeafP_checked hh hh₀ hh₁ (.inl (by simp [termSubst_func hf hv.isUTerm]))
      · let a : Bootstrapping.Term V ℒₒᵣ := ⟨termSubst ℒₒᵣ l v.[0],hl.termSubst (hv.nth (by simp))⟩
        let b : Bootstrapping.Term V ℒₒᵣ := ⟨termSubst ℒₒᵣ r v.[0],hr.termSubst (hv.nth (by simp))⟩
        let c : Bootstrapping.Term V ℒₒᵣ := ⟨termSubst ℒₒᵣ l v.[1],hl.termSubst (hv.nth (by simp))⟩
        let d : Bootstrapping.Term V ℒₒᵣ := ⟨termSubst ℒₒᵣ r v.[1],hr.termSubst (hv.nth (by simp))⟩
        have e₀ := ih v.[0] (nth_lt_qqFunc_of_lt (by simp [hv.lh])) (hv.nth (by simp : (0:V)<2))
        have e₁ := ih v.[1] (nth_lt_qqFunc_of_lt (by simp [hv.lh])) (hv.nth (by simp : (1:V)<2))
        have R := useCongruenceP_checked .add h (termEqOut v.[0] h l r) (termEqOut v.[1] h l r) a b c d hh e₀ e₁
        have ee : (⌜(Language.Add.add : Language.Func ℒₒᵣ 2)⌝ : V) = ↑addIndex := rfl
        rw [out_bin _ _ _ _ _ hv.lh,if_pos ee,
          substTermOut_exact _ _ (hv.nth (by simp : (0:V)<2)).isUTerm,
          substTermOut_exact _ _ (hv.nth (by simp : (0:V)<2)).isUTerm,
          substTermOut_exact _ _ (hv.nth (by simp : (1:V)<2)).isUTerm,
          substTermOut_exact _ _ (hv.nth (by simp : (1:V)<2)).isUTerm]
        have H := R.2
        rw [R.1] at H
        simpa [residual,termEqualityContext,termSubst_func hf hv.isUTerm,subst_binary_vec hv,
          a,b,c,d,qqAdd] using H
      · let a : Bootstrapping.Term V ℒₒᵣ := ⟨termSubst ℒₒᵣ l v.[0],hl.termSubst (hv.nth (by simp))⟩
        let b : Bootstrapping.Term V ℒₒᵣ := ⟨termSubst ℒₒᵣ r v.[0],hr.termSubst (hv.nth (by simp))⟩
        let c : Bootstrapping.Term V ℒₒᵣ := ⟨termSubst ℒₒᵣ l v.[1],hl.termSubst (hv.nth (by simp))⟩
        let d : Bootstrapping.Term V ℒₒᵣ := ⟨termSubst ℒₒᵣ r v.[1],hr.termSubst (hv.nth (by simp))⟩
        have e₀ := ih v.[0] (nth_lt_qqFunc_of_lt (by simp [hv.lh])) (hv.nth (by simp : (0:V)<2))
        have e₁ := ih v.[1] (nth_lt_qqFunc_of_lt (by simp [hv.lh])) (hv.nth (by simp : (1:V)<2))
        have R := useCongruenceP_checked .mul h (termEqOut v.[0] h l r) (termEqOut v.[1] h l r) a b c d hh e₀ e₁
        have ene : (↑mulIndex:V) ≠ ↑addIndex := by exact_mod_cast (by decide : mulIndex ≠ addIndex)
        have ee : (⌜(Language.Mul.mul : Language.Func ℒₒᵣ 2)⌝ : V) ≠ ↑addIndex := ene
        rw [out_bin _ _ _ _ _ hv.lh,if_neg ee,
          substTermOut_exact _ _ (hv.nth (by simp : (0:V)<2)).isUTerm,
          substTermOut_exact _ _ (hv.nth (by simp : (0:V)<2)).isUTerm,
          substTermOut_exact _ _ (hv.nth (by simp : (1:V)<2)).isUTerm,
          substTermOut_exact _ _ (hv.nth (by simp : (1:V)<2)).isUTerm]
        have H := R.2
        rw [R.1] at H
        simpa [residual,termEqualityContext,termSubst_func hf hv.isUTerm,subst_binary_vec hv,
          a,b,c,d,qqMul] using H

end
end PropSnd.NumeralRule.NativeTermEqualityFoldPR
