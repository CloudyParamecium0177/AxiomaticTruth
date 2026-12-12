import PropSnd.Arithmetic.Closed

namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

theorem paStrong {P : V → Prop} (arith : Language.DefinablePred ℒₒᵣ P)
    (step : ∀ n, (∀ i < n, P i) → P n) (n : V) : P n := by
  letI := arith
  have all (k : V) : ∀ i < k, P i := by
    induction k using paInd
    · arith_def
    case z => simp
    case step k ih =>
      intro i hi
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi) with h | rfl
      · exact ih i h
      · exact step i ih
  exact step n (all n)

namespace Code
private theorem splitFour (a : V) : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by
  apply le_three_iff_eq_zero_or_one_or_two_or_three.mp
  apply lt_succ_iff_le.mp
  rw [show (3:V)+1=4 by exact_mod_cast (by decide : 3+1=4)]
  exact mod_lt a (b := 4) (by exact_mod_cast (by decide : 0<4))

private theorem blocks (a : V) : a = (a/4)*4+a%4 := by simpa [mul_comm] using (div_add_mod a 4).symm

theorem termCases (c : V) : c=0 ∨ (∃ v, c=variableTerm v) ∨ (∃ t, c=succ t) ∨
    (∃ t u, c=add t u) ∨ (∃ t u, c=mul t u) := by
  rcases zero_or_succ c with h | ⟨n,rfl⟩
  · exact Or.inl h
  have eq := congrArg (· + 1) (blocks n)
  rcases splitFour n with h|h|h|h
  · exact Or.inr (Or.inl ⟨_,by simpa [variableTerm,h] using eq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨n/4,by simpa [succ,h,add_assoc,one_add_one_eq_two] using eq⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨π₁ (n/4),π₂ (n/4),by simpa [add,h,add_assoc,two_add_one_eq_three] using eq⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨π₁ (n/4),π₂ (n/4),by simpa [mul,h,add_assoc,show (3:V)+1=4 by exact_mod_cast (by decide : 3+1=4)] using eq⟩)))

theorem formulaCases (c : V) : (∃ t u, c=eqn t u) ∨ (∃ p, c=neg p) ∨
    (∃ p q, c=and p q) ∨ (∃ x p, c=allQ x p) := by
  have eq := blocks c
  rcases splitFour c with h|h|h|h
  · exact Or.inl ⟨π₁ (c/4),π₂ (c/4),by simpa [eqn,h] using eq⟩
  · exact Or.inr (Or.inl ⟨_,by simpa [neg,h] using eq⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨π₁ (c/4),π₂ (c/4),by simpa [and,h] using eq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨π₁ (c/4),π₂ (c/4),by simpa [allQ,h] using eq⟩))

private theorem mulFourInj {a b : V} : a*4 = b*4 ↔ a=b :=
  mul_left_inj' (by exact_mod_cast (by decide : (4:Nat) ≠ 0))

private theorem subTermTest (c : V) : ∀ x r, replaceTerm x 0 c=c ∨ c<x → replaceTerm x r c=c := by
  apply paStrong (P := fun c : V => ∀ x r, replaceTerm x 0 c=c ∨ c<x → replaceTerm x r c=c)
  · arith_def
  intro t ih x r h
  rcases termCases t with rfl | ⟨v,rfl⟩ | ⟨u,rfl⟩ | ⟨u,v,rfl⟩ | ⟨u,v,rfl⟩
  · simp
  · by_cases eq : v=x
    · subst x
      have lt : v < variableTerm v := by simpa [variableTerm] using tag_lt v 1 (by decide)
      have pos := lt_of_le_of_lt (zero_le _) lt
      simp [Ne.symm (ne_of_gt pos),not_lt_of_ge lt.le] at h
    · simp [eq]
  · have l : u < succ u := tag_lt u 2 (by decide)
    rw [sub_succ] at h
    simp only [succ,add_left_inj,mulFourInj] at h
    have hu : replaceTerm x 0 u=u ∨ u<x := h.imp id (lt_trans l)
    simp [ih u l x r hu]
  · have lt := tag_lt ⟪u,v⟫ 3 (by decide)
    have lu : u < add u v := (le_pair_left _ _).trans_lt lt
    have lv : v < add u v := (le_pair_right _ _).trans_lt lt
    rw [sub_add] at h
    simp only [add,add_left_inj,mulFourInj,pair_ext_iff] at h
    exact (sub_add ..).trans (congrArg₂ add
      (ih u lu x r (h.imp And.left (lt_trans lu))) (ih v lv x r (h.imp And.right (lt_trans lv))))
  · have lt := tag_lt ⟪u,v⟫ 4 (by decide)
    have lu : u < mul u v := (le_pair_left _ _).trans_lt lt
    have lv : v < mul u v := (le_pair_right _ _).trans_lt lt
    rw [sub_mul] at h
    simp only [mul,add_left_inj,mulFourInj,pair_ext_iff] at h
    exact (sub_mul ..).trans (congrArg₂ mul
      (ih u lu x r (h.imp And.left (lt_trans lu))) (ih v lv x r (h.imp And.right (lt_trans lv))))

private theorem subFormulaTest (c : V) : ∀ x r, replace x 0 c=c ∨ c<x → replace x r c=c := by
  apply paStrong (P := fun c : V => ∀ x r, replace x 0 c=c ∨ c<x → replace x r c=c)
  · arith_def
  intro f ih x r h
  rcases formulaCases f with ⟨t,u,rfl⟩ | ⟨p,rfl⟩ | ⟨p,q,rfl⟩ | ⟨v,p,rfl⟩
  · have le : ⟪t,u⟫ ≤ eqn t u := le_mul_of_one_le_right (zero_le _) (by exact_mod_cast (by decide : 1 ≤ 4))
    have lt : t ≤ eqn t u := (le_pair_left _ _).trans le
    have lu : u ≤ eqn t u := (le_pair_right _ _).trans le
    rw [sub_eqn] at h
    simp only [eqn,mulFourInj,pair_ext_iff] at h
    exact (sub_eqn ..).trans (congrArg₂ eqn
      (subTermTest t x r (h.imp And.left lt.trans_lt)) (subTermTest u x r (h.imp And.right lu.trans_lt)))
  · have l : p < neg p := by simpa [neg] using tag_lt p 1 (by decide)
    rw [sub_neg] at h
    simp only [neg,add_left_inj,mulFourInj] at h
    exact (sub_neg ..).trans (congrArg neg (ih p l x r (h.imp id (lt_trans l))))
  · have lt := tag_lt ⟪p,q⟫ 2 (by decide)
    have lp : p < and p q := (le_pair_left _ _).trans_lt lt
    have lq : q < and p q := (le_pair_right _ _).trans_lt lt
    rw [sub_and] at h
    simp only [and,add_left_inj,mulFourInj,pair_ext_iff] at h
    exact (sub_and ..).trans (congrArg₂ and
      (ih p lp x r (h.imp And.left (lt_trans lp))) (ih q lq x r (h.imp And.right (lt_trans lq))))
  · by_cases e : v=x
    · simp [e]
    · have lp : p < allQ v p := (le_pair_right _ _).trans_lt (tag_lt ⟪v,p⟫ 3 (by decide))
      rw [sub_allQ,if_neg e] at h
      simp only [allQ,add_left_inj,mulFourInj,pair_ext_iff, true_and, eq_self] at h
      simp [e,ih p lp x r (h.imp id (lt_trans lp))]

/-- Finite, decidable closedness test. Zero substitution detects exactly the
free occurrences of the queried variable. The grammar bounds the variable
indices by the code. -/
theorem sent_iff_bounded (f : V) : Sent f ↔ ∀ x ≤ f, replace x 0 f=f := by
  refine ⟨fun h x _ => h x 0,?_⟩
  intro h x r
  exact subFormulaTest f x r (if hx : x ≤ f then Or.inl (h x hx) else Or.inr (lt_of_not_ge hx))

end Code
end PropSnd.Arithmetic
