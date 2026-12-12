import PropSnd.Arithmetic.Bounded

/-! Legality of every unary numeral instance of an arbitrary internal
closed universal formula. Hence restricting T to sentences preserves all
the compositional axioms and PropSnd, including in nonstandard models. -/
namespace PropSnd.Arithmetic
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open Code
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem four_inj {a b : V} : a*4=b*4 ↔ a=b := mul_left_inj' (by exact_mod_cast (by decide : (4:Nat)≠0))

private theorem avoids_term (f : V) : ∀ x v a : V,
    x=v ∨ replaceTerm x 0 f=f →
    replaceTerm x 0 (replaceTerm v (num a) f)=replaceTerm v (num a) f := by
  apply paStrong (P := fun f : V => ∀ x v a, x=v ∨ replaceTerm x 0 f=f →
    replaceTerm x 0 (replaceTerm v (num a) f)=replaceTerm v (num a) f)
  · arith_def
  intro t ih x v a h
  rcases termCases t with rfl | ⟨y,rfl⟩ | ⟨u,rfl⟩ | ⟨u,w,rfl⟩ | ⟨u,w,rfl⟩
  · simp
  · by_cases e : y=v
    · simp [e]
    · rw [sub_variableTerm,if_neg e]
      rcases h with rfl|h
      · simp [e]
      · exact h
  · rw [sub_succ] at h
    simp only [succ,add_left_inj,four_inj] at h
    simp only [sub_succ,ih u (tag_lt u 2 (by decide)) x v a h]
  · rw [Code.sub_add] at h
    simp only [Code.add,add_left_inj,four_inj,pair_ext_iff] at h
    have lt := tag_lt ⟪u,w⟫ 3 (by decide)
    simp only [Code.sub_add,ih u ((le_pair_left _ _).trans_lt lt) x v a (h.imp_right And.left),
      ih w ((le_pair_right _ _).trans_lt lt) x v a (h.imp_right And.right)]
  · rw [Code.sub_mul] at h
    simp only [Code.mul,add_left_inj,four_inj,pair_ext_iff] at h
    have lt := tag_lt ⟪u,w⟫ 4 (by decide)
    simp only [Code.sub_mul,ih u ((le_pair_left _ _).trans_lt lt) x v a (h.imp_right And.left),
      ih w ((le_pair_right _ _).trans_lt lt) x v a (h.imp_right And.right)]

private theorem avoids_formula (f : V) : ∀ x v a : V,
    x=v ∨ replace x 0 f=f → replace x 0 (replace v (num a) f)=replace v (num a) f := by
  apply paStrong (P := fun f : V => ∀ x v a, x=v ∨ replace x 0 f=f →
    replace x 0 (replace v (num a) f)=replace v (num a) f)
  · arith_def
  intro f ih x v a h
  rcases formulaCases f with ⟨t,u,rfl⟩ | ⟨p,rfl⟩ | ⟨p,q,rfl⟩ | ⟨y,p,rfl⟩
  · rw [sub_eqn] at h
    simp only [eqn,four_inj,pair_ext_iff] at h
    simp only [sub_eqn,avoids_term t x v a (h.imp_right And.left),avoids_term u x v a (h.imp_right And.right)]
  · rw [Code.sub_neg] at h
    simp only [Code.neg,add_left_inj,four_inj] at h
    have lt : p < Code.neg p := by simpa [Code.neg] using tag_lt p 1 (by decide)
    simp only [Code.sub_neg,ih p lt x v a h]
  · rw [sub_and] at h
    simp only [Code.and,add_left_inj,four_inj,pair_ext_iff] at h
    have lt := tag_lt ⟪p,q⟫ 2 (by decide)
    simp only [sub_and,ih p ((le_pair_left _ _).trans_lt lt) x v a (h.imp_right And.left),
      ih q ((le_pair_right _ _).trans_lt lt) x v a (h.imp_right And.right)]
  · by_cases ey : y=v
    · rw [sub_allQ,if_pos ey]
      rcases h with rfl|h
      · simp [ey]
      · exact h
    · rw [sub_allQ,if_neg ey]
      by_cases ex : y=x
      · simp [ex]
      · rw [sub_allQ,if_neg ex] at h
        simp only [Code.allQ,add_left_inj,four_inj,pair_ext_iff,eq_self,true_and] at h
        simp [ex,ih p ((le_pair_right _ _).trans_lt (tag_lt ⟪y,p⟫ 3 (by decide))) x v a h]

theorem sentInstance {v f : V} (h : Sent (Code.allQ v f)) (a : V) : Sent (replace v (num a) f) := by
  apply (sent_iff_bounded _).mpr
  intro x _
  apply avoids_formula
  by_cases e : v=x
  · exact Or.inl e.symm
  · have hx := h x 0
    rw [sub_allQ,if_neg e] at hx
    exact Or.inr (by simpa only [Code.allQ,add_left_inj,four_inj,pair_ext_iff,eq_self,true_and] using hx)

theorem restrictedLaws {T : V → Prop} (ct : TruthLaws T) : TruthLaws (Ts T) where
  atom l r hl hr := by
    have hs : Sent (eqn l r) := by intro x w; simp [hl x w,hr x w]
    simp [Ts,hs,ct.atom l r hl hr]
  neg p hp := by simp [Ts,hp,sentNeg p hp,ct.neg p hp]
  and p q hp hq := by simp [Ts,hp,hq,sentAnd p q hp hq,ct.and p q hp hq]
  allQ v p hp := by simp [Ts,hp,ct.allQ v p hp,sentInstance hp]
  propSnd f hf pr := ⟨hf,ct.propSnd f hf pr⟩

end PropSnd.Arithmetic
