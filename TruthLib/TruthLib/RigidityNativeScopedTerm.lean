import TruthLib.RigidityNativeFreeTermShift

/-! Positive bounded parser certificate for the exact Foundation arithmetic
semiter­m predicate, with an arbitrary internally specified binder bound. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def scopedTermRow : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “C n t.
    (∃ z < t, !qqBvarDef t z ∧ z < n) ∨
    (∃ z < t, !qqFvarDef t z) ∨
    (∃ f < t, !qqFuncDef t 0 f 0 ∧ (f = 0 ∨ f = 1)) ∨
    (∃ f < t, ∃ v < t, ∃ a < v, ∃ d < v, ∃ b < d,
      !qqFuncDef t 2 f v ∧ (f = 0 ∨ f = 1) ∧ !adjoinDef v a d ∧ !adjoinDef d b 0 ∧
      a ∈ C ∧ b ∈ C)”

attribute [local irreducible] scopedTermRow

def scopedTermCertificate : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “C n t. t ∈ C ∧ ∀ q < C, q ∈ C → !scopedTermRow C n q”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem scopeTermRow_eval (C n t : V) :
    (V ⊧/![C,n,t] scopedTermRow.val) ↔
    (∃ z < t, t = ^#z ∧ z < n) ∨
    (∃ z < t, t = ^&z) ∨
    (∃ f < t, t = ^func 0 f 0 ∧ (f = 0 ∨ f = 1)) ∨
    (∃ f < t, ∃ v < t, ∃ a < v, ∃ d < v, ∃ b < d,
      t = ^func 2 f v ∧ (f = 0 ∨ f = 1) ∧ v = a ∷ d ∧ d = b ∷ 0 ∧
      a ∈ C ∧ b ∈ C) := by simp [scopedTermRow,Semiformula.Evalb]

private theorem fun_zero (f : V) : (ℒₒᵣ).IsFunc (0 : V) f ↔ (f = 0 ∨ f = 1) := by
  rw [isFunc_iff_LOR]
  simp [show (⌜(Language.Zero.zero : (ℒₒᵣ).Func 0)⌝ : V) = 0 by change (((0 : ℕ) : V) = _); simp,
    show (⌜(Language.One.one : (ℒₒᵣ).Func 0)⌝ : V) = 1 by change (((1 : ℕ) : V) = _); simp]

private theorem fun_two (f : V) : (ℒₒᵣ).IsFunc (2 : V) f ↔ (f = 0 ∨ f = 1) := by
  rw [isFunc_iff_LOR]
  simp [show (⌜(Language.Add.add : (ℒₒᵣ).Func 2)⌝ : V) = 0 by change (((0 : ℕ) : V) = _); simp,
    show (⌜(Language.Mul.mul : (ℒₒᵣ).Func 2)⌝ : V) = 1 by change (((1 : ℕ) : V) = _); simp]

theorem scopedTermRows_sound (C n : V)
    (hC : ∀ t ∈ C, V ⊧/![C,n,t] scopedTermRow.val) :
    ∀ t ∈ C, IsSemiterm ℒₒᵣ n t := by
  intro t
  induction t using ISigma1.pi1_order_induction
  · definability
  case ind t ih =>
   intro ht
   rcases (scopeTermRow_eval _ _ _).mp (hC _ ht) with
     (⟨z,_,rfl,hz⟩ | ⟨z,_,rfl⟩ | ⟨f,_,rfl,hf⟩ |
        ⟨f,_,v,hv,a,ha,d,_,b,hb,rfl,hf,rfl,rfl,hCa,hCb⟩)
   · simpa using hz
   · simp
   · exact IsSemiterm.func.mpr ⟨(fun_zero _).mpr hf,by simp⟩
   · have fa := ih a (ha.trans hv) hCa
     have fb := ih b (hb.trans ((lt_adjoin' a (?[b] : V)).trans hv)) hCb
     exact IsSemiterm.func.mpr ⟨(fun_two _).mpr hf,by simp [fa,fb]⟩

theorem scopedTermCertificate_iff (n t : V) :
    (∃ C : V, V ⊧/![C,n,t] scopedTermCertificate.val) ↔ IsSemiterm ℒₒᵣ n t := by
  constructor
  · rintro ⟨C,h⟩
    simp [scopedTermCertificate, Semiformula.Evalb] at h
    exact scopedTermRows_sound C n (fun q hq => h.2 q (lt_of_mem hq) hq) t h.1
  · intro ht
    let P := fun q : V => q ≤ t ∧ IsSemiterm ℒₒᵣ n q
    have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
    obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨t+1, by
      intro q hq; exact lt_succ_iff_le.mpr hq.1⟩).exists
    refine ⟨C,?_⟩
    simp [scopedTermCertificate, Semiformula.Evalb]
    refine ⟨(hC t).mpr ⟨le_rfl,ht⟩,fun q _ hq => ?_⟩
    obtain ⟨hl,hp⟩ := (hC q).mp hq
    apply (scopeTermRow_eval _ _ _).mpr
    rcases hp.case with (⟨z,hz,rfl⟩ | ⟨z,rfl⟩ | ⟨k,f,v,hf,hv,rfl⟩)
    · exact Or.inl ⟨z,by simp,rfl,hz⟩
    · exact Or.inr <| Or.inl ⟨z,by simp,rfl⟩
    · have hk : k = 0 ∨ k = 2 := by
        rcases isFunc_iff_LOR.mp hf with (⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩)
        · exact Or.inl h
        · exact Or.inl h
        · exact Or.inr h
        · exact Or.inr h
      rcases hk with rfl | rfl
      · have hv' := len_zero_iff_eq_nil.mp hv.isUTerm.lh.symm
        subst v
        exact Or.inr <| Or.inr <| Or.inl ⟨f,by simp,rfl,(fun_zero _).mp hf⟩
      · obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.isUTerm.lh.symm
        have fa : IsSemiterm ℒₒᵣ n a := by simpa using hv.nth (show (0 : V) < 2 by simp)
        have fb : IsSemiterm ℒₒᵣ n b := by simpa using hv.nth (show (1 : V) < 2 by simp)
        have ha : a < ^func (2:V) f ?[a,b] := (lt_adjoin a ?[b]).trans (terms_lt_qqFunc _ _ _)
        have hb : b < ^func (2:V) f ?[a,b] :=
          (lt_adjoin b 0).trans ((lt_adjoin' a ?[b]).trans (terms_lt_qqFunc _ _ _))
        exact Or.inr <| Or.inr <| Or.inr
          ⟨f,by simp,?[a,b],by simp,a,by simp,?[b],by simp,b,by simp,rfl,
           (fun_two _).mp hf,rfl,rfl,(hC a).mpr ⟨ha.le.trans hl,fa⟩,(hC b).mpr ⟨hb.le.trans hl,fb⟩⟩
#print axioms scopedTermCertificate_iff
end
end TruthLib.RigidityFullReflection
