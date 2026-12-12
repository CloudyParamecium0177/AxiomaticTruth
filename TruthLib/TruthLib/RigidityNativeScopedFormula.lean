import TruthLib.RigidityNativeScopedTerm
import TruthLib.RigidityNegationCertificate

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

attribute [local irreducible] scopedTermCertificate

def scopedFormulaRow : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C B n p.
    (∃ r < p, ∃ v < p, ∃ a < v, ∃ d < v, ∃ b < d,
     (!qqRelDef p 2 r v ∨ !qqNRelDef p 2 r v) ∧ (r = 0 ∨ r = 1) ∧
      !adjoinDef v a d ∧ !adjoinDef d b 0 ∧
      ∃ X < B, ∃ Y < B, !scopedTermCertificate X n a ∧ !scopedTermCertificate Y n b) ∨
    !qqVerumDef p ∨ !qqFalsumDef p ∨
    (∃ a < p, ∃ b < p, (!qqAndDef p a b ∨ !qqOrDef p a b) ∧ :⟪a,n⟫:∈ C ∧ :⟪b,n⟫:∈ C) ∨
    (∃ a < p, (!qqAllDef p a ∨ !qqExsDef p a) ∧ :⟪a,n+1⟫:∈ C)”

attribute [local irreducible] scopedFormulaRow

def scopedFormulaCertificate : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “C B n p. :⟪p,n⟫:∈ C ∧ ∀ i < C, i ∈ C →
    ∃ q <⁺ i, ∃ m <⁺ i, !pairDef i q m ∧ !scopedFormulaRow C B m q”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem rel_two (r : V) : (ℒₒᵣ).IsRel (2 : V) r ↔ (r = 0 ∨ r = 1) := by
  rw [isRel_iff_LOR]
  simp [show (⌜(Language.Eq.eq : (ℒₒᵣ).Rel 2)⌝ : V) = 0 by change (((0 : ℕ) : V) = _); simp,
    show (⌜(Language.LT.lt : (ℒₒᵣ).Rel 2)⌝ : V) = 1 by change (((1 : ℕ) : V) = _); simp]

private theorem scopeFormulaRow_eval (C B n p : V) :
    (V ⊧/![C,B,n,p] scopedFormulaRow.val) ↔
    (∃ r < p, ∃ v < p, ∃ a < v, ∃ d < v, ∃ b < d,
     (p = ^rel 2 r v ∨ p = ^nrel 2 r v) ∧ (r = 0 ∨ r = 1) ∧
       v = a ∷ d ∧ d = b ∷ 0 ∧ ∃ X < B, ∃ Y < B,
        (V ⊧/![X,n,a] scopedTermCertificate.val) ∧ (V ⊧/![Y,n,b] scopedTermCertificate.val)) ∨
    p = ^⊤ ∨ p = ^⊥ ∨
    (∃ a < p, ∃ b < p, (p = a ^⋏ b ∨ p = a ^⋎ b) ∧ ⟪a,n⟫ ∈ C ∧ ⟪b,n⟫ ∈ C) ∨
    (∃ a < p, (p = ^∀ a ∨ p = ^∃ a) ∧ ⟪a,n+1⟫ ∈ C) := by
  have num0 (v : Fin 0 → V) (x : Empty → V) : FirstOrder.Semiterm.val v x (Semiterm.Operator.numeral ℒₒᵣ 0).term = 0 := by rfl
  have num1 (v : Fin 0 → V) (x : Empty → V) : FirstOrder.Semiterm.val v x (Semiterm.Operator.numeral ℒₒᵣ 1).term = 1 := by rfl
  have num2 (v : Fin 0 → V) (x : Empty → V) : FirstOrder.Semiterm.val v x (Semiterm.Operator.numeral ℒₒᵣ 2).term = 2 := by
    change (1 : V) + 1 = 2
    exact one_add_one_eq_two
  simp [scopedFormulaRow,Semiformula.Evalb,Semiterm.Operator.val,Semiterm.Operator.Add.term_eq,FirstOrder.Semiterm.val_func,num0,num1,num2,
    Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]

theorem scopedFormulaRows_sound (C B : V)
    (hC : ∀ p n : V, ⟪p,n⟫ ∈ C → V ⊧/![C,B,n,p] scopedFormulaRow.val) :
    ∀ p n : V, ⟪p,n⟫ ∈ C → IsSemiformula ℒₒᵣ n p := by
  intro p
  induction p using ISigma1.pi1_order_induction
  · definability
  case ind p ih =>
    intro n hpn
    rcases (scopeFormulaRow_eval _ _ _ _).mp (hC _ _ hpn) with
      (⟨r,_,v,_,a,_,d,_,b,_,h,hr,rfl,rfl,X,_,Y,_,hX,hY⟩ | rfl | rfl |
        ⟨a,ha,b,hb,h,ea,eb⟩ | ⟨a,ha,h,ea⟩)
    · have sa := (scopedTermCertificate_iff _ _).mp ⟨X,hX⟩
      have sb := (scopedTermCertificate_iff _ _).mp ⟨Y,hY⟩
      have hvec : IsSemitermVec ℒₒᵣ (2 : V) n ?[a,b] := by simp [sa,sb]
      rcases h with rfl | rfl
      · exact IsSemiformula.rel.mpr ⟨(rel_two _).mpr hr,hvec⟩
      · exact IsSemiformula.nrel.mpr ⟨(rel_two _).mpr hr,hvec⟩
    · simp
    · simp
    · rcases h with rfl | rfl
      · exact IsSemiformula.and.mpr ⟨ih _ ha _ ea,ih _ hb _ eb⟩
      · exact IsSemiformula.or.mpr ⟨ih _ ha _ ea,ih _ hb _ eb⟩
    · rcases h with rfl | rfl
      · exact IsSemiformula.all.mpr (ih _ ha _ ea)
      · exact IsSemiformula.exs.mpr (ih _ ha _ ea)

theorem scopedFormulaCertificate_eval (C B n p : V) :
    (V ⊧/![C,B,n,p] scopedFormulaCertificate.val) ↔
      ⟪p,n⟫ ∈ C ∧ (∀ q m : V, ⟪q,m⟫ ∈ C → V ⊧/![C,B,m,q] scopedFormulaRow.val) ∧
      (∀ i ∈ C, ∃ q m : V, i = ⟪q,m⟫) := by
  simp [scopedFormulaCertificate,Semiformula.Evalb,Matrix.comp_vecCons',Matrix.constant_eq_singleton,Function.comp_def]
  intro _
  constructor
  · intro hr
    refine ⟨fun q m h => ?_,fun i hi => ?_⟩
    · obtain ⟨a,_,j,_,he,hh⟩ := hr _ (lt_of_mem h) h
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp he
      exact hh
    · obtain ⟨q,_,m,_,he,_⟩ := hr _ (lt_of_mem hi) hi
      exact ⟨q,m,he⟩
  · rintro ⟨hr,hm⟩ i _ hi
    obtain ⟨q,m,rfl⟩ := hm i hi
    exact ⟨q,by simp,m,by simp,rfl,hr _ _ hi⟩

attribute [local irreducible] isSemiterm

noncomputable def scopedTermsBoundDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “N n B. ∀ t < N, !(isSemiterm ℒₒᵣ).pi n t → ∃ C < B, !scopedTermCertificate C n t”

private theorem scopedTermsBound_eval (N n B : V) :
    (V ⊧/![N,n,B] scopedTermsBoundDef.val) ↔
      ∀ t < N, IsSemiterm ℒₒᵣ n t → ∃ C < B, V ⊧/![C,n,t] scopedTermCertificate.val := by
  simp [scopedTermsBoundDef,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]

noncomputable def scopedTermBoundRowDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “n t B. !(isSemiterm ℒₒᵣ).pi n t → ∃ C < B, !scopedTermCertificate C n t”

private theorem scopedTermBoundRow_eval (n t B : V) :
    (V ⊧/![n,t,B] scopedTermBoundRowDef.val) ↔
      (IsSemiterm ℒₒᵣ n t → ∃ C < B, V ⊧/![C,n,t] scopedTermCertificate.val) := by
  simp [scopedTermBoundRowDef,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]

private theorem scopedTermsBound_exists (M : V) :
    ∃ B : V, ∀ n < M, ∀ t < M, IsSemiterm ℒₒᵣ n t →
      ∃ C < B, V ⊧/![C,n,t] scopedTermCertificate.val := by
  let R := fun n B : V => ∀ t < M, IsSemiterm ℒₒᵣ n t →
    ∃ C < B, V ⊧/![C,n,t] scopedTermCertificate.val
  have hR₀ : 𝚺ᴬ₁-Relation₃[V] (fun (M n B : V) => ∀ t < M,
      IsSemiterm ℒₒᵣ n t → ∃ C < B, V ⊧/![C,n,t] scopedTermCertificate.val)
      via scopedTermsBoundDef := .mk fun q => by
    simpa only [← Matrix.fun_eq_vec_three q] using scopedTermsBound_eval (q 0) (q 1) (q 2)
  have hR₁ : 𝚺ᴬ₁.DefinableRel₃ (fun (M n B : V) => ∀ t < M,
      IsSemiterm ℒₒᵣ n t → ∃ C < B, V ⊧/![C,n,t] scopedTermCertificate.val) := hR₀.to_definable
  have hR : 𝚺ᴬ₁.DefinableRel R := hR₁.comp (f₁ := fun _ => M) (by definability)
      (f₂ := fun q => q 0) (by definability) (f₃ := fun q => q 1) (by definability)
  obtain ⟨B,hB⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR M (fun n _ => by
    let S := fun t D : V => IsSemiterm ℒₒᵣ n t → ∃ C < D,
      V ⊧/![C,n,t] scopedTermCertificate.val
    have hS₀ : 𝚺ᴬ₁-Relation₃[V] (fun (n t D : V) => IsSemiterm ℒₒᵣ n t →
        ∃ C < D, V ⊧/![C,n,t] scopedTermCertificate.val) via scopedTermBoundRowDef := .mk fun q => by
      simpa only [← Matrix.fun_eq_vec_three q] using scopedTermBoundRow_eval (q 0) (q 1) (q 2)
    have hS₁ : 𝚺ᴬ₁.DefinableRel₃ (fun (n t D : V) => IsSemiterm ℒₒᵣ n t →
        ∃ C < D, V ⊧/![C,n,t] scopedTermCertificate.val) := hS₀.to_definable
    have hS : 𝚺ᴬ₁.DefinableRel S := hS₁.comp (f₁ := fun _ => n) (by definability)
      (f₂ := fun q => q 0) (by definability) (f₃ := fun q => q 1) (by definability)
    obtain ⟨D,hD⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hS M (fun t _ => by
      by_cases ht : IsSemiterm ℒₒᵣ n t
      · obtain ⟨C,hC⟩ := (scopedTermCertificate_iff _ _).mpr ht
        exact ⟨C+1,fun _ => ⟨C,lt_add_one _,hC⟩⟩
      · exact ⟨0,fun h => (ht h).elim⟩)
    refine ⟨D,fun t ht hl => ?_⟩
    obtain ⟨d,hd,h⟩ := hD t ht
    obtain ⟨C,hC,hh⟩ := h hl
    exact ⟨C,hC.trans hd,hh⟩)
  refine ⟨B,fun n hn t ht h => ?_⟩
  obtain ⟨D,hD,e⟩ := hB n hn
  obtain ⟨C,hC,hh⟩ := e t ht h
  exact ⟨C,hC.trans hD,hh⟩

private theorem scopedAtomInRow (C B m w t r : V)
    (hm : m < w) (ht : t < w)
    (hBound : ∀ n < w, ∀ x < w, IsSemiterm ℒₒᵣ n x →
      ∃ D < B, V ⊧/![D,n,x] scopedTermCertificate.val)
    (hrel : (ℒₒᵣ).IsRel (2 : V) r) (v : V) (hv : IsSemitermVec ℒₒᵣ (2 : V) m v)
    (he : t = ^rel 2 r v ∨ t = ^nrel 2 r v) :
    V ⊧/![C,B,m,t] scopedFormulaRow.val := by
  have hr : r < t := by rcases he with rfl | rfl <;> simp
  have hvec : v < t := by rcases he with rfl | rfl <;> simp
  obtain ⟨a,b,rfl⟩ := eq_doubleton_of_len_eq_two.mp hv.isUTerm.lh.symm
  have sa : IsSemiterm ℒₒᵣ m a := by simpa using hv.nth (show (0 : V) < 2 by simp)
  have sb : IsSemiterm ℒₒᵣ m b := by simpa using hv.nth (show (1 : V) < 2 by simp)
  have aa : a < (?[a,b] : V) := by simp
  have bb : b < (?[b] : V) := by simp
  have dd : (?[b] : V) < ?[a,b] := by simp
  obtain ⟨X,hX,hx⟩ := hBound m hm a (aa.trans (hvec.trans ht)) sa
  obtain ⟨Y,hY,hy⟩ := hBound m hm b (bb.trans (dd.trans (hvec.trans ht))) sb
  exact (scopeFormulaRow_eval _ _ _ _).mpr (Or.inl
    ⟨r,hr,?[a,b],hvec,a,aa,?[b],dd,b,bb,he,(rel_two _).mp hrel,rfl,rfl,X,hX,Y,hY,hx,hy⟩)

theorem scopedFormulaCertificate_iff (n p : V) :
    (∃ C B : V, V ⊧/![C,B,n,p] scopedFormulaCertificate.val) ↔ IsSemiformula ℒₒᵣ n p := by
  constructor
  · rintro ⟨C,B,h⟩
    obtain ⟨hm,hr,_⟩ := (scopedFormulaCertificate_eval _ _ _ _).mp h
    exact scopedFormulaRows_sound C B hr p n hm
  · intro hp
    let N := n+p
    obtain ⟨B,hB⟩ := scopedTermsBound_exists (N+1)
    let P := fun i : V => ∃ q m : V, m+q ≤ N ∧ IsSemiformula ℒₒᵣ m q ∧ i = ⟪q,m⟫
    have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
    obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨⟪N,N⟫ + 1,by
      rintro i ⟨q,m,hN,_,rfl⟩
      have hq : q ≤ N := (le_add_self).trans hN
      have hm : m ≤ N := (le_self_add).trans hN
      exact lt_succ_iff_le.mpr (pair_le_pair hq hm)⟩).exists
    have enter (q m : V) (h : m + q ≤ N) (hl : IsSemiformula ℒₒᵣ m q) : ⟪q,m⟫ ∈ C :=
      (hC _).mpr ⟨q,m,h,hl,rfl⟩
    refine ⟨C,B,(scopedFormulaCertificate_eval _ _ _ _).mpr ⟨enter p n le_rfl hp,?_,?_⟩⟩
    · intro q m hm
      obtain ⟨q',m',hN,hf,he⟩ := (hC _).mp hm
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp he
      have hq : q < N+1 := lt_succ_iff_le.mpr ((le_add_self).trans hN)
      have hm' : m < N+1 := lt_succ_iff_le.mpr ((le_self_add).trans hN)
      rcases IsSemiformula.case_iff.mp hf with
        (⟨k,r,v,hr,hv,rfl⟩ | ⟨k,r,v,hr,hv,rfl⟩ | rfl | rfl |
          ⟨a,b,fa,fb,rfl⟩ | ⟨a,b,fa,fb,rfl⟩ | ⟨a,fa,rfl⟩ | ⟨a,fa,rfl⟩)
      · have hk : k = 2 := by rcases isRel_iff_LOR.mp hr with h | h <;> exact h.1
        subst k
        exact scopedAtomInRow C B m (N+1) _ _ hm' hq hB hr v hv (Or.inl rfl)
      · have hk : k = 2 := by rcases isRel_iff_LOR.mp hr with h | h <;> exact h.1
        subst k
        exact scopedAtomInRow C B m (N+1) _ _ hm' hq hB hr v hv (Or.inr rfl)
      · exact (scopeFormulaRow_eval _ _ _ _).mpr (Or.inr (Or.inl rfl))
      · exact (scopeFormulaRow_eval _ _ _ _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      · have ha : a < a ^⋏ b := by simp
        have hb : b < a ^⋏ b := by simp
        exact (scopeFormulaRow_eval _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨a,ha,b,hb,Or.inl rfl,enter a m ((add_le_add_right ha.le m).trans hN) fa,
            enter b m ((add_le_add_right hb.le m).trans hN) fb⟩))))
      · have ha : a < a ^⋎ b := by simp
        have hb : b < a ^⋎ b := by simp
        exact (scopeFormulaRow_eval _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨a,ha,b,hb,Or.inr rfl,enter a m ((add_le_add_right ha.le m).trans hN) fa,
            enter b m ((add_le_add_right hb.le m).trans hN) fb⟩))))
      · have ha : a < ^∀ a := by simp
        have hh : m+1+a ≤ N := by calc m+1+a = m+(a+1) := by rw [add_assoc,add_comm (1 : V) a]
                                   _ ≤ N := (add_le_add_right (lt_iff_succ_le.mp ha) m).trans hN
        exact (scopeFormulaRow_eval _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨a,ha,Or.inl rfl,enter a (m+1) hh fa⟩))))
      · have ha : a < ^∃ a := by simp
        have hh : m+1+a ≤ N := by calc m+1+a = m+(a+1) := by rw [add_assoc,add_comm (1 : V) a]
                                   _ ≤ N := (add_le_add_right (lt_iff_succ_le.mp ha) m).trans hN
        exact (scopeFormulaRow_eval _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨a,ha,Or.inr rfl,enter a (m+1) hh fa⟩))))
    · intro i hi
      obtain ⟨q,m,_,_,h⟩ := (hC _).mp hi
      exact ⟨q,m,h⟩

#print axioms scopedFormulaCertificate_iff

end
end TruthLib.RigidityFullReflection
