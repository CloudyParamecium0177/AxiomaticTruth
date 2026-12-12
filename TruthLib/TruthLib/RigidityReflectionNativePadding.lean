import TruthLib.RigidityReflectionCoherentNumbering

namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def nativePaddingOneAnd : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “y v. ∃ top < y, !qqVerumDef top ∧ !qqAndDef y top v”

def nativePaddingRow : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “C x y. (x = 0 ∧ !qqVerumDef y) ∨
    (∃ i < x, x = i+1 ∧ ∃ v < C, :⟪i,v⟫:∈ C ∧ !nativePaddingOneAnd y v)”

attribute [local irreducible] nativePaddingRow
def nativePaddingCertificate : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “C x y. :⟪x,y⟫:∈ C ∧
    ∀ r < C, r ∈ C → ∃ i <⁺ r, ∃ j <⁺ r, !pairDef r i j ∧ !nativePaddingRow C i j”

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem nativePaddingOneAnd_eval (y v : V) :
    (V ⊧/![y,v] nativePaddingOneAnd.val) ↔ y = (^⊤ : V) ^⋏ v := by
  simp [nativePaddingOneAnd,Semiformula.Evalb]
  intro h
  subst y
  exact lt_K!_left _ _

theorem nativePaddingRow_eval (C x y : V) :
    (V ⊧/![C,x,y] nativePaddingRow.val) ↔
      (x = 0 ∧ y = ^⊤) ∨
      (∃ i < x, x = i+1 ∧ ∃ v < C, ⟪i,v⟫ ∈ C ∧ y = (^⊤ : V) ^⋏ v) := by
  simp [nativePaddingRow,Semiformula.Evalb,nativePaddingOneAnd_eval,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def,Matrix.empty_eq]

theorem nativePaddingCertificate_eval (C x y : V) :
    (V ⊧/![C,x,y] nativePaddingCertificate.val) ↔
    ⟪x,y⟫ ∈ C ∧ (∀ i j : V, ⟪i,j⟫ ∈ C → V ⊧/![C,i,j] nativePaddingRow.val) ∧
    (∀ r ∈ C, ∃ i j : V, r = ⟪i,j⟫) := by
  simp [nativePaddingCertificate, Semiformula.Evalb]
  intro _
  constructor
  · intro hr
    refine ⟨fun i j h => ?_,fun r h => ?_⟩
    · obtain ⟨a,_,b,_,e,h⟩ := hr _ (lt_of_mem h) h
      obtain ⟨rfl,rfl⟩ := pair_ext_iff.mp e
      simpa [Matrix.comp_vecCons', Matrix.constant_eq_singleton, Function.comp_def] using h
    · obtain ⟨a,_,b,_,e,_⟩ := hr r (lt_of_mem h) h
      exact ⟨a,b,e⟩
  · rintro ⟨hr,hm⟩ r _ h
    obtain ⟨a,b,rfl⟩ := hm r h
    exact ⟨a,by simp,b,by simp,rfl,
      by simpa [Matrix.comp_vecCons', Matrix.constant_eq_singleton, Function.comp_def] using hr a b h⟩

theorem nativePaddingRows_sound (C : V)
    (hr : ∀ i j : V, ⟪i,j⟫ ∈ C → V ⊧/![C,i,j] nativePaddingRow.val) :
    ∀ x y : V, ⟪x,y⟫ ∈ C → y = qqVerums x := by
  intro x
  induction x using ISigma1.pi1_succ_induction
  · definability
  case zero =>
    intro y hy
    simpa [nativePaddingRow_eval] using hr 0 y hy
  case succ x ih =>
    intro y hy
    have r := (nativePaddingRow_eval C (x+1) y).mp (hr _ _ hy)
    rcases r with (⟨r,_⟩ | ⟨i,_,r,v,_,hv,e⟩)
    · simp at r
    · have eq : i = x := (add_right_cancel r).symm
      subst i
      rw [e, ih _ hv, qqVerums_succ]

theorem nativePaddingCertificate_complete (x : V) :
    ∃ C : V, V ⊧/![C,x,qqVerums x] nativePaddingCertificate.val := by
  let R := fun i a : V => a = ⟪i,qqVerums i⟫
  have hR : 𝚺ᴬ₁.DefinableRel R := by unfold R; definability
  obtain ⟨B,hB⟩ := CollectionOnPrenexHierarchy.collection_of_definable (Γ := 𝚺) hR
    (x+1) (fun _ _ => ⟨_,rfl⟩)
  let P := fun y : V => ∃ i ≤ x, y = ⟪i,qqVerums i⟫
  have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
  obtain ⟨C,hC⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨B, by
    rintro i ⟨a,ha,rfl⟩
    obtain ⟨j,hj,h⟩ := hB a (lt_succ_iff_le.mpr ha)
    exact h ▸ hj⟩).exists
  have enters (i : V) (hi : i ≤ x) : ⟪i,qqVerums i⟫ ∈ C :=
    (hC _).mpr ⟨i,hi,rfl⟩
  refine ⟨C,(nativePaddingCertificate_eval _ _ _).mpr ⟨enters _ le_rfl,?_,?_⟩⟩
  · intro a y h
    obtain ⟨i,hi,e⟩ := (hC _).mp h
    obtain ⟨ea,ey⟩ := pair_ext_iff.mp e
    subst a
    subst y
    apply (nativePaddingRow_eval _ _ _).mpr
    rcases zero_or_succ i with (rfl | ⟨i,rfl⟩)
    · exact Or.inl ⟨rfl,qqVerums_zero⟩
    · have hm := enters i ((lt_add_one i).le.trans hi)
      exact Or.inr ⟨i,lt_add_one i,rfl,qqVerums i,
        (le_pair_right i _).trans_lt (lt_of_mem hm),hm,qqVerums_succ _⟩

  · intro r hr
    obtain ⟨i,_,e⟩ := (hC r).mp hr
    exact ⟨i,qqVerums i,e⟩

theorem nativePaddingCertificate_iff (x y : V) :
    (∃ C : V, V ⊧/![C,x,y] nativePaddingCertificate.val) ↔ y = qqVerums x := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨hm,hr,_⟩ := (nativePaddingCertificate_eval _ _ _).mp hC
    exact nativePaddingRows_sound C hr x y hm
  · rintro rfl
    exact nativePaddingCertificate_complete x


namespace NativePAInstanceCheck
variable (A : NativePAInstanceCheck)

attribute [local irreducible] nativePaddingCertificate specifiedStageAxWitness

noncomputable def paddedAxiomRow : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “C x. ∃ b < x, ∃ p < x, ∃ v < x, !qqAndDef x p v ∧
      !nativePaddingCertificate C b v ∧ !(specifiedStageAxWitness A).val b p”

private theorem paddedAxiomRow_eval (C x : V) :
    (V ⊧/![C,x] (paddedAxiomRow A).val) ↔
    ∃ b < x, ∃ p < x, ∃ v < x, x = p ^⋏ v ∧
      (V ⊧/![C,b,v] nativePaddingCertificate.val) ∧
      V ⊧/![b,p] (specifiedStageAxWitness A).val := by
  simp [paddedAxiomRow,Semiformula.Evalb,Matrix.comp_vecCons',
    Matrix.constant_eq_singleton,Function.comp_def]

theorem paddedAxiomRow_exact (x : V) :
    (∃ C : V, V ⊧/![C,x] (paddedAxiomRow A).val) ↔ IsSpecifiedStageAxiom A x := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨b,_,p,_,v,_,e,hc,hw⟩ := (paddedAxiomRow_eval A _ _).mp h
    have hv := (nativePaddingCertificate_iff b v).mp ⟨C,hc⟩
    exact ⟨b,p,e.trans (congrArg (fun v' => p ^⋏ v') hv),hw⟩
  · rintro ⟨b,p,rfl,hw⟩
    obtain ⟨C,hc⟩ := nativePaddingCertificate_complete b
    exact ⟨C,(paddedAxiomRow_eval A _ _).mpr ⟨b,(le_qqVerums b).trans_lt (lt_K!_right _ _),
      p,lt_K!_left _ _,qqVerums b,lt_K!_right _ _,rfl,hc,hw⟩⟩

end NativePAInstanceCheck

#print axioms NativePAInstanceCheck.paddedAxiomRow_exact
#print axioms nativePaddingCertificate_iff
end TruthLib.RigidityFullReflection
