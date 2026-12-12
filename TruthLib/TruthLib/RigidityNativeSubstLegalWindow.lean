import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions

/-! The actual native formula-substitution construction already provides a
finite locally closed computation window. There is no replacement operation
or external induction on internally coded syntax. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable abbrev nativeSubstConstruction :=
  Substs.construction (V := V) ℒₒᵣ

theorem nativeSubstWindow (w p : V) (hp : IsUFormula ℒₒᵣ p) :
    ∃ S : V, ⟪w,p,subst ℒₒᵣ w p⟫ ∈ S ∧ ∀ i ∈ S,
      (nativeSubstConstruction (V := V)).Phi ℒₒᵣ {j : V | j ∈ S} i := by
  let c := nativeSubstConstruction (V := V)
  let f := c.construction ℒₒᵣ
  have hg := c.result_prop w hp
  change f.Fixpoint ![] ⟪w,p,subst ℒₒᵣ w p⟫ at hg
  obtain ⟨s,hs⟩ := (f.fixpoint_iff_succ (v := ![])).mp hg
  refine ⟨f.limSeq ![] (s+1),hs,?_⟩
  intro i hi
  have hrow := (f.mem_limSeq_succ_iff (v := ![])).mp hi |>.2
  exact f.monotone (fun j hj => f.limSeq_cumulative (v := ![]) (by simp) hj) hrow

private theorem nativeTripleBounds (a b c : V) :
    a ≤ ⟪a,b,c⟫ ∧ b ≤ ⟪a,b,c⟫ ∧ c ≤ ⟪a,b,c⟫ :=
  ⟨le_pair_left _ _,(le_pair_left _ _).trans (le_pair_right _ _),
    (le_pair_right _ _).trans (le_pair_right _ _)⟩

theorem nativeQVec_legal (w : V) (hw : IsUTermVec ℒₒᵣ (len w) w) :
    IsUTermVec ℒₒᵣ (len (qVec ℒₒᵣ w)) (qVec ℒₒᵣ w) := by
  rw [len_qVec hw]
  exact hw.isSemitermVec.qVec.isUTerm

theorem nativeSubstLegalWindow (w p : V) (hp : IsUFormula ℒₒᵣ p)
    (hw : IsUTermVec ℒₒᵣ (len w) w) :
    ∃ S : V, ⟪w,p,subst ℒₒᵣ w p⟫ ∈ S ∧
      (∀ i ∈ S, (nativeSubstConstruction (V := V)).Phi ℒₒᵣ {j : V | j ∈ S} i) ∧
      ∀ i ∈ S, ∃ v a y, i = ⟪v,a,y⟫ ∧ IsUTermVec ℒₒᵣ (len v) v := by
  obtain ⟨S,hs,hS⟩ := nativeSubstWindow w p hp
  let P := fun i : V => i ∈ S ∧ ∃ v ≤ i, ∃ a ≤ i, ∃ y ≤ i,
    i = ⟪v,a,y⟫ ∧ IsUTermVec ℒₒᵣ (len v) v
  have hP : 𝚺ᴬ₁.DefinablePred P := by unfold P; definability
  obtain ⟨R,hR⟩ := (finite_comprehension₁! hP (Γ := 𝚺) ⟨S, by
    intro i hi
    exact lt_of_mem hi.1⟩).exists
  have enters (v a y : V) (hv : IsUTermVec ℒₒᵣ (len v) v) (h : ⟪v,a,y⟫ ∈ S) :
      ⟪v,a,y⟫ ∈ R := by
    obtain ⟨h₁,h₂,h₃⟩ := nativeTripleBounds v a y
    exact (hR _).mpr ⟨h,v,h₁,a,h₂,y,h₃,rfl,hv⟩
  refine ⟨R,enters _ _ _ hw hs,?_,?_⟩
  · intro i hi
    obtain ⟨hiS,v,_,a,_,y,_,rfl,hv⟩ := (hR _).mp hi
    obtain ⟨v',a',y',e,ha,hd⟩ := hS _ hiS
    obtain ⟨ev,eq⟩ := pair_ext_iff.mp e
    obtain ⟨ea,ey⟩ := pair_ext_iff.mp eq
    subst v'
    subst a'
    subst y'
    refine ⟨v,a,y,rfl,ha,?_⟩
    rcases hd with (h | h | h | h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr <| Or.inl h
    · exact Or.inr <| Or.inr <| Or.inl h
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inl h
    · obtain ⟨l,r,u,t,hl,hr,e₁,e₂⟩ := h
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨l,r,u,t,enters _ _ _ hv hl,enters _ _ _ hv hr,e₁,e₂⟩
    · obtain ⟨l,r,u,t,hl,hr,e₁,e₂⟩ := h
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨l,r,u,t,enters _ _ _ hv hl,enters _ _ _ hv hr,e₁,e₂⟩
    · obtain ⟨l,s,⟨hs,h₁⟩,e₁,e₂⟩ := h
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
        ⟨l,s,⟨hs,fun i hi => enters _ _ _ (nativeQVec_legal v hv) (h₁ i hi)⟩,e₁,e₂⟩
    · obtain ⟨l,s,⟨hs,h₁⟩,e₁,e₂⟩ := h
      exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨l,s,⟨hs,fun i hi => enters _ _ _ (nativeQVec_legal v hv) (h₁ i hi)⟩,e₁,e₂⟩
  · intro i hi
    obtain ⟨_,v,_,a,_,y,_,e,h⟩ := (hR i).mp hi
    exact ⟨v,a,y,e,h⟩

#print axioms nativeSubstWindow
#print axioms nativeSubstLegalWindow
end
end TruthLib.RigidityFullReflection
