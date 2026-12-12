import PropSnd.NumeralRule.PositiveHistoryDescentRead

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
open Code WitnessVectorBase
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
open private unaryDx from PropSnd.NumeralRule.PositiveHistorySourceAtom
open private directUnary from PropSnd.NumeralRule.PositiveHistoryDescentRead
set_option maxHeartbeats 550000

set_option linter.unusedSimpArgs false in
theorem descentMatrix_read {U : V → Prop} (cl : Clauses U) (θ : ThetaInduction U) (K i m u : V)
    (hM : Only 0 m) :
    U (replace 1 (num u) (descentMatrix K i m)) ↔
      ∃ a m', u = ⟪a,m'⟫ ∧ BadRank U K i (replace 0 (num a) m) m' := by
  let cs := Dof_clauses ((wclauses_num_iff U).mpr cl)
  rw [←unaryDx cl θ 1 _ 0 u (descentMatrix_only K i m hM)]
  simp only [descentMatrix,Dx_exQ cs,Dx_and cs,Dx_neg cs,descentGuard_dx cs,descentTerminal_dx cs,
    directUnary cl θ 0 m _ hM,descentQuery_dx cl θ]
  have e01 : (0:V) ≠ 1 := by exact_mod_cast (by decide : (0:ℕ)≠1)
  have e02 : (0:V) ≠ 2 := by exact_mod_cast (by decide : (0:ℕ)≠2)
  have e03 : (0:V) ≠ 3 := by exact_mod_cast (by decide : (0:ℕ)≠3)
  have e12 : (1:V) ≠ 2 := by exact_mod_cast (by decide : (1:ℕ)≠2)
  have e13 : (1:V) ≠ 3 := by exact_mod_cast (by decide : (1:ℕ)≠3)
  have e23 : (2:V) ≠ 3 := by exact_mod_cast (by decide : (2:ℕ)≠3)
  simp only [lookupE_concat,if_true,if_neg e01,if_neg e02,if_neg e03,if_neg e12,
    if_neg e13,if_neg e23,if_neg e01.symm,if_neg e02.symm,if_neg e03.symm,
    if_neg e12.symm,if_neg e13.symm,if_neg e23.symm]
  constructor
  · rintro ⟨a,m',w',⟨hu,hw'⟩,no,⟨sw,hm',pr⟩,prem⟩
    subst w'
    exact ⟨a,m',hu,sw,no,hm',prem,pr⟩
  · rintro ⟨a,m',hu,sw,no,hm',prem,pr⟩
    exact ⟨a,m',replace 0 (num a) m,⟨hu,rfl⟩,no,⟨sw,hm',pr⟩,prem⟩


private theorem descMatrixOnly_of_sent {m : V} (hm : Sent (allQ 0 m)) : Only 0 m := by
  intro y r hy
  have z := hm y r
  rw [sub_allQ,if_neg hy.symm] at z
  exact (PropSnd.Hilbert.allQ_inj z).2

theorem descentRequest_true {U : V → Prop} (ct : (expanded U).toStruc ⊧* CT0)
    (cl : Clauses U) (θ : ThetaInduction U) (K i w m : V)
    (hk : ∀ r < len K, Sent (nth K r) ∧ U (nth K r))
    (bad : BadRank U K (i+1) w m) :
    Sent (exQ 1 (descentMatrix K i m)) ∧ U (exQ 1 (descentMatrix K i m)) := by
  have hM := descMatrixOnly_of_sent bad.2.2.1
  have legal := descentRequest_sent K i m hM
  obtain ⟨a,m',new⟩ := badRank_step ct cl K i w m hk bad
  refine ⟨legal,(((wclauses_num_iff U).mpr cl).truth_exQ witnessClass_num legal).mpr ?_⟩
  exact ⟨num ⟪a,m'⟫,⟨⟪a,m'⟫,rfl⟩,(descentMatrix_read cl θ _ _ _ _ hM).mpr ⟨a,m',rfl,new⟩⟩

theorem descentRequest_numeral_payload {U : V → Prop}
    (cl : Clauses U) (θ : ThetaInduction U) (K i w m u : V) (bad : BadRank U K (i+1) w m)
    (trueBody : U (replace 1 (num u) (descentMatrix K i m))) :
    BadRank U K i (replace 0 (num (π₁ u)) m) (π₂ u) := by
  obtain ⟨a,m',hu,new⟩ := (descentMatrix_read cl θ K i m u (descMatrixOnly_of_sent bad.2.2.1)).mp trueBody
  subst u
  simpa only [pi₁_pair,pi₂_pair] using new

end PropSnd.NumeralRule.PositiveHistory
