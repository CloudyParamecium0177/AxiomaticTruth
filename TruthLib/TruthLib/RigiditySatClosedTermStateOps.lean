import TruthLib.RigidityArithmeticUpperNormalizerTyping
import TruthLib.RigiditySatClosedTermMerge

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def closeTermsCandidate (k e c : M) : M :=
  ⟪π₁ c,closeMatrixTerms (len (π₁ c)+k) e (π₂ c)⟫

noncomputable def closeTermsState (k e c : M) : M :=
  ⟪closeTermsCandidate k e (π₁ c),closeTermsCandidate k e (π₂ c)⟫

theorem closeTermsCandidate_joinData {v w k e p q : M} (hc : ClosedTerms e)
    (hp : IsSemiformula ℒₒᵣ (len v+(k+len e)) p)
    (hq : IsSemiformula ℒₒᵣ (len w+(k+len e)) q) (d : Bool) :
    closeTermsCandidate k e (joinData d v w (k+len e) p q) =
      joinData d v w k (closeMatrixTerms (len v+k) e p) (closeMatrixTerms (len w+k) e q) := by
  have hᵥ : ∀ j < len v, ∃ t < len (schedule v w), slot (schedule v w).[t] = (0 : M)+j := by
    intro j hj
    obtain ⟨t,ht,he⟩ := (schedule_covers v w).1 j hj
    exact ⟨t,ht,by simp [he]⟩
  have hw : ∀ j < len w, ∃ t < len (schedule v w), slot (schedule v w).[t] = len v+j := by
    intro j hj
    obtain ⟨t,ht,he⟩ := (schedule_covers v w).2 j hj
    exact ⟨t,ht,by simp [he]⟩
  have hL := closeMatrixTerms_mergeChild (k:=k) (e:=e) hᵥ hc hp
  have hR := closeMatrixTerms_mergeChild (k:=k) (e:=e) hw hc hq
  rw [schedule_len] at hL hR
  have hl : IsSemiformula ℒₒᵣ (len v+len w+(k+len e)) (leftBody v w (k+len e) p) :=
    hp.subst (leftMatrix_slots v w (k+len e))
  have hr : IsSemiformula ℒₒᵣ (len v+len w+(k+len e)) (rightBody v w (k+len e) q) :=
    hq.subst (rightMatrix_slots v w (k+len e))
  have hL' : closeMatrixTerms (len v+len w+k) e (leftBody v w (k+len e) p) =
      leftBody v w k (closeMatrixTerms (len v+k) e p) := hL
  have hR' : closeMatrixTerms (len v+len w+k) e (rightBody v w (k+len e) q) =
      rightBody v w k (closeMatrixTerms (len w+k) e q) := hR
  cases d
  · simp only [closeTermsCandidate,joinData,pi₁_pair,pi₂_pair,mergeBody,Bool.false_eq_true,ite_false,tags_len,schedule_len]
    rw [show closeMatrixTerms (len v+len w+k) e (leftBody v w (k+len e) p ^⋎ rightBody v w (k+len e) q) =
        closeMatrixTerms (len v+len w+k) e (leftBody v w (k+len e) p) ^⋎
        closeMatrixTerms (len v+len w+k) e (rightBody v w (k+len e) q) from
          substs_or hl.isUFormula hr.isUFormula,hL',hR']
  · simp only [closeTermsCandidate,joinData,pi₁_pair,pi₂_pair,mergeBody,ite_true,tags_len,schedule_len]
    rw [show closeMatrixTerms (len v+len w+k) e (leftBody v w (k+len e) p ^⋏ rightBody v w (k+len e) q) =
        closeMatrixTerms (len v+len w+k) e (leftBody v w (k+len e) p) ^⋏
        closeMatrixTerms (len v+len w+k) e (rightBody v w (k+len e) q) from
          substs_and hl.isUFormula hr.isUFormula,hL',hR']

theorem closeTermsCandidate_dual {k e a : M} (hc : ClosedTerms e) (ha : View (k+len e) a) :
    closeTermsCandidate k e (dual a) = dual (closeTermsCandidate k e a) := by
  have h : IsSemiformula ℒₒᵣ (len (π₁ a)+k+len e) (π₂ a) := by
    rw [show len (π₁ a)+k+len e = k+len e+len (π₁ a) by ac_rfl]
    exact ha.2.2
  simp only [closeTermsCandidate,dual,dualData,pi₁_pair,pi₂_pair,flip_len]
  have eq : closeMatrixTerms (len (π₁ a)+k) e (neg ℒₒᵣ (π₂ a)) =
      neg ℒₒᵣ (closeMatrixTerms (len (π₁ a)+k) e (π₂ a)) :=
    substs_neg h (retainClosedVec_wf _ _ hc)
  rw [eq]

theorem closeTermsCandidate_prepend (b k e a : M) :
    closeTermsCandidate k e (prepend b a) = prepend b (closeTermsCandidate (k+1) e a) := by
  simp only [closeTermsCandidate,prepend,pi₁_pair,pi₂_pair,len_adjoin]
  rw [show len (π₁ a)+1+k = len (π₁ a)+(k+1) by ac_rfl]

theorem closeTermsCandidate_sigJoin {k e p q : M} (hc : ClosedTerms e) (hp : View (k+len e) p) (hq : View (k+len e) q) (d : Bool) :
    closeTermsCandidate k e (sigJoin d (k+len e) p q) =
      sigJoin d k (closeTermsCandidate k e p) (closeTermsCandidate k e q) := by
  have hp' : IsSemiformula ℒₒᵣ (len (π₁ p)+(k+len e)) (π₂ p) := by simpa only [add_comm] using hp.2.2
  have hq' : IsSemiformula ℒₒᵣ (len (π₁ q)+(k+len e)) (π₂ q) := by simpa only [add_comm] using hq.2.2
  simpa only [sigJoin,closeTermsCandidate,pi₁_pair,pi₂_pair] using closeTermsCandidate_joinData hc hp' hq' d

theorem closeTermsCandidate_piJoin {k e p q : M} (hc : ClosedTerms e) (hp : View (k+len e) p) (hq : View (k+len e) q) (d : Bool) :
    closeTermsCandidate k e (piJoin d (k+len e) p q) =
      piJoin d k (closeTermsCandidate k e p) (closeTermsCandidate k e q) := by
  simp only [piJoin]
  rw [closeTermsCandidate_dual hc (sigJoin_view _ (dual_view hp) (dual_view hq)),
    closeTermsCandidate_sigJoin hc (dual_view hp) (dual_view hq),
    closeTermsCandidate_dual hc hp,closeTermsCandidate_dual hc hq]

theorem closeTermsState_joins {k e p q : M} (hc : ClosedTerms e) (hp : StateView (k+len e) p)
    (hq : StateView (k+len e) q) (d : Bool) :
    closeTermsState k e (joins d (k+len e) p q) = joins d k (closeTermsState k e p) (closeTermsState k e q) := by
  simp only [closeTermsState,joins,pi₁_pair,pi₂_pair]
  rw [closeTermsCandidate_sigJoin hc hp.1 hq.1,closeTermsCandidate_piJoin hc hp.2.1 hq.2.1]

theorem closeTermsCandidate_canon {k e p : M} (hc : ClosedTerms e) (hp : View (k+len e) p) :
    closeTermsCandidate k e (canon (k+len e) p) = canon k (closeTermsCandidate k e p) := by
  have hp' : IsSemiformula ℒₒᵣ (len (π₁ p)+(k+len e)) (π₂ p) := by simpa only [add_comm] using hp.2.2
  have h := closeTermsCandidate_joinData (v:=dummy M) (p:=(^⊤ : M)) hc (by simp) hp' true
  simpa [canon,canonData,closeTermsCandidate,closeMatrixTerms,substs_verum] using h

theorem closeTermsState_bindPi {k e p : M} (hc : ClosedTerms e) (hp : StateView ((k+len e)+1) p) :
    closeTermsState k e (bindPi (k+len e) p) = bindPi k (closeTermsState (k+1) e p) := by
  have hq : View (k+len e) (prepend 1 (π₂ p)) := prepend_view hp.2.1 (Or.inr rfl)
  simp only [closeTermsState,bindPi,pi₁_pair,pi₂_pair]
  rw [closeTermsCandidate_canon hc hq,closeTermsCandidate_prepend]

theorem closeTermsState_bindSig {k e p : M} (hc : ClosedTerms e) (hp : StateView ((k+len e)+1) p) :
    closeTermsState k e (bindSig (k+len e) p) = bindSig k (closeTermsState (k+1) e p) := by
  have hq : View (k+len e) (prepend 0 (π₁ p)) := prepend_view hp.1 (Or.inl rfl)
  simp only [closeTermsState,bindSig,pi₁_pair,pi₂_pair]
  rw [closeTermsCandidate_dual hc (canon_view (dual_view hq)),
    closeTermsCandidate_canon hc (dual_view hq),closeTermsCandidate_dual hc hq,closeTermsCandidate_prepend]

#print axioms closeTermsCandidate_joinData
#print axioms closeTermsState_joins
#print axioms closeTermsState_bindPi
#print axioms closeTermsState_bindSig
#print axioms closeTermsCandidate_dual
#print axioms closeTermsCandidate_prepend
end TruthLib.RigidityArithmeticUpper.SatBlock
