import TruthLib.RigidityArithmeticUpperNormalizerTyping
import TruthLib.RigiditySatMergeAmbientClosure

namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def closeCandidate (k e c : M) : M :=
  ⟪π₁ c,closeMatrixAmbient (len (π₁ c)+k) e (π₂ c)⟫

noncomputable def closeState (k e c : M) : M :=
  ⟪closeCandidate k e (π₁ c),closeCandidate k e (π₂ c)⟫

theorem closeCandidate_joinData {v w k e p q : M}
    (hp : IsSemiformula ℒₒᵣ (len v+(k+len e)) p)
    (hq : IsSemiformula ℒₒᵣ (len w+(k+len e)) q) (d : Bool) :
    closeCandidate k e (joinData d v w (k+len e) p q) =
      joinData d v w k (closeMatrixAmbient (len v+k) e p) (closeMatrixAmbient (len w+k) e q) := by
  have hᵥ : ∀ j < len v, ∃ t < len (schedule v w), slot (schedule v w).[t] = (0 : M)+j := by
    intro j hj
    obtain ⟨t,ht,he⟩ := (schedule_covers v w).1 j hj
    exact ⟨t,ht,by simp [he]⟩
  have hw : ∀ j < len w, ∃ t < len (schedule v w), slot (schedule v w).[t] = len v+j := by
    intro j hj
    obtain ⟨t,ht,he⟩ := (schedule_covers v w).2 j hj
    exact ⟨t,ht,by simp [he]⟩
  have hL := closeMatrixAmbient_mergeChild (k:=k) (e:=e) hᵥ hp
  have hR := closeMatrixAmbient_mergeChild (k:=k) (e:=e) hw hq
  rw [schedule_len] at hL hR
  have hl : IsSemiformula ℒₒᵣ (len v+len w+(k+len e)) (leftBody v w (k+len e) p) :=
    hp.subst (leftMatrix_slots v w (k+len e))
  have hr : IsSemiformula ℒₒᵣ (len v+len w+(k+len e)) (rightBody v w (k+len e) q) :=
    hq.subst (rightMatrix_slots v w (k+len e))
  have hL' : closeMatrixAmbient (len v+len w+k) e (leftBody v w (k+len e) p) =
      leftBody v w k (closeMatrixAmbient (len v+k) e p) := hL
  have hR' : closeMatrixAmbient (len v+len w+k) e (rightBody v w (k+len e) q) =
      rightBody v w k (closeMatrixAmbient (len w+k) e q) := hR
  cases d
  · simp only [closeCandidate,joinData,pi₁_pair,pi₂_pair,mergeBody,Bool.false_eq_true,ite_false,tags_len,schedule_len]
    rw [show closeMatrixAmbient (len v+len w+k) e (leftBody v w (k+len e) p ^⋎ rightBody v w (k+len e) q) =
        closeMatrixAmbient (len v+len w+k) e (leftBody v w (k+len e) p) ^⋎
        closeMatrixAmbient (len v+len w+k) e (rightBody v w (k+len e) q) from
          substs_or hl.isUFormula hr.isUFormula,hL',hR']
  · simp only [closeCandidate,joinData,pi₁_pair,pi₂_pair,mergeBody,ite_true,tags_len,schedule_len]
    rw [show closeMatrixAmbient (len v+len w+k) e (leftBody v w (k+len e) p ^⋏ rightBody v w (k+len e) q) =
        closeMatrixAmbient (len v+len w+k) e (leftBody v w (k+len e) p) ^⋏
        closeMatrixAmbient (len v+len w+k) e (rightBody v w (k+len e) q) from
          substs_and hl.isUFormula hr.isUFormula,hL',hR']

theorem closeCandidate_dual {k e a : M} (ha : View (k+len e) a) :
    closeCandidate k e (dual a) = dual (closeCandidate k e a) := by
  have h : IsSemiformula ℒₒᵣ (len (π₁ a)+k+len e) (π₂ a) := by
    rw [show len (π₁ a)+k+len e = k+len e+len (π₁ a) by ac_rfl]
    exact ha.2.2
  simp only [closeCandidate,dual,dualData,pi₁_pair,pi₂_pair,flip_len]
  have eq : closeMatrixAmbient (len (π₁ a)+k) e (neg ℒₒᵣ (π₂ a)) =
      neg ℒₒᵣ (closeMatrixAmbient (len (π₁ a)+k) e (π₂ a)) :=
    substs_neg h (retainPrefixVec_wf _ _)
  rw [eq]

theorem closeCandidate_prepend (b k e a : M) :
    closeCandidate k e (prepend b a) = prepend b (closeCandidate (k+1) e a) := by
  simp only [closeCandidate,prepend,pi₁_pair,pi₂_pair,len_adjoin]
  rw [show len (π₁ a)+1+k = len (π₁ a)+(k+1) by ac_rfl]

theorem closeCandidate_sigJoin {k e p q : M} (hp : View (k+len e) p) (hq : View (k+len e) q) (d : Bool) :
    closeCandidate k e (sigJoin d (k+len e) p q) =
      sigJoin d k (closeCandidate k e p) (closeCandidate k e q) := by
  have hp' : IsSemiformula ℒₒᵣ (len (π₁ p)+(k+len e)) (π₂ p) := by simpa only [add_comm] using hp.2.2
  have hq' : IsSemiformula ℒₒᵣ (len (π₁ q)+(k+len e)) (π₂ q) := by simpa only [add_comm] using hq.2.2
  simpa only [sigJoin,closeCandidate,pi₁_pair,pi₂_pair] using closeCandidate_joinData hp' hq' d

theorem closeCandidate_piJoin {k e p q : M} (hp : View (k+len e) p) (hq : View (k+len e) q) (d : Bool) :
    closeCandidate k e (piJoin d (k+len e) p q) =
      piJoin d k (closeCandidate k e p) (closeCandidate k e q) := by
  simp only [piJoin]
  rw [closeCandidate_dual (sigJoin_view _ (dual_view hp) (dual_view hq)),
    closeCandidate_sigJoin (dual_view hp) (dual_view hq),
    closeCandidate_dual hp,closeCandidate_dual hq]

theorem closeState_joins {k e p q : M} (hp : StateView (k+len e) p)
    (hq : StateView (k+len e) q) (d : Bool) :
    closeState k e (joins d (k+len e) p q) = joins d k (closeState k e p) (closeState k e q) := by
  simp only [closeState,joins,pi₁_pair,pi₂_pair]
  rw [closeCandidate_sigJoin hp.1 hq.1,closeCandidate_piJoin hp.2.1 hq.2.1]

theorem closeCandidate_canon {k e p : M} (hp : View (k+len e) p) :
    closeCandidate k e (canon (k+len e) p) = canon k (closeCandidate k e p) := by
  have hp' : IsSemiformula ℒₒᵣ (len (π₁ p)+(k+len e)) (π₂ p) := by simpa only [add_comm] using hp.2.2
  have h := closeCandidate_joinData (v:=dummy M) (p:=(^⊤ : M)) (by simp) hp' true
  simpa [canon,canonData,closeCandidate,closeMatrixAmbient,substs_verum] using h

theorem closeState_bindPi {k e p : M} (hp : StateView ((k+len e)+1) p) :
    closeState k e (bindPi (k+len e) p) = bindPi k (closeState (k+1) e p) := by
  have hq : View (k+len e) (prepend 1 (π₂ p)) := prepend_view hp.2.1 (Or.inr rfl)
  simp only [closeState,bindPi,pi₁_pair,pi₂_pair]
  rw [closeCandidate_canon hq,closeCandidate_prepend]

theorem closeState_bindSig {k e p : M} (hp : StateView ((k+len e)+1) p) :
    closeState k e (bindSig (k+len e) p) = bindSig k (closeState (k+1) e p) := by
  have hq : View (k+len e) (prepend 0 (π₁ p)) := prepend_view hp.1 (Or.inl rfl)
  simp only [closeState,bindSig,pi₁_pair,pi₂_pair]
  rw [closeCandidate_dual (canon_view (dual_view hq)),
    closeCandidate_canon (dual_view hq),closeCandidate_dual hq,closeCandidate_prepend]

#print axioms closeCandidate_joinData
#print axioms closeState_joins
#print axioms closeState_bindPi
#print axioms closeState_bindSig
#print axioms closeCandidate_dual
#print axioms closeCandidate_prepend
end TruthLib.RigidityArithmeticUpper.SatBlock
