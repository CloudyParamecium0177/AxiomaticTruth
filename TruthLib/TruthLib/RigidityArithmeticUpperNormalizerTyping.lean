import TruthLib.RigidityArithmeticUpperNormalizer
import TruthLib.RigidityArithmeticUpperNormalizerInvariantData

/-! Arithmetic-internal typing of the actual two-polarity normalizer. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

def StateView (n a : M) : Prop :=
  View n (π₁ a) ∧ View n (π₂ a) ∧ SigFirst (π₁ a) ∧ PiFirst (π₂ a)

instance compile.definable : 𝚺ᴬ₁-Function₂ (compile : M → M → M) :=
  (show 𝚺ᴬ₁-Function₂ (compile : M → M → M) via compileGraph from .mk fun v => by
    have e : (![v 0,v 1,v 2] : Fin 3 → M) = v := by apply funext; simp [Fin.forall_fin_succ]
    rw [←e]
    exact compileGraph_iff (v 0) (v 1) (v 2)).to_definable

theorem leaf_stateView {n p : M} (ht : IsSemiformula ℒₒᵣ n p) (hb : IsBounded p) :
    StateView n (leaf p) := by
  simp [StateView,leaf,View,SigFirst,PiFirst,ht,hb]

theorem joins_stateView (d : Bool) {n a b : M} (ha : StateView n a) (hb : StateView n b) :
    StateView n (joins d n a b) := by
  simp only [StateView,joins,pi₁_pair,pi₂_pair]
  exact ⟨sigJoin_view d ha.1 hb.1,piJoin_view d ha.2.1 hb.2.1,
    sigJoin_SigFirst d ha.2.2.1 hb.2.2.1,piJoin_PiFirst d ha.2.2.2 hb.2.2.2⟩

theorem prepend_view {n a b : M} (ha : View (n+1) a) (hb : b=0 ∨ b=1) : View n (prepend b a) := by
  simp only [View,prepend,pi₁_pair,pi₂_pair,bits_adjoin,len_adjoin] at *
  have e : n+(len (π₁ a)+1) = n+1+len (π₁ a) := by ac_rfl
  exact ⟨⟨hb,ha.1⟩,ha.2.1,e.symm ▸ ha.2.2⟩

theorem canon_view {n a : M} (ha : View n a) : View n (canon n a) := by
  have hx : View n (⟪dummy M,(^⊤ : M)⟫) := by simp [View,dummy]
  simpa [canon,canonData,sigJoin] using sigJoin_view true hx ha

theorem canon_SigFirst (n a : M) : SigFirst (canon n a) := by
  simp [SigFirst,canon,canonData,joinData,tags_schedule_dummy]

theorem bindPi_stateView {n a : M} (ha : StateView (n+1) a) : StateView n (bindPi n a) := by
  have hb := prepend_view ha.2.1 (b := 1) (Or.inr rfl)
  simp only [StateView,bindPi,pi₁_pair,pi₂_pair]
  exact ⟨canon_view hb,hb,canon_SigFirst _ _,Or.inr (by simp [prepend])⟩

theorem bindSig_stateView {n a : M} (ha : StateView (n+1) a) : StateView n (bindSig n a) := by
  have hb := prepend_view ha.1 (b := 0) (Or.inl rfl)
  simp only [StateView,bindSig,pi₁_pair,pi₂_pair]
  exact ⟨hb,dual_view (canon_view (dual_view hb)),by simp [SigFirst,prepend],
    dual_PiFirst (canon_SigFirst _ _)⟩

theorem favorBounded_stateView {n p r : M} (hp : IsSemiformula ℒₒᵣ n p) (hr : StateView n r) :
    StateView n (favorBounded p r) := by
  by_cases h : IsBounded p
  · simpa [favorBounded,h] using leaf_stateView hp h
  · simpa [favorBounded,h] using hr

theorem compile_stateView {n p : M} (hp : IsSemiformula ℒₒᵣ n p) : StateView n (compile n p) := by
  apply IsSemiformula.pi1_structural_induction (L := ℒₒᵣ)
    (P := fun n p => StateView n (compile n p)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · unfold StateView View SigFirst PiFirst
    definability
  · intro n k r v hr hv
    rw [compile_atom hr hv.isUTerm]
    exact leaf_stateView (by simp [hr,hv]) (IsBounded.case_iff.mpr (Or.inr (Or.inr (Or.inl ⟨k,r,v,rfl⟩))))
  · intro n k r v hr hv
    rw [compile_natom hr hv.isUTerm]
    exact leaf_stateView (by simp [hr,hv]) (IsBounded.case_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k,r,v,rfl⟩)))))
  · intro n; simpa using leaf_stateView (n := n) (p := (^⊤)) (by simp) (by simp)
  · intro n; simpa using leaf_stateView (n := n) (p := (^⊥)) (by simp) (by simp)
  · intro n p q hp hq ihp ihq
    rw [compile_and hp.isUFormula hq.isUFormula]
    exact favorBounded_stateView (IsSemiformula.and.mpr ⟨hp,hq⟩) (joins_stateView true ihp ihq)
  · intro n p q hp hq ihp ihq
    rw [compile_or hp.isUFormula hq.isUFormula]
    exact favorBounded_stateView (IsSemiformula.or.mpr ⟨hp,hq⟩) (joins_stateView false ihp ihq)
  · intro n p hp ih
    rw [compile_all hp.isUFormula]
    exact favorBounded_stateView (by simp [hp]) (bindPi_stateView ih)
  · intro n p hp ih
    rw [compile_exs hp.isUFormula]
    exact favorBounded_stateView (by simp [hp]) (bindSig_stateView ih)

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
