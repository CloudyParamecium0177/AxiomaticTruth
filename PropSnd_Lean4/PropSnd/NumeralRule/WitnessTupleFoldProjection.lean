import PropSnd.NumeralRule.WitnessTupleOldProjection
import PropSnd.NumeralRule.WitnessTupleProofFold

namespace PropSnd.NumeralRule.WitnessTable
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open PropSnd.NumeralRule.NamedEncode PropSnd.NumeralRule.WitnessVectorBase
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 2100000
local instance paTupleFoldProjection : (𝗣𝗔 : ArithmeticTheory).Δ₁ := PAInductionRecognizer.paDeltaOne

local instance vectorBase_def_proj : Language.DefinableRel ℒₒᵣ (VBase (V:=V)) := by
  refine ⟨Rewriting.emb vectorNamedProvability,?_⟩
  intro v
  have he : (![v 0,v 1] : Fin 2 → V) = v := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact Fin.cases rfl (fun j => Fin.elim0 j) j
  rw [Semiformula.Evalm,Semiformula.eval_emb]
  change Semiformula.Evalbm V v vectorNamedProvability ↔
    Semiformula.Evalbm V ![v 0,v 1] vectorNamedProvability
  rw [he]

/-- Numeral-instance projection for every row of an arbitrarily long
internally coded suffix. The induction is arithmetic and model-internal. -/
theorem tupleFold_project {k r t u y n σ : V}
    (h : TupleFold r t u y n σ) (hn : n≤len r)
    (ht : 2<t) (hu : 2<u) (hy : 2<y)
    (htu : t≠u) (hty : t≠y) (huy : u≠y)
    (hR : ∀ i < len r, Sent (nth r i) ∧ (exTagP .arg).eval (nth r i)=1 ∧ nth r i<y) :
    ∀ j ≤ n, ∀ w, len w=j → ∀ i < j,
      let p := nth r (len r-(j-i))
      let q := rowInstance p (nth w i)
      (VBase k (replace t (num w) (π₁ (nth σ j))) → VBase k q) ∧
      (VBase k (replace u (num w) (π₂ (nth σ j))) → VBase k q) := by
  apply paInd
  · unfold rowInstance; arith_def
  · intro _ _ _ i hi
    exact ((zero_le i).not_gt hi).elim
  · intro j ih hj w hw i hi
    have hlt : j < n := lt_of_lt_of_le (lt_add_one j) hj
    have hpos : 0 < len r := (zero_le j).trans_lt (hlt.trans_le hn)
    have hidx : len r-(j+1)< len r := tsub_lt_self hpos ((zero_le j).trans_lt (lt_add_one j))
    obtain ⟨hS,hE,hY⟩ := hR _ hidx
    obtain ⟨hT,hU⟩ := tupleFold_scope h (fun i hi => ⟨(hR i hi).1,(hR i hi).2.1⟩)
      hn _ hlt.le
    rcases zero_or_succ w with rfl | ⟨v,rfl⟩
    · simp at hw
    let a := π₁ v
    let b := π₂ v
    have hW : v+1 = a ∷ b := succ_eq_adjoin v
    have hb : len b = j := by
      have e : len b+1=j+1 := by simpa [hW] using hw
      exact add_right_cancel e
    dsimp only
    rw [h.2.2 j hlt]
    simp only [tupleFoldStep,pi₁_pair,pi₂_pair]
    have p₁ := vector_tuplePrepend_project (k:=k) ht hu hy htu hty huy hY hS hE hU hW
    have p₂ := vector_tuplePrepend_project (k:=k) hu ht hy htu.symm huy hty hY hS hE hT hW
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · rw [tsub_zero,show nth (v+1) 0=a by rw [hW,nth_adjoin_zero]]
      exact ⟨fun f => (p₁ f).2,fun f => (p₂ f).2⟩
    · have hi' : i<j := (add_lt_add_iff_right _).mp hi
      have hcomp : j+1-(i+1)=j-i := by simp
      rw [hcomp,show nth (v+1) (i+1)=nth b i by rw [hW,nth_adjoin_succ]]
      have H := ih hlt.le b hb i hi'
      exact ⟨fun f => H.2 (p₁ f).1,fun f => H.1 (p₂ f).1⟩

/-- A syntactic ordinary refutation of every tuple name of incorrect arity. -/
theorem tupleFold_illLength {k r t u y n σ out : V}
    (h : TupleFold r t u y n σ) (hn : n≤len r)
    (ht : 2<t) (hu : 2<u) (hy : 2<y)
    (htu : t≠u) (hty : t≠y) (huy : u≠y)
    (hR : ∀ i < len r, Sent (nth r i) ∧ (exTagP .arg).eval (nth r i)=1 ∧ nth r i<y) :
    ∀ j ≤ n, ∀ w, len w≠j →
      (VBase k (replace t (num w) (π₁ (nth σ j))) → VBase k out) ∧
      (VBase k (replace u (num w) (π₂ (nth σ j))) → VBase k out) := by
  apply paInd
  · arith_def
  · intro _ w hw
    have hw' : w≠0 := by
      intro e
      subst w
      exact hw (by simp)
    rw [h.2.1,pi₁_pair,pi₂_pair]
    exact ⟨vector_tupleZero_impossible hw',vector_tupleZero_impossible hw'⟩
  · intro j ih hj w hw
    have hlt : j < n := lt_of_lt_of_le (lt_add_one j) hj
    have hpos : 0 < len r := (zero_le j).trans_lt (hlt.trans_le hn)
    have hidx : len r-(j+1)<len r := tsub_lt_self hpos ((zero_le j).trans_lt (lt_add_one j))
    obtain ⟨hS,hE,hY⟩ := hR _ hidx
    obtain ⟨hT,hU⟩ := tupleFold_scope h (fun i hi => ⟨(hR i hi).1,(hR i hi).2.1⟩)
      hn _ hlt.le
    rw [h.2.2 j hlt]
    simp only [tupleFoldStep,pi₁_pair,pi₂_pair]
    rcases zero_or_succ w with rfl | ⟨v,rfl⟩
    · exact ⟨vector_tuplePrepend_zero_impossible ht hu hy htu hty huy hY hS hE hU,
        vector_tuplePrepend_zero_impossible hu ht hy htu.symm huy hty hY hS hE hT⟩
    have hW : v+1 = π₁ v ∷ π₂ v := succ_eq_adjoin v
    have hb : len (π₂ v)≠j := by
      intro e
      exact hw (by rw [hW,len_adjoin,e])
    have H := ih hlt.le (π₂ v) hb
    have P₁ := vector_tuplePrepend_project (k:=k) ht hu hy htu hty huy hY hS hE hU hW
    have P₂ := vector_tuplePrepend_project (k:=k) hu ht hy htu.symm huy hty hY hS hE hT hW
    exact ⟨fun f => H.2 (P₁ f).1,fun f => H.1 (P₂ f).1⟩

end
end PropSnd.NumeralRule.WitnessTable
