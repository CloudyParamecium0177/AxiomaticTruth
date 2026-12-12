import TruthLib.RigidityArithmeticUpperRelativeEndEmbedding
import TruthLib.RigidityArithmeticUpperTrace

namespace TruthLib.RigidityArithmeticUpper.RelativeHenkin
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (T : Theory L) [T.Δ₁]

noncomputable def finiteRelativeStep : ArithmeticSemisentence 3 :=
  “b e f. !(cutRuleEval T) b e ∨ ∃ p, !(extraRuleEval L) e p ∧ p ∈ f”

theorem finiteRelativeStep_iff (b e f : M) :
     (M ⊧/![b,e,f] (finiteRelativeStep T)) ↔
       relativePhi T (fun p => p ∈ f) {i | i ∈ b ∧ i < e} e := by
  simp [finiteRelativeStep,relativePhi,eval_cutRuleEval,eval_extraRuleEval]
  grind

noncomputable def finiteRelativeDerivable : ArithmeticSemisentence 2 :=
  “f s. ∃ d, ∃ b, !fstIdxDef.val s d ∧ d ∈ b ∧
    ∀ e, e ∈ b → e ≤ d ∧ !(finiteRelativeStep T) b e f”

theorem finiteRelativeDerivable_iff (f s : M) :
    (M ⊧/![f,s] (finiteRelativeDerivable T)) ↔ RelativeDerivable T (fun p => p ∈ f) s := by
  simp [finiteRelativeDerivable,finiteRelativeStep_iff,RelativeDerivable,RelativeDerivation,
    _root_.eq_comm]

noncomputable def finiteRelativeFalse : ArithmeticSemisentence 1 :=
  “f. ∃ p, ∃ s, !qqFalsumDef p ∧ !insertDef s p 0 ∧ !(finiteRelativeDerivable T) f s”

theorem finiteRelativeFalse_iff (f : M) :
    (M ⊧/![f] (finiteRelativeFalse T)) ↔ RelativeProvable T (fun p => p ∈ f) (^⊥ : M) := by
  simp [finiteRelativeFalse,finiteRelativeDerivable_iff,RelativeDerivable,RelativeProvable,eq_comm]
  simp only [singleton_eq_insert,emptyset_def]

variable {N : Type*} [ORingStructure N] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The native negative code, not just expressible meaning, commutes with
the arithmetic elementary map. -/
theorem native_neg_of_elementary (e : M ⊆ₑ N)
    (elem : ∀ {n : ℕ} (φ : ArithmeticSemisentence n) (v : Fin n → M),
      (N ⊧/(e ∘ v) φ) ↔ (M ⊧/v φ)) (p : M) :
    e (neg L p) = neg L (e p) := by
  have h := elem (negGraph L).val ![neg L p,p]
  have hv : (e ∘ (![neg L p,p] : Fin 2 → M)) = ![e (neg L p),e p] := by
    apply funext; simp [Fin.forall_fin_succ]
  rw [hv] at h
  have ho : M ⊧/![neg L p,p] (negGraph L).val := (neg.defined (V:=M) (L:=L)).iff.mpr rfl
  exact (neg.defined (V:=N) (L:=L)).iff.mp (h.mpr ho)

theorem old_positive_bit_of_elementary (e : M ⊆ₑ N) (f p : M) :
    e p ∈ e f ↔ p ∈ f := e.emb_mem_emb_iff

theorem old_negative_bit_of_elementary (e : M ⊆ₑ N)
    (elem : ∀ {n : ℕ} (φ : ArithmeticSemisentence n) (v : Fin n → M),
      (N ⊧/(e ∘ v) φ) ↔ (M ⊧/v φ)) (f p : M) :
    neg L (e p) ∈ e f ↔ neg L p ∈ f := by
  rw [←native_neg_of_elementary (L:=L) e elem p]
  exact e.emb_mem_emb_iff

/-- Internally finite supports in the end extension consisting entirely of
old elements descend to the old model. The maximum bit supplies its own
old bound, so no prior externally given cutoff is needed. -/
theorem finiteSet_in_range (e : M ⊆ₑ N) (f : N)
    (hf : ∀ q ∈ f, q ∈ Set.range e.emb) : f ∈ Set.range e.emb := by
  by_cases hz : f = 0
  · exact ⟨0,by simpa using hz.symm⟩
  · have hp := pos_iff_ne_zero.mpr hz
    obtain ⟨i,hi⟩ := hf (log f) (log_mem_of_pos hp)
    have hb : f < Exp.exp (log f+1) := by
      simpa [exp_succ,mul_comm] using lt_two_mul_exponential_log hp
    have hr : Exp.exp (log f+1) = e (Exp.exp (i+1)) := by
      rw [RigidityArithmeticUpper.endExtension_exp e]
      congr 1
      simpa only [hi] using (show e (i+1) = e i+1 by simp).symm
    rw [hr] at hb
    exact e.mem_range_of_lt hb

/-- No internally finite derivation in the larger model can refute a
locally coded old-range trace that was already relatively consistent over
the same base. Elementarity is used for the exact native proof graph. -/
theorem relativeConsistent_old_range_trace (e : M ⊆ₑ N)
    (elem : ∀ {n : ℕ} (φ : ArithmeticSemisentence n) (v : Fin n → M),
      (N ⊧/(e ∘ v) φ) ↔ (M ⊧/v φ))
    {A : M → Prop} (hc : RelativeConsistent T A)
    {B : N → Prop} (hB : LocallyCoded B)
    (old : ∀ q : N, B q → ∃ p : M, e p = q ∧ A p) : RelativeConsistent T B := by
  apply (relativeConsistent_iff_finite T hB).mpr
  intro f hf
  have hr : f ∈ Set.range e.emb := finiteSet_in_range e f (fun q hq => by
    obtain ⟨p,hp,-⟩ := old q (hf q hq)
    exact ⟨p,hp⟩)
  obtain ⟨g,rfl⟩ := hr
  intro hp
  have h' := (finiteRelativeFalse_iff T (e g)).mpr hp
  have hev : (e ∘ (![g] : Fin 1 → M)) = ![e g] := by
    apply funext; simp
  have hh := elem (finiteRelativeFalse T) ![g]
  rw [hev] at hh
  have ha := (finiteRelativeFalse_iff T g).mp (hh.mp h')
  have hs (p : M) (hpg : p ∈ g) : A p := by
    have hb := hf (e p) (e.emb_mem_emb_iff.mpr hpg)
    obtain ⟨p',he,hpa⟩ := old (e p) hb
    exact e.emb_injective he ▸ hpa
  apply hc
  obtain ⟨d,hd,b,hdb,hb⟩ := ha
  refine ⟨d,hd,b,hdb,?_⟩
  intro j hj
  obtain ⟨hle,hphi⟩ := hb j hj
  refine ⟨hle,?_⟩
  rcases hphi with h | ⟨c,q,he,hc,hq,hqa⟩
  · exact Or.inl h
  · exact Or.inr ⟨c,q,he,hc,hq,hs q hqa⟩

#print axioms finiteRelativeDerivable_iff
#print axioms native_neg_of_elementary
#print axioms old_positive_bit_of_elementary
#print axioms old_negative_bit_of_elementary
#print axioms finiteSet_in_range
#print axioms relativeConsistent_old_range_trace
end TruthLib.RigidityArithmeticUpper.RelativeHenkin
