import TruthLib.Arithmetic.LocalCoding.Basic
import AlphaCentauri.Model.Basic
import TruthLib.PAInductionTruth

/-! A coding step in the proof of Łełyk 5.2 from its prolongation chain.
An arithmetically definable slice in the next model has an actual bit-code
already in the current model. No prolongation or conservativity is assumed. -/
namespace TruthLib.RigidityArithmeticUpper
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M N : Type*} [ORingStructure M] [ORingStructure N]
  [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The numerical bound on a binary trace is preserved along end extensions. -/
theorem endExtension_exp (e : M ⊆ₑ N) (b : M) : e (Exp.exp b) = Exp.exp (e b) := by
  have h := (Bounding.HierarchySymbol.Defined.sigmaZero_absolute e.emb
    (exp_defined_deltaZero (V := M)) (exp_defined_deltaZero (V := N)) ![Exp.exp b, b])
  simpa [Function.comp_def] using h.mp rfl

/-- The code for a definable bounded slice of the later model is in the
range of the earlier model. In particular it need not be chosen as an
additional point beyond the end extension. -/
theorem code_in_earlier_stage (e : M ⊆ₑ N) {P : N → Prop} {m : ℕ}
    [Fact (1 ≤ m)] (hP : 𝚺ᴬ_[m]-Predicate P) (b : M) :
    ∃ d : M, d < Exp.exp b ∧ ∀ i < b, i ∈ d ↔ P (e i) := by
  obtain ⟨d, hd, h⟩ := finset_comprehension hP (e b)
  rw [← endExtension_exp e b] at hd
  obtain ⟨d, rfl⟩ := e.mem_range_of_lt hd
  exact ⟨d, e.emb_lt_emb.mp hd, fun i hi =>
    (e.emb_mem_emb_iff (i := i) (a := d)).symm.trans (h (e i) (e.emb_lt_emb.mpr hi))⟩

/-- The quantitative bound is useful for moving the code to an earlier
model; for the actual application to trace induction its existence suffices. -/
def LocallyCoded (T : M → Prop) : Prop :=
  TruthLib.Arithmetic.LocalCoding.LocallyCoded T

/-- Every internally coded sequence has all its entries below one common
numerical bound. Coding (T) on that bound permits an ordinary arithmetic
induction on the sequence without a truth symbol. -/
theorem traceInduction_of_locallyCoded {T : M → Prop} (h : LocallyCoded T) :
    PAInductionTruth.TraceInduction T := by
  intro w hw h0 hs i hi
  obtain ⟨d, hd⟩ := h (w + 1)
  have hmem (k : M) (hk : k < len w) : w.[k] ∈ d ↔ T w.[k] :=
    hd _ (lt_trans (nth_lt_self hk) (lt_add_one w))
  have H (k : M) : k < len w → w.[k] ∈ d := by
    induction k using ISigma1.sigma1_succ_induction
    · apply Bounding.HierarchySymbol.Definable.of_iff
        (Q := fun v : Fin 1 → M => len w ≤ v 0 ∨ v 0 < len w ∧ w.[v 0] ∈ d)
      · definability
      · intro v
        by_cases hv : v 0 < len w <;> simp [hv, not_le.mpr, le_of_not_gt]
    case zero => intro _; exact (hmem 0 hw).mpr h0
    case succ k ih =>
      intro hk
      have hk' : k < len w := (lt_add_one k).trans hk
      exact (hmem _ hk).mpr (hs k hk ((hmem k hk').mp (ih hk')))
  exact (hmem i hi).mp (H i hi)

/-- An exact slice in a later model transfers its bit trace to every
limit-model argument below the earlier bound. The earlier-to-limit map
must be an end extension: elementarity alone cannot supply the preimage
of each argument. -/
theorem code_slice_at_limit {K : Type*} [ORingStructure K] [K↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (earlierToLater : M ⊆ₑ N) (earlierToLimit : M ⊆ₑ K)
    {P : N → Prop} {T : K → Prop} {m : ℕ} [Fact (1 ≤ m)]
    (hP : 𝚺ᴬ_[m]-Predicate P) (b : M)
    (agree : ∀ x < b, P (earlierToLater x) ↔ T (earlierToLimit x)) :
    ∃ d : K, ∀ y < earlierToLimit b, y ∈ d ↔ T y := by
  obtain ⟨d, -, hd⟩ := code_in_earlier_stage earlierToLater hP b
  refine ⟨earlierToLimit d, ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := earlierToLimit.mem_range_of_lt hy
  have hx := earlierToLimit.emb_lt_emb.mp hy
  exact (earlierToLimit.emb_mem_emb_iff (i := x) (a := d)).trans
    ((hd x hx).trans (agree x hx))

/-- If the slices above cover the limit, the limit predicate supplies the
arithmetically coded trace induction consumed by the repository's native
arithmetical reflection proofs. This combines actual binary codes and
actual end extensions, rather than postulating trace induction outright. -/
theorem traceInduction_of_cofinal_slices {T : N → Prop}
    (slices : ∀ b : N, ∃ (M' K' : Type) (oM : ORingStructure M') (oK : ORingStructure K'),
      let _ := oM
      let _ := oK
      ∃ (_ : M'↓[ℒₒᵣ] ⊧* 𝗣𝗔) (_ : K'↓[ℒₒᵣ] ⊧* 𝗣𝗔),
      ∃ (later : M' ⊆ₑ K') (limit : M' ⊆ₑ N) (a : M') (P : K' → Prop) (m : ℕ),
        1 ≤ m ∧ (𝚺ᴬ_[m]-Predicate P) ∧ b ≤ limit a ∧
          ∀ x < a, P (later x) ↔ T (limit x)) :
    PAInductionTruth.TraceInduction T := by
  apply traceInduction_of_locallyCoded
  intro b
  obtain ⟨M', K', oM, oK, hM, hK, later, limit, a, P, m, hm, hP, hb, ha⟩ := slices b
  let := oM
  let := oK
  let := hM
  let := hK
  let : Fact (1 ≤ m) := ⟨hm⟩
  obtain ⟨d, hd⟩ := code_slice_at_limit later limit hP a ha
  exact ⟨d, fun i hi => hd i (hi.trans_le hb)⟩

end TruthLib.RigidityArithmeticUpper
