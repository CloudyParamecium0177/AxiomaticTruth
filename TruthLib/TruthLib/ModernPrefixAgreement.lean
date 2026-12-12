import TruthLib.ModernTruthBox
namespace TruthLib.FirstOrderReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PAInductionTruth (TraceInduction)
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable (A : ArithmeticReader M)

/-- A single agreement clause at one suffix. Out-of-box codes are padded
with verum, so the arithmetic scan is over a fixed code interval. -/
noncomputable def agreementEntry (x e : M) : M := by
  classical
  exact if BoundedAssignment x.[0] (x.[2+1] - x.[2+1+1]) e then
    Bootstrapping.iff ℒₒᵣ
      (A.code (boundedPrefix x.[1] x.[2] x.[2+1+1]) e)
      (extensionBox A x.[0] x.[2] x.[2+1] x.[2+1+1] e)
    else ^⊤

instance : 𝚺ᴬ₁-Function₂ (agreementEntry A) := by
  let G := fun (x e : M) => Bootstrapping.iff ℒₒᵣ (A.code (boundedPrefix x.[1] x.[2] x.[2+1+1]) e)
    (extensionPacked A (?[x.[0],x.[2],x.[2+1],x.[2+1+1],e] : M))
  have : 𝚺ᴬ₁-Function₂ G := by dsimp [G]; definability
  apply FFL.FirstOrder.Bounding.HierarchySymbol.Definable.of_iff
    (Q := fun v : Fin 3 → M =>
      (BoundedAssignment (v 1).[0] ((v 1).[2+1] - (v 1).[2+1+1]) (v 2) ∧
         v 0 = G (v 1) (v 2)) ∨
      (¬BoundedAssignment (v 1).[0] ((v 1).[2+1] - (v 1).[2+1+1]) (v 2) ∧
         v 0 = ^⊤))
  · unfold BoundedAssignment
    definability
  · intro v
    by_cases h : BoundedAssignment (v 1).[0] ((v 1).[2+1] - (v 1).[2+1+1]) (v 2) <;>
      simp [agreementEntry, h, G, extensionBox]

noncomputable def agreementPacked (x : M) : M :=
  boxCode (agreementEntry A) x (repeatVec x.[0] (x.[2+1] - x.[2+1+1]) + 1)

instance : 𝚺ᴬ₁-Function₁ (agreementPacked A) := by unfold agreementPacked; definability

noncomputable def agreementCode (b guard p m k : M) : M :=
  agreementPacked A (?[b,guard,p,m,k] : M)

/-- Exact compiler from the two nested bounded scans of the invariant to a
single closed arithmetic sentence code. -/
theorem agreementCode_truth {T : M → Prop} (ind : TraceInduction T)
    (top : T (^⊤ : M)) (bot : ¬T (^⊥ : M))
    (orT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (p ^⋎ q) ↔ T p ∨ T q))
    (negT : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬ T p))
    (iffT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (Bootstrapping.iff ℒₒᵣ p q) ↔ (T p ↔ T q)))
    (extSent : ∀ b p m k e, (ℒₒᵣ).IsSentence (extensionBox A b p m k e))
    (b guard p m k : M) :
    T (agreementCode A b guard p m k) ↔ PrefixAgreement (fun p e => T (A.code p e)) b guard p m k := by
  classical
  unfold agreementCode agreementPacked
  simp only [nth_adjoin_zero, nth_adjoin_one, nth_adjoin_two, nth_adjoin_succ]
  rw [boxCode_truth ind bot orT negT]
  · unfold PrefixAgreement
    simp only [agreementEntry, nth_adjoin_zero, nth_adjoin_one, nth_adjoin_two, nth_adjoin_succ,
      lt_iff_succ_le, add_le_add_iff_right]
    apply forall_congr'
    intro e
    apply imp_congr_right
    intro _
    by_cases h : BoundedAssignment b (m-k) e
    · simp only [h, ite_eq_left, true_implies, iffT (A.legal _ _) (extSent _ _ _ _ _)]
      rw [extensionBox_truth A ind top bot orT negT]
    · simp [h, top]
  · intro i _
    unfold agreementEntry
    split
    · exact Language.IsSemisentence.and_iff.mpr
        ⟨Language.IsSemisentence.imp_iff.mpr ⟨A.legal _ _, extSent _ _ _ _ _⟩,
          Language.IsSemisentence.imp_iff.mpr ⟨extSent _ _ _ _ _, A.legal _ _⟩⟩
    · simp


theorem boxCode_sent (F : M → M → M) [𝚺ᴬ₁-Function₂ F] (x l : M)
    (sent : ∀ i < l, (ℒₒᵣ).IsSentence (F x i)) :
    (ℒₒᵣ).IsSentence (boxCode F x l) := by
  let G := fun x i : M => neg ℒₒᵣ (F x i)
  have : 𝚺ᴬ₁-Function₂ G := by dsimp [G]; definability
  let ps := tabCode G x l
  obtain ⟨hl, hv⟩ := tabCode_spec G x l
  have hs : ∀ i < len ps, (ℒₒᵣ).IsSentence ps.[i] := by
    intro i hi
    have hi' : i < l := by simpa [ps, hl] using hi
    change (ℒₒᵣ).IsSentence (tabCode G x l).[i]
    rw [hv i hi']
    exact Language.IsSemisentence.neg_iff.mpr (sent i hi')
  have ht : ∀ k ≤ len ps, (ℒₒᵣ).IsSentence (qqDisj (takeLast ps k)) := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · definability
    case zero => simp
    case succ k ih =>
      intro hk
      rw [takeLast_succ_of_lt (lt_iff_succ_le.mpr hk), qqDisj_cons]
      exact Language.IsSemisentence.or_iff.mpr
        ⟨hs _ ((tsub_lt_iff_left hk).mpr (by simp)), ih (le_trans (by simp) hk)⟩
  exact Language.IsSemisentence.neg_iff.mpr (by simpa using ht _ le_rfl)

theorem extensionBox_sent (b p m k e : M) : (ℒₒᵣ).IsSentence (extensionBox A b p m k e) := by
  apply boxCode_sent
  intro i hi
  unfold extensionEntry
  split
  · exact A.legal _ _
  · simp

/-- An internal-length truth trace now proves bounded-prefix agreement from
the one-step compositional clause. Neither its entries nor the quantified
assignment tables are sampled externally. -/
theorem prefixAgreement_of_trace {T : M → Prop} (ind : TraceInduction T)
    (top : T (^⊤ : M)) (bot : ¬T (^⊥ : M))
    (orT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (p ^⋎ q) ↔ T p ∨ T q))
    (negT : ∀ {p : M}, (ℒₒᵣ).IsSentence p → (T (neg ℒₒᵣ p) ↔ ¬ T p))
    (iffT : ∀ {p q : M}, (ℒₒᵣ).IsSentence p → (ℒₒᵣ).IsSentence q →
      (T (Bootstrapping.iff ℒₒᵣ p q) ↔ (T p ↔ T q)))
    (b guard p m : M)
    (one : ∀ k, k+1 ≤ m → ∀ e, BoundedAssignment b (m-(k+1)) e →
      (T (A.code (qqBall guard (boundedPrefix guard p k)) e) ↔
        ∀ a < b, T (A.code (boundedPrefix guard p k) (a ∷ e)))) :
    PrefixAgreement (fun q e => T (A.code q e)) b guard p m m := by
  have read := fun k => agreementCode_truth A ind top bot orT negT iffT (extensionBox_sent A) b guard p m k
  obtain ⟨w, hw, hwc⟩ := sigmaOne_skolem_vec
    (R := fun x y : M => y = agreementCode A b guard p m x)
    (by unfold agreementCode; definability) (l := m + 1) (fun x _ => ⟨_,rfl⟩)
  have hn : m < len w := by simp [hw]
  have hz : 0 < len w := lt_of_le_of_lt zero_le hn
  have base : T w.[0] := by
    rw [hwc 0 (by simp)]
    exact (read 0).mpr (prefixAgreement_zero _ _ _ _ _)
  have step : ∀ k, k+1 < len w → T w.[k] → T w.[k+1] := by
    intro k h ht
    have hm : k+1 ≤ m := (lt_iff_succ_le.mp (by simpa [hw] using h : k+1 < m+1))
      |> fun h => (add_le_add_iff_right (1 : M)).mp h
    have h' : k < m+1 := lt_of_lt_of_le (lt_iff_succ_le.mpr le_rfl) (by simpa [hw] using h.le)
    rw [hwc k h'] at ht
    rw [hwc (k+1) (by simpa [hw] using h)]
    exact (read _).mpr (prefixAgreement_step hm (one k hm) ((read k).mp ht))
  have ht := ind w hz base step m hn
  rw [hwc m (by simp)] at ht
  exact (read m).mp ht

end TruthLib.FirstOrderReflection
