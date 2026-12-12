import TruthLib.RigidityReflectionRawGraph

/-! Compilation of the positive and negative native reflection-axiom
characteristics from the previous stage's positive provability code. -/
namespace TruthLib.RigidityFullReflection
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

private def truthCond : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “x. ⊤”) (.mkPi “x. ⊤”)

/-- Native first-slot numeral substitution quoted without normalizing a
closed arithmetic code. -/
theorem substNumeralParam_quote (k : ℕ) (φ : ArithmeticSemisentence (k+1)) (c : ℕ) :
    substNumeralParams k (⌜φ⌝ : ℕ) c =
      (⌜φ ⇜ ((↑c : Semiterm ℒₒᵣ Empty k) :> fun j : Fin k => #j)⌝ : ℕ) := by
  rw [Semisentence.quote_substs, substNumeralParams]
  apply congrArg (fun a : Fin (k + 1) → ℕ => subst ℒₒᵣ (matrixToVec a) (⌜φ⌝ : ℕ))
  funext j
  cases j using Fin.cases <;> simp

noncomputable def sigmaTemplate : ArithmeticSemisentence 2 :=
  “pc p.
    ∃ k < p + 1, ∃ b < p + 1, ∃ w, !bvarVecDef w 0 k ∧ ∃ z, !numeralGraph z 0 ∧
      ∃ v, !adjoinDef v z w ∧ ∃ q, !(substsGraph ℒₒᵣ) q v b ∧
        !(isSemisentence ℒₒᵣ).sigma k q ∧ !truthCond.sigma q ∧
          !graphTemplate pc p k q”

noncomputable def piTemplate : ArithmeticSemisentence 2 :=
  “pc p.
    ∃ k < p + 1, ∃ b < p + 1, ∀ w, !bvarVecDef w 0 k → ∀ z, !numeralGraph z 0 →
      ∀ v, !adjoinDef v z w → ∀ q, !(substsGraph ℒₒᵣ) q v b →
        !(isSemisentence ℒₒᵣ).pi k q ∧ !truthCond.pi q ∧
          ∀ y, !graphTemplate pc y k q → p = y”

private noncomputable def sigmaFixed (c : ℕ) : ArithmeticSemisentence 1 :=
  “p.
    ∃ k < p + 1, ∃ b < p + 1, ∃ w, !bvarVecDef w 0 k ∧ ∃ z, !numeralGraph z 0 ∧
      ∃ v, !adjoinDef v z w ∧ ∃ q, !(substsGraph ℒₒᵣ) q v b ∧
        !(isSemisentence ℒₒᵣ).sigma k q ∧ !truthCond.sigma q ∧
          !(graphFixed c) p k q”

private noncomputable def piFixed (c : ℕ) : ArithmeticSemisentence 1 :=
  “p.
    ∃ k < p + 1, ∃ b < p + 1, ∀ w, !bvarVecDef w 0 k → ∀ z, !numeralGraph z 0 →
      ∀ v, !adjoinDef v z w → ∀ q, !(substsGraph ℒₒᵣ) q v b →
        !(isSemisentence ℒₒᵣ).pi k q ∧ !truthCond.pi q ∧
          ∀ y, !(graphFixed c) y k q → p = y”

private theorem subst_graphFixed (c : ℕ) {k : ℕ} (v : Fin 3 → Semiterm ℒₒᵣ Empty k) :
    (graphFixed c ⇜ v) = graphTemplate ⇜ ((↑c : Semiterm ℒₒᵣ Empty k) :> v) := by
  rw [← graph_specialize c _ rfl]
  simp only [Rewriting.subst, ← TransitiveRewriting.comp_app, Rew.subst_comp_subst,
    Matrix.comp_vecCons'', rew_numeral]
  rfl

set_option maxHeartbeats 1000000 in
private theorem sigma_specialize (c : ℕ) :
    sigmaTemplate ⇜ ![(↑c : Semiterm ℒₒᵣ Empty 1), #0] = sigmaFixed c := by
  simp only [sigmaTemplate, sigmaFixed, subst_graphFixed, Rewriting.subst,
    Semiformula.bexsLT, bexs, Rewriting.app_exs,
    LogicalConnective.HomClass.map_and, Rew.hom_finitary2, ← TransitiveRewriting.comp_app]
  simp only [Rew.q_comp_bShift_app, Rew.finitary2, Rew.subst_bvar, rew_numeral]
  simp only [q_subst, Rew.subst_comp_subst, Matrix.comp₁, Matrix.comp₂,
    Matrix.comp₃, Matrix.comp₄, Rew.subst_bvar, rew_numeral]
  simp (disch := decide) only [Function.comp_apply, cons_of_zero, cons_of_pos,
    Rew.bShift_bvar, rew_numeral]
  rfl

set_option maxHeartbeats 1000000 in
private theorem pi_specialize (c : ℕ) :
    piTemplate ⇜ ![(↑c : Semiterm ℒₒᵣ Empty 1), #0] = piFixed c := by
  simp only [piTemplate, piFixed, subst_graphFixed, Rewriting.subst,
    Semiformula.bexsLT, bexs, Rewriting.app_exs, Rewriting.app_all,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply, Rew.hom_finitary2,
    ← TransitiveRewriting.comp_app]
  simp only [Rew.q_comp_bShift_app, Rew.finitary2, Rew.subst_bvar, rew_numeral]
  simp only [q_subst, Rew.subst_comp_subst, Matrix.comp₁, Matrix.comp₂,
    Matrix.comp₃, Matrix.comp₄, Rew.subst_bvar, rew_numeral]
  simp (disch := decide) only [Function.comp_apply, cons_of_zero, cons_of_pos,
    Rew.bShift_bvar, rew_numeral]
  rfl

noncomputable def reflectionSigmaRaw (c : ℕ) : ℕ :=
  substNumeralParams 1 (⌜sigmaTemplate⌝ : ℕ) c

noncomputable def reflectionPiRaw (c : ℕ) : ℕ :=
  substNumeralParams 1 (⌜piTemplate⌝ : ℕ) c

theorem reflectionSigmaRaw_computable : Computable reflectionSigmaRaw :=
  substNumeralParam_computable 1 ⌜sigmaTemplate⌝

theorem reflectionPiRaw_computable : Computable reflectionPiRaw :=
  substNumeralParam_computable 1 ⌜piTemplate⌝

private theorem oneTail (c : ℕ) :
    ((↑c : Semiterm ℒₒᵣ Empty 1) :> fun j : Fin 1 => #j) = ![↑c,#0] := by
  funext j
  match j with
  | ⟨0,_⟩ | ⟨1,_⟩ => rfl

theorem reflectionSigmaRaw_quote (T : ArithmeticTheory) [T.Δ₁] :
    reflectionSigmaRaw (Encodable.encode T.standardProvability.prov) =
      (⌜(chUniformReflection T truthCond).sigma.val⌝ : ℕ) := by
  have hc (c : ℕ) : reflectionSigmaRaw c = (⌜sigmaFixed c⌝ : ℕ) := by
    rw [reflectionSigmaRaw, substNumeralParam_quote, oneTail, sigma_specialize]
  have hs : sigmaFixed (Encodable.encode T.standardProvability.prov) =
      (chUniformReflection T truthCond).sigma.val := rfl
  exact (hc _).trans (congrArg (fun p : ArithmeticSemisentence 1 => (⌜p⌝ : ℕ)) hs)

theorem reflectionPiRaw_quote (T : ArithmeticTheory) [T.Δ₁] :
    reflectionPiRaw (Encodable.encode T.standardProvability.prov) =
      (⌜(chUniformReflection T truthCond).pi.val⌝ : ℕ) := by
  have hc (c : ℕ) : reflectionPiRaw c = (⌜piFixed c⌝ : ℕ) := by
    rw [reflectionPiRaw, substNumeralParam_quote, oneTail, pi_specialize]
  have hs : piFixed (Encodable.encode T.standardProvability.prov) =
      (chUniformReflection T truthCond).pi.val := rfl
  exact (hc _).trans (congrArg (fun p : ArithmeticSemisentence 1 => (⌜p⌝ : ℕ)) hs)


attribute [local irreducible] reflectionSigmaRaw reflectionPiRaw
private theorem rawOr_computable : Computable (fun x : ℕ × ℕ => x.1 ^⋎ x.2) := by
  have hh : Computable (fun p : ℕ => (π₁ p) ^⋎ (π₂ p)) :=
    computable_iff_sigma1.mpr (by definability)
  have hpair : Computable (fun z : ℕ × ℕ => Nat.pair z.1 z.2) :=
    (show Primrec (fun z : ℕ × ℕ => Nat.pair z.1 z.2) from by primrec).to_comp
  exact (hh.comp hpair).of_eq (fun x => by simp [← nat_pair_eq])

/-- The actual next-stage characteristic-code update, parameterized by
the previous two axiom-characteristic codes and positive provability
code. Those three numbers carry no extra semantic certificate. -/
noncomputable def nextAxiomCodes (x : (ℕ × ℕ) × ℕ) : ℕ × ℕ :=
  (x.1.1 ^⋎ reflectionSigmaRaw x.2, x.1.2 ^⋎ reflectionPiRaw x.2)

private theorem computeNext (op : ℕ × ℕ → ℕ) (f g : ℕ → ℕ)
    (hop : Computable op) (hf : Computable f) (hg : Computable g) :
    Computable (fun x : (ℕ × ℕ) × ℕ => (op (x.1.1, f x.2), op (x.1.2, g x.2))) := by
  have hp : Computable (fun x : (ℕ × ℕ) × ℕ => f x.2) := hf.comp Computable.snd
  have hn : Computable (fun x : (ℕ × ℕ) × ℕ => g x.2) := hg.comp Computable.snd
  have hs : Computable (fun x : (ℕ × ℕ) × ℕ => x.1.1) :=
    (Computable.fst (α := ℕ) (β := ℕ)).comp (Computable.fst (α := ℕ × ℕ) (β := ℕ))
  have ht : Computable (fun x : (ℕ × ℕ) × ℕ => x.1.2) :=
    (Computable.snd (α := ℕ) (β := ℕ)).comp (Computable.fst (α := ℕ × ℕ) (β := ℕ))
  exact (hop.comp (hs.pair hp)).pair (hop.comp (ht.pair hn))

theorem nextAxiomCodes_computable : Computable nextAxiomCodes :=
  computeNext (fun p => p.1 ^⋎ p.2) reflectionSigmaRaw reflectionPiRaw
    rawOr_computable reflectionSigmaRaw_computable reflectionPiRaw_computable

noncomputable def axiomCodes (T : ArithmeticTheory) [T.Δ₁] : ℕ × ℕ :=
  (⌜T.Δ₁ch.sigma.val⌝, ⌜T.Δ₁ch.pi.val⌝)

noncomputable def stageCodes (n : ℕ) : ℕ × ℕ := axiomCodes (stage n)

private theorem nextAxiomCodes_eqAux (T U : ArithmeticTheory) [T.Δ₁] [U.Δ₁]
    (hσ : (chUniformReflection T truthCond).sigma.val = U.Δ₁ch.sigma.val)
    (hπ : (chUniformReflection T truthCond).pi.val = U.Δ₁ch.pi.val) :
    nextAxiomCodes (axiomCodes T, Encodable.encode T.standardProvability.prov) =
      axiomCodes (T ∪ U) := by
  unfold nextAxiomCodes
  rw [reflectionSigmaRaw_quote, reflectionPiRaw_quote, hσ, hπ]
  change (_,_)=
    ((⌜T.Δ₁ch.sigma.val ⋎ U.Δ₁ch.sigma.val⌝ : ℕ),
     (⌜T.Δ₁ch.pi.val ⋎ U.Δ₁ch.pi.val⌝ : ℕ))
  rfl

private abbrev full {k : ℕ} (_ : ArithmeticSemisentence k) : Prop := True

@[instance_reducible] private noncomputable def fullCh (T : ArithmeticTheory) [T.Δ₁] :
    Theory.Δ₁ (𝗥𝗙𝗡[full] T) :=
  Theory.uniformReflectionOn.delta1_of T (cond := truthCond)
    (S := fun _ _ _ _ => True)
    (fun _ _ _ => .mk (by constructor <;> intro v <;> simp [truthCond]))
    (fun _ _ => Iff.rfl)

private noncomputable def nextData (d : Σ' T : ArithmeticTheory, T.Δ₁) :
    Σ' T : ArithmeticTheory, T.Δ₁ :=
  match d with
  | ⟨U,hu⟩ =>
    letI := hu
    letI := fullCh U
    ⟨U ∪ 𝗥𝗙𝗡[full] U, inferInstance⟩

private noncomputable def packedCodes (d : Σ' T : ArithmeticTheory, T.Δ₁) : ℕ × ℕ :=
  letI := d.2
  axiomCodes d.1

private noncomputable def packedProv (d : Σ' T : ArithmeticTheory, T.Δ₁) : ℕ :=
  letI := d.2
  Encodable.encode d.1.standardProvability.prov

private theorem exactNext (d : Σ' T : ArithmeticTheory, T.Δ₁) :
    nextAxiomCodes (packedCodes d, packedProv d) = packedCodes (nextData d) := by
  rcases d with ⟨U,hu⟩
  let _ : U.Δ₁ := hu
  let _ : Theory.Δ₁ (𝗥𝗙𝗡[full] U) := fullCh U
  exact nextAxiomCodes_eqAux U (𝗥𝗙𝗡[full] U) rfl rfl

/-- Exact quote equations using the dependent upstream stage data. -/
theorem nextAxiomCodes_quote (n : ℕ) :
    nextAxiomCodes (stageCodes n, Encodable.encode (stage n).standardProvability.prov) =
      stageCodes (n+1) :=
  exactNext (stageData n)

end TruthLib.RigidityFullReflection
