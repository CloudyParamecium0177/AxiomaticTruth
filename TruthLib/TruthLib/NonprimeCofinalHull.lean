import AlphaCentauri.Model.Basic

namespace TruthLib.DefinableElements
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Tarski.Structure
open FFL.FirstOrder.Semiformula
set_option maxHeartbeats 100000

variable {K N : Type} [ORingStructure K] [ORingStructure N]
  [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/-- The downward closure of an arithmetic embedding is an actual closed cut;
cofinality refers to the image in this cut, not necessarily in the ambient model. -/
def imageHull (ι : K ↪ₛ[ℒₒᵣ] N) : ClosedCut N where
  carrier := {a | ∃ k : K, a < ι k}
  succ_mem := by
    rintro a ⟨k, hk⟩
    exact ⟨k+1, by simpa [HomClass.map_add, HomClass.map_one] using (add_lt_add_right hk 1)⟩
  mem_of_lt := by
    rintro a b h ⟨k, hk⟩
    exact ⟨k, h.trans hk⟩
  zero_mem := ⟨1, by simp [HomClass.map_one]⟩
  one_mem := ⟨1+1, by simp [HomClass.map_add, HomClass.map_one]⟩
  add_mem := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨k+l, by simpa [HomClass.map_add] using add_lt_add hk hl⟩
  mul_mem := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k*l, ?_⟩
    rw [HomClass.map_mul]
    exact (mul_le_mul_of_nonneg_right hk.le zero_le).trans_lt
      (mul_lt_mul_of_pos_left hl (zero_le.trans_lt hk))

theorem mem_imageHull (ι : K ↪ₛ[ℒₒᵣ] N) (k : K) : ι k ∈ (imageHull ι).carrier :=
  ⟨k+1, by simp [HomClass.map_add, HomClass.map_one]⟩

/-- A standard finite tuple in the cut has a common strict bound in the image. -/
theorem imageHull_tuple_bound [K↓[ℒₒᵣ] ⊧* 𝗣𝗔] (ι : K ↪ₛ[ℒₒᵣ] N)
    {n : ℕ} (v : Fin n → N) (h : ∀ i, v i ∈ (imageHull ι).carrier) :
    ∃ k, ∀ i, v i < ι k := by
  induction n with
  | zero => exact ⟨0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := ih (v ·.succ) (fun i => h i.succ)
    refine ⟨max a b, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      exact ha.trans_le (by rw [← not_lt, EmbeddingClass.map_lt_map_iff ι]; exact not_lt.mpr (le_max_left _ _))
    | succ i =>
      exact (hb i).trans_le (by rw [← not_lt, EmbeddingClass.map_lt_map_iff ι]; exact not_lt.mpr (le_max_right _ _))

/-- Tarski–Vaught for the actual closed cut using the upstream criterion;
the input requires the witness for the whole matrix, not just preservation of
the existence formula. -/
def imageHullElementary (ι : K ↪ₛ[ℒₒᵣ] N)
    (h : ∀ {n : ℕ} (φ : Semiformula ℒₒᵣ ℕ (n+1)) (v : Fin n → N) (f : ℕ → N),
      (∀ j, v j ∈ (imageHull ι).carrier) → (∀ j, f j ∈ (imageHull ι).carrier) →
      (∃ x, φ.Eval (x :> v) f) → ∃ x ∈ (imageHull ι).carrier, φ.Eval (x :> v) f) :
    (imageHull ι).carrier ≼ₑ[ℒₒᵣ] N where
  emb := (imageHull ι).endExtension.emb
  isElementary := by
    apply IsElementary.of_tarskiVaught
    intro n φ v f hex
    obtain ⟨x, hx, hv⟩ := h φ (Subtype.val ∘ v) (Subtype.val ∘ f)
      (fun j => (v j).2) (fun j => (f j).2) hex
    exact ⟨⟨x, hx⟩, hv⟩
/-- Supply only a witness lemma for semisentences. Free variables in the 
Tarski–Vaught test reduce to a finite extra block of bound variables. -/
def imageHullElementaryOfBound (ι : K ↪ₛ[ℒₒᵣ] N)
    (h : ∀ {n : ℕ} (φ : Semisentence ℒₒᵣ (n+1)) (v : Fin n → N),
      (∀ j, v j ∈ (imageHull ι).carrier) →
      (∃ x, N ⊧/(x :> v) φ) → ∃ x ∈ (imageHull ι).carrier, N ⊧/(x :> v) φ) :
    (imageHull ι).carrier ≼ₑ[ℒₒᵣ] N := by
  apply imageHullElementary ι
  intro n φ v f hv hf hex
  let m := φ.fvSup + 1
  let F (j : Fin m) : N := f j
  let p := Fin.append v F
  let ω : Rew ℒₒᵣ ℕ (n+1) Empty (n+m+1) :=
    Rew.bind (fun i => #(Fin.cases 0 (fun j : Fin n => (j.castAdd m).succ) i))
      (fun j => #((Fin.natAdd n ⟨min j φ.fvSup, by omega⟩).succ))
  let ψ := ω ▹ φ
  have hp (j : Fin (n+m)) : p j ∈ (imageHull ι).carrier := by
    refine Fin.addCases (motive := fun j => p j ∈ (imageHull ι).carrier) ?_ ?_ j
    · intro a; simpa [p] using hv a
    · intro b; simpa [p, F] using hf b
  have step (x : N) : (N ⊧/(x :> p) ψ) ↔ φ.Eval (x :> v) f := by
    have he : Function.funEqOn φ.FVar? (fun j ↦ f (min j φ.fvSup)) f := by
      intro j hj
      simp [(lt_fvSup_of_fvar? hj).le]
    have hr : (N ⊧/(x :> p) ψ) ↔ φ.Eval (x :> v) (fun j => f (min j φ.fvSup)) := by
      dsimp only [ψ]
      rw [eval_rew]
      have eEq :
          (Semiterm.val (x :> p) Empty.elim ∘ ⇑ω ∘ Semiterm.bvar) = x :> v := by
        funext i
        cases i using Fin.cases with
        | zero => simp [ω, Function.comp_def]
        | succ i => simp [ω, p, Function.comp_def]
      have fEq :
          (Semiterm.val (x :> p) Empty.elim ∘ ⇑ω ∘ Semiterm.fvar) =
            (fun j => f (min j φ.fvSup)) := by
        funext j
        change p (Fin.natAdd n (⟨min j φ.fvSup, by omega⟩ : Fin m)) = _
        exact Fin.append_right v F _
      rw [eEq, fEq]
    exact hr.trans (eval_iff_of_funEqOn φ he)
  obtain ⟨x, hx, hψ⟩ := h ψ p hp (by
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, (step x).mpr hx⟩)
  exact ⟨x, hx, (step x).mp hψ⟩
/-- The original copy inside its cut is an arithmetic embedding. -/
def imageHullFactor (ι : K ↪ₛ[ℒₒᵣ] N) : K ↪ₛ[ℒₒᵣ] (imageHull ι).carrier where
  toFun k := ⟨ι k, mem_imageHull ι k⟩
  func' f v := by
    apply Subtype.ext
    have hh := ι.func' f v
    cases f <;> exact hh
  rel' r v h := by
    cases r
    · exact Subtype.ext (ι.rel' _ v h)
    · exact ι.rel' _ v h
  toFun_inj := fun a b eq => ι.toFun_inj (congrArg Subtype.val eq)
  rel_inv' r v h := by
    cases r
    · exact ι.rel_inv' _ v (congrArg Subtype.val h)
    · exact ι.rel_inv' _ v h

theorem imageHullFactor_cofinal (ι : K ↪ₛ[ℒₒᵣ] N)
    (x : (imageHull ι).carrier) : ∃ k, x < imageHullFactor ι k :=
  x.property

/-- Factor the elementary embedding through an elementary image hull. -/
def imageHullFactorElementary (ι : K ≼ₑ[ℒₒᵣ] N)
    (h : IsElementary (fun {_} _ ↦ True) (imageHull ι.emb).endExtension.emb) :
    K ≼ₑ[ℒₒᵣ] (imageHull ι.emb).carrier where
  emb := imageHullFactor ι.emb
  isElementary := by
    intro n φ _ v f
    exact (h trivial (imageHullFactor ι.emb ∘ v) (imageHullFactor ι.emb ∘ f)).symm.trans
      (ι.isElementary trivial v f)

end TruthLib.DefinableElements
