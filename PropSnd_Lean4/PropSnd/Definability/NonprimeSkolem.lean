import PropSnd.Definability.NonprimeTuple

namespace PropSnd.Definability.Nonprime
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗣𝗔]

theorem definableLeast {P : M → Prop} [Language.DefinablePred ℒₒᵣ P]
    (ex : ∃ x, P x) : ∃ y, P y ∧ ∀ z < y, ¬ P z := by
  suffices h : ∀ b : M, (∃ x < b, P x) → ∃ y, P y ∧ ∀ z < y, ¬ P z by
    obtain ⟨x,hx⟩ := ex
    exact h (x+1) ⟨x, by simp, hx⟩
  intro b
  induction b using paInd
  · definability
  case z => simp
  case step b ih =>
    intro h
    by_cases hb : ∃ x < b, P x
    · exact ih hb
    · obtain ⟨x,hx,hP⟩ := h
      have hx' : x = b := by
        rcases le_iff_eq_or_lt.mp (lt_succ_iff_le.mp hx) with h | h
        · exact h
        · exact False.elim (hb ⟨x,h,hP⟩)
      exact ⟨b, hx' ▸ hP, fun z hz hp => hb ⟨z,hz,hp⟩⟩

private def leastGraph {n : ℕ} (φ : Semisentence ℒₒᵣ (n+1)) :
    Semisentence ℒₒᵣ (n+1) :=
  (φ ⋏ (∀' ((“z y. z < y” : Semisentence ℒₒᵣ 2) ⇜ ![#0,#1] ➝
    ∼(φ ⇜ (#0 :> fun i => #i.succ.succ))))) ⋎
      ((“y. y = 0” : Semisentence ℒₒᵣ 1) ⇜ ![#0] ⋏
        ∼(∃' (φ ⇜ (#0 :> fun i => #i.succ.succ))))

omit [M ⊧ₘ* 𝗣𝗔] in
private theorem evalLeastGraph {n : ℕ} (φ : Semisentence ℒₒᵣ (n+1))
    (v : Fin n → M) (y : M) :
    Semiformula.Evalbm M (y :> v) (leastGraph φ) ↔
      (Semiformula.Evalbm M (y :> v) φ ∧
        ∀ z < y, ¬Semiformula.Evalbm M (z :> v) φ) ∨
      (y = 0 ∧ ¬ ∃ z, Semiformula.Evalbm M (z :> v) φ) := by
  have h (x : M) : (fun i => Semiterm.val (standardModel M) (x :> y :> v) Empty.elim
      ((#0 :> fun i : Fin n => (#i.succ.succ : Semiterm ℒₒᵣ Empty (n+2))) i)) = x :> v := by
    funext i; cases i using Fin.cases <;> rfl
  simp [leastGraph, h]

omit [M ⊧ₘ* 𝗣𝗔] in
private theorem matrixDefinable {n : ℕ} (φ : Semisentence ℒₒᵣ (n+1))
    (v : Fin n → M) : Language.DefinablePred ℒₒᵣ (fun y => Semiformula.Evalbm M (y :> v) φ) := by
  let φ' : Semiformula ℒₒᵣ M 1 := (Rewriting.emb φ : Semiformula ℒₒᵣ M (n+1)) ⇜
    (#0 :> fun i => &(v i))
  refine ⟨φ', ?_⟩
  intro w
  have h : (fun i => Semiterm.val (standardModel M) w id
      ((#0 :> fun i : Fin n => (&(v i) : Semiterm ℒₒᵣ M 1)) i)) = w 0 :> v := by
    funext i; cases i using Fin.cases <;> rfl
  simp [φ', Semiformula.eval_substs, h]

private theorem leastUnique {n : ℕ} (φ : Semisentence ℒₒᵣ (n+1))
    (v : Fin n → M) : ∃! y, Semiformula.Evalbm M (y :> v) (leastGraph φ) := by
      haveI := matrixDefinable φ v
      by_cases ex : ∃ x, Semiformula.Evalbm M (x :> v) φ
      · obtain ⟨y,hy,hmin⟩ := definableLeast ex
        refine ⟨y, (evalLeastGraph φ v y).mpr (.inl ⟨hy,hmin⟩), ?_⟩
        intro z hz
        rcases (evalLeastGraph φ v z).mp hz with ⟨hz,hzmin⟩ | ⟨_, no⟩
        · rcases lt_trichotomy z y with h | h | h
          · exact False.elim (hmin z h hz)
          · exact h
          · exact False.elim (hzmin y h hy)
        · exact False.elim (no ex)
      · refine ⟨0, (evalLeastGraph φ v 0).mpr (.inr ⟨rfl,ex⟩), ?_⟩
        intro y hy
        rcases (evalLeastGraph φ v y).mp hy with ⟨hy,_⟩ | ⟨hy,_⟩
        · exact False.elim (ex ⟨y,hy⟩)
        · exact hy

private noncomputable def leastValue {n : ℕ} (φ : Semisentence ℒₒᵣ (n+1))
    (v : Fin n → M) : M := Classical.choose (leastUnique φ v)

private theorem leastValue_spec {n : ℕ} (φ : Semisentence ℒₒᵣ (n+1))
    (v : Fin n → M) (y : M) :
    Semiformula.Evalbm M (y :> v) (leastGraph φ) ↔ y = leastValue φ v :=
  ⟨(Classical.choose_spec (leastUnique φ v)).2 y,
    fun hy => hy.symm ▸ (Classical.choose_spec (leastUnique φ v)).1⟩

private instance leastValue_def {n : ℕ} (φ : Semisentence ℒₒᵣ (n+1)) :
    Language.DefinableFunction ℒₒᵣ (leastValue (M := M) φ) := by
  refine ⟨Rewriting.emb (leastGraph φ), ?_⟩
  intro w
  have h : w 0 :> (w ·.succ) = w := by funext i; cases i using Fin.cases <;> rfl
  simpa only [Semiformula.eval_emb, h] using leastValue_spec φ (w ·.succ) (w 0)

private theorem boundLeast {n : ℕ} (φ : Semisentence ℒₒᵣ (n+1)) (b : M) (hb : 0 < b) :
    ∃ m : M, ∀ v : Fin n → M, (∀ i, v i < b) →
      (∃ x, Semiformula.Evalbm M (x :> v) φ) →
      ∃ x ≤ m, Semiformula.Evalbm M (x :> v) φ := by
  obtain ⟨w, _, hm⟩ := arithmetic_box_max (leastValue φ) b hb
  refine ⟨leastValue φ w, fun v hv ex => ?_⟩
  rcases (evalLeastGraph φ v _).mp ((leastValue_spec φ v _).mpr rfl) with h | h
  · exact ⟨_, hm v hv, h.1⟩
  · exact False.elim (h.2 ex)

end PropSnd.Definability.Nonprime
