import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.Interpretation

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Hilbert PropSnd.Witness
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem qt_map_same (s : Fin n → Fin n) (a : Fin n → V) :
    ∀ t : ClosedSemiterm ℒₒᵣ n, qt a (Rew.map s id t) = qt (a ∘ s) t
  | #i => rfl
  | &x => x.elim
  | .func .zero _ => rfl
  | .func .one _ => rfl
  | .func .add v => by simp [Rew.func,qt,qt_map_same]
  | .func .mul v => by simp [Rew.func,qt,qt_map_same]

omit [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] in
private theorem cons_map_same (z : V) (a : Fin n → V) (s : Fin n → Fin n) :
    (z :> a) ∘ (0 :> Fin.succ ∘ s) = z :> (a ∘ s) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

theorem qf_map_same (b : ℕ) :
    ∀ {n : ℕ} (φ : Semisentence ℒₒᵣ n) (s : Fin n → Fin n) (a : Fin n → V),
      qf b a (Rew.map s id ▹ φ) = qf b (a ∘ s) φ
  | _, .verum, s, a => rfl
  | _, .falsum, s, a => rfl
  | _, .rel .eq v, s, a => by simp [FirstOrder.Semiformula.rew_rel,qf,qt_map_same]
  | _, .nrel .eq v, s, a => by simp [FirstOrder.Semiformula.rew_nrel,qf,qt_map_same]
  | _, .rel .lt v, s, a => by simp [FirstOrder.Semiformula.rew_rel,qf,qt_map_same]
  | _, .nrel .lt v, s, a => by simp [FirstOrder.Semiformula.rew_nrel,qf,qt_map_same]
  | _, .and p q, s, a => by
    change Code.and (qf b a (Rew.map s id ▹ p)) (qf b a (Rew.map s id ▹ q)) = _
    rw [qf_map_same b p s a,qf_map_same b q s a]
    rfl
  | _, .or p q, s, a => by
    change Code.or (qf b a (Rew.map s id ▹ p)) (qf b a (Rew.map s id ▹ q)) = _
    rw [qf_map_same b p s a,qf_map_same b q s a]
    rfl
  | n, .all p, s, a => by
    change Code.allQ (bname b n)
      (qf b (variableTerm (bname b n) :> a) ((Rew.map s id).q ▹ p)) = _
    rw [Rew.q_map,qf_map_same b p (0 :> Fin.succ ∘ s) (variableTerm (bname b n) :> a),
      cons_map_same]
    rfl
  | n, .ex p, s, a => by
    change Code.exQ (bname b n)
      (qf b (variableTerm (bname b n) :> a) ((Rew.map s id).q ▹ p)) = _
    rw [Rew.q_map,qf_map_same b p (0 :> Fin.succ ∘ s) (variableTerm (bname b n) :> a),
      cons_map_same]
    rfl

private theorem qf_swap_ex (F : Semisentence ℒₒᵣ 3) (m u : V) :
    qf 3 ![m,u] (∃' (Rew.subst
      (![ #2,#1,#0] : Fin 3 → ClosedSemiterm ℒₒᵣ 3) ▹ F)) =
      exQ (bname 3 2) (qf 3 ![u,m,variableTerm (bname 3 2)] F) := by
  let σ : Fin 3 → Fin 3 := ![2,1,0]
  have e : (Rew.subst (![ #2,#1,#0] : Fin 3 → ClosedSemiterm ℒₒᵣ 3)) = Rew.map σ id := by
    ext j
    · fin_cases j <;> rfl
    · exact j.elim
  rw [e]
  change exQ (bname 3 2)
    (qf 3 (variableTerm (bname 3 2) :> ![m,u]) (Rew.map σ id ▹ F)) = _
  rw [qf_map_same]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem literal_inRange_split (m u : V) :
    qf 3 ![num m,u] Internal.inRange =
      exQ (bname 3 2) (qf 3 ![u,num m,variableTerm (bname 3 2)] instanceGraph) :=
  qf_swap_ex instanceGraph (num m) u

end
end PropSnd.NumeralRule.PositiveHistory
