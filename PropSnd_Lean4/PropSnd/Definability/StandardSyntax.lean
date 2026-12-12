import Foundation.FirstOrder.Basic.Syntax.Rew

/-! Standard syntax only: shifting ordinary free variables detects whether
a formula has any such variable. The displayed de Bruijn slots are unaffected. -/
namespace PropSnd.Definability
open LO LO.FirstOrder

private theorem noFreeTerm_of_shift {L : Language} {n : ℕ}
    (t : SyntacticSemiterm L n) (h : Rew.shift t = t) :
    t.freeVariables = ∅ := by
  induction t with
  | bvar => simp
  | fvar x =>
    exfalso
    simp at h
  | func f v ih =>
    have hv : (fun i => Rew.shift (v i)) = v := by
      simpa [Rew.shift_func] using h
    simp [Semiterm.freeVariables_func, Finset.biUnion_eq_empty, fun i => ih i (congrFun hv i)]

theorem noFreeFormula_of_shift {L : Language} {n : ℕ}
    (φ : SyntacticSemiformula L n) (h : Rewriting.shift φ = φ) :
    φ.freeVariables = ∅ := by
  induction φ using Semiformula.rec' with
  | hverum => simp
  | hfalsum => simp
  | hrel R v =>
    have hv : (fun i => Rew.shift (v i)) = v := by
      simpa [Rewriting.shift, Semiformula.rew_rel] using h
    simp [Semiformula.freeVariables_rel, Finset.biUnion_eq_empty,
      fun i => noFreeTerm_of_shift (v i) (congrFun hv i)]
  | hnrel R v =>
    have hv : (fun i => Rew.shift (v i)) = v := by
      simpa [Rewriting.shift, Semiformula.rew_nrel] using h
    simp [Semiformula.freeVariables_nrel, Finset.biUnion_eq_empty,
      fun i => noFreeTerm_of_shift (v i) (congrFun hv i)]
  | hand φ ψ ihφ ihψ =>
    have hh : Rewriting.shift φ = φ ∧ Rewriting.shift ψ = ψ := by
      simpa [Rewriting.shift] using h
    simp [ihφ hh.1, ihψ hh.2]
  | hor φ ψ ihφ ihψ =>
    have hh : Rewriting.shift φ = φ ∧ Rewriting.shift ψ = ψ := by
      simpa [Rewriting.shift] using h
    simp [ihφ hh.1, ihψ hh.2]
  | hall φ ih =>
    simp [ih (by simpa [Rewriting.shift] using h)]
  | hex φ ih =>
    simp [ih (by simpa [Rewriting.shift] using h)]

theorem standardEmb_shift {L : Language} {n : ℕ} (φ : Semisentence L n) :
    Rewriting.shift (Rewriting.emb φ : SyntacticSemiformula L n) = Rewriting.emb φ :=
  Semiformula.rew_eq_self_of (fun _ => rfl) (by simp [Semiformula.FVar?])

end PropSnd.Definability
