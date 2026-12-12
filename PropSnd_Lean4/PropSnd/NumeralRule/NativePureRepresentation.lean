import PropSnd.NumeralRule.PortableArithmetic
import PropSnd.NumeralRule.NativeTraceChosen

namespace PropSnd.NumeralRule.NativeTrace
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open ATPortableBounded.GroundTrace
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V]
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000


/-- Every standard native term has its ordinary arithmetic meaning in
the common term grammar. The valuation of free names is unconstrained. -/
theorem pure_term (V : Type) [ORingStructure V] {n : ℕ} (t : Semiterm ℒₒᵣ ℕ n) :
    ∃ u : PureTerm n, ∀ (e : Fin n → V) (v : ℕ → V), u.val e v = Semiterm.valm V e v t := by
  induction t with
  | bvar i => exact ⟨.bvar i,fun _ _ => rfl⟩
  | fvar i => exact ⟨.fvar i,fun _ _ => rfl⟩
  | func f w ih =>
    cases f with
    | zero => exact ⟨.zero,fun _ _ => rfl⟩
    | one => exact ⟨.one,fun _ _ => rfl⟩
    | add =>
      obtain ⟨a,ha⟩ := ih 0
      obtain ⟨b,hb⟩ := ih 1
      exact ⟨.add a b, fun e v => congrArg₂ (· + ·) (ha e v) (hb e v)⟩
    | mul =>
      obtain ⟨a,ha⟩ := ih 0
      obtain ⟨b,hb⟩ := ih 1
      exact ⟨.mul a b, fun e v => congrArg₂ (· * ·) (ha e v) (hb e v)⟩

omit [ORingStructure V] in
theorem push_eq {n : ℕ} (x : V) (e : Fin n → V) : Fin.cases x e = (x :> e) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem pure_formula (V : Type) [ORingStructure V] {n : ℕ} (p : Semiformula ℒₒᵣ ℕ n) :
    ∃ q : PureFormula n, ∀ (e : Fin n → V) (v : ℕ → V),
      q.holds e v ↔ Semiformula.Evalm V e v p := by
  induction p using Semiformula.rec' with
  | hrel j w =>
    cases j with
    | eq =>
      obtain ⟨a,ha⟩ := pure_term V (w 0)
      obtain ⟨b,hb⟩ := pure_term V (w 1)
      exact ⟨.eq a b,fun e v => iff_of_eq (congrArg₂ Eq (ha e v) (hb e v))⟩
    | lt =>
      obtain ⟨a,ha⟩ := pure_term V (w 0)
      obtain ⟨b,hb⟩ := pure_term V (w 1)
      exact ⟨.less a b,fun e v => iff_of_eq (congrArg₂ LT.lt (ha e v) (hb e v))⟩
  | hnrel j w =>
    cases j with
    | eq =>
      obtain ⟨a,ha⟩ := pure_term V (w 0)
      obtain ⟨b,hb⟩ := pure_term V (w 1)
      exact ⟨.neg (.eq a b),fun e v => not_congr (iff_of_eq (congrArg₂ Eq (ha e v) (hb e v)))⟩
    | lt =>
      obtain ⟨a,ha⟩ := pure_term V (w 0)
      obtain ⟨b,hb⟩ := pure_term V (w 1)
      exact ⟨.neg (.less a b),fun e v => not_congr (iff_of_eq (congrArg₂ LT.lt (ha e v) (hb e v)))⟩
  | hverum => exact ⟨.verum,fun _ _ => Iff.rfl⟩
  | hfalsum => exact ⟨.falsum,fun _ _ => Iff.rfl⟩
  | hand p q ihp ihq =>
    obtain ⟨a,ha⟩ := ihp
    obtain ⟨b,hb⟩ := ihq
    exact ⟨.conj a b,fun e v => and_congr (ha e v) (hb e v)⟩
  | hor p q ihp ihq =>
    obtain ⟨a,ha⟩ := ihp
    obtain ⟨b,hb⟩ := ihq
    exact ⟨.disj a b,fun e v => or_congr (ha e v) (hb e v)⟩
  | hall p ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨.all a,fun e v => ?_⟩
    rw [PureFormula.holds]
    exact forall_congr' (fun x => by rw [push_eq]; exact ha _ _)
  | hex p ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨.exs a,fun e v => ?_⟩
    rw [PureFormula.holds]
    exact exists_congr (fun x => by rw [push_eq]; exact ha _ _)

end
end PropSnd.NumeralRule.NativeTrace
