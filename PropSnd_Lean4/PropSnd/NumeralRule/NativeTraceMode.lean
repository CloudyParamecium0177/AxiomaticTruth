import PropSnd.NumeralRule.NativeTraceTerms

namespace PropSnd.NumeralRule.NativeTrace
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open PropSnd.Arithmetic PropSnd.Definability
open ATPortableBounded.GroundTrace
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000


open NamedEncode NativeOpen
open private bShift_closed from PropSnd.NumeralRule.NativeOpenFormulaProgram

theorem closed_bshift {z : V} (hz : IsTerm ℒₒᵣ z) : termBShift ℒₒᵣ z = z :=
  bShift_closed z hz

theorem stack_exists {z : V} (hz : IsTerm ℒₒᵣ z) (d : V) : ∃ w, Stack d z w := by
  induction d using paInd
  · arith_def
  case z => exact ⟨_,stack₀ _ hz⟩
  case step d ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨_,hw.qVec (closed_bshift hz)⟩

def allowed : Option V → Prop
  | none => True
  | some z => IsTerm ℒₒᵣ z

def slots : Option V → V → V
  | none, k => k
  | some _, k => k + 1

def termResult : Option V → V → V → V
  | none, _, t => t
  | some z, k, t => termOut k z t

def formulaResult : Option V → V → V → V
  | none, _, p => neg ℒₒᵣ p
  | some z, k, p => formulaOut k z p

def TermTable (r : Option V) (B : V) (T : Table V) : Prop :=
  ∀ k t v, T.seen k t v ↔ t+k ≤ B ∧ TT (slots r k) t ∧ v = termResult r k t

def FormulaTable (r : Option V) (B : V) (F : Table V) : Prop :=
  ∀ k p q, F.seen k p q ↔ p+k ≤ B ∧ FF (slots r k) p ∧ q = formulaResult r k p

theorem make_term_table (r : Option V) (B : V) : ∃ T, TermTable r B T := by
  haveI : Language.DefinableRel ℒₒᵣ (fun k t => TT (slots r k) t) := by
    cases r <;> simp only [TT,slots] <;> arith_def
  haveI : Language.DefinableFunction₂ ℒₒᵣ (termResult r) := by
    cases r with
    | none => exact Language.DefinableFunction.projection 1
    | some z =>
      change Language.DefinableFunction₂ ℒₒᵣ (fun k t => termOut k z t)
      unfold termOut; arith_def
  exact make_table (fun k t => TT (slots r k) t) (termResult r) B

theorem make_formula_table (r : Option V) (B : V) : ∃ F, FormulaTable r B F := by
  haveI : Language.DefinableRel ℒₒᵣ (fun k p => FF (slots r k) p) := by
    cases r <;> simp only [FF,slots] <;> arith_def
  haveI : Language.DefinableFunction₂ ℒₒᵣ (formulaResult r) := by
    cases r with
    | none =>
      change Language.DefinableFunction₂ ℒₒᵣ (fun (_ p : V) => neg ℒₒᵣ p)
      arith_def
    | some z =>
      change Language.DefinableFunction₂ ℒₒᵣ (fun k p => formulaOut k z p)
      unfold formulaOut; arith_def
  exact make_table (fun k p => FF (slots r k) p) (formulaResult r) B

theorem TermTable.child {r : Option V} {B k x t : V} {T : Table V} (hT : TermTable r B T)
    (hB : x+k ≤ B) (ht : TT (slots r k) t) (h : t < x) : T.seen k t (termResult r k t) :=
  (hT _ _ _).mpr ⟨(add_le_add_right h.le k).trans hB,ht,rfl⟩

theorem FormulaTable.child {r : Option V} {B k x p : V} {F : Table V} (hF : FormulaTable r B F)
    (hB : x+k ≤ B) (hp : FF (slots r k) p) (h : p < x) : F.seen k p (formulaResult r k p) :=
  (hF _ _ _).mpr ⟨(add_le_add_right h.le k).trans hB,hp,rfl⟩

theorem FormulaTable.body {r : Option V} {B k x p : V} {F : Table V} (hF : FormulaTable r B F)
    (hB : x+k ≤ B) (hp : FF (slots r k + 1) p) (h : p < x) :
    F.seen (k+1) p (formulaResult r (k+1) p) := by
  have h₁ : p+1 ≤ x := not_lt.mp (fun hl => (lt_succ_iff_le.mp hl).not_gt h)
  refine (hF _ _ _).mpr ⟨?_,?_,rfl⟩
  · rw [show p+(k+1)=p+1+k by ac_rfl]
    exact (add_le_add_right h₁ k).trans hB
  · cases r <;> exact hp

end
end PropSnd.NumeralRule.NativeTrace
