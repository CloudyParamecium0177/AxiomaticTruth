import TruthLib.EAFormulaTemplates
import TruthLib.EAPackedLookup

/-! Paper III's padded, quadratic-bit table for F values. The intermediate
course-of-values existence proof constructs a larger coded set; this file
recodes it to the manuscript's rectangular table, in the same EA model. -/
namespace TruthLib.EAFormulaTemplates
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem F_locallyDelta0 (p : Templates V) (sk : Skeleton V) (s : V) :
    LocallyDelta0Function₁ (F p sk s) := by
  let c := construction p sk
  change LocallyDelta0Function₁ (fun i => c.result (fun _ => s) i)
  let vi := LocallyDelta0Function.var (V := V) (0:Fin 1)
  have hh := c.result_locallyDelta0.comp_cons vi
    (fun _ => LocallyDelta0Function.const s)
  convert hh using 2
  rfl

private theorem divLocal : LocallyDelta0Function₂ ((· / ·) : V → V → V) where
  graph := LocallyDelta0.of_definable div_definable
  bounded X := ⟨X,fun _ hv => (Arithmetic.div_le _ _).trans (hv 0)⟩

private theorem modLocal : LocallyDelta0Function₂ ((· % ·) : V → V → V) := by
  have h := LocallyDelta0Function.sub.comp₂ (LocallyDelta0Function.var (V := V) (0:Fin 2))
    (LocallyDelta0Function.mul.comp₂ (LocallyDelta0Function.var (V := V) (1:Fin 2)) divLocal)
  exact h

/-- All F codes for the first m token rows can be read from a single
leading-one word of exactly m(3Cm+1) bits. Here C is the maximum fixed
literal length; both m and the row number are model-internal. -/
theorem F_packed_table (p : Templates V) (sk : Skeleton V) (s m : V) :
    let w := p.width*3*m+1
    ∃ t : V, 0 < t ∧ log t = m*w ∧ t < Exp.exp (m*w+1) ∧
      ∀ i < m, F p sk s i < Exp.exp w ∧
        ∀ j < w, (j ∈ F p sk s i ↔ i*w+j ∈ t) := by
  let w := p.width*3*m+1
  let P (q : V) := q%w ∈ F p sk s (q/w)
  have hP : LocallyDelta0Pred P :=
    (LocallyDelta0.of_definable (R := fun v : Fin 2 → V => v 0 ∈ v 1) EA.mem_definable).comp₂
      (modLocal.comp₂ (.var 0) (.const w))
      ((F_locallyDelta0 p sk s).comp₁ (divLocal.comp₂ (.var 0) (.const w)))
  obtain ⟨Q,hQ,hagree⟩ := hP (m*w)
  let R (q : V) := Q ![q]
  have hR : 𝚺ᴬ₀.DefinablePred R :=
    (hQ.retraction (![0] : Fin 1 → Fin 1)).of_iff (fun v => by
      change Q ![v 0] ↔ Q _
      apply iff_of_eq
      apply congrArg Q
      funext i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      rfl)
  obtain ⟨t,hpos,hlen,hbound,hr⟩ := TruthLib.EAStrings.packedTable hR m w
  refine ⟨t,hpos,hlen,hbound,?_⟩
  intro i hi
  refine ⟨?_,?_⟩
  · have hl := F_log_le p sk s i
    have hi' := (sk.span_le s i).trans (lt_iff_succ_le.mp hi)
    exact (TruthLib.EAStrings.code_lt (F_pos _ _ _ _)).trans_le
      (EA.exp_monotone_le.mpr (add_le_add_left
        (hl.trans (Arithmetic.mul_le_mul_left hi')) 1))
  · intro j hj
    have hq : i*w+j ≤ m*w :=
      (add_lt_add_right hj _).le.trans (by
        rw [← add_one_mul]
        exact Arithmetic.mul_le_mul_right (lt_iff_succ_le.mp hi))
    have hspec : P (i*w+j) ↔ R (i*w+j) :=
      hagree ![i*w+j] (fun k => by simpa [Fin.eq_zero k] using hq)
    rw [hr i hi j hj, ← hspec]
    have hj' : j < w := hj
    change j ∈ F p sk s i ↔ (i*w+j)%w ∈ F p sk s ((i*w+j)/w)
    rw [Arithmetic.mod_mul_add_of_lt i w hj', Arithmetic.div_mul_add i w hj']
  
end TruthLib.EAFormulaTemplates
