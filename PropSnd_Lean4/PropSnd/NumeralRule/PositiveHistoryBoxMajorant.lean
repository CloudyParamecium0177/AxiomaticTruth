import PropSnd.NumeralRule.PositiveHistoryCompatibility
import PropSnd.NumeralRule.PositiveHistoryDepth

/-! A cap-independent arithmetic majorant for finitely many fixed
query-producing programs. Each program takes a nested six-slot tuple;
unused slots can be ignored. The scan is internal PA arithmetic. -/
namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic
open scoped LO.FirstOrder.Arithmetic

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def prefixMaxStep (P : Program) : Program := maxP .acc (.call P .k)
def prefixMaxP (P : Program) : Program := Program.loop .arg .zero .zero (prefixMaxStep P)

@[simp] theorem prefixMax_zero (P : Program) : (prefixMaxP P).eval (0:V) = 0 := by
  simp [prefixMaxP,Program.loop]

theorem prefixMax_succ (P : Program) (n : V) :
    (prefixMaxP P).eval (n+1) = max ((prefixMaxP P).eval n) (P.eval n) := by
  simp [prefixMaxP,prefixMaxStep,Program.loop,Program.k,Program.acc]

theorem prefixMax_bounds (P : Program) (n : V) :
    ∀ x < n, P.eval x ≤ (prefixMaxP P).eval n := by
  induction n using paInd
  · arith_def
  case z => simp
  case step n hn =>
    intro x hx
    rw [prefixMax_succ]
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hx) with hi | rfl
    · exact (hn x hi).trans (le_max_left _ _)
    · exact le_max_right _ _

def maxOutputsP : List Program → Program
  | [] => .zero
  | P::ps => maxP P (maxOutputsP ps)

theorem maxOutputs_bounds {ps : List Program} {P : Program} (h : P ∈ ps) (x : V) :
    P.eval x ≤ (maxOutputsP ps).eval x := by
  induction ps with
  | nil => simp at h
  | cons Q qs ih =>
    rw [List.mem_cons] at h
    simp only [maxOutputsP,maxP_eval]
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

noncomputable def boxInput (x₀ x₁ x₂ x₃ x₄ x₅ : V) : V :=
  ⟪x₀,⟪x₁,⟪x₂,⟪x₃,⟪x₄,x₅⟫⟫⟫⟫⟫

def boxInputP (x : Program) : Program :=
  .pair x (.pair x (.pair x (.pair x (.pair x x))))

def boxedMajorantP (ps : List Program) : Program :=
  let b := maxP (.fst .arg) (.snd .arg)
  maxP b (.call (prefixMaxP (maxOutputsP ps)) (.plus (boxInputP b) .one))

theorem boxedMajorant_bounds (ps : List Program) {P : Program} (mem : P ∈ ps)
    (b g x₀ x₁ x₂ x₃ x₄ x₅ : V)
    (h₀ : x₀ ≤ max b g) (h₁ : x₁ ≤ max b g) (h₂ : x₂ ≤ max b g)
    (h₃ : x₃ ≤ max b g) (h₄ : x₄ ≤ max b g) (h₅ : x₅ ≤ max b g) :
    P.eval (boxInput x₀ x₁ x₂ x₃ x₄ x₅) ≤ (boxedMajorantP ps).eval ⟪b,g⟫ := by
  let B := max b g
  let x := boxInput x₀ x₁ x₂ x₃ x₄ x₅
  have hb : x ≤ boxInput B B B B B B :=
    pair_le_pair h₀ (pair_le_pair h₁ (pair_le_pair h₂ (pair_le_pair h₃ (pair_le_pair h₄ h₅))))
  have hs := (maxOutputs_bounds mem x).trans
    (prefixMax_bounds (maxOutputsP ps) (boxInput B B B B B B + 1) x (lt_succ_iff_le.mpr hb))
  exact hs.trans (by simp [boxedMajorantP,boxInputP,boxInput,B])

theorem boxedMajorant_input_bound (ps : List Program) (b g : V) :
    max b g ≤ (boxedMajorantP ps).eval ⟪b,g⟫ := by
  simp [boxedMajorantP]

def boxedMajorant (ps : List Program) : Semisentence ℒₒᵣ 4 :=
  “b g a s. !(binaryApp (boxedMajorantP ps)) a b g”

theorem boxedMajorant_read (ps : List Program) (b g a s : V) :
    Semiformula.Evalbm V ![b,g,a,s] (boxedMajorant ps) ↔
      a = (boxedMajorantP ps).eval ⟪b,g⟫ := by
  simp [boxedMajorant]

theorem boxedMajorant_single (ps : List Program) :
    HistoryMajorantSingle (V:=V) (boxedMajorant ps) := by
  intro b g a a' s t h h'
  exact ((boxedMajorant_read ps b g a s).mp h).trans ((boxedMajorant_read ps b g a' t).mp h').symm

theorem boxedMajorant_total (ps : List Program) (b g s : V) :
    ∃ a, Semiformula.Evalbm V ![b,g,a,s] (boxedMajorant ps) :=
  ⟨_,(boxedMajorant_read ps b g _ s).mpr rfl⟩

theorem boxedMajorant_primrec (ps : List Program) :
    Primrec (Native.run (boxedMajorantP ps)) :=
  Native.run_primrec _

#print axioms boxedMajorant_bounds
#print axioms boxedMajorant_single
#print axioms boxedMajorant_total
#print axioms boxedMajorant_primrec

end PropSnd.NumeralRule.PositiveHistory
