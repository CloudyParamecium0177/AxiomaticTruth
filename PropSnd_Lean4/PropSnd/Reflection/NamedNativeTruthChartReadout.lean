import PropSnd.Reflection.NamedNativeTruthChartScope
import PropSnd.Reflection.FoundationFormulaFreeOdd

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Hilbert
open PropSnd.NumeralRule.NamedEncode
open scoped LO.FirstOrder.Arithmetic
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option maxHeartbeats 2000000

private def idSlot (i : V) : V := i
private def oddSlot (i : V) : V := i*2+1
private noncomputable def oddInv (i : V) : V := i/2

private instance idSlot_def : Language.DefinableFunction₁ ℒₒᵣ (idSlot (V:=V)) := by
  unfold idSlot; arith_def
private instance oddSlot_def : Language.DefinableFunction₁ ℒₒᵣ (oddSlot (V:=V)) := by
  unfold oddSlot; arith_def
private instance oddInv_def : Language.DefinableFunction₁ ℒₒᵣ (oddInv (V:=V)) := by
  unfold oddInv; arith_def

private theorem oddInv_slot (i : V) : oddInv (oddSlot i) = i := by
  unfold oddInv oddSlot
  exact div_mul_add _ _ (by simp : (1:V)<2)

private noncomputable def decoded (p : V) : V := foundationEnvFormula 0 (encodeFormula p)

private instance decoded_def : Language.DefinableFunction₁ ℒₒᵣ (decoded (V:=V)) := by
  unfold decoded
  arith_def

private def sizeN (p q : V) : V := p+q+1
private def sizeG (n : V) : V := n*2+6

private theorem slot_lt (n i : V) (hi : i < n) : oddSlot i < sizeG n := by
  unfold oddSlot sizeG
  have h : (1 : V) ≤ 6 := by exact_mod_cast (by decide : (1:ℕ)≤6)
  exact (add_lt_add_right (mul_lt_mul_of_pos_right hi (by simp : (0:V)<2)) 1).trans_le
    (add_le_add_left h _)

private theorem id_lt_odd (i : V) : i ≤ oddSlot i := by
  unfold oddSlot
  have h : i*1 ≤ i*2 := mul_le_mul_of_nonneg_left (by simp) (zero_le _)
  exact (by simpa using h : i ≤ i*2).trans le_self_add

open private subFormulaTest from PropSnd.Arithmetic.Legality
private theorem free_le_code {q x : V} (h : FreeIn x q) : x ≤ q := by
  by_contra hh
  exact ((freeIn_iff_zero _ _).mp h) (subFormulaTest q x 0 (Or.inr (lt_of_not_ge hh)))

private theorem decoded_free_slot (p : V) {x : V} (h : FreeIn x (decoded p)) :
    ∃ j, oddSlot j = x := by
  by_contra hn
  have hOdd : ∀ i : V, x ≠ i*2+1 := fun i h => hn ⟨i,h.symm⟩
  exact ((freeIn_iff_zero _ _).mp h) (foundationEnvFormula_nonfree _ (encode_signed p).1.isUFormula 0 x hOdd
    (fun i => by simp [nth_lt_len (show len (0:V) ≤ i by simp)]))

/-- A genuine old closed code for the entire paired-environment truth
comparison. Its branches bind disjointly in their own scopes, so the
reuse of a numeric name between the two conventions cannot collapse
the distinct coordinates of an assignment. -/
noncomputable def namedNativeChartRow (p : V) : V :=
  let q := decoded p
  let n := sizeN p q
  let g := sizeG n
  let y := g+2
  Code.allQ y (Code.iffCode (guidedBranch idSlot n y g p) (guidedBranch oddSlot n y g q))

instance namedNativeChartRow_def : Language.DefinableFunction₁ ℒₒᵣ (namedNativeChartRow (V:=V)) := by
  haveI : Language.DefinableFunction₂ ℒₒᵣ (Code.iffCode (V := V)) := by
    change Language.DefinableFunction₂ ℒₒᵣ (fun p q : V => Code.and (Code.imp p q) (Code.imp q p))
    arith_def
  unfold namedNativeChartRow sizeN sizeG
  arith_def

private theorem left_support (p q : V) :
    ∀ x, FreeIn x p → ∃ i < sizeN p q, idSlot i = x := by
  intro x hx
  exact ⟨x,((free_le_code hx).trans (le_self_add : p ≤ p+q)).trans_lt (lt_add_one _),rfl⟩

private theorem right_support (p : V) :
    ∀ x, FreeIn x (decoded p) → ∃ i < sizeN p (decoded p), oddSlot i = x := by
  intro x hx
  obtain ⟨i,rfl⟩ := decoded_free_slot p hx
  exact ⟨i,((id_lt_odd i).trans ((free_le_code hx).trans le_add_self)).trans_lt (lt_add_one _),rfl⟩

theorem namedNativeChartRow_sent (p : V) : Sent (namedNativeChartRow p) := by
  let q := decoded p
  let n := sizeN p q
  let g := sizeG n
  let y := g+2
  have hg : (6:V) ≤ g := le_add_self
  apply sent_all
  intro x r hx
  change Code.replace x r (Code.iffCode (guidedBranch idSlot n y g p) (guidedBranch oddSlot n y g q)) = _
  rw [sub_iff, guidedBranch_scope idSlot hg
    (fun i hi => (id_lt_odd i).trans_lt (slot_lt n i hi)) (left_support p q) hx,
    guidedBranch_scope oddSlot hg (slot_lt n) (right_support p) hx]

open private dx_closed from PropSnd.Reflection.GlobalNamedFixedChart
open private dx_iff from PropSnd.Reflection.FoundationTruthChart
theorem namedNativeChartRow_truth {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (p : V) :
    T (namedNativeChartRow p) ↔
      ∀ e f : V, (∀ i, lookupE f (i*2+1) = lookupE e i) →
        (Dx (Dof T) (foundationEnvFormula 0 (encodeFormula p)) f ↔ Dx (Dof T) p e) := by
  let cs := Dof_clauses ((wclauses_num_iff T).mpr cl)
  let q := decoded p
  let n := sizeN p q
  let g := sizeG n
  let y := g+2
  have hg : (6:V) ≤ g := le_add_self
  have hy : g < y := by unfold y; exact lt_add_of_pos_right _ (by simp)
  rw [← dx_closed (T:=T) (namedNativeChartRow_sent p) (0:V)]
  change Dx (Dof T) (Code.allQ y (Code.iffCode (guidedBranch idSlot n y g p) (guidedBranch oddSlot n y g q))) 0 ↔ _
  rw [Dx_allQ cs]
  simp only [dx_iff cs]
  have E (e f : V) (h : ∀ i, lookupE f (i*2+1) = lookupE e i) :
      (Dx (Dof T) (guidedBranch idSlot n y g p) (concat 0 ⟪y,e⟫) ↔
        Dx (Dof T) (guidedBranch oddSlot n y g q) (concat 0 ⟪y,e⟫)) ↔
      (Dx (Dof T) q f ↔ Dx (Dof T) p e) := by
    have L := guidedBranch_eval cl ind idSlot idSlot hg hy
      (fun i hi => (id_lt_odd i).trans_lt (slot_lt n i hi))
      (fun _ _ => rfl) (left_support p q) (d:=e) (e:=concat 0 ⟪y,e⟫)
      (fun i _ => by rw [lookupE_concat,if_pos rfl]; rfl)
    have R := guidedBranch_eval cl ind oddSlot oddInv hg hy
      (slot_lt n) (fun i _ => oddInv_slot i) (right_support p)
      (d:=f) (e:=concat 0 ⟪y,e⟫)
      (fun i _ => by rw [lookupE_concat,if_pos rfl]; exact h i)
    rw [L,R]
    exact ⟨Iff.symm,Iff.symm⟩
  constructor
  · intro H e f he
    exact (E e f he).mp (H e)
  · intro H e
    obtain ⟨f,hf⟩ := exists_native_odd_env e
    exact (E e f hf).mpr (H e f hf)

end PropSnd.Reflection
