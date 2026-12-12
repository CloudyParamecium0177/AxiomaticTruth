import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.PositiveHistoryD3NativeTemplates

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Definability
open WitnessVectorBase NamedEncode NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
noncomputable local instance d3LookupDeltaOne : (𝗣𝗔 : ArithmeticTheory).Δ₁ :=
  PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (n : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ n

def openLookupOuter (M : F V 3) : F V 2 :=
  M.shift.subst ![#'0, #'1, &'0]

def openLookupMiddle (M : F V 3) : F V 1 :=
  (openLookupOuter M).shift.subst ![#'0, &'0]

def openLookupAll (M : F V 3) : F V 0 := (openLookupMiddle M).free

private theorem open_lookup_outer (M : F V 3) :
    (∃' ∃' M).free = ∃' ∃' openLookupOuter M := by
  simp only [Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_ex,
    Bootstrapping.Semiformula.substs_ex,openLookupOuter]
  congr 3
  funext i
  fin_cases i <;> simp [Bootstrapping.SemitermVec.q]

private theorem open_lookup_middle (M : F V 3) :
    (∃' openLookupOuter M).free = ∃' openLookupMiddle M := by
  simp only [Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_ex,
    Bootstrapping.Semiformula.substs_ex,openLookupMiddle]
  congr 2
  funext i
  fin_cases i <;> simp [Bootstrapping.SemitermVec.q]

abbrev lookupShift (Γ : List (F V 0)) := Γ.map (fun a => a.shift)
abbrev lookupCtx3 (M : F V 3) (Γ : List (F V 0)) : List (F V 0) :=
  openLookupAll M :: lookupShift (lookupShift (lookupShift Γ))

theorem native_ctx_ex3_elim {Γ : List (F V 0)} {C : F V 0} {M : F V 3}
    (h : Γ ⊢[𝓣open] ∃' ∃' ∃' M)
    (h' : lookupCtx3 M Γ ⊢[𝓣open] C.shift.shift.shift) :
    Γ ⊢[𝓣open] C := by
  classical
  apply native_ctx_ex_elim h
  rw [open_lookup_outer]
  apply native_ctx_ex_elim (M:=∃' openLookupOuter M)
  · exact FiniteContext.by_axm! (by simp)
  · simp only [List.map_cons]
    rw [open_lookup_middle]
    apply native_ctx_ex_elim (M:=openLookupMiddle M)
    · exact FiniteContext.by_axm! (by simp)
    · apply FiniteContext.weakening! _ h'
      intro a ha
      simp only [lookupCtx3,List.map_cons,List.mem_cons] at ha ⊢
      rcases ha with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (Or.inr (Or.inr h0))

theorem native_ctx_shift_lookup {Γ : List (F V 0)} {C : F V 0}
    (h : Γ ⊢[𝓣open] C) : lookupShift Γ ⊢[𝓣open] C.shift := by
  refine ⟨FiniteContext.ofDef ?_⟩
  have H : 𝓣open ⊢ (⋀Γ) ➝ C := ⟨FiniteContext.toDef h.get⟩
  have HH := TProof.shift! H
  simpa [lookupShift,TProof.conj_shift] using HH.get

private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ

private theorem SNum_shift_lookup (x : V) : (SNum x).shift = SNum x := by
  apply Bootstrapping.Semiterm.ext
  exact successorNumeral_termShift x

private theorem lookupOpenAll_exact (M : F V 3) :
    openLookupAll M = M.shift.shift.shift.subst ![&'0,&'1,&'2] := by
  have htwo : (1:V)+1 = 2 := by
    simpa only [Nat.cast_one] using (Nat.cast_add (R:=V) 1 1).symm
  simp [openLookupAll,openLookupMiddle,openLookupOuter,Bootstrapping.Semiformula.free,
    Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,
    htwo]

open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
set_option maxHeartbeats 1000000 in
private theorem lookupBody_open_exact (i K : V) (m v : Tm V) :
    openLookupAll (d3LookupBody i K m v) =
      d3RangeNative m.shift.shift.shift (&'2) ⋏
      d3AtNative i K (&'2) (&'1) ⋏
      openImpGraph (&'0) (&'1) v.shift.shift.shift ⋏
      openSentGuard v.shift.shift.shift ⋏ openVectorCheck (SNum K) (&'0) := by
  have hSubTerm (z : Tm V) :
      z.bShift.bShift.bShift.subst (![&'0,&'1,&'2] : Bootstrapping.SemitermVec V ℒₒᵣ 3 0) = z := by
    rw [Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ),
      Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ)]
    simp
  simp [lookupOpenAll_exact, d3LookupBody,
    d3RangeNative,d3AtNative,openImpGraph,openSentGuard,openVectorCheck,
    Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs,quote_shift_fixed,
    ← Bootstrapping.Semiterm.bShift_shift_comm,SNum_shift_lookup,hSubTerm]

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
def d3RangeQueryBody (i K : V) (m : Tm V) : F V 1 :=
  (⌜normalFormula Internal.inRange⌝ : F V 2).subst ![m.bShift,#'0] ➝
    oneMatrix 0 (Internal.template vectorNamedProvability i K)

open private oneMatrix oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend in
open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
theorem d3RankPred_shift (i K : V) (v : Tm V) :
    (d3RankPred i K v).shift = d3RankPred i K v.shift := by
  simp [d3RankPred,Bootstrapping.Semiformula.shift_substs,
    oneMatrix_closed (Internal.only_template vectorNamedProvability K i)]

open private oneMatrix oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend in
open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
theorem d3RangeQueryBody_shift (i K : V) (m : Tm V) :
    (d3RangeQueryBody i K m).shift = d3RangeQueryBody i K m.shift := by
  simp [d3RangeQueryBody,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed,
    ← Bootstrapping.Semiterm.bShift_shift_comm,
    oneMatrix_closed (Internal.only_template vectorNamedProvability K i)]

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
private theorem d3RangeQueryBody_instance (i K : V) (m u : Tm V) :
    (d3RangeQueryBody i K m).subst ![u] =
      d3RangeNative m u ➝ d3RankPred i K u := by
  simp [d3RangeQueryBody,d3RangeNative,d3RankPred,
    Bootstrapping.Semiformula.substs_substs]

open private oneMatrix oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend in
open private openQuery quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
theorem d3RangeQuery_open_exact (i K : V) :
    (openQuery (Internal.template vectorNamedProvability i K)).free =
      ∀' d3RangeQueryBody i K (&'0) := by
  simp [openQuery,d3RangeQueryBody,Bootstrapping.Semiformula.free,
    Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,
    quote_shift_fixed,oneMatrix_closed (Internal.only_template vectorNamedProvability K i),
    Bootstrapping.SemitermVec.q]

theorem native_d3_lookup_elim {Γ : List (F V 0)} (i K : V) (m v : Tm V)
    (hQ : Γ ⊢[𝓣open] ∀' d3RangeQueryBody i K m)
    (hL : Γ ⊢[𝓣open] d3LookupOutput i K m v)
    (hD : 𝓣open ⊢ d3Open i K) :
    Γ ⊢[𝓣open] d3RankPred i K v := by
  classical
  apply native_ctx_ex3_elim (M:=d3LookupBody i K m v) hL
  let Δ := lookupCtx3 (d3LookupBody i K m v) Γ
  let w := v.shift.shift.shift
  let u : Tm V := &'2
  let q : Tm V := &'1
  let c : Tm V := &'0
  have hA : Δ ⊢[𝓣open] openLookupAll (d3LookupBody i K m v) :=
    FiniteContext.by_axm! (by simp [Δ,lookupCtx3])
  rw [lookupBody_open_exact] at hA
  have hR : Δ ⊢[𝓣open] d3RangeNative m.shift.shift.shift u := and₁! ⨀ hA
  have tail₁ := and₂! ⨀ hA
  have hG : Δ ⊢[𝓣open] d3AtNative i K u q := and₁! ⨀ tail₁
  have tail₂ := and₂! ⨀ tail₁
  have hG' : Δ ⊢[𝓣open] openImpGraph c q w := and₁! ⨀ tail₂
  have tail₃ := and₂! ⨀ tail₂
  have hS : Δ ⊢[𝓣open] openSentGuard w := and₁! ⨀ tail₃
  have hB : Δ ⊢[𝓣open] openVectorCheck (SNum K) c := and₂! ⨀ tail₃
  have shiftQ := native_ctx_shift_lookup (native_ctx_shift_lookup (native_ctx_shift_lookup hQ))
  simp only [Bootstrapping.Semiformula.shift_all,d3RangeQueryBody_shift] at shiftQ
  have hQQ : Δ ⊢[𝓣open] ∀' d3RangeQueryBody i K m.shift.shift.shift :=
    FiniteContext.weakening! (fun _ hh => List.mem_cons_of_mem _ hh) shiftQ
  have hP := native_ctx_all_elim u hQQ
  rw [d3RangeQueryBody_instance] at hP
  have hU : Δ ⊢[𝓣open] d3RankPred i K u := hP ⨀ hR
  have hN : Δ ⊢[𝓣open] d3RankPred i K q := native_d3_open_use i K u q hD hG hU
  simpa only [d3RankPred_shift] using native_d3_consequence_use i K q w c hN hG' hS hB

end
end PropSnd.NumeralRule.PositiveHistory
