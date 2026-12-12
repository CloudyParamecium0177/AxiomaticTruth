import Mathlib.Tactic.FinCases
import PropSnd.NumeralRule.PositiveHistoryD2OpenZero
import PropSnd.NumeralRule.PositiveHistoryD3LookupLogic

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.FirstOrder LO.FirstOrder.Arithmetic LO.FirstOrder.Arithmetic.Bootstrapping
open LO.Entailment LO.Entailment.FiniteContext
open PropSnd.Arithmetic PropSnd.Arithmetic.Code PropSnd.Witness PropSnd.Definability
open WitnessVectorBase NamedEncode NativeFixedNormalize
open scoped LO.FirstOrder.Arithmetic
noncomputable section
attribute [local instance] PropSnd.Hilbert.PAInductionRecognizer.paDeltaOne
variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
set_option quotPrecheck false in
local notation "𝓣open" => (𝗣𝗔 : ArithmeticTheory).internalize V
local prefix:max "#'" => Bootstrapping.Semiterm.bvar (V:=V) (L:=ℒₒᵣ)
local prefix:max "&'" => Bootstrapping.Semiterm.fvar (V:=V) (L:=ℒₒᵣ)
private abbrev F (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (d : ℕ) :=
  Bootstrapping.Semiformula V ℒₒᵣ d
private abbrev Tm (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] := Bootstrapping.Term V ℒₒᵣ

def openAndRangeBody (m n u : Tm V) : F V 2 :=
  let M := m.bShift.bShift
  let N := n.bShift.bShift
  let U := u.bShift.bShift
  let R : F V 2 := ⌜normalFormula Internal.inRange⌝
  let J : F V 3 := ⌜normalFormula vectorAndGraph⌝
  let S : F V 1 := ⌜normalFormula sentenceDef⌝
  R.subst ![M,#'1] ⋏ R.subst ![N,#'0] ⋏ J.subst ![U,#'1,#'0] ⋏ S.subst ![#'1] ⋏ S.subst ![#'0]

def openAndRangeLookup (m n u : Tm V) : F V 0 := ∃' ∃' openAndRangeBody m n u

theorem openRankAnd_use {Γ : List (F V 0)} (i K : V) (p q r : Tm V)
    (hAnd : 𝓣open ⊢ openRankAnd i K)
    (hJ : Γ ⊢[𝓣open] openVectorAndGraph r p q)
    (hS : Γ ⊢[𝓣open] openSentGuard p)
    (hT : Γ ⊢[𝓣open] openSentGuard q)
    (hP : Γ ⊢[𝓣open] d3RankPred i K p)
    (hQ : Γ ⊢[𝓣open] d3RankPred i K q) :
    Γ ⊢[𝓣open] d3RankPred i K r := by
  classical
  obtain H := TProof.specialize₃! (φ:=openRankAndBody i K) hAnd p q r
  rw [openRankAndBody_instance] at H
  exact (of'! H) ⨀ hJ ⨀ hS ⨀ hT ⨀ hP ⨀ hQ

def openAndRangeOuter (M : F V 2) : F V 1 :=
  M.shift.subst ![#'0,&'0]

private theorem openAndRangeOuter_exact (M : F V 2) : (∃' M).free = ∃' openAndRangeOuter M := by
  simp only [Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_ex,
    Bootstrapping.Semiformula.substs_ex,openAndRangeOuter]
  congr 2
  funext i
  fin_cases i <;> simp [Bootstrapping.SemitermVec.q]

private theorem openAndRangeAll_exact (M : F V 2) :
    (openAndRangeOuter M).free = M.shift.shift.subst ![&'0,&'1] := by
  simp [openAndRangeOuter,Bootstrapping.Semiformula.free,Bootstrapping.Semiformula.shift_substs,
    Bootstrapping.Semiformula.substs_substs]

private theorem native_ctx_ex2_elim {Γ : List (F V 0)} {C : F V 0} {M : F V 2}
    (h : Γ ⊢[𝓣open] ∃' ∃' M)
    (h' : ((openAndRangeOuter M).free :: lookupShift (lookupShift Γ)) ⊢[𝓣open] C.shift.shift) :
    Γ ⊢[𝓣open] C := by
  classical
  apply native_ctx_ex_elim h
  rw [openAndRangeOuter_exact]
  apply native_ctx_ex_elim (M:=openAndRangeOuter M)
  · exact FiniteContext.by_axm! (by simp)
  · apply FiniteContext.weakening! _ h'
    intro a ha
    simp only [List.map_cons,List.mem_cons] at ha ⊢
    exact ha.imp_right Or.inr

open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
private theorem openAndRangeBody_exact (m n u : Tm V) :
    (openAndRangeOuter (openAndRangeBody m n u)).free =
      d3RangeNative m.shift.shift (&'1) ⋏ d3RangeNative n.shift.shift (&'0) ⋏
      openVectorAndGraph u.shift.shift (&'1) (&'0) ⋏ openSentGuard (&'1) ⋏ openSentGuard (&'0) := by
  have hs (x : Tm V) :
      x.bShift.bShift.subst (![&'0,&'1] : Bootstrapping.SemitermVec V ℒₒᵣ 2 0) = x := by
    rw [Bootstrapping.Semiterm.bShift_substs_succ (L:=ℒₒᵣ)]
    simp
  simp [openAndRangeAll_exact,openAndRangeBody,d3RangeNative,openVectorAndGraph,openSentGuard,
    Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,quote_shift_fixed,
    ← Bootstrapping.Semiterm.bShift_shift_comm,hs]

open private oneMatrix from PropSnd.NumeralRule.WitnessTupleActualPrepend in
private theorem queryAnd_instance (i K : V) (m u : Tm V) :
    (d3RangeQueryBody i K m).subst ![u] = d3RangeNative m u ➝ d3RankPred i K u := by
  simp [d3RangeQueryBody,d3RangeNative,d3RankPred,Bootstrapping.Semiformula.substs_substs]

theorem native_d2_andRange_elim {Γ : List (F V 0)} (i K : V) (m n u : Tm V)
    (hM : Γ ⊢[𝓣open] ∀' d3RangeQueryBody i K m)
    (hN : Γ ⊢[𝓣open] ∀' d3RangeQueryBody i K n)
    (hL : Γ ⊢[𝓣open] openAndRangeLookup m n u)
    (hAnd : 𝓣open ⊢ openRankAnd i K) :
    Γ ⊢[𝓣open] d3RankPred i K u := by
  classical
  apply native_ctx_ex2_elim (M:=openAndRangeBody m n u) hL
  let Δ := (openAndRangeOuter (openAndRangeBody m n u)).free :: lookupShift (lookupShift Γ)
  let p : Tm V := &'1
  let q : Tm V := &'0
  let w := u.shift.shift
  have hA : Δ ⊢[𝓣open] (openAndRangeOuter (openAndRangeBody m n u)).free :=
    FiniteContext.by_axm! (by simp [Δ])
  rw [openAndRangeBody_exact] at hA
  have hRp : Δ ⊢[𝓣open] d3RangeNative m.shift.shift p := and₁! ⨀ hA
  have tail₁ := and₂! ⨀ hA
  have hRq : Δ ⊢[𝓣open] d3RangeNative n.shift.shift q := and₁! ⨀ tail₁
  have tail₂ := and₂! ⨀ tail₁
  have hG : Δ ⊢[𝓣open] openVectorAndGraph w p q := and₁! ⨀ tail₂
  have tail₃ := and₂! ⨀ tail₂
  have hS : Δ ⊢[𝓣open] openSentGuard p := and₁! ⨀ tail₃
  have hT : Δ ⊢[𝓣open] openSentGuard q := and₂! ⨀ tail₃
  have read (s t : Tm V) (hs : Γ ⊢[𝓣open] ∀' d3RangeQueryBody i K s)
      (hR : Δ ⊢[𝓣open] d3RangeNative s.shift.shift t) : Δ ⊢[𝓣open] d3RankPred i K t := by
    have h' := native_ctx_shift_lookup (native_ctx_shift_lookup hs)
    simp only [Bootstrapping.Semiformula.shift_all,d3RangeQueryBody_shift] at h'
    have h'' : Δ ⊢[𝓣open] ∀' d3RangeQueryBody i K s.shift.shift :=
      FiniteContext.weakening! (fun _ hh => List.mem_cons_of_mem _ hh) h'
    have H := native_ctx_all_elim t h''
    rw [queryAnd_instance] at H
    exact H ⨀ hR
  simpa only [d3RankPred_shift] using
    openRankAnd_use i K p q w hAnd hG hS hT (read m p hM hRp) (read n q hN hRq)

private def andLookupQuoteBody : Semisentence ℒₒᵣ 4 :=
  “u s n m. !(normalFormula vectorAndGraph) s m n →
    !(normalFormula matrixTest) m → !(normalFormula matrixTest) n →
    !(normalFormula Internal.inRange) s u →
    ∃ p q, !(normalFormula Internal.inRange) m p ∧ !(normalFormula Internal.inRange) n q ∧
      !(normalFormula vectorAndGraph) u p q ∧ !(normalFormula sentenceDef) p ∧
      !(normalFormula sentenceDef) q”

private theorem pa_andLookupQuoteBody : (𝗣𝗔 : ArithmeticTheory) ⊢ ∀' ∀' ∀' ∀' andLookupQuoteBody := by
  letI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (𝓣 := 𝗣𝗔⁻) inferInstance inferInstance
  apply provable_of_models.{0}
  intro M _ h
  change Semiformula.Evalbm M ![] (∀' ∀' ∀' ∀' andLookupQuoteBody)
  have hv : Semiformula.Evalbm M ![] vectorAndRange := models_of_provable h paVectorAndRange
  simpa [andLookupQuoteBody,vectorAndRange,normalFormula_eval] using hv

def openMatrixTest (m : Tm V) : F V 0 :=
  (⌜normalFormula matrixTest⌝ : F V 1).subst ![m]

open private quoteSubst from PropSnd.NumeralRule.NativeRankOneTransport in
set_option maxHeartbeats 2000000 in
theorem native_andRangeLookup_quote (m n s u : Tm V) :
    𝓣open ⊢ openVectorAndGraph s m n ➝ openMatrixTest m ➝ openMatrixTest n ➝
      d3RangeNative s u ➝ openAndRangeLookup m n u := by
  let B : F V 4 := ⌜andLookupQuoteBody⌝
  have h : 𝓣open ⊢ ∀' ∀' ∀' ∀' B := by
    have hh : 𝓣open ⊢ (⌜∀' ∀' ∀' ∀' andLookupQuoteBody⌝ : F V 0) :=
      (tprovable_tquote_iff_provable_quote_sentence (V:=V) (T:=𝗣𝗔)).mpr
        ⟨⌜pa_andLookupQuoteBody.get⌝,proof_of_quote_proof _⟩
    simpa [B] using hh
  have H := TProof.specialize₄! h u s n m
  let W : Bootstrapping.SemitermVec V ℒₒᵣ 4 0 := ![u,s,n,m]
  change 𝓣open ⊢ B.subst W at H
  have eM : ((Bootstrapping.Semiterm.subst W.q.q)⨟ fun j => (⌜(![(#5 : ClosedSemiterm ℒₒᵣ 6), #1] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![m.bShift.bShift,#'1] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  have eN : ((Bootstrapping.Semiterm.subst W.q.q)⨟ fun j => (⌜(![(#4 : ClosedSemiterm ℒₒᵣ 6), #0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![n.bShift.bShift,#'0] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  have eG : ((Bootstrapping.Semiterm.subst W.q.q)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 6),#1,#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![u.bShift.bShift,#'1,#'0] := by
    funext j; fin_cases j <;> simp [W,Bootstrapping.SemitermVec.q]
  have eP : ((Bootstrapping.Semiterm.subst W.q.q)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 6)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![#'1] := by
    funext j; fin_cases j; simp [W,Bootstrapping.SemitermVec.q]
  have eQ : ((Bootstrapping.Semiterm.subst W.q.q)⨟ fun j => (⌜(![(#0 : ClosedSemiterm ℒₒᵣ 6)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 6)) = ![#'0] := by
    funext j; fin_cases j; simp [W,Bootstrapping.SemitermVec.q]
  have eA : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 4), #3,#2] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![s,m,n] := by
    funext j; fin_cases j <;> simp [W]
  have eC : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#3 : ClosedSemiterm ℒₒᵣ 4)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![m] := by
    funext j; fin_cases j; simp [W]
  have eD : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#2 : ClosedSemiterm ℒₒᵣ 4)] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![n] := by
    funext j; fin_cases j; simp [W]
  have eE : ((Bootstrapping.Semiterm.subst W)⨟ fun j => (⌜(![(#1 : ClosedSemiterm ℒₒᵣ 4),#0] j)⌝ :
      Bootstrapping.Semiterm V ℒₒᵣ 4)) = ![s,u] := by
    funext j; fin_cases j <;> simp [W]
  simpa only [B,andLookupQuoteBody,openVectorAndGraph,openMatrixTest,d3RangeNative,openAndRangeLookup,
    openAndRangeBody,LCWQIsoGödelQuote.imply,LCWQIsoGödelQuote.ex,LCWQIsoGödelQuote.and,
    quoteSubst,Bootstrapping.Semiformula.substs_substs,Bootstrapping.Semiformula.substs_ex,
    Bootstrapping.Semiformula.substs_imp,Bootstrapping.Semiformula.substs_and,
    eA,eC,eD,eE,eM,eN,eG,eP,eQ] using H

open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
theorem openVectorAndGraph_shift (r p q : Tm V) :
    (openVectorAndGraph r p q).shift = openVectorAndGraph r.shift p.shift q.shift := by
  simp [openVectorAndGraph,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]

open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
theorem openMatrixTest_shift (m : Tm V) : (openMatrixTest m).shift = openMatrixTest m.shift := by
  simp [openMatrixTest,Bootstrapping.Semiformula.shift_substs,quote_shift_fixed]

open private oneMatrix oneMatrix_closed from PropSnd.NumeralRule.WitnessTupleActualPrepend in
open private quote_shift_fixed from PropSnd.NumeralRule.PositiveHistoryOpenFreshProof in
theorem d3RangeQueryBody_free (i K : V) (m : Tm V) :
    (d3RangeQueryBody i K m).free = d3RangeNative m.shift (&'0) ➝ d3RankPred i K (&'0) := by
  simp [d3RangeQueryBody,d3RangeNative,d3RankPred,Bootstrapping.Semiformula.free,
    Bootstrapping.Semiformula.shift_substs,Bootstrapping.Semiformula.substs_substs,
    quote_shift_fixed,oneMatrix_closed (Internal.only_template vectorNamedProvability K i),
    ← Bootstrapping.Semiterm.bShift_shift_comm]

theorem native_rankAnd_joint_range {Γ : List (F V 0)} (i K : V) (m n s : Tm V)
    (hJ : Γ ⊢[𝓣open] openVectorAndGraph s m n)
    (hTm : Γ ⊢[𝓣open] openMatrixTest m)
    (hTn : Γ ⊢[𝓣open] openMatrixTest n)
    (hM : Γ ⊢[𝓣open] ∀' d3RangeQueryBody i K m)
    (hN : Γ ⊢[𝓣open] ∀' d3RangeQueryBody i K n)
    (hAnd : 𝓣open ⊢ openRankAnd i K) :
    Γ ⊢[𝓣open] ∀' d3RangeQueryBody i K s := by
  classical
  apply TProof.generalize!
  rw [d3RangeQueryBody_free]
  apply deduct!
  let u : Tm V := &'0
  let Δ := d3RangeNative s.shift u :: lookupShift Γ
  have liftHyp {A : F V 0} (h : Γ ⊢[𝓣open] A) : Δ ⊢[𝓣open] A.shift :=
    FiniteContext.weakening! (fun _ hx => List.mem_cons_of_mem _ hx) (native_ctx_shift_lookup h)
  have hL : Δ ⊢[𝓣open] openAndRangeLookup m.shift n.shift u := by
    exact (of'! (native_andRangeLookup_quote m.shift n.shift s.shift u)) ⨀
      (by simpa only [openVectorAndGraph_shift] using liftHyp hJ) ⨀
      (by simpa only [openMatrixTest_shift] using liftHyp hTm) ⨀
      (by simpa only [openMatrixTest_shift] using liftHyp hTn) ⨀
      (FiniteContext.by_axm! (by simp [Δ]))
  exact native_d2_andRange_elim i K m.shift n.shift u
    (by simpa only [Bootstrapping.Semiformula.shift_all,d3RangeQueryBody_shift] using liftHyp hM)
    (by simpa only [Bootstrapping.Semiformula.shift_all,d3RangeQueryBody_shift] using liftHyp hN)
    hL hAnd

end
end PropSnd.NumeralRule.PositiveHistory
