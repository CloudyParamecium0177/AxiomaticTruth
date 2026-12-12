import PropSnd.Witness.ContextRowProof
import PropSnd.Witness.OuterGraph
import PropSnd.Witness.Interpretation

namespace PropSnd.Witness.ContextSelector
set_option maxHeartbeats 90000
set_option maxRecDepth 300
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Arithmetic.Object PropSnd.Hilbert.Object
open Code ContextIteration

def selectorBodyP (s C u e : Program) : Program :=
  let b := Program.length s
  let x := Program.varTerm .zero
  let params := Program.pair C (.pair u (.pair x s))
  let m := Program.call (MatrixFold.matrixCore contextRowProgram) (.pair b params)
  .exQ .zero (.conj (memberGuardP x e b) m)

def selectorCheckP (s : Program) : Program :=
  let b := Program.length s
  let step := Program.call Program.sentenceTest (.entry (.snd .arg) (.fst .arg))
  Program.testAnd (Program.testLt .zero b) (Program.allBelow step b s)

/-- Constructor input `(s,(C,(u,e)))`: sentence list, context, seed, value list. -/
def selectorProgram : Program :=
  let s := Program.fst .arg
  let C := Program.fst (.snd .arg)
  let u := Program.fst (.snd (.snd .arg))
  let e := Program.snd (.snd (.snd .arg))
  .condEq (selectorCheckP s) .one (selectorBodyP s C u e) (.neg (.eqn .zero .zero))

variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem check_eval (s : Program) (v : V) :
    (selectorCheckP s).eval v = 1 ↔ 0 < len (s.eval v) ∧ SentSeq (s.eval v) := by
  simp only [selectorCheckP, Program.andPass, Program.ltPass, Program.allPass,
    Program.eval_length, Program.eval_zero, Program.eval_call, Program.eval_entry,
    Program.eval_fst, Program.eval_snd, Program.eval_arg, pi₁_pair, pi₂_pair, Program.sentencePass,
    SentSeq]

private theorem body_eval (s C u e : Program) (v : V) :
    (selectorBodyP s C u e).eval v = Code.exQ 0
      (Code.and (memberGuard (variableTerm 0) (e.eval v) (len (s.eval v)))
        (MatrixFold.matrix contextRowProgram
          (rowParameters (C.eval v) (u.eval v) (variableTerm 0) (s.eval v)) (len (s.eval v)))) := by
  simp only [selectorBodyP, interp_exQ, interp_conj, eval_memberGuardP, interp_var,
    Program.eval_length, Program.eval_zero, Program.eval_call, Program.eval_pair,
    MatrixFold.matrix, rowParameters]

open Classical in
theorem selector_eval (s C u e : V) :
    selectorProgram.eval ⟪s,⟪C,⟪u,e⟫⟫⟫ =
      if 0 < len s ∧ SentSeq s then
        Code.exQ 0 (Code.and (memberGuard (variableTerm 0) e (len s))
          (MatrixFold.matrix contextRowProgram (rowParameters C u (variableTerm 0) s) (len s)))
      else Code.neg zeroEq := by
  classical
  simp only [selectorProgram, Program.eval_condEq, Program.eval_one, check_eval, body_eval,
    Program.eval_fst, Program.eval_snd, Program.eval_arg, pi₁_pair, pi₂_pair,
    interp_neg, interp_eqn, Program.eval_zero, zeroEq]

/-- Composition with an arbitrary PA-provably-functional arithmetic graph
selecting the packed triple (context, seed, value list) from b. -/
def contextOuterGraph (choice : OuterGraph.Graph) : OuterGraph.Graph :=
  “y s. ∃ b c, !lenDef b s ∧ !choice c b ∧ !(binaryApp selectorProgram) y s c”

private theorem output_eval (choice : OuterGraph.Graph) (hc : ProvablyFunctional choice) (s y : V) :
    Semiformula.Evalbm V ![y,s] (contextOuterGraph choice) ↔
      y = selectorProgram.eval ⟪s, fnOf choice (len s)⟫ := by
  have h (a : V) :
      (fun i => Semiterm.val (standardModel V) ![a,len s,y,s] Empty.elim
        (![(#0 : Semiterm ℒₒᵣ Empty 4),#1] i)) = ![a,len s] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases with
      | zero => rfl
      | succ j => exact j.elim0
  simp [contextOuterGraph, h, fnOf_spec hc]


theorem choice_total (choice : OuterGraph.Graph) (hc : ProvablyFunctional choice) :
    ProvablyFunctional (contextOuterGraph choice) := by
  haveI : 𝗘𝗤 ⪯ 𝗣𝗔 := Entailment.WeakerThan.trans (inferInstanceAs (𝗘𝗤 ⪯ 𝗜𝚺₁))
    (inferInstanceAs (𝗜𝚺₁ ⪯ 𝗣𝗔))
  apply provable_of_models.{0}
  intro M _ _
  apply (models_totalSentence _).mpr
  intro s
  let y := selectorProgram.eval ⟪s, fnOf choice (len s)⟫
  exact ⟨y, (output_eval choice hc s y).mpr rfl, (fun z hz => (output_eval choice hc s z).mp hz)⟩

theorem choice_eval (choice : OuterGraph.Graph) (hc : ProvablyFunctional choice) (s : V) :
    fnOf (contextOuterGraph choice) s = selectorProgram.eval ⟪s, fnOf choice (len s)⟫ := by
  exact (output_eval choice hc s _).mp ((fnOf_spec (choice_total choice hc) s _).mpr rfl)

private theorem unpack_exists (c : V) : ∃ C u e, c = ⟪C,⟪u,e⟫⟫ := by
  refine ⟨π₁ c,π₁ (π₂ c),π₂ (π₂ c),?_⟩
  rw [pair_unpair, pair_unpair]

/-- The relevant arithmetic requirements on choices in a PA model. -/
def ChoiceSpec (W : V → Prop) (choice : OuterGraph.Graph) : Prop :=
  ∀ b : V, 0 < b → ∀ C u e, fnOf choice b = ⟪C,⟪u,e⟫⟫ →
    OnlyVariable 0 C ∧ Code.ClosedTerm u ∧
    value (iter 0 C b u) ≠ value (iter 0 C (b+factorial b) u) ∧
    (∀ i < b, W (iter 0 C i u)) ∧
    (∀ i < b, value (iter 0 C i u) = nth e i) ∧
    (∀ i < b, ∀ w, W w → value w = nth e i → w = iter 0 C i u)

theorem graph_law {W T : V → Prop} (choice : OuterGraph.Graph) (hC : ProvablyFunctional choice)
    (spec : ChoiceSpec W choice) (wc : WitnessClass W) (cl : WClauses W T) (snd : SndH T)
    (s : V) (hs : SentSeq s) :
    T (fnOf (contextOuterGraph choice) s) ↔ ∃ i < len s, T (nth s i) := by
  obtain ⟨C,u,e,h⟩ := unpack_exists (fnOf choice (len s) : V)
  rw [choice_eval choice hC, h, selector_eval]
  by_cases hb : 0 < len s
  · rw [if_pos ⟨hb,hs⟩]
    obtain ⟨hc,hu,ends,mem,hv,unq⟩ := spec (len s) hb C u e h
    exact context_outer_law wc cl snd C u e s hc hu ends hs mem hv unq
  · rw [if_neg (fun h' => hb h'.1)]
    have hz : T (zeroEq : V) := (cl.atom 0 0 (fun x r => Code.sub_zero x r) (fun x r => Code.sub_zero x r)).mpr rfl
    rw [cl.neg _ sentZeroEq]
    exact ⟨fun h' => (h' hz).elim, fun ⟨i, hi, _⟩ => (hb ((zero_le i).trans_lt hi)).elim⟩

theorem graph_legal {W : V → Prop} (choice : OuterGraph.Graph) (hC : ProvablyFunctional choice)
    (spec : ChoiceSpec W choice) (s : V) (hs : SentSeq s) :
    Sent (fnOf (contextOuterGraph choice) s) := by
  obtain ⟨C,u,e,h⟩ := unpack_exists (fnOf choice (len s) : V)
  rw [choice_eval choice hC, h, selector_eval]
  by_cases hb : 0 < len s
  · rw [if_pos ⟨hb,hs⟩]
    obtain ⟨hc,hu,_,_,_,_⟩ := spec (len s) hb C u e h
    apply sent_ex
    intro x r hne
    simp only [Code.sub_and, memberGuard_only e (len s) x r hne, open_matrix_only C u s _ hc hu hs x r hne]
  · rw [if_neg (fun h' => hb h'.1)]
    exact sentNeg _ sentZeroEq

/-- Paper II §5.1. A PA-provably total arithmetic choice graph whose
hypotheses hold in every PA model gives deductive equivalence on the same
truth symbol. The arithmetic hypothesis may be supplied by proofs in PA;
all induction in the proof of the selector itself is arithmetic. -/
theorem context_deductiveEquivalence (ω : Semisentence ℒₒᵣ 1)
    (hW : WitnessClassAx ω) (cg : OuterGraph.Graph) (ht : ProvablyFunctional cg)
    (spec : ∀ (M : Type) [ORingStructure M] [M ⊧ₘ* 𝗣𝗔], ChoiceSpec (Wof (V := M) ω) cg)
    (φ : Sentence L) :
    (CTminusW ω + {sndH}) ⊢ φ ↔ CT0W ω ⊢ φ := by
  apply provable_iff_of_models ((PAL_sub_CTminusW ω).trans Set.subset_union_left) (PAL_sub_CT0W ω) _ φ
  intro M _ _ T
  letI expM := expanded T
  have wcls := witnessClass_of_ax (V := M) hW
  constructor
  · intro hm
    obtain ⟨hct, hs⟩ := ModelsTheory.add_iff.mp hm
    obtain ⟨cl, typ⟩ := (models_CTminusW (T := T) ω).mp hct
    have snd : SndH T := (models_sndH T).mp (modelsTheory_iff.mp hs (Set.mem_singleton _))
    refine (models_CT0W (T := T) ω).mpr ⟨⟨cl, typ⟩, ?_⟩
    intro k p
    have agree (x : M) : Ts T x ↔ T x := ⟨And.right, fun h => ⟨typ x h, h⟩⟩
    have read (e : M) : p.holdsRaw T e ↔ p.holds T e :=
      ((holds_iff_holdsRaw T p e).trans (holdsRaw_congr agree p e)).symm
    intro e base step
    simp only [read] at base step ⊢
    exact OuterGraph.bounded_induction (choice_total cg ht) (graph_legal cg ht (spec M))
      cl.toAtomBool (graph_law cg ht (spec M) wcls cl snd) p (packV e) base step
  · intro hm
    obtain ⟨⟨cl,typ⟩,ind⟩ := (models_CT0W (T := T) ω).mp hm
    refine ModelsTheory.add_iff.mpr ⟨(models_CTminusW (T := T) ω).mpr ⟨cl,typ⟩, ?_⟩
    apply modelsTheory_iff.mpr
    intro σ hσ
    have hEq : σ = sndH := Set.mem_singleton_iff.mp hσ
    subst σ
    apply (models_sndH T).mpr
    intro f _ hf
    exact propRef_of_thetaInduction ⟨cl.neg,cl.and⟩ (thetaInduction_of_modelsRaw ((models_inductionSentenceRaw T thetaB).mpr (ind _ thetaB)))
      (fun j hj => by simp at hj) hf

end PropSnd.Witness.ContextSelector
