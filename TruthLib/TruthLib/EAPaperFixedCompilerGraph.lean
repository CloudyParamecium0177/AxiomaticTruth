import TruthLib.EAFixedFGraph
import TruthLib.EAFixedWordNaturality
import TruthLib.EAPaperLeafChildGraph

/-! A parameter-free arithmetic graph on the actual raw sentence code.
Only the standard choice of the five graph formulas is external. -/
set_option maxHeartbeats 2100000
set_option linter.unusedSimpArgs false
namespace TruthLib.EAPaperFixedCompilerGraph
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open EAFormulaTemplates EAFixedGraphWords EATypedFormulaTemplates
open EAFieldLexer EAPaperLeafChildGraph EATypedPrefix

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def fixedTableGraph (w : Fin 9 → ℕ) : ArithmeticSemisentence 1 :=
  “a. !znthDef ↑(w 0) a 0 ∧ !znthDef ↑(w 1) a 1 ∧ !znthDef ↑(w 2) a 2 ∧
      !znthDef ↑(w 3) a 3 ∧ !znthDef ↑(w 4) a 4 ∧ !znthDef ↑(w 5) a 5 ∧
      !znthDef ↑(w 6) a 6 ∧ !znthDef ↑(w 7) a 7 ∧ !znthDef ↑(w 8) a 8”

private theorem fixedTableGraph_spec (w : Fin 9 → ℕ) (v : Fin 1 → V) :
    (V ⊧/v (fixedTableGraph w)) ↔ ∀ k : Fin 9, znth (v 0) (k.val : V) = (w k : V) := by
  simp [fixedTableGraph,EA.znth_defined.iff,numeral_eq_natCast]
  have hk : ∀ i : Fin 9, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by decide
  constructor
  · intro h k
    rcases hk k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp_all
  · intro h
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals first | exact (h 0).symm | simpa using (h 1).symm | exact (h 2).symm |
      exact (h 3).symm | exact (h 4).symm | exact (h 5).symm | exact (h 6).symm |
      exact (h 7).symm | exact (h 8).symm

private theorem vecToSeq_entry {n : ℕ} (v : Fin n → V) (i : Fin n) :
    znth (EA.vecToSeq v) (i.val : V) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [EA.vecToSeq] using
        (EA.vecToSeq_seq (fun j => v j.castSucc)).znth_seqCons_lh (x := v (Fin.last n))
    · have hj : (j.val : V) < EA.lh (EA.vecToSeq (fun j => v j.castSucc)) := by
        rw [EA.lh_vecToSeq]; exact_mod_cast j.isLt
      have h := (EA.vecToSeq_seq (fun j => v j.castSucc)).znth_seqCons_of_lt
        (x := v (Fin.last n)) hj
      simpa [EA.vecToSeq] using h.trans (ih (fun j => v j.castSucc) j)

def compilerGraphAux (w : Fin 9 → ℕ) (cap : ℕ) : ArithmeticSemisentence 2 :=
  “f s. ∃ t, ∃ n, ∃ i, !closedRootGraph s t n i ∧
     ∃ a, !(fixedTableGraph w) a ∧ !EAFixedFGraph.fullFGraph f a ↑cap t i”

noncomputable def compilerGraph (E : ArithmeticSemisentence 1) (Ln L0 L1 : ArithmeticSemisentence 2)
    (J : ArithmeticSemisentence 3) : ArithmeticSemisentence 2 :=
  compilerGraphAux (templateWords E Ln L0 L1 J) (templates E Ln L0 L1 J : Templates ℕ).width

private theorem compilerGraphAux_spec (w : Fin 9 → ℕ) (cap : ℕ) (v : Fin 2 → V) :
    (V ⊧/v (compilerGraphAux w cap)) ↔
      ∃ t n i, t = rawTokens (v 1) ∧ n = EA.lh t ∧ i+1=n ∧
      sort t i=2 ∧ endpoint t i=1 ∧ (¬ ∃ x, FreeSlot t i x) ∧ ∃ a,
        (∀ k : Fin 9, znth a (k.val : V) = (w k : V)) ∧
          (V ⊧/![v 0,a,(cap:V),t,i] EAFixedFGraph.fullFGraph) := by
  have henv (a i t n : V) :
      Semiterm.val (a :> i :> n :> t :> v) Empty.elim ∘
        (![(#4),#0,↑cap,#3,#1] : Fin 5 → ClosedSemiterm ℒₒᵣ 6)
        = ![v 0,a,(cap:V),t,i] := by
    funext j
    have hj : ∀ j : Fin 5, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide
    rcases hj j with rfl | rfl | rfl | rfl | rfl <;>
      simp [Function.comp_def,numeral_eq_natCast,Matrix.comp₀]
    let e : Fin 0 → V := (Semiterm.val (a :> i :> n :> t :> v) Empty.elim) ∘
      (![] : Fin 0 → ClosedSemiterm ℒₒᵣ 6)
    have he : e = ![] := Subsingleton.elim .. 
    change (Semiterm.Operator.numeral ℒₒᵣ cap).val e = _
    rw [he,Tarski.Structure.numeral_eq_numeral,numeral_eq_natCast]
  simp [compilerGraphAux,closedRootGraph_spec,fixedTableGraph_spec,henv,Semiformula.Evalb]
  tauto

theorem compilerGraph_spec (E : ArithmeticSemisentence 1) (Ln L0 L1 : ArithmeticSemisentence 2)
    (J : ArithmeticSemisentence 3) (v : Fin 2 → V) :
    (V ⊧/v (compilerGraph E Ln L0 L1 J)) ↔ ∃ t n i, t = rawTokens (v 1) ∧ n = EA.lh t ∧ i+1=n ∧
      sort t i=2 ∧ endpoint t i=1 ∧ (¬ ∃ x, FreeSlot t i x) ∧
      v 0 = F (templates E Ln L0 L1 J) skeleton t i := by
  let p : Templates V := templates E Ln L0 L1 J
  let w : Fin 9 → ℕ := templateWords E Ln L0 L1 J
  let cap : ℕ := (templates E Ln L0 L1 J : Templates ℕ).width
  have hcap : (cap : V) = p.width := templateWidth_nat_cast _ _ _ _ _
  have hW (k : Fin 9) : (w k : V) = p.text k := templateWords_nat_cast _ _ _ _ _ k
  have read (a t i : V) (h : ∀ k : Fin 9, znth a (k.val : V) = (w k : V)) :
      (V ⊧/![v 0,a,(cap:V),t,i] EAFixedFGraph.fullFGraph) ↔
        v 0 = F p skeleton t i := by
    simpa using EAFixedFGraph.fullFGraph_spec p ![v 0,a,(cap:V),t,i]
      (fun k => (h k).trans (hW k)) hcap
  rw [compilerGraph,compilerGraphAux_spec]
  constructor
  · rintro ⟨t,n,i,ht,hn,hi,hs,he,hc,a,ha,hout⟩
    exact ⟨t,n,i,ht,hn,hi,hs,he,hc,(read a t i ha).1 hout⟩
  · rintro ⟨t,n,i,ht,hn,hi,hs,he,hc,hout⟩
    let a := EA.vecToSeq (fun k => (w k : V))
    have ha (k : Fin 9) : znth a (k.val : V) = (w k : V) := vecToSeq_entry _ k
    exact ⟨t,n,i,ht,hn,hi,hs,he,hc,a,ha,(read a t i ha).2 hout⟩

end TruthLib.EAPaperFixedCompilerGraph
