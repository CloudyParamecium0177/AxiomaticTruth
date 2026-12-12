import TruthLib.EAPaperLanguage
import TruthLib.EAPaperTransferRoot

/-! Connect the exact-language defining formula to the actual mathematical
predicate checked by the one-node proof. -/
namespace TruthLib.EAPaperPredicateReadout
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open EAPaperLanguage EAPaperDefinitionFormulas EAPaperTransferRoot
open EAPaperTransferReadout EAPaperTransferNodes EAPaperTransferFixedGraphs
open scoped FFL.FirstOrder.Bounding

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem paperTruth_readout (D : V → V → Prop) (closed : Bool) (s : V) :
    (paperTruthFromSatisfaction closed).Eval
      (s := paperStructure (fun v => D (v 0) (v 1))) ![s] Empty.elim ↔
      compiledTruth D closed s := by
  unfold paperTruthFromSatisfaction
  rw [lower_eval,truthFromSatisfaction_readout]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,h⟩

theorem paperSatisfaction_readout (T : V → Prop) (s a : V) :
    paperSatisfactionFromTruth.Eval (s := paperStructure (fun v => T (v 0))) ![s,a] Empty.elim ↔
      ∃ c f z, (V ⊧/![c,s,a] EAPaperInstanceGraphClosing.closingGraph) ∧
        (V ⊧/![f,c] (paperCompile false)) ∧ 0 < f ∧
        (V ⊧/![EAFixedGraphWords.ex 0 f,c,z] EAPaperInstanceGraph.Jnum) ∧ T z := by
  unfold paperSatisfactionFromTruth
  rw [lower_eval,satisfactionFromTruth_eval]
  constructor
  · rintro ⟨c,f,b,z,hc,hf,⟨hp,hb⟩,hz,ht⟩
    exact ⟨c,f,z,hc,hf,hp,(hb.trans (attachExistsZero f)) ▸ hz,ht⟩
  · rintro ⟨c,f,z,hc,hf,hp,hz,ht⟩
    exact ⟨c,f,EAFixedGraphWords.ex 0 f,z,hc,hf,⟨hp,(attachExistsZero f).symm⟩,hz,ht⟩

/-- Outside the legitimate formula/assignment pairs the constructed
binary predicate is false. This is separate from all local CS clauses. -/
theorem paperSatisfaction_typed (T : V → Prop) {s a : V}
    (h : paperSatisfactionFromTruth.Eval (s := paperStructure (fun v => T (v 0))) ![s,a] Empty.elim) :
    EAPaperInstanceGraphClosing.Legal s a (EACanonicalDenseRead.root s) := by
  obtain ⟨c,_,_,hc,_,_,_,_⟩ := (paperSatisfaction_readout T s a).1 h
  obtain ⟨i,hi,_⟩ := (EAPaperInstanceGraphClosing.closingGraph_exact ![c,s,a]).1 hc
  change EAPaperInstanceGraphClosing.Legal s a i at hi
  have hn : i+1 = EA.lh (EAFieldLexer.rawTokens s) := hi.1
  have eq : EACanonicalDenseRead.root s = i := by
    unfold EACanonicalDenseRead.root
    rw [← hn,add_tsub_cancel_right]
  rwa [eq]

end TruthLib.EAPaperPredicateReadout
