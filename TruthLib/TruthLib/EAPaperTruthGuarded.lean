import TruthLib.EAPaperTruthRead
import TruthLib.EAPaperTransferGuarded

/-! Source-CT witness profile to target guarded CT, through the exact same
actual parser and F-transport as the binary-CS direction. -/
namespace TruthLib.EAPaperTruthGuarded
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAPaperTruthRead TruthLib.EAPaperRawCT
open TruthLib.EAPaperTransferFixedGraphs TruthLib.EASatisfactionTransfer
open TruthLib.EAPaperTransferNodes TruthLib.EAFixedGraphDisquotation
open TruthLib.EAPaperTransferReadout TruthLib.EAPaperTransferRoot TruthLib.EAPaperTransferGuarded

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def profile (closed : Bool) (T : V → Prop) (s a : V) : Prop :=
  ∃ h : FormulaWord s, read T ⟨s,h⟩ (seed closed (EA.znth a 0))

theorem profile_readF (closed targetClosed : Bool) (T : V → Prop) (i : FormulaNode V) (a : V) :
    ReadF (profile closed T) targetClosed i a ↔
      H (Fword targetClosed) (read T) (seed closed) i a := by
  have ha : EA.znth !⟦a⟧ 0 = a :=
    (EA.singleton_seq _).znth_eq_of_mem ((EA.mem_singleton_seq_iff _ _).mpr rfl)
  unfold ReadF profile H
  rw [ha]
  constructor
  · rintro ⟨h,hh⟩; exact hh
  · intro h; exact ⟨(Fword targetClosed i).2,h⟩

theorem compiledTruth_eq_profile (closed targetClosed : Bool) (T : V → Prop) (s : V) :
    compiledTruth (profile closed T) targetClosed s ↔
      ∃ i, ∃ hs : TruthLib.EAPaperLeafChildGraph.ClosedRoot s i,
        H (Fword targetClosed) (read T) (seed closed) (RootNode s i hs) s := by
  unfold compiledTruth
  exact exists_congr (fun i => exists_congr (fun hs => profile_readF closed targetClosed T _ s))

theorem profile_compiledTruth_guardedCT {closed : Bool} {T : V → Prop} (ct : RawCT closed T)
    (codes : CloseEquations (V := V) closed) (targetClosed : Bool)
    (fg : FixedGraphs EAPaperTransferSyntax.paperSyntax (paperGraphs targetClosed) (read T)
      (fun e x => value (name (closed:=closed) e x).1)) :
    GuardedCT targetClosed (compiledTruth (profile closed T) targetClosed) := by
  apply compiledTruth_guarded_of_one_node
  intro i a
  have h := witness_profile ct codes targetClosed fg i a
  cases ht : nodeTag i <;> simpa only [ht, profile_readF] using h

end TruthLib.EAPaperTruthGuarded
