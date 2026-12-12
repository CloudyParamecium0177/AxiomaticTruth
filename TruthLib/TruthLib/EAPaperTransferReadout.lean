import TruthLib.EAPaperTransferNodes

/-! Exact forward truth readout at a parsed node with a literal singleton
assignment. The formula tags and child nodes are from the actual parser. -/
namespace TruthLib.EAPaperTransferReadout
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAPaperTransferSyntax TruthLib.EAFixedGraphDisquotation
open TruthLib.EASatisfactionTransfer TruthLib.EACanonicalDenseRead
open TruthLib.EAPaperTransferFixedGraphs TruthLib.EAPaperTransferNodes

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def ReadF (D : V → V → Prop) (closed : Bool) (p : FormulaNode V) (a : V) : Prop :=
  D (Fword closed p).1 !⟦a⟧

theorem readF_one_node {D : V → V → Prop} (hD : CanonicalCS D) (closed : Bool)
    (i : FormulaNode V) (a : V) :
    let K := paperGraphs (V:=V) closed
    ReadF D closed i a ↔ match nodeTag i with
      | .leaf => K.eqVal a
      | .neg p => ¬ ∃ b, K.negChild a b ∧ ReadF D closed p b
      | .conj p q => (∃ b, K.leftChild a b ∧ ReadF D closed p b) ∧
                      (∃ b, K.rightChild a b ∧ ReadF D closed q b)
      | .disj p q => (∃ b, K.leftChild a b ∧ ReadF D closed p b) ∨
                      (∃ b, K.rightChild a b ∧ ReadF D closed q b)
      | .ex p => ∃ n b, K.instanceOf a n b ∧ ReadF D closed p b
      | .all p => ∀ n b, K.instanceOf a n b → ReadF D closed p b := by
  have h := readout_one_node (localClauses hD) (fixedGraphs hD closed) (actualTemplates closed)
    (support_of_mask D (Fword closed) (fun j k => (mask_Fword closed j k).mp)) seed seed_read
    (fun e x a => by rw [densePut_read,ite_eq_left rfl])
    (fun e x y a ne => by rw [densePut_read,ite_eq_right ne.symm])
    (by norm_num [paperSyntax]) (by norm_num [paperSyntax]) (by norm_num [paperSyntax]) i a
  have he (j : FormulaNode V) (b : V) :
      H (Fword closed) (sread D) seed j b = ReadF D closed j b := by
    unfold H sread EACanonicalDenseRead.read ReadF
    rw [assign_seed_singleton (mask_Fword closed j)]
  dsimp only
  cases ht : nodeTag i <;> simpa only [ht,he] using h

end TruthLib.EAPaperTransferReadout
