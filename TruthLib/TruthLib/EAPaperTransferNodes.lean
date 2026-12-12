import TruthLib.EAPaperTransferFixedGraphs
import TruthLib.EAFixedTemplateFree

namespace TruthLib.EAPaperTransferNodes
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAPaperTransferSyntax TruthLib.EAFixedGraphDisquotation
open TruthLib.EAFixedGraphWords TruthLib.EASatisfactionTransfer
open TruthLib.EAPaperLeafChildGraph TruthLib.EAPaperTransferFixedGraphs
open TruthLib.EACanonicalDenseRead TruthLib.EATypedPrefix
open TruthLib.EATypedFormulaTemplates TruthLib.EAFormulaTemplates

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

abbrev FormulaNode (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] :=
  {p : V × V // sort p.1 p.2 = 2}

noncomputable def Fword (closed : Bool) (p : FormulaNode V) : LegalFormula V :=
  ⟨F (templates closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph (J closed))
       skeleton p.1.1 p.1.2,
   F_legal closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph (J closed) _ _ p.2⟩

noncomputable def Gword (closed : Bool) (p : FormulaNode V) : LegalFormula V :=
  ⟨G (templates closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph (J closed))
       skeleton p.1.1 p.1.2,
   G_legal closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph (J closed) p.2⟩

noncomputable def leftNode (p : FormulaNode V) : FormulaNode V :=
  if h : sort p.1.1 (left p.1.1 p.1.2) = 2 then ⟨⟨p.1.1,left p.1.1 p.1.2⟩,h⟩ else p

noncomputable def rightNode (p : FormulaNode V) : FormulaNode V :=
  if h : sort p.1.1 (right p.1.1 p.1.2) = 2 then ⟨⟨p.1.1,right p.1.1 p.1.2⟩,h⟩ else p

noncomputable def nodeTag (p : FormulaNode V) : Node (FormulaNode V) :=
  let k := logicalTag p.1.1 p.1.2
  if k=1 then .neg (leftNode p) else if k=2 then .conj (leftNode p) (rightNode p) else
  if k=3 then .disj (leftNode p) (rightNode p) else if k=4 then .ex (leftNode p) else
  if k=5 then .all (leftNode p) else .leaf

theorem mask_Fword (closed : Bool) (p : FormulaNode V) (x : V) :
    x ∈ rawMask (Fword closed p).1 ↔ x=0 := by
  have ⟨n,hn⟩ := (Fword closed p).2
  exact (rawMask_iff hn.1).trans ((HasFree.atCount hn.1).symm.trans
    (F_free_exact closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph (J closed) p.2))

theorem actualTemplates (closed : Bool) :
    EASatisfactionTransfer.Templates (paperSyntax (V := V)) (paperGraphs closed) nodeTag (Fword closed) (Gword closed) := by
  constructor
  · intro p; apply Subtype.ext
    exact F_named_wrapper closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph (J closed) p.2
  · intro p; apply Subtype.ext
    rcases p with ⟨⟨s,i⟩,hi⟩
    have hg := G_named closedEqualityGraph negChildGraph binaryLeftGraph binaryRightGraph (J closed) s i
    change _ = _
    have hc := formulaChildCases hi
    rcases hc with ht | ⟨ht,_,hl⟩ | ⟨ht,_,_,hl,hr⟩
    · simpa [Gword,Fword,paperSyntax,paperGraphs,stdWord,nodeTag,ht,namedG] using hg
    · rcases ht with ht|ht|ht <;>
      simpa [Gword,Fword,paperSyntax,paperGraphs,stdWord,nodeTag,ht,namedG,leftNode,hl,
        child,instanceBranch] using hg
    · rcases ht with ht|ht <;>
      simpa [Gword,Fword,paperSyntax,paperGraphs,stdWord,nodeTag,ht,namedG,leftNode,hl,rightNode,hr,
        child,instanceBranch] using hg

theorem canonicalCS_to_actualNodes_CT {D : V → V → Prop} (hD : CanonicalCS D)
    (closed : Bool) {U : Target V} {sk : V → FormulaNode V}
    (hs : TargetSyntaxF U (paperGraphs closed) (Fword closed) sk nodeTag) :
    CTClauses U (fun s => U.sent s ∧ D (Fword closed (sk s)).1 !⟦s⟧) :=
  rawCanonicalCS_to_CT hD closed (actualTemplates closed) (mask_Fword closed) hs

end TruthLib.EAPaperTransferNodes
