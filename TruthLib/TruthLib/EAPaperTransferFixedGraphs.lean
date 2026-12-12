import TruthLib.EAPaperTransferSyntax
import TruthLib.EASatisfactionTransferF
import TruthLib.EAPaperFixedCompilerGraph
import TruthLib.EAPaperInstanceGraph
set_option maxHeartbeats 2000000

/-! Main local forward proof for the actual canonical binary satisfaction
reader. The final assembly below makes remaining purely arithmetic
syntax data separate from the binary satisfaction hypotheses. -/
namespace TruthLib.EAPaperTransferFixedGraphs
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAPaperTransferSyntax TruthLib.EAFixedGraphDisquotation
open TruthLib.EAFixedGraphWords TruthLib.EASatisfactionTransfer
open TruthLib.EAPaperLeafChildGraph TruthLib.EAPaperInstanceGraph
open TruthLib.EACanonicalDenseRead

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def J (closed : Bool) : ArithmeticSemisentence 3 := if closed then Jterm else Jnum

noncomputable def stdWord {n} (f : ArithmeticSemisentence n) (v : Fin n → ℕ) : LegalFormula V :=
  ⟨code f v 3,legal_code f v 3⟩

noncomputable def paperGraphs (closed : Bool) : Graphs V (LegalFormula V) where
  E := stdWord closedEqualityGraph ![1]
  Ln := stdWord negChildGraph ![1,0]
  L₀ := stdWord binaryLeftGraph ![1,0]
  L₁ := stdWord binaryRightGraph ![1,0]
  J := stdWord (J closed) ![1,2,0]
  eqVal s := V ⊧/![s] closedEqualityGraph
  negChild s p := V ⊧/![s,p] negChildGraph
  leftChild s p := V ⊧/![s,p] binaryLeftGraph
  rightChild s p := V ⊧/![s,p] binaryRightGraph
  instanceOf s w p := V ⊧/![s,w,p] (J closed)

private theorem v1_lt (i : Fin 1) : (![1] : Fin 1 → ℕ) i < 3 := by decide +revert
private theorem v2_lt (i : Fin 2) : (![1,0] : Fin 2 → ℕ) i < 3 := by decide +revert
private theorem v3_lt (i : Fin 3) : (![1,2,0] : Fin 3 → ℕ) i < 3 := by decide +revert

/-- Verify all five fixed graphs once for any reader that disquotes
standard arithmetic templates.  The arguments of the instance graph
are ordered y,w,x; no identification of literal term names is involved. -/
theorem fixedGraphs_of_disquotation {Env : Type} (R : LegalFormula V → Env → Prop)
    (val : Env → V → V)
    (disq : ∀ {n} (p : ArithmeticSemisentence n) (v : Fin n → ℕ) (f : ℕ),
      (∀ i, v i < f) → ∀ e, R ⟨code p v f, legal_code p v f⟩ e ↔ V ⊧/(fun i => val e (v i : V)) p)
    (closed : Bool) : FixedGraphs paperSyntax (paperGraphs closed) R val := by
  have h1 (e : Env) : (fun i : Fin 1 => val e (((![1] : Fin 1 → ℕ) i):V)) =
      ![val e 1] := by
    funext i
    obtain rfl : i=0 := Subsingleton.elim ..
    simp
  have h2 (e : Env) : (fun i : Fin 2 => val e (((![1,0] : Fin 2 → ℕ) i):V)) =
      ![val e 1,val e 0] := by
    funext i
    have hi : ∀ j : Fin 2, j=0 ∨ j=1 := by decide
    rcases hi i with rfl | rfl <;> simp
  have h3 (e : Env) : (fun i : Fin 3 => val e (((![1,2,0] : Fin 3 → ℕ) i):V)) =
      ![val e 1,val e 2,val e 0] := by
    funext i
    have hi : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
    rcases hi i with rfl | rfl | rfl <;> simp
  constructor <;> intro e
  · have hd := disq closedEqualityGraph ![1] 3 v1_lt e
    rw [h1 e] at hd
    exact hd
  · have hd := disq negChildGraph ![1,0] 3 v2_lt e
    rw [h2 e] at hd
    exact hd
  · have hd := disq binaryLeftGraph ![1,0] 3 v2_lt e
    rw [h2 e] at hd
    exact hd
  · have hd := disq binaryRightGraph ![1,0] 3 v2_lt e
    rw [h2 e] at hd
    exact hd
  · have hd := disq (J closed) ![1,2,0] 3 v3_lt e
    rw [h3 e] at hd
    exact hd

theorem fixedGraphs {D : V → V → Prop} (h : CanonicalCS D) (closed : Bool) :
    FixedGraphs paperSyntax (paperGraphs closed) (sread D) (fun e x => EA.znth e x) :=
  fixedGraphs_of_disquotation (sread D) (fun e x => EA.znth e x)
    (fun p v f hf e => canonical_code_disquotation h p v f hf e) closed

/-- Proof composition after the arithmetic constructor/transport data are
available. No CT theorem or truth induction is used as an input. -/
theorem rawCanonicalCS_to_CT {I : Type} {D : V → V → Prop} (hD : CanonicalCS D)
    (closed : Bool) {U : Target V} {sk : V → I} {tag : I → Node I}
    {F G : I → LegalFormula V}
    (tm : Templates paperSyntax (paperGraphs closed) tag F G)
    (fs : ∀ i k, k ∈ rawMask (F i).1 ↔ k=0)
    (hs : TargetSyntaxF U (paperGraphs closed) F sk tag) :
    CTClauses U (fun s => U.sent s ∧ D (F (sk s)).1 !⟦s⟧) := by
  have hh := ct_of_one_node_F seed hs (readout_one_node (localClauses hD) (fixedGraphs hD closed) tm
    (support_of_mask D F (fun i k => (fs i k).mp)) seed seed_read
    (fun e x a => by rw [densePut_read,ite_eq_left rfl])
    (fun e x y a ne => by rw [densePut_read,ite_eq_right ne.symm])
    (by norm_num [paperSyntax]) (by norm_num [paperSyntax]) (by norm_num [paperSyntax]))
  have H : translated U sk F (sread D) seed =
      (fun s => U.sent s ∧ D (F (sk s)).1 !⟦s⟧) := by
    funext s
    unfold translated EASatisfactionTransfer.H sread EACanonicalDenseRead.read
    rw [assign_seed_singleton (fs (sk s))]
  rw [H] at hh
  exact hh

end TruthLib.EAPaperTransferFixedGraphs
