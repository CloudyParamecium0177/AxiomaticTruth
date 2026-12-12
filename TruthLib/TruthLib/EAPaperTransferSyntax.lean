import TruthLib.EACanonicalDenseRead
import TruthLib.EASatisfactionTransfer

namespace TruthLib.EAPaperTransferSyntax
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EACanonicalDenseRead TruthLib.EAFixedGraphDisquotation
open TruthLib.EAFixedGraphWords TruthLib.EASatisfactionTransfer

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

abbrev LegalFormula (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] := {s : V // FormulaWord s}

noncomputable def paperSyntax : Syntax V (LegalFormula V) where
  x := 0
  y := 1
  w := 2
  eq x y := ⟨eql (var x) (var y),legal_eql (legal_var x) (legal_var y)⟩
  neg p := ⟨neg p.1,legal_neg p.2⟩
  conj p q := ⟨meet p.1 q.1,legal_meet p.2 q.2⟩
  disj p q := ⟨join p.1 q.1,legal_join p.2 q.2⟩
  ex x p := ⟨ex x p.1,legal_ex x p.2⟩

noncomputable def sread (D : V → V → Prop) (p : LegalFormula V) (e : V) : Prop :=
  read D p.1 e

theorem localClauses {D : V → V → Prop} (H : CanonicalCS D) :
    LocalClauses paperSyntax (sread D) (fun e x => EA.znth e x) densePut := by
  have h := H.toRawCS
  constructor
  · intro e x y
    change read D (eql (var x) (var y)) e ↔ EA.znth e x = EA.znth e y
    rw [h.eql _ _ _ (legal_var x) (legal_var y),wordValue_var,wordValue_var]
  · intro e p
    exact h.neg _ _ p.2
  · intro e p q
    exact h.meet _ _ _ p.2 q.2
  · intro e p q
    exact h.join _ _ _ p.2 q.2
  · intro e x p
    exact h.ex _ _ _ p.2

noncomputable def seed (a : V) : V := densePut 0 0 a

theorem seed_read (a : V) : EA.znth (seed a) 0 = a := by
  rw [seed,densePut_read,ite_eq_left rfl]

theorem assign_seed_singleton {p : V} {a : V} (h : ∀ k, k ∈ rawMask p ↔ k=0) :
    assign p (seed a) = !⟦a⟧ := by
  rw [assign_singleton h,seed_read]

theorem support_of_mask {I : Type} (D : V → V → Prop) (F : I → LegalFormula V)
    (h : ∀ i k, k ∈ rawMask (F i).1 → k=0) :
    FSupport paperSyntax F (sread D) (fun e k => EA.znth e k) := by
  intro i e e' he
  unfold sread EACanonicalDenseRead.read
  rw [assign_congr (fun k hk => by simpa only [h i k hk, paperSyntax] using he)]

end TruthLib.EAPaperTransferSyntax
