import TruthLib.RigidityArithmeticUpperTowerLiteral
import TruthLib.RigidityArithmeticUpperTowerFinite
import TruthLib.RigidityArithmeticUpperCutTableExtension

namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 750000

open RelativeHenkin CutLanguage
set_option maxHeartbeats 2400000
set_option maxRecDepth 2100

def ExtendsAt (n : ℕ) (A : Node) : Prop := LiteralStage n A.cut A.sat

theorem node_map_le {A B : Node} (f : A.carrier ⊆ₑ B.carrier) {u v : A.carrier}
    (h : u ≤ v) : f u ≤ f v := by
  rcases h.lt_or_eq with hl|he
  · exact (f.emb_lt_emb.mpr hl).le
  · exact le_of_eq (congrArg f he)

section
variable (n : ℕ) (A : Node) (h : LiteralStage (n+2) A.cut A.sat)
local notation "U" => literalSuccessorBase n
local notation "ax" => literalSuccessor_PA (M:=A.carrier) n
local notation "inc" => fixedSatInclusion
local notation "red" => fixedSatStructure_reduct A.sat
local notation "O" => literalSuccessorOracle n
local notation "hU" => literalSuccessor_sentential (M:=A.carrier) n
local notation "hA" => literalSuccessor_sentences n A.sat
local notation "h0" => literalSuccessor_consistent h
local notation "hd" => literalSuccessor_diagram h
local notation "Ar" => relativeCutORing U inc red h.ind O hU hA h0
local notation "Pm" => relativeCutPA U ax inc red h.ind O hU hA h0 hd
local notation "Rv" => relativeTermValue U inc red h.ind O hU hA h0
local notation "F" => relativeCutEndEmbedding U ax inc red h.ind O hU hA h0 hd
  (SigmaPullback A.cut 0) A.sat (literalStage_PA_GR h) (literalSuccessor_accepts h)
  (oldCutPredecessors_scope A.cut)

include h in
/-- The full edge, not just its elementary arithmetic reduct.
Its old reader agrees with the new literal reader on both signed ranks. -/
theorem successor (a : A.carrier) (ha : A.cut ≤ a) :
    ∃ (B : Node) (f : Edge A B) (fresh : B.carrier), ExtendsAt n B ∧
      f.map a = B.cut ∧ ∀ x, f.map x < fresh := by
  let := fixedSatStructure A.sat
  let := fixedSatStructure_oring A.sat
  let := Ar
  let := Pm
  let B := literal_node U ax inc red h.ind O hU hA h0 hd a
  obtain ⟨hel,hpt,_,hfresh,ht⟩ := literalStage_step h a ha
  have agree (p e : A.carrier) (hp : Ready A.cut (len e) p) :
      B.sat (F p) (F e) ↔ A.sat p e :=
    coherent_open U ax inc red h.ind O hU hA h0 hd A.laws.reads ha
      (literalSuccessor_accepts h) F hel hpt hp
  let f : Edge A B := ⟨F,hel,node_map_le (A:=A) (B:=B) F ha,agree⟩
  exact ⟨B,f,Rv cutName,ht,rfl,hfresh⟩
end

/-- Complete finite towers from actual literal stages. -/
theorem literal_panels (Q : Node → Prop)
    (seed : ∀ n, ∃ A : Node, LiteralStage n A.cut A.sat ∧ Q A) :
    ∃ P : ℕ → Ladder, (∀ n, Q ((P n).node 0)) ∧
      ∀ n i, i < n → (P n).Covers i :=
  Ladder.finite_panel ExtendsAt successor Q seed

end TruthLib.RigidityArithmeticUpper.Tower
