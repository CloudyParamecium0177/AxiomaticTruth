import TruthLib.RigidityArithmeticUpperNormalizerGraphs

/-! Standard coded state operations for carrying both polarized normal
forms through the arithmetic syntax tree. -/
namespace TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def leaf (p : M) : M :=
  ⟪⟪0,p⟫,⟪0,p⟫⟫

def leafGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “z p. ∃ a, !pairDef a 0 p ∧ !pairDef z a a”

theorem leafGraph_iff (z p : M) :
    leafGraph.val.Eval ![z,p] Empty.elim ↔ z = leaf p := by
  simp [Matrix.comp_vecCons'',leafGraph,leaf]

noncomputable def dual (a : M) : M := dualData (π₁ a) (π₂ a)

noncomputable def dualGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “z a. ∃ v p, !pi₁Def v a ∧ !pi₂Def p a ∧ !dualDataGraph z v p”

theorem dualGraph_iff (z a : M) :
    dualGraph.val.Eval ![z,a] Empty.elim ↔ z = dual a := by
  simp [Matrix.comp_vecCons'',dualGraph,dualDataGraph_iff,dual]

noncomputable def sigJoin (d : Bool) (n a b : M) : M :=
  joinData d (π₁ a) (π₁ b) n (π₂ a) (π₂ b)

noncomputable def sigJoinGraph (d : Bool) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z n a b. ∃ v w p q, !pi₁Def v a ∧ !pi₁Def w b ∧ !pi₂Def p a ∧ !pi₂Def q b ∧
    !(joinDataGraph d) z v w n p q”

theorem sigJoinGraph_iff (d : Bool) (z n a b : M) :
    (sigJoinGraph d).val.Eval ![z,n,a,b] Empty.elim ↔ z = sigJoin d n a b := by
  simp [Matrix.comp_vecCons'',sigJoinGraph,joinDataGraph_iff,sigJoin]

noncomputable def piJoin (d : Bool) (n a b : M) : M :=
  dual (sigJoin (!d) n (dual a) (dual b))

noncomputable def piJoinGraph (d : Bool) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z n a b. ∃ a' b' c, !dualGraph a' a ∧ !dualGraph b' b ∧
    !(sigJoinGraph (!d)) c n a' b' ∧ !dualGraph z c”

theorem piJoinGraph_iff (d : Bool) (z n a b : M) :
    (piJoinGraph d).val.Eval ![z,n,a,b] Empty.elim ↔ z = piJoin d n a b := by
  simp [Matrix.comp_vecCons'',piJoinGraph,sigJoinGraph_iff,dualGraph_iff,piJoin]

noncomputable def joins (d : Bool) (n a b : M) : M :=
  ⟪sigJoin d n (π₁ a) (π₁ b),piJoin d n (π₂ a) (π₂ b)⟫

noncomputable def joinsGraph (d : Bool) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “z n a b. ∃ av bv ap bp s p, !pi₁Def av a ∧ !pi₁Def bv b ∧ !pi₂Def ap a ∧ !pi₂Def bp b ∧
    !(sigJoinGraph d) s n av bv ∧ !(piJoinGraph d) p n ap bp ∧ !pairDef z s p”

theorem joinsGraph_iff (d : Bool) (z n a b : M) :
    (joinsGraph d).val.Eval ![z,n,a,b] Empty.elim ↔ z = joins d n a b := by
  simp [Matrix.comp_vecCons'',joinsGraph,sigJoinGraph_iff,piJoinGraph_iff,joins]

noncomputable def canon (n a : M) : M := canonData (π₁ a) n (π₂ a)

noncomputable def canonGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z n a. ∃ v p, !pi₁Def v a ∧ !pi₂Def p a ∧ !canonDataGraph z v n p”

theorem canonGraph_iff (z n a : M) :
    canonGraph.val.Eval ![z,n,a] Empty.elim ↔ z = canon n a := by
  simp [Matrix.comp_vecCons'',canonGraph,canonDataGraph_iff,canon]

noncomputable def prepend (b a : M) : M :=
  ⟪b ∷ π₁ a,π₂ a⟫

def prependGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z b a. ∃ v p u, !pi₁Def v a ∧ !pi₂Def p a ∧ !adjoinDef u b v ∧ !pairDef z u p”

theorem prependGraph_iff (z b a : M) :
    prependGraph.val.Eval ![z,b,a] Empty.elim ↔ z = prepend b a := by
  simp [Matrix.comp_vecCons'',prependGraph,prepend]

noncomputable def bindPi (n a : M) : M :=
  let p := prepend 1 (π₂ a)
  ⟪canon n p,p⟫

noncomputable def bindPiGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z n a. ∃ a' p s, !pi₂Def a' a ∧ !prependGraph p 1 a' ∧ !canonGraph s n p ∧ !pairDef z s p”

theorem bindPiGraph_iff (z n a : M) :
    bindPiGraph.val.Eval ![z,n,a] Empty.elim ↔ z = bindPi n a := by
  simp [Matrix.comp_vecCons'',bindPiGraph,prependGraph_iff,canonGraph_iff,bindPi]

noncomputable def bindSig (n a : M) : M :=
  let s := prepend 0 (π₁ a)
  ⟪s,dual (canon n (dual s))⟫

noncomputable def bindSigGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z n a. ∃ a' s d c p, !pi₁Def a' a ∧ !prependGraph s 0 a' ∧ !dualGraph d s ∧
    !canonGraph c n d ∧ !dualGraph p c ∧ !pairDef z s p”

theorem bindSigGraph_iff (z n a : M) :
    bindSigGraph.val.Eval ![z,n,a] Empty.elim ↔ z = bindSig n a := by
  simp [Matrix.comp_vecCons'',bindSigGraph,prependGraph_iff,dualGraph_iff,canonGraph_iff,bindSig]

end TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
