import TruthLib.RigidityArithmeticUpperSatProofShellRules

/-! One actual outer binder is the last, not first, coordinate of the new raw tuple. Transport the guard by snoc without changing either word or environment argument of the child. -/
namespace TruthLib.RigidityArithmeticUpper.SatBlock
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic
open TruthLib.RigidityArithmeticUpper.InternalPrefix
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge
open TruthLib.RigidityArithmeticUpper.InternalPrefix.Merge.Normalize
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option maxHeartbeats 550000
variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def peelHeader (d : Bool) : 𝚺ᴬ₁.Semisentence 2 :=
  if d then .mkSigma “V v. !adjoinDef V 0 v” else .mkSigma “V v. !adjoinDef V 1 v”

theorem peelHeader_iff (d : Bool) (V v : M) :
    (M ⊧/![V,v] (peelHeader d).val) ↔ V = polarityBit d ∷ v := by
  cases d <;> simp [peelHeader,polarityBit,Matrix.comp_vecCons'']

noncomputable def peelHead (d : Bool) (v : M) : M := polarityBit d ∷ v

theorem tprovable_peelHeader (d : Bool) (v : M) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (⌜(peelHeader d).val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 (peelHead d v),𝕹 v] := by
  have h := tprovable_subst_numeral_of_sigma1 (T:=(𝗣𝗔 : ArithmeticTheory)) (peelHeader d)
    (w:=![peelHead d v,v]) ((peelHeader_iff d _ _).mpr rfl)
  rwa [numeral_vec_two] at h

theorem transition_add_one {b v e z w u x : M} (h : Transition b v (x ∷ e) u w z) :
    ∃ r, Transition b (b ∷ v) e r w z := by
  refine ⟨append u (x ∷ 0),?_,?_,?_⟩
  · simp [append_len,h.1]
  · exact h.2.1.trans (rest_cons_match b v).symm
  · simp [append_assoc,h.2.2]

theorem transition_remove_one {b v e z w u : M} (h : Transition b (b ∷ v) e u w z) :
    ∃ x r, Transition b v (x ∷ e) r w z := by
  have hl : len u = run b v + 1 := by simpa using h.1
  have hn : u ≠ 0 := by intro h0; simp [h0] at hl
  obtain ⟨r,x,hu⟩ := exists_block_snoc hn
  refine ⟨x,r,?_,h.2.1.trans (rest_cons_match b v),?_⟩
  · simpa [hu,append_len] using hl
  · simpa [hu,append_assoc] using h.2.2

noncomputable def nativeDecode (e t : Term M ℒₒᵣ) : Formula M ℒₒᵣ :=
  (⌜decGraph.val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![e,t]

theorem nativeDecode_shift (e t : Term M ℒₒᵣ) :
    (nativeDecode e t).shift = nativeDecode e.shift t.shift := by
  simp [nativeDecode,Bootstrapping.Semiformula.shift_substs,typed_quote_shift,Matrix.vecHead,Matrix.vecTail]

private noncomputable def peelExtendLaw (d : Bool) : ArithmeticSemisentence 10 :=
  “V v m e t x y z w u. !(peelHeader d).val V v → !decGraph.val e t →
    !decGraph.val y ((x+t)*(x+t)+t+1) → !(polarityGuard d) z w u v y m →
    ∃ r, !(polarityGuard d) z w r V e m”

private theorem eval_peelExtendLaw (d : Bool) (s : Fin 10 → M) : M ⊧/s (peelExtendLaw d) := by
  have h (V v e t x y z w u : M) (hv : V=polarityBit d ∷ v) (he : e=dec t)
      (hy : y=dec ((x+t)*(x+t)+t+1)) (hg : Transition (polarityBit d) v y u w z) :
      ∃ r, Transition (polarityBit d) V e r w z := by
    change y=dec (ppair x t) at hy
    rw [dec_ppair,←he] at hy
    subst V y
    exact transition_add_one hg
  simpa [peelExtendLaw,LogicalConnective.Prop.arrow_eq,peelHeader_iff,polarityGuard_iff,
    Matrix.comp_vecCons''] using h (s 0) (s 1) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)

theorem tprovable_peel_extend (d : Bool) (v m : M) (e t x y z w u : Term M ℒₒᵣ) :
    (𝗣𝗔 : ArithmeticTheory).internalize M ⊢ nativeDecode e t 🡒 nativeDecode y (pTerm x t) 🡒
      shellGuardAt d v m y z w u 🡒 (∃¹ guardTuple d (peelHead d v) m e z w) := by
  have h := tprovable_subst_of_PA_models (F:=peelExtendLaw d) (fun _ _ _ s => eval_peelExtendLaw d s)
    (![𝕹 (peelHead d v),𝕹 v,𝕹 m,e,t,x,y,z,w,u] : Bootstrapping.SemitermVec M ℒₒᵣ 10 0)
  have h' : (𝗣𝗔 : ArithmeticTheory).internalize M ⊢
      (⌜(peelHeader d).val⌝ : Bootstrapping.Semiformula M ℒₒᵣ 2).subst ![𝕹 (peelHead d v),𝕹 v] 🡒
      nativeDecode e t 🡒 nativeDecode y (pTerm x t) 🡒
      shellGuardAt d v m y z w u 🡒 (∃¹ guardTuple d (peelHead d v) m e z w) := by
    simpa [peelExtendLaw,nativeDecode,shellGuardAt,guardTuple,pTerm,typed_quote_rew_subst,
      Bootstrapping.Semiformula.substs_substs,Bootstrapping.SemitermVec.q,Matrix.vecHead,Matrix.vecTail] using h
  exact h' ⨀ tprovable_peelHeader d v

end TruthLib.RigidityArithmeticUpper.SatBlock
