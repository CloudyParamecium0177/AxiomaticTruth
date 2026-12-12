import PropSnd.NumeralRule.PositiveHistoryStandardRankCap
import Foundation.FirstOrder.Completeness.Completeness
import PropSnd.Hilbert.ObjectBase
import PropSnd.Hilbert.Regularity
import PropSnd.NumeralRule.PositiveHistoryRhoBoxCountermodel
import PropSnd.NumeralRule.PositiveHistoryRhoStandardFix

namespace PropSnd.NumeralRule.PositiveHistory
open LO LO.Entailment LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Arithmetic.Object PropSnd.Hilbert PropSnd.Hilbert.Object PropSnd.Witness
open CountableWitness
open scoped LO.FirstOrder.Arithmetic
noncomputable section

local instance oldTruthEncodable (n : ℕ) : Encodable (TruthSym n) :=
  Encodable.ofInj (fun _ => ()) (by intro a b _; cases a; cases b; rfl)

local instance oldLanguageEncodable : L.Encodable where
  func k := inferInstanceAs (Encodable (Language.ORing.Func k))
  rel k := inferInstanceAs (Encodable (Language.ORing.Rel k ⊕ TruthSym k))

/-- Countable equality-correct countermodel, using the actual countable
syntactic-term model in Foundation's completeness construction. -/
theorem countable_countermodel_eq {E : Theory L} (eqs : (𝗘𝗤 : Theory L) ⊆ E)
    (σ : Sentence L) (hn : ¬ E ⊢ σ) :
    ∃ (M : Type) (_ : Structure L M) (_ : Nonempty M) (_ : Countable M),
      Structure.Eq L M ∧ M ⊧ₘ* E ∧ ¬ M ⊧ₘ σ := by
  classical
  let G : Sequent L := [↑σ]
  have nwf : ¬ WellFounded (FirstOrder.Completeness.SearchTree.Lt E G) := by
    intro wf
    apply hn
    exact ⟨FirstOrder.Completeness.syntacticMainLemmaTop wf⟩
  let M := FirstOrder.Completeness.Model E G
  letI : Structure L M := FirstOrder.Completeness.Model.structure E G
  have hm : M ⊧ₘ* E := FirstOrder.Completeness.Model.models nwf
  have hnM : ¬ M ⊧ₘ σ := by
    have hs := FirstOrder.Completeness.semanticMainLemmaTop nwf (φ := ↑σ)
      (List.mem_of_mem_head? rfl)
    simpa [models_iff] using hs
  letI : M ⊧ₘ* (𝗘𝗤 : Theory L) := ModelsTheory.of_ss hm eqs
  haveI : Countable M := inferInstanceAs (Countable (SyntacticTerm L))
  let N := Structure.Eq.QuotEq L M
  haveI : Countable N := by
    unfold N Structure.Eq.QuotEq
    exact Quotient.countable
  let e : N ≡ₑ[L] M := Structure.Eq.QuotEq.elementaryEquiv L M
  exact ⟨N,inferInstance,inferInstance,inferInstance,inferInstance,
    e.modelsTheory.mpr hm,fun h => hnM (e.models.mp h)⟩

/-- The exact object sentence for no accepted code by the same program
which the transformation probes, rather than an unrelated consistency
formalization. -/
def cutoffNoHit (test : Program) : Sentence L :=
  lift “∀ j, ¬!test.graph 1 j”

theorem cutoffNoHit_iff {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (T : V → Prop) (test : Program) :
    (expanded T).toStruc ⊧ cutoffNoHit test ↔ ∀ j : V, test.eval j ≠ 1 := by
  letI expV := expanded T
  change V ⊧ₘ cutoffNoHit test ↔ _
  simp [cutoffNoHit,models_iff,expV,(Program.impl (V:=V) test).spec.iff,eq_comm]

open private eq_nat_of_le from PropSnd.NumeralRule.PositiveHistoryVectorParity in
theorem nonstandard_least_cutoff_of_hit {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]
    (test : Program) (std : ∀ n : ℕ, (test.eval n : ℕ) ≠ 1) (s : V) (hit : test.eval s = 1) :
    ∃ p : V, Nonstandard p ∧ test.eval p = 1 ∧ ∀ j < p, test.eval j ≠ 1 := by
  rcases BoundedCutoff.scan_cases test (s+1) with ⟨_,H⟩ | ⟨p,_,_,hp,first⟩
  · exact (H s (lt_add_one s) hit).elim
  · refine ⟨p,?_,hp,first⟩
    intro n
    apply lt_of_not_ge
    intro h
    obtain ⟨k,e⟩ := eq_nat_of_le n p h
    rw [e,program_eval_nat_cast] at hp
    exact std k (by exact_mod_cast hp)

open private presentation from PropSnd.Arithmetic.Theory in
theorem countable_cutoff_source (test : Program) (std : ∀ n : ℕ, (test.eval n : ℕ) ≠ 1)
    (hn : ¬ (CT0 + {regSentence}) ⊢ cutoffNoHit test) :
    ∃ (V : Type) (_ : ORingStructure V) (_ : V ⊧ₘ* 𝗣𝗔) (_ : Countable V) (T : V → Prop),
      (expanded T).toStruc ⊧* CT0 ∧ Simul.Reg T ∧
      ∃ p z : V, Nonstandard p ∧ test.eval p = 1 ∧ (∀ j < p, test.eval j ≠ 1) ∧
        CanonicalSignTable p z ∧ T (signedPrefix p z) := by
  have ep : (𝗘𝗤 : Theory L) ⊆ CT0 + {regSentence} :=
    fun f h => Or.inl (Cbase_sub_CT0 (Or.inl (Or.inl h)))
  obtain ⟨N,instN,neN,cN,eqN,hN,noN⟩ := countable_countermodel_eq ep _ hn
  letI : Structure L N := instN
  letI : Nonempty N := neN
  letI : Countable N := cN
  letI : Structure.Eq L N := eqN
  let V := Structure.Model L N
  haveI : Countable V := Function.Injective.countable (f := Structure.Model.intro)
    (by intro a b h; cases a; cases b; cases h; rfl)
  have hV : V ⊧ₘ* (CT0 + {regSentence}) := Structure.ElementaryEquiv.modelsTheory.mp hN
  have noV : ¬ V ⊧ₘ cutoffNoHit test := fun h =>
    noN ((Structure.ElementaryEquiv.models (M₁ := N) (M₂ := V)).mpr h)
  obtain ⟨T,e⟩ := presentation (W:=V)
  change ((inferInstance : Structure L V).toStruc ⊧* (CT0 + {regSentence})) at hV
  change ¬ ((inferInstance : Structure L V).toStruc ⊧ cutoffNoHit test) at noV
  rw [e] at hV noV
  letI expV := expanded T
  change V ⊧ₘ* (CT0 + {regSentence}) at hV
  have ct : (expanded T).toStruc ⊧* CT0 := (ModelsTheory.add_iff.mp hV).1
  have mc : V ⊧ₘ* PAL := ModelsTheory.of_ss (ModelsTheory.add_iff.mp hV).1
    (fun f h => Cbase_sub_CT0 (Or.inl h))
  obtain ⟨_,pa⟩ := ModelsTheory.add_iff.mp mc
  haveI : V ⊧ₘ* 𝗣𝗔 := Theory.modelsTheory_onTheory₁.mp pa
  have reg : Simul.Reg T := models_regSentence.mp ((ModelsTheory.add_iff.mp hV).2.models_set (Set.mem_singleton _))
  have hits : ∃ j : V, test.eval j = 1 := by
    by_contra! no
    exact noV ((cutoffNoHit_iff T test).mpr no)
  obtain ⟨j,hj⟩ := hits
  obtain ⟨p,hp,hit,first⟩ := nonstandard_least_cutoff_of_hit test std j hj
  have cl := extractClauses T (ct.models_set (Cbase_sub_CT0 (Or.inr rfl)))
  have θ := theta_of_bounded_entries (raw_bounded_truth_table_CT0 ct)
  have ind : (expanded T).toStruc ⊧ inductionSentenceRaw sourceCodingB :=
    ct.models_set (Or.inr ⟨⟨3,sourceCodingB⟩,rfl⟩)
  obtain ⟨z,chosen,_⟩ := unique_true_signedPrefix cl θ ind p
  exact ⟨V,inferInstance,inferInstance,inferInstance,T,ct,reg,p,z,hp,hit,first,chosen⟩

/-- Any exact portable test with no standard hit and object-theoretic
unprovability of its own no-hit sentence supplies the desired countable
disagreement model, provided the already separate literal rank-Löb law
of the same old vector hierarchy is available. -/
theorem countable_box_countermodel_of_test (test : Program)
    (std : ∀ n : ℕ, (test.eval n : ℕ) ≠ 1)
    (hn : ¬ (CT0 + {regSentence}) ⊢ cutoffNoHit test)
    (lob : ∀ (V : Type) [ORingStructure V] [V ⊧ₘ* 𝗣𝗔] (T : V → Prop),
      (expanded T).toStruc ⊧* CT0 → ∀ p z a : V, T (signedPrefix p z) → InitialLob T p z a) :
    ∃ (V : Type) (_ : ORingStructure V) (_ : V ⊧ₘ* 𝗣𝗔) (_ : Countable V) (U : V → Prop),
      (expanded U).toStruc ⊧* CT0 ∧ Simul.Reg U ∧
      let S := fun s => U ((rhoActual test descentMajorant).eval s)
      (expanded S).toStruc ⊧* CT0 ∧ Simul.Reg S ∧
        ∃ e : V, Code.Sent e ∧ U e ∧ ¬ S e := by
  obtain ⟨V,arith,pa,count,T,ct,_,p,z,hp,hit,first,canon,pref⟩ := countable_cutoff_source test std hn
  letI : ORingStructure V := arith
  letI : V ⊧ₘ* 𝗣𝗔 := pa
  letI : Countable V := count
  obtain ⟨U,ctU,regU,ctS,regS,yes,no⟩ :=
    countable_rhoBox_disagreement_from_lob ct test p z hp hit first ⟨canon,pref⟩
      (fun a => lob V T ct p z (a:V) pref)
      (fun W ctW _ prefW _ a _ _ => lob V W ctW p z a prefW)
  exact ⟨V,arith,pa,count,U,ctU,regU,ctS,regS,
    vectorSigma p z 1,vectorSigma_sent p z 1,yes,no⟩

#print axioms countable_box_countermodel_of_test

#print axioms countable_countermodel_eq
#print axioms nonstandard_least_cutoff_of_hit
#print axioms countable_cutoff_source


end
end PropSnd.NumeralRule.PositiveHistory
