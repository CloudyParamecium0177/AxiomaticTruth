import TruthLib.RigidityMacroLegal
import TruthLib.RigidityFormulaSubstitutionComplete

/-! One concrete bounded arithmetic checker for each fixed native macro,
with a common bound for the finitely many auxiliary certificate codes. -/
namespace TruthLib.RigidityFullReflection.Macro
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option linter.unusedSimpArgs false
attribute [local irreducible] negCertificate substCertificate

noncomputable def boundedGraph : Macro k → 𝚺ᴬ₀.Semisentence 4
  | .const f => .mkSigma “K z s p. z = ↑(Encodable.encode f)”
  | .sigma => .mkSigma “K z s p. z = s”
  | .pi => .mkSigma “K z s p. z = p”
  | .subst f v => .mkSigma “K z s p. ∃ a < K, ∃ C < K, ∃ B < K,
      !f.boundedGraph K a s p ∧
      !substCertificate C B ↑(matrixToVec (fun i => (⌜v i⌝ : ℕ))) a z”
  | .conj f g => .mkSigma “K z s p. ∃ u < K, ∃ v < K,
      !f.boundedGraph K u s p ∧ !g.boundedGraph K v s p ∧ !qqAndDef z u v”
  | .disj f g => .mkSigma “K z s p. ∃ u < K, ∃ v < K,
      !f.boundedGraph K u s p ∧ !g.boundedGraph K v s p ∧ !qqOrDef z u v”
  | .neg f => .mkSigma “K z s p. ∃ u < K, ∃ C < K,
      !f.boundedGraph K u s p ∧ !negCertificate C u z”
  | .all f => .mkSigma “K z s p. ∃ u < K, !f.boundedGraph K u s p ∧ !qqAllDef z u”
  | .exs f => .mkSigma “K z s p. ∃ u < K, !f.boundedGraph K u s p ∧ !qqExsDef z u”

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private noncomputable def Trace (K z s p : V) : Macro k → Prop
  | .const f => z = (Encodable.encode f : V)
  | .sigma => z = s
  | .pi => z = p
  | .subst f v => ∃ a < K, ∃ C < K, ∃ B < K,
      f.Trace K a s p ∧
      V ⊧/![C,B,↑(matrixToVec (fun i => (⌜v i⌝ : ℕ))),a,z] substCertificate.val
  | .conj f g => ∃ u < K, ∃ v < K, f.Trace K u s p ∧ g.Trace K v s p ∧ z = u ^⋏ v
  | .disj f g => ∃ u < K, ∃ v < K, f.Trace K u s p ∧ g.Trace K v s p ∧ z = u ^⋎ v
  | .neg f => ∃ u < K, ∃ C < K, f.Trace K u s p ∧ V ⊧/![C,u,z] negCertificate.val
  | .all f => ∃ u < K, f.Trace K u s p ∧ z = ^∀ u
  | .exs f => ∃ u < K, f.Trace K u s p ∧ z = ^∃ u

private theorem boundedGraph_eval (f : Macro k) (K z s p : V) :
    (V ⊧/![K,z,s,p] f.boundedGraph.val) ↔ f.Trace K z s p := by
  induction f generalizing K z with
  | const f => simp [boundedGraph,Trace,Semiformula.Evalb,numeral_eq_natCast]
  | sigma | pi => simp [boundedGraph,Trace]
  | subst f v ih =>
    simp [boundedGraph,Trace,Semiformula.Evalb,ih,Matrix.comp_vecCons',
      Matrix.constant_eq_singleton,Function.comp_def,Matrix.empty_eq,numeral_eq_natCast]
  | conj f g ihf ihg | disj f g ihf ihg =>
    simp [boundedGraph,Trace,Semiformula.Evalb,ihf,ihg,Matrix.comp_vecCons',
      Matrix.constant_eq_singleton,Function.comp_def]
  | neg f ih | all f ih | exs f ih =>
    simp [boundedGraph,Trace,Semiformula.Evalb,ih,Matrix.comp_vecCons',
      Matrix.constant_eq_singleton,Function.comp_def]

private theorem trace_mono (f : Macro k) {K D z s p : V} (hKD : K ≤ D)
    (h : f.Trace K z s p) : f.Trace D z s p := by
  induction f generalizing z with
  | const f => exact h
  | sigma | pi => exact h
  | subst f v ih =>
    obtain ⟨a,ha,C,hC,B,hB,h,e⟩ := h
    exact ⟨a,ha.trans_le hKD,C,hC.trans_le hKD,B,hB.trans_le hKD,ih h,e⟩
  | conj f g ihf ihg | disj f g ihf ihg =>
    obtain ⟨u,hu,v,hv,hf,hg,e⟩ := h
    exact ⟨u,hu.trans_le hKD,v,hv.trans_le hKD,ihf hf,ihg hg,e⟩
  | neg f ih =>
    obtain ⟨u,hu,C,hC,h,e⟩ := h
    exact ⟨u,hu.trans_le hKD,C,hC.trans_le hKD,ih h,e⟩
  | all f ih | exs f ih =>
    obtain ⟨u,hu,h,e⟩ := h
    exact ⟨u,hu.trans_le hKD,ih h,e⟩

theorem boundedGraph_mono (f : Macro k) {K D z s p : V} (hKD : K ≤ D)
    (h : V ⊧/![K,z,s,p] f.boundedGraph.val) :
    V ⊧/![D,z,s,p] f.boundedGraph.val :=
  (boundedGraph_eval _ _ _ _ _).mpr <| trace_mono f hKD ((boundedGraph_eval _ _ _ _ _).mp h)

private theorem trace_sound (f : Macro k) {K z s p : V}
    (hs : IsSemiformula ℒₒᵣ 1 s) (hp : IsSemiformula ℒₒᵣ 1 p)
    (h : f.Trace K z s p) : z = f.modelRaw s p := by
  induction f generalizing z with
  | const f => exact h
  | sigma | pi => exact h
  | subst f v ih =>
    obtain ⟨a,_,C,_,B,_,hf,e⟩ := h
    rw [ih hf] at e
    let w : V := (↑(matrixToVec (fun i => (⌜v i⌝ : ℕ))) : V)
    have hv := (macro_termVec_legal (V := V) v).isUTerm
    have hwl : IsUTermVec ℒₒᵣ (len w) w := by
      rw [← hv.lh]
      exact hv
    exact substCertificate_sound C B w _ z (f.modelRaw_legal s p hs hp).isUFormula hwl e
  | conj f g ihf ihg | disj f g ihf ihg =>
    obtain ⟨u,_,v,_,hf,hg,e⟩ := h
    simpa [modelRaw,ihf hf,ihg hg] using e
  | neg f ih =>
    obtain ⟨u,_,C,_,hf,e⟩ := h
    rw [ih hf] at e
    exact (f.negEdge_exact s p z hs hp).mp ⟨C,e⟩
  | all f ih | exs f ih =>
    obtain ⟨u,_,hf,e⟩ := h
    simpa [modelRaw,ih hf] using e

private theorem trace_complete (f : Macro k) (s p : V)
    (hs : IsSemiformula ℒₒᵣ 1 s) (hp : IsSemiformula ℒₒᵣ 1 p) :
    ∃ K : V, f.Trace K (f.modelRaw s p) s p := by
  induction f with
  | const f => exact ⟨0,rfl⟩
  | sigma | pi => exact ⟨0,rfl⟩
  | subst f v ih =>
    obtain ⟨J,hJ⟩ := ih
    let w : V := (↑(matrixToVec (fun i => (⌜v i⌝ : ℕ))) : V)
    have hv := (macro_termVec_legal (V := V) v).isUTerm
    have hwl : IsUTermVec ℒₒᵣ (len w) w := by
      rw [← hv.lh]
      exact hv
    obtain ⟨C,B,h⟩ := substCertificate_complete w _ hwl (f.modelRaw_legal s p hs hp).isUFormula
    let D := max (max J (f.modelRaw s p)) (max C B)
    refine ⟨D+1,_,lt_succ_iff_le.mpr ?_,C,lt_succ_iff_le.mpr ?_,B,lt_succ_iff_le.mpr ?_,?_,h⟩
    · exact (le_max_right J _).trans (le_max_left _ _)
    · exact (le_max_left C B).trans (le_max_right _ _)
    · exact (le_max_right C B).trans (le_max_right _ _)
    · exact trace_mono f (((le_max_left J _).trans (le_max_left _ _)).trans (le_self_add : D ≤ D+1)) hJ
  | conj f g ihf ihg | disj f g ihf ihg =>
    obtain ⟨A,hA⟩ := ihf
    obtain ⟨B,hB⟩ := ihg
    let u := f.modelRaw s p
    let v := g.modelRaw s p
    let D := max (max A B) (max u v)
    refine ⟨D+1,u,lt_succ_iff_le.mpr ?_,v,lt_succ_iff_le.mpr ?_,?_,?_,rfl⟩
    · exact (le_max_left u v).trans (le_max_right _ _)
    · exact (le_max_right u v).trans (le_max_right _ _)
    · exact trace_mono f (((le_max_left A B).trans (le_max_left _ _)).trans (le_self_add : D ≤ D+1)) hA
    · exact trace_mono g (((le_max_right A B).trans (le_max_left _ _)).trans (le_self_add : D ≤ D+1)) hB
  | neg f ih =>
    obtain ⟨A,hA⟩ := ih
    let u := f.modelRaw s p
    obtain ⟨C,e⟩ := negCertificate_complete u (f.modelRaw_legal s p hs hp).isUFormula
    let D := max A (max u C)
    refine ⟨D+1,u,lt_succ_iff_le.mpr ?_,C,lt_succ_iff_le.mpr ?_,?_,e⟩
    · exact (le_max_left u C).trans (le_max_right _ _)
    · exact (le_max_right u C).trans (le_max_right _ _)
    · exact trace_mono f ((le_max_left A (max u C)).trans (le_self_add : D ≤ D+1)) hA
  | all f ih | exs f ih =>
    obtain ⟨A,hA⟩ := ih
    let u := f.modelRaw s p
    let D := max A u
    refine ⟨D+1,u,lt_succ_iff_le.mpr (le_max_right A u),?_,rfl⟩
    exact trace_mono f ((le_max_left A u).trans (le_self_add : D ≤ D+1)) hA

theorem boundedGraph_exact (f : Macro k) (z s p : V)
    (hs : IsSemiformula ℒₒᵣ 1 s) (hp : IsSemiformula ℒₒᵣ 1 p) :
    (∃ K : V, V ⊧/![K,z,s,p] f.boundedGraph.val) ↔ z = f.modelRaw s p := by
  constructor
  · rintro ⟨K,h⟩
    exact trace_sound f hs hp ((boundedGraph_eval _ _ _ _ _).mp h)
  · rintro rfl
    obtain ⟨K,h⟩ := trace_complete f s p hs hp
    exact ⟨K,(boundedGraph_eval _ _ _ _ _).mpr h⟩

#print axioms boundedGraph_exact
#print axioms boundedGraph_mono
end
end TruthLib.RigidityFullReflection.Macro
