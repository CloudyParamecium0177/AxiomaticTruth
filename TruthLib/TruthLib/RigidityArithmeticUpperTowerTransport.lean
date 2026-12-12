import TruthLib.RigidityArithmeticUpperTowerEmbedding

/-! Arithmetic transport along elementary end embeddings, including the literal compiler scope and the negated code. No elementary expansion by the truth predicate is used. -/
namespace TruthLib.RigidityArithmeticUpper.Tower
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Bootstrapping.Arithmetic InternalPrefix InternalPrefix.Merge InternalPrefix.Merge.Normalize SatBlock
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
set_option maxHeartbeats 600000

variable {M N : Type} [ORingStructure M] [ORingStructure N] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable (E : M ⊆ₑ N) (h : IsElementary (fun {_} _ => True) E.emb)

include h in
omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] [N↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
theorem map_eval {k : ℕ} (φ : ArithmeticSemisentence k) (w : Fin k → M) :
    (N ⊧/(E ∘ w) φ) ↔ (M ⊧/w φ) := by
  simpa [FirstOrder.Semiformula.Evalb] using h (φ:=Rewriting.emb φ) trivial w (fun _ => 0)

include h in
theorem map_semisentence (n p : M) :
    (ℒₒᵣ).IsSemisentence (E n) (E p) ↔ (ℒₒᵣ).IsSemisentence n p := by
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using
    map_eval E h (isSemisentence ℒₒᵣ).val ![n,p]

include h in
theorem map_sigma (a n p : M) :
    SigmaPullback (E a) (E n) (E p) ↔ SigmaPullback a n p := by
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons'',sigmaPullbackGraph_iff] using
    map_eval E h sigmaPullbackGraph.val ![a,n,p]

include h in
theorem map_len (e : M) : E (len e) = len (E e) := by
  have hh := (map_eval E h lenDef.val ![len e,e]).mpr (by simp)
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using hh

include h in
theorem map_adjoin (x e : M) : E (x ∷ e) = (E x ∷ E e) := by
  have hh := (map_eval E h adjoinDef.val ![x ∷ e,x,e]).mpr (by simp)
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using hh

include h in
theorem map_neg (p : M) : E (neg ℒₒᵣ p) = neg ℒₒᵣ (E p) := by
  have hh := (map_eval E h (negGraph ℒₒᵣ).val ![neg ℒₒᵣ p,p]).mpr (by simp)
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using hh

include h in
theorem map_bool (d : Bool) (p q : M) : E (boolCode d p q) = boolCode d (E p) (E q) := by
  cases d
  · have hh := (map_eval E h qqOrDef.val ![p ^⋎ q,p,q]).mpr (by simp)
    simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons'',boolCode] using hh
  · have hh := (map_eval E h qqAndDef.val ![p ^⋏ q,p,q]).mpr (by simp)
    simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons'',boolCode] using hh

include h in
theorem map_ex (p : M) : E (^∃ p) = (^∃ (E p) : N) := by
  have hh := (map_eval E h qqExsDef.val ![^∃ p,p]).mpr (by simp)
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using hh

include h in
theorem map_all (p : M) : E (^∀ p) = (^∀ (E p) : N) := by
  have hh := (map_eval E h qqAllDef.val ![^∀ p,p]).mpr (by simp)
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using hh

include h in
theorem map_isBounded (p : M) : IsBounded (E p) ↔ IsBounded p := by
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using
    map_eval E h isBounded.val ![p]

include h in
theorem map_boundedSat (e p : M) :
    BoundedSatisfied (E e) (E p) ↔ BoundedSatisfied e p := by
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using
    map_eval E h boundedSatisfied.val ![e,p]

/-- Keep a strict two-sided rank margin, including the rank of the
negation even when the positive code is only just admitted. -/
def Ready (c n p : M) : Prop :=
  (ℒₒᵣ).IsSemisentence n p ∧ SigmaPullback c n p ∧ SigmaPullback c n (neg ℒₒᵣ p)

include h in
theorem map_ready_above {c : N} (big : ∀ x : M, E x ≤ c) {n p : M}
    (hp : (ℒₒᵣ).IsSemisentence n p) : Ready c (E n) (E p) := by
  have go (q : M) (hq : IsSemiformula ℒₒᵣ n q) : SigmaPullback c (E n) (E q) := by
    let b := sigmaRank (π₁ (π₁ (compile n q)))
    have hh := (map_sigma E h b n q).mpr ⟨hq,le_rfl⟩
    exact ⟨hh.1,hh.2.trans (big b)⟩
  refine ⟨(map_semisentence E h n p).mpr hp,go p hp.isSemiformula,?_⟩
  rw [←map_neg E h]
  exact go _ (Language.IsSemisentence.neg_iff.mpr hp).isSemiformula

end TruthLib.RigidityArithmeticUpper.Tower
