import TruthLib.RigidityCompactQuoteContext
import TruthLib.RigidityReflectionRawAxioms

namespace TruthLib.RigidityFullReflection.RigidityCompactStages
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TruthLib.RigidityCompactLiteral
set_option linter.unusedSimpArgs false

def ctxEmb (a : ArithmeticSemisentence n) : ArithmeticSemiformula ℕ n := Rewriting.emb a

noncomputable def ssnumsConjunctContext : ArithmeticSemiformula ℕ 2 :=
  “y i.
    ∃ z₀, !(ctxEmb qqBvarDef.val) z₀ 0 ∧ ∃ z₁, !(ctxEmb qqBvarDef.val) z₁ 1 ∧
    ∃ m, !(ctxEmb numeralGraph.val) m i ∧
    ∃ v₂, !(ctxEmb adjoinDef.val) v₂ m 0 ∧ ∃ v₁, !(ctxEmb adjoinDef.val) v₁ z₁ v₂ ∧
    ∃ v₀, !(ctxEmb adjoinDef.val) v₀ z₀ v₁ ∧
    ∃ a, !(ctxEmb (substsGraph ℒₒᵣ).val) a v₀ &0 ∧
    ∃ z₄, !(ctxEmb qqBvarDef.val) z₄ (i + 4) ∧ ∃ w₁, !(ctxEmb adjoinDef.val) w₁ z₄ 0 ∧
    ∃ w₀, !(ctxEmb adjoinDef.val) w₀ z₀ w₁ ∧
    ∃ b, !(ctxEmb (substsGraph ℒₒᵣ).val) b w₀ &1 ∧
    ∃ c, !(ctxEmb qqAndDef.val) c a b ∧ !(ctxEmb qqExsDef.val) y c”

noncomputable def ssnumsCseqContext : ArithmeticSemiformula ℕ 1 :=
  “s.
    :Seq s
    ∧ (∃ z < s, z = 0 ∧ 0 ∼[s] z)
    ∧ (∀ i < 2 * s,
        (∃ l <⁺ 2 * s, !(ctxEmb lhDef.val) l s ∧ i + 1 < l) →
        ∀ z < s, i ∼[s] z →
        ∃ u < s, (∃ c, !ssnumsConjunctContext c i ∧ !(ctxEmb concatDef.val) u z c) ∧
        i + 1 ∼[s] u)”

noncomputable def ssnumsConjunctsContext : ArithmeticSemiformula ℕ 2 :=
  “z u. ∃ s, !ssnumsCseqContext s ∧ u ∼[s] z”

noncomputable def ssnumsCodeContext : ArithmeticSemiformula ℕ 2 :=
  “y k.
    ∃ z₀, !(ctxEmb qqBvarDef.val) z₀ 0 ∧ ∃ z₁, !(ctxEmb qqBvarDef.val) z₁ 1 ∧
    ∃ z₂, !(ctxEmb qqBvarDef.val) z₂ 2 ∧
    ∃ m, !(ctxEmb numeralGraph.val) m k ∧ ∃ v₁, !(ctxEmb adjoinDef.val) v₁ z₀ 0 ∧
    ∃ v₀, !(ctxEmb adjoinDef.val) v₀ m v₁ ∧
    ∃ a, !(ctxEmb (substsGraph ℒₒᵣ).val) a v₀ &2 ∧
    ∃ w₂, !(ctxEmb adjoinDef.val) w₂ z₂ 0 ∧ ∃ w₁, !(ctxEmb adjoinDef.val) w₁ z₀ w₂ ∧
    ∃ w₀, !(ctxEmb adjoinDef.val) w₀ z₁ w₁ ∧
    ∃ b, !(ctxEmb (substsGraph ℒₒᵣ).val) b w₀ &3 ∧
    ∃ cs, !ssnumsConjunctsContext cs k ∧ ∃ c, !(ctxEmb qqConjGraph.val) c cs ∧
    ∃ d, !(ctxEmb qqAndDef.val) d c b ∧ ∃ e, !(ctxEmb qqAndDef.val) e a d ∧ !(ctxEmb qqExsDef.val) y e”

noncomputable def literalNumber : ℕ → ℕ
  | 0 => ⌜nthDef.val⌝
  | 1 => ⌜numeralGraph.val⌝
  | 2 => ⌜lenDef.val⌝
  | 3 => ⌜(substsGraph ℒₒᵣ).val⌝
  | _ => 0

noncomputable def literalPlan : ℕ → CodePlan
  | 0 => .numeralCode (formulaTree nthDef.val).plan
  | 1 => .numeralCode (formulaTree numeralGraph.val).plan
  | 2 => .numeralCode (formulaTree lenDef.val).plan
  | 3 => .numeralCode (formulaTree (substsGraph ℒₒᵣ).val).plan
  | _ => .numeralCode (.lit 0)

noncomputable def ssnumsCodePlan : CodePlan := formulaContext literalPlan ssnumsCodeContext


noncomputable abbrev closeRew (n : Nat) : Rew ℒₒᵣ ℕ n Empty n :=
  Rew.rewrite (fun x => (↑(literalNumber x) : ClosedSemiterm ℒₒᵣ n))

private theorem closeRew_q : (closeRew n).q = closeRew (n+1) := by
  rw [Rew.q_rewrite]
  congr 1
  funext x
  exact TruthLib.RigidityFullReflection.rew_numeral _ _

private theorem closeRew_emb (a : ArithmeticSemisentence n) :
    (closeRew n) ▹ ctxEmb a = a := by
  unfold ctxEmb Rewriting.emb
  rw [← TransitiveRewriting.comp_app]
  have he : (closeRew n).comp (Rew.emb : Rew ℒₒᵣ Empty n ℕ n) = Rew.id := by
    ext x
    · rfl
    · exact x.elim
  rw [he]
  simp

private theorem closeRew_subst (a : ArithmeticSemiformula ℕ k) (v : Fin k → ArithmeticSemiterm ℕ n) :
    (closeRew n) ▹ (a ⇜ v) = ((closeRew k) ▹ a) ⇜ (closeRew n ∘ v) := by
  unfold Rewriting.subst
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]
  have h : (closeRew n).comp (Rew.subst v) = (Rew.subst (closeRew n ∘ v)).comp (closeRew k) := by
    ext x
    · rfl
    · exact (TruthLib.RigidityFullReflection.rew_numeral (Rew.subst _) _).symm
  rw [h]

private theorem close_num (k : Nat) :
    closeRew n (↑k : ArithmeticSemiterm ℕ n) = (↑k : ClosedSemiterm ℒₒᵣ n) := by
  change closeRew n ((Semiterm.Operator.numeral ℒₒᵣ k).operator ![]) =
    (Semiterm.Operator.numeral ℒₒᵣ k).operator ![]
  rw [Rew.operator]
  congr 1
  exact Matrix.empty_eq _

private theorem close_bvar (i : Fin n) : closeRew n (#i) = #i := rfl

private theorem close_fvar (i : Nat) :
    closeRew n (&i) = (↑(literalNumber i) : ClosedSemiterm ℒₒᵣ n) := rfl

private theorem close_add (a b : ArithmeticSemiterm ℕ n) :
    closeRew n (‘(!!a + !!b)’) = ‘(!!(closeRew n a) + !!(closeRew n b))’ := by
  rw [Rew.operator]
  congr 1
  exact Matrix.fun_eq_vec_two _

private theorem close_mul (a b : ArithmeticSemiterm ℕ n) :
    closeRew n (‘(!!a * !!b)’) = ‘(!!(closeRew n a) * !!(closeRew n b))’ := by
  rw [Rew.operator]
  congr 1
  exact Matrix.fun_eq_vec_two _

private theorem ssnumsConjunct_close :
    closeRew 2 ▹ ssnumsConjunctContext = ssnumsConjunctGraph.val := by
  simp only [ssnumsConjunctContext,ssnumsConjunctGraph,Rewriting.app_exs,LogicalConnective.HomClass.map_and,
    closeRew_q,closeRew_subst,closeRew_emb]
  simp only [Matrix.comp₀,Matrix.comp₁,Matrix.comp₂,Matrix.comp₃,Matrix.empty_eq,close_bvar,close_fvar,close_num,close_add,close_mul,literalNumber]
  rfl

private theorem closeRew_emb_raw (a : ArithmeticSemisentence n) :
    closeRew n ▹ (Rewriting.emb a : ArithmeticSemiformula ℕ n) = a :=
  closeRew_emb a

private theorem close_bShift (a : ArithmeticSemiterm ℕ n) :
    closeRew (n+1) (Rew.bShift a) = Rew.bShift (closeRew n a) := by
  rw [← closeRew_q, Rew.q_comp_bShift_app]

private theorem ssnums_zero_read :
    (ssnumsConjuncts.blueprint.zero.val ⇜ ![#0] : ArithmeticSemisentence 2) = (“z s. z = 0”) := by
  simp only [Bounding.HierarchySymbol.Semiformula.val_mkSigma,ssnumsConjuncts.blueprint,Rewriting.subst,Rew.hom_operator',
    Matrix.comp₀,Matrix.comp₂,Rew.subst_bvar,TruthLib.RigidityFullReflection.rew_numeral]
  rfl

private theorem ssnums_succ_read :
    (ssnumsConjuncts.blueprint.succ.val ⇜ ![#0,#1,#2] : ArithmeticSemisentence 4) =
       (“u z i s. ∃ c, !ssnumsConjunctGraph.val c i ∧ !concatDef.val u z c”) := by
  simp only [Bounding.HierarchySymbol.Semiformula.val_mkSigma,ssnumsConjuncts.blueprint,Rewriting.subst,Rewriting.app_exs,LogicalConnective.HomClass.map_and,
    TruthLib.RigidityFullReflection.q_subst, ← TransitiveRewriting.comp_app,Rew.subst_comp_subst,
    Matrix.comp₁,Matrix.comp₂, Matrix.comp₃,Rew.subst_bvar,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_succ,Rew.bShift_bvar]
  rfl

private theorem ssnumsCseq_close :
    closeRew 1 ▹ ssnumsCseqContext = ssnumsConjuncts.blueprint.cseqDef.val := by
  simp only [Bounding.HierarchySymbol.Semiformula.val_mkSigma,ssnumsCseqContext,PR.Blueprint.cseqDef,
    Rewriting.app_exs,Rewriting.app_all,LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_neg,closeRew_q,closeRew_subst,ssnumsConjunct_close,closeRew_emb,
    Semiformula.bexsLT,Semiformula.bexsLTSucc,Semiformula.ballLT,bexs,ball,
    LogicalConnective.HomClass.map_imply,closeRew_emb_raw,Rew.hom_operator',close_bShift]
  simp only [Matrix.comp₀,Matrix.comp₁,Matrix.comp₂,Matrix.comp₃,Matrix.empty_eq,close_bvar,close_fvar,close_num,close_bShift,close_add,close_mul,literalNumber]
  rw [ssnums_zero_read,ssnums_succ_read]

private theorem ssnumsConjuncts_close :
    closeRew 2 ▹ ssnumsConjunctsContext = ssnumsConjunctsGraph.val := by
  unfold ssnumsConjunctsGraph
  unfold PR.Blueprint.resultDef
  simp only [ssnumsConjunctsContext,Rewriting.app_exs,LogicalConnective.HomClass.map_and,
    closeRew_q,closeRew_subst,ssnumsCseq_close,closeRew_emb,Rew.hom_operator',close_bShift]
  simp only [Matrix.comp₀,Matrix.comp₁,Matrix.comp₂,Matrix.comp₃,Matrix.empty_eq,close_bvar,close_fvar,close_num,close_add,close_mul,literalNumber]
  rfl

theorem ssnumsCode_close :
    closeRew 2 ▹ ssnumsCodeContext = ssnumsCodeGraph.val := by
  simp only [ssnumsCodeContext,ssnumsCodeGraph,Rewriting.app_exs,LogicalConnective.HomClass.map_and,
    closeRew_q,closeRew_subst,closeRew_emb,ssnumsConjuncts_close]
  simp only [Matrix.comp₀,Matrix.comp₁,Matrix.comp₂,Matrix.comp₃,Matrix.empty_eq,close_bvar,close_fvar,close_num,close_add,close_mul,literalNumber]
  rfl

#print axioms ssnumsCode_close
/-- Direct template context, preserving every binder in the pinned graph. -/
noncomputable def graphTemplateContext : ArithmeticSemiformula ℕ 4 :=
  “pc y k q.
    ∃ z₀, !(ctxEmb qqBvarDef.val) z₀ 0 ∧ ∃ m, !(ctxEmb numeralGraph.val) m q ∧
    ∃ bs, !(ctxEmb bvarVecDef.val) bs 1 k ∧
    ∃ v₁, !(ctxEmb adjoinDef.val) v₁ m bs ∧ ∃ v₀, !(ctxEmb adjoinDef.val) v₀ z₀ v₁ ∧
    ∃ c, !ssnumsCodeContext c k ∧
    ∃ a, !(ctxEmb (substsGraph ℒₒᵣ).val) a v₀ c ∧ ∃ u, !(ctxEmb adjoinDef.val) u z₀ 0 ∧
    ∃ pr, !(ctxEmb (substsGraph ℒₒᵣ).val) pr u pc ∧
    ∃ sh, !(ctxEmb (substsGraph ℒₒᵣ).val) sh bs q ∧
    ∃ i₂, !(ctxEmb (impGraph ℒₒᵣ).val) i₂ pr sh ∧
    ∃ i₁, !(ctxEmb (impGraph ℒₒᵣ).val) i₁ a i₂ ∧
    ∃ al, !(ctxEmb qqAllDef.val) al i₁ ∧ !(ctxEmb qqAllsDef.val) y al k”

noncomputable def sigmaContext : ArithmeticSemiformula ℕ 2 :=
  “pc p.
    ∃ k < p + 1, ∃ b < p + 1, ∃ w, !(ctxEmb bvarVecDef.val) w 0 k ∧
    ∃ z, !(ctxEmb numeralGraph.val) z 0 ∧
    ∃ v, !(ctxEmb adjoinDef.val) v z w ∧ ∃ q, !(ctxEmb (substsGraph ℒₒᵣ).val) q v b ∧
    !(ctxEmb (isSemisentence ℒₒᵣ).sigma.val) k q ∧ (⊤ ∧ !graphTemplateContext pc p k q)”

noncomputable def piContext : ArithmeticSemiformula ℕ 2 :=
  “pc p.
    ∃ k < p + 1, ∃ b < p + 1, ∀ w, !(ctxEmb bvarVecDef.val) w 0 k →
    ∀ z, !(ctxEmb numeralGraph.val) z 0 →
    ∀ v, !(ctxEmb adjoinDef.val) v z w → ∀ q, !(ctxEmb (substsGraph ℒₒᵣ).val) q v b →
    !(ctxEmb (isSemisentence ℒₒᵣ).pi.val) k q ∧ (⊤ ∧
    ∀ y, !graphTemplateContext pc y k q → p = y)”

private theorem graphTemplate_close :
    closeRew 4 ▹ graphTemplateContext = graphTemplate := by
  simp only [graphTemplateContext,graphTemplate,Rewriting.app_exs,LogicalConnective.HomClass.map_and,
    closeRew_q,closeRew_subst,closeRew_emb,ssnumsCode_close,
    Matrix.comp₀,Matrix.comp₁,Matrix.comp₂,Matrix.comp₃,Matrix.comp₄,Matrix.empty_eq,
    close_bvar,close_fvar,close_num,close_add,close_mul,literalNumber]

theorem sigmaContext_close :
    closeRew 2 ▹ sigmaContext = sigmaTemplate := by
  simp only [sigmaContext,sigmaTemplate,Semiformula.bexsLT,bexs,Rewriting.app_exs,
    LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_top,
    closeRew_q,closeRew_subst,closeRew_emb,graphTemplate_close,Rew.hom_operator',
    Matrix.comp₀,Matrix.comp₁,Matrix.comp₂,Matrix.comp₃,Matrix.comp₄,Matrix.empty_eq,
    close_bvar,close_fvar,close_num,close_bShift,close_add,close_mul,literalNumber]
  rfl

theorem piContext_close :
    closeRew 2 ▹ piContext = piTemplate := by
  simp only [piContext,piTemplate,Semiformula.bexsLT,bexs,Rewriting.app_exs,Rewriting.app_all,
    LogicalConnective.HomClass.map_and,LogicalConnective.HomClass.map_top,
    LogicalConnective.HomClass.map_imply,closeRew_q,closeRew_subst,closeRew_emb,graphTemplate_close,
    Rew.hom_operator',Matrix.comp₀,Matrix.comp₁,Matrix.comp₂,Matrix.comp₃,Matrix.comp₄,Matrix.empty_eq,
    close_bvar,close_fvar,close_num,close_bShift,close_add,close_mul,literalNumber]
  rfl

section
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem literalPlan_value (m x : Nat) :
    (literalPlan x).value = (⌜(↑(literalNumber x) : ClosedSemiterm ℒₒᵣ m)⌝ : V) := by
  match x with
  | 0 => exact CodePlan.numeral_quote nthDef.val
  | 1 => exact CodePlan.numeral_quote numeralGraph.val
  | 2 => exact CodePlan.numeral_quote lenDef.val
  | 3 => exact CodePlan.numeral_quote (substsGraph ℒₒᵣ).val
  | x + 4 => simp [literalPlan,literalNumber,CodePlan.value]

noncomputable def sigmaPlan : CodePlan := formulaContext literalPlan sigmaContext
noncomputable def piPlan : CodePlan := formulaContext literalPlan piContext

theorem sigmaPlan_value : (sigmaPlan.value : V) = (⌜sigmaTemplate⌝ : V) := by
  have h := formulaContext_quote sigmaContext literalPlan literalNumber (literalPlan_value (V := V))
  change (sigmaPlan.value : V) = ⌜closeRew 2 ▹ sigmaContext⌝ at h
  rw [sigmaContext_close] at h
  exact h

theorem piPlan_value : (piPlan.value : V) = (⌜piTemplate⌝ : V) := by
  have h := formulaContext_quote piContext literalPlan literalNumber (literalPlan_value (V := V))
  change (piPlan.value : V) = ⌜closeRew 2 ▹ piContext⌝ at h
  rw [piContext_close] at h
  exact h
end

#print axioms sigmaPlan_value
#print axioms piPlan_value
end TruthLib.RigidityFullReflection.RigidityCompactStages
