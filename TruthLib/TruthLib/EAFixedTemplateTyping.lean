import TruthLib.EAFixedGraphDisquotation
import TruthLib.EATypedFormulaTemplates

/-! The nine concrete prefix pieces assemble genuine raw formulas at each
legal node; the complete parser predicate serves as an EA induction invariant. -/
namespace TruthLib.EAFixedGraphWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAFieldLexer TruthLib.EAStrings TruthLib.EAFormulaTemplates
open TruthLib.EAFixedGraphDisquotation TruthLib.EATypedPrefix TruthLib.EATypedFormulaTemplates

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem formula_pos {p : V} (h : FormulaWord p) : 0 < p := by
  obtain ⟨_,hr⟩ := h
  exact hr.1.1

private theorem append_node {tag l r : V} (hl : 0 < l) (hr : 0 < r) :
    append (node tag l) r = node tag (append l r) :=
  append_assoc (TruthLib.EAWordConstructors.fixedToken_pos tag) hl hr

private theorem append_bind {tag x l r : V} (hl : 0 < l) (hr : 0 < r) :
    append (bind tag x l) r = bind tag x (append l r) :=
  append_assoc (TruthLib.EAWordConstructors.variableToken_pos tag x) hl hr

private theorem append_u {b f : V} (_hb : FormulaWord b) (hf : FormulaWord f) :
    append (ex 0 (node 7 b)) f = ex 0 (meet b f) := by
  unfold ex
  rw [append_bind (l := node 7 b) (append_pos _ _) (formula_pos hf)]
  rfl

private theorem emitG_legal (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3)
    {tag l r : V} (h : tag = 0 ∨
      ((tag = 1 ∨ tag = 4 ∨ tag = 5) ∧ FormulaWord l) ∨
      ((tag = 2 ∨ tag = 3) ∧ FormulaWord l ∧ FormulaWord r)) :
    FormulaWord (emitG (templates E Ln L0 L1 J) tag l r) := by
  let bN : V := code Ln ![1,0] 3
  let b0 : V := code L0 ![1,0] 3
  let b1 : V := code L1 ![1,0] 3
  let bJ : V := code J ![1,2,0] 3
  have hN : FormulaWord bN := legal_code .. 
  have h0 : FormulaWord b0 := legal_code ..
  have h1 : FormulaWord b1 := legal_code ..
  have hJ : FormulaWord bJ := legal_code ..
  have hp : (0:V) < TruthLib.EAWordConstructors.fixedToken 6 :=
    TruthLib.EAWordConstructors.fixedToken_pos 6
  have u_pos (b : V) : 0 < ex 0 (node 7 b) := append_pos _ _
  rcases h with rfl | ⟨h,hL⟩ | ⟨h,hL,hR⟩
  · simpa [emitG,templates,templateWords] using (legal_code (V := V) E ![1] 3)
  · have hl := formula_pos hL
    rcases h with rfl | rfl | rfl
    · simp [emitG]
      change FormulaWord (append (neg (ex 0 (node 7 bN))) l)
      unfold neg
      rw [append_node (u_pos _) hl,append_u hN hL]
      exact legal_neg (legal_ex _ (legal_meet hN hL))
    · simp [emitG]
      change FormulaWord (append (ex 2 (ex 0 (node 7 bJ))) l)
      change FormulaWord (append (bind 9 2 (ex 0 (node 7 bJ))) l)
      rw [append_bind (u_pos bJ) hl,append_u hJ hL]
      exact legal_ex _ (legal_ex _ (legal_meet hJ hL))
    · simp [emitG]
      change FormulaWord (append (neg (ex 2 (ex 0
        (append (node 7 bJ) (TruthLib.EAWordConstructors.fixedToken 6))))) l)
      unfold neg ex
      let m := append (node 7 bJ) (TruthLib.EAWordConstructors.fixedToken 6)
      have hm : 0 < m := append_pos _ _
      rw [append_node (l := bind 9 2 (bind 9 0 m)) (append_pos _ _) hl,
        append_bind (l := bind 9 0 m) (append_pos _ _) hl,append_bind hm hl,
        append_assoc (x := node 7 bJ) (append_pos _ _) hp hl]
      change FormulaWord (neg (ex 2 (ex 0 (meet bJ (neg l)))))
      exact legal_neg (legal_ex _ (legal_ex _ (legal_meet hJ (legal_neg hL))))
  · have hl := formula_pos hL
    have hr := formula_pos hR
    rcases h with rfl | rfl
    · simp [emitG]
      change FormulaWord (append (append (append (node 7 (ex 0 (node 7 b0))) l)
        (ex 0 (node 7 b1))) r)
      rw [append_node (u_pos _) hl,append_u h0 hL,
        append_assoc (x := node 7 (ex 0 (meet b0 l))) (append_pos _ _) (u_pos b1) hr,append_u h1 hR]
      exact legal_meet (legal_ex _ (legal_meet h0 hL)) (legal_ex _ (legal_meet h1 hR))
    · simp [emitG]
      change FormulaWord (append (append (append (node 8 (ex 0 (node 7 b0))) l)
        (ex 0 (node 7 b1))) r)
      rw [append_node (u_pos _) hl,append_u h0 hL,
        append_assoc (x := node 8 (ex 0 (meet b0 l))) (append_pos _ _) (u_pos b1) hr,append_u h1 hR]
      exact legal_join (legal_ex _ (legal_meet h0 hL)) (legal_ex _ (legal_meet h1 hR))

private theorem wrapper_legal (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3)
    {g : V} (hg : FormulaWord g) :
    FormulaWord (append ((templates E Ln L0 L1 J).text 0) g) := by
  change FormulaWord (append (ex 1 (node 7 (eql (var 1) (var 0)))) g)
  unfold ex
  rw [append_bind (l := node 7 (eql (var 1) (var 0))) (append_pos _ _) (formula_pos hg)]
  exact legal_ex _ (legal_meet (legal_eql (legal_var 1) (legal_var 0)) hg)

end TruthLib.EAFixedGraphWords

namespace TruthLib.EAFixedGraphWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAFieldLexer TruthLib.EAStrings TruthLib.EAFormulaTemplates
open TruthLib.EAFixedGraphDisquotation TruthLib.EATypedPrefix TruthLib.EATypedFormulaTemplates

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem unaryTags {s i : V} (h : arity s i = 1) :
    tag s i = 2 ∨ tag s i = 6 ∨ tag s i = 9 ∨ tag s i = 10 := by
  unfold arity at h
  dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · assumption
  split at h <;> simp at h

private theorem binaryTags {s i : V} (h : arity s i = 2) :
    tag s i = 3 ∨ tag s i = 4 ∨ tag s i = 5 ∨ tag s i = 7 ∨ tag s i = 8 := by
  unfold arity at h
  dsimp only at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · assumption
  · simp at h

theorem formulaChildCases {s i : V} (h : sort s i = 2) :
    logicalTag s i = 0 ∨
    ((logicalTag s i = 1 ∨ logicalTag s i = 4 ∨ logicalTag s i = 5) ∧
      left s i < i ∧ sort s (left s i) = 2) ∨
    ((logicalTag s i = 2 ∨ logicalTag s i = 3) ∧
      left s i < i ∧ right s i < i ∧ sort s (left s i) = 2 ∧ sort s (right s i) = 2) := by
  have hne : sort s i ≠ 0 := by rw [h]; simp
  rcases sort_branch hne with ha | ⟨hi,ha,_⟩ | ⟨hi,ha,hu,_,_⟩
  · have hs := sort_leaf ha
    rw [h] at hs
    simp at hs
  · have ht : tag s i ≠ 2 := by
      intro hbad
      rw [sort_recur] at h
      by_cases hc : sort s (left s i) = 1 <;> simp [sortStep,ha,hi.ne',hbad,hc] at h
    have hc := (sort_unary_formula hi ha ht).mp h
    have htag : logicalTag s i = 1 ∨ logicalTag s i = 4 ∨ logicalTag s i = 5 := by
      rcases unaryTags ha with h2 | h6 | h9 | h10
      · exact (ht h2).elim
      · simp [logicalTag,h6]
      · simp [logicalTag,h9]
      · simp [logicalTag,h10]
    exact .inr (.inl ⟨htag,left_lt hi,hc⟩)
  · have notTerm (ht : tag s i = 3 ∨ tag s i = 4) : False := by
      rw [sort_recur] at h
      rcases ht with h3 | h4
      · by_cases hc : sort s (left s i) = 1 ∧ sort s (right s i) = 1 <;>
          simp [sortStep,ha,hi.ne',hu,h3,hc] at h
      · by_cases hc : sort s (left s i) = 1 ∧ sort s (right s i) = 1 <;>
          simp [sortStep,ha,hi.ne',hu,h4,hc] at h
    rcases binaryTags ha with h3 | h4 | h5 | h7 | h8
    · exact (notTerm (.inl h3)).elim
    · exact (notTerm (.inr h4)).elim
    · exact .inl (by simp [logicalTag,h5])
    · have hb := (sort_binary_formula hi ha (.inl h7) hu).mp h
      exact .inr (.inr ⟨.inl (by simp [logicalTag,h7]),left_lt hi,right_lt hi hu,hb⟩)
    · have hb := (sort_binary_formula hi ha (.inr h8) hu).mp h
      exact .inr (.inr ⟨.inr (by simp [logicalTag,h8]),left_lt hi,right_lt hi hu,hb⟩)

/-- The F code of every accepted formula in the actual source registry is
itself an accepted raw formula. Induction is in EA on a locally bounded parse
test of the actual emitted word, not an external induction on truth. -/
theorem F_legal (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3) (s : V) :
    ∀ i, sort s i = 2 → FormulaWord (F (templates E Ln L0 L1 J) skeleton s i) := by
  let t := templates (V := V) E Ln L0 L1 J
  let P (i : V) := sort s i = 2 → FormulaWord (F t skeleton s i)
  have hP : LocallyDelta0Pred P := by
    let i := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    let sc := sort_locallyDelta0.comp₂ (.const s) i
    have hF : LocallyDelta0Function₁ (F t skeleton s) :=
      ((construction t skeleton).result_locallyDelta0).comp
        (f := ![(· 0),fun _ => s])
        (Fin.forall_fin_succ.mpr ⟨i,Fin.forall_fin_succ.mpr ⟨.const s,finZeroElim⟩⟩)
    exact (LocallyDelta0.eq sc (.const 2)).imp (FormulaWord.locallyDelta0.pred_comp hF)
  apply LocallyDelta0Pred.order_induction hP
  intro i ih hi
  rw [F_G_typed t hi]
  apply wrapper_legal E Ln L0 L1 J
  unfold G
  apply emitG_legal E Ln L0 L1 J
  rcases formulaChildCases hi with h | ⟨h,hl,hsl⟩ | ⟨h,hl,hr,hsl,hsr⟩
  · exact .inl h
  · exact .inr (.inl ⟨h,ih _ hl hsl⟩)
  · exact .inr (.inr ⟨h,ih _ hl hsl,ih _ hr hsr⟩)

theorem G_legal (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3) {s i : V}
    (hi : sort s i = 2) :
    FormulaWord (G (templates E Ln L0 L1 J) skeleton s i) := by
  unfold G
  apply emitG_legal E Ln L0 L1 J
  rcases formulaChildCases hi with h | ⟨h,_,hsl⟩ | ⟨h,_,_,hsl,hsr⟩
  · exact .inl h
  · exact .inr (.inl ⟨h,F_legal E Ln L0 L1 J s _ hsl⟩)
  · exact .inr (.inr ⟨h,F_legal E Ln L0 L1 J s _ hsl,F_legal E Ln L0 L1 J s _ hsr⟩)

end TruthLib.EAFixedGraphWords

namespace TruthLib.EAFixedGraphWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAStrings TruthLib.EAFormulaTemplates TruthLib.EAFixedGraphDisquotation
open TruthLib.EATypedPrefix TruthLib.EATypedFormulaTemplates

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Explicit named constructors of the paper's graph template, without
any implicit syntactic association or freshly chosen variable names. -/
noncomputable def namedG (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3)
    (k l r : V) : V :=
  let u (b f : V) := ex 0 (meet b f)
  if k = 1 then neg (u (code Ln ![1,0] 3) l)
  else if k = 2 then meet (u (code L0 ![1,0] 3) l) (u (code L1 ![1,0] 3) r)
  else if k = 3 then join (u (code L0 ![1,0] 3) l) (u (code L1 ![1,0] 3) r)
  else if k = 4 then ex 2 (u (code J ![1,2,0] 3) l)
  else if k = 5 then neg (ex 2 (u (code J ![1,2,0] 3) (neg l)))
  else code E ![1] 3

private theorem append_u' {b f : V} (hf : 0 < f) :
    append (ex 0 (node 7 b)) f = ex 0 (meet b f) := by
  unfold ex
  rw [append_bind (l := node 7 b) (append_pos _ _) hf]
  rfl

theorem emitG_named (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3)
    {k l r : V} (hl : 0 < l) (hr : 0 < r) :
    emitG (templates E Ln L0 L1 J) k l r = namedG E Ln L0 L1 J k l r := by
  let bN : V := code Ln ![1,0] 3
  let b0 : V := code L0 ![1,0] 3
  let b1 : V := code L1 ![1,0] 3
  let bJ : V := code J ![1,2,0] 3
  have hp : (0:V) < TruthLib.EAWordConstructors.fixedToken 6 :=
    TruthLib.EAWordConstructors.fixedToken_pos 6
  have u_pos (b : V) : 0 < ex 0 (node 7 b) := append_pos _ _
  by_cases h1 : k=1
  · simp only [emitG,namedG,ite_eq_left h1]
    change append (neg (ex 0 (node 7 bN))) l = neg (ex 0 (meet bN l))
    unfold neg
    rw [append_node (u_pos _) hl,append_u' hl]
  by_cases h2 : k=2
  · simp only [emitG,namedG,ite_eq_right h1,ite_eq_left h2]
    change append (append (append (node 7 (ex 0 (node 7 b0))) l)
      (ex 0 (node 7 b1))) r = meet (ex 0 (meet b0 l)) (ex 0 (meet b1 r))
    rw [append_node (u_pos _) hl,append_u' hl,
      append_assoc (x := node 7 (ex 0 (meet b0 l))) (append_pos _ _) (u_pos b1) hr,append_u' hr]
    rfl
  by_cases h3 : k=3
  · simp only [emitG,namedG,ite_eq_right h1,ite_eq_right h2,ite_eq_left h3]
    change append (append (append (node 8 (ex 0 (node 7 b0))) l)
      (ex 0 (node 7 b1))) r = join (ex 0 (meet b0 l)) (ex 0 (meet b1 r))
    rw [append_node (u_pos _) hl,append_u' hl,
      append_assoc (x := node 8 (ex 0 (meet b0 l))) (append_pos _ _) (u_pos b1) hr,append_u' hr]
    rfl
  by_cases h4 : k=4
  · simp only [emitG,namedG,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_left h4]
    change append (bind 9 2 (ex 0 (node 7 bJ))) l = ex 2 (ex 0 (meet bJ l))
    rw [append_bind (u_pos bJ) hl,append_u' hl]
    rfl
  by_cases h5 : k=5
  · simp only [emitG,namedG,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_left h5]
    let m := append (node 7 bJ) (TruthLib.EAWordConstructors.fixedToken 6)
    have hm : 0 < m := append_pos _ _
    change append (node 6 (bind 9 2 (bind 9 0 m))) l = neg (ex 2 (ex 0 (meet bJ (neg l))))
    rw [append_node (l := bind 9 2 (bind 9 0 m)) (append_pos _ _) hl,
      append_bind (l := bind 9 0 m) (append_pos _ _) hl,append_bind hm hl,
      append_assoc (x := node 7 bJ) (append_pos _ _) hp hl]
    rfl
  · simp only [emitG,namedG,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5]
    rfl

theorem G_named (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3)
    (s i : V) :
    let t := templates E Ln L0 L1 J
    G t skeleton s i = namedG E Ln L0 L1 J (logicalTag s i)
      (F t skeleton s (left s i)) (F t skeleton s (right s i)) :=
  emitG_named E Ln L0 L1 J (F_pos _ _ _ _) (F_pos _ _ _ _)

theorem F_named_wrapper (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3)
    {s i : V} (hi : sort s i = 2) :
    let t := templates E Ln L0 L1 J
    F t skeleton s i = ex 1 (meet (eql (var 1) (var 0)) (G t skeleton s i)) := by
  dsimp only
  rw [F_G_typed _ hi]
  change append (bind 9 1 (node 7 (eql (var 1) (var 0)))) _ = _
  have hg : 0 < G (templates E Ln L0 L1 J) skeleton s i := emitG_pos _ _ _ _
  rw [append_bind (l := node 7 (eql (var 1) (var 0))) (append_pos _ _) hg]
  rfl

end TruthLib.EAFixedGraphWords
