import TruthLib.EAFieldLexer

/-! Uniform arithmetic graphs of the actual raw-bit lexer, using formulas
in the ordinary arithmetic language rather than a model-local choice. -/
namespace TruthLib.EAFieldLexer
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open Bounding

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

def sliceGraph : ArithmeticSemisentence 4 :=
  “z s a w. ∃ h, !expDef h w ∧ z < h ∧ ∀ i < w,
    (!bitDef i z ↔ !bitDef (a+i) s)”

theorem sliceGraph_spec (v : Fin 4 → V) :
    (V ⊧/v sliceGraph) ↔ v 0 = slice (v 1) (v 2) (v 3) := by
  simp [sliceGraph, EA.exp_defined_deltaZero.iff, EA.bit_defined.iff, slice_eq_iff]

def frontFieldGraph : ArithmeticSemisentence 5 :=
  “z s m a w. ∃ b, !subDef b m (a+w) ∧ !sliceGraph z s b w”

theorem frontFieldGraph_spec (v : Fin 5 → V) :
    (V ⊧/v frontFieldGraph) ↔ v 0 = frontField (v 1) (v 2) (v 3) (v 4) := by
  simp [frontFieldGraph, sub_defined.iff, sliceGraph_spec, frontField]

def frontBitGraph : ArithmeticSemisentence 3 :=
  “s m i. ∃ b, !subDef b m (i+1) ∧ !bitDef b s”

theorem frontBitGraph_spec (v : Fin 3 → V) :
    (V ⊧/v frontBitGraph) ↔ frontBit (v 0) (v 1) (v 2) := by
  simp [frontBitGraph,frontBit, sub_defined.iff,EA.bit_defined.iff]

def firstStopGraph : ArithmeticSemisentence 4 :=
  “k s m a. ∃ r, !subDef r m a ∧ k ≤ r ∧
    (k = r ∨ ¬ !frontBitGraph s m (a+k)) ∧
      ∀ j < k, ¬ (j = r ∨ ¬ !frontBitGraph s m (a+j))”

theorem firstStopGraph_spec (v : Fin 4 → V) :
    (V ⊧/v firstStopGraph) ↔ v 0 = firstStop (v 1) (v 2) (v 3) := by
  simp [firstStopGraph,sub_defined.iff,frontBitGraph_spec,firstStop_eq_iff,stop]

private def nameTagGraph : ArithmeticSemisentence 1 :=
  “t. t = 1 ∨ t = 9 ∨ t = 10”

private theorem nameTagGraph_spec (v : Fin 1 → V) :
    (V ⊧/v nameTagGraph) ↔ nameTag (v 0) := by
  simp [nameTagGraph,nameTag,numeral_eq_natCast]

private def nameLengthOK : ArithmeticSemisentence 4 :=
  “s m u k. ∃ r, !subDef r m u ∧ k < r ∧
    u+k+1+k ≤ m ∧ (k = 0 ∨ !frontBitGraph s m (u+k+1))”

private theorem nameLengthOK_spec (v : Fin 4 → V) :
    (V ⊧/v nameLengthOK) ↔ v 3 < v 1-v 2 ∧
      v 2+v 3+1+v 3 ≤ v 1 ∧ (v 3=0 ∨ frontBit (v 0) (v 1) (v 2+v 3+1)) := by
  simp [nameLengthOK,sub_defined.iff,frontBitGraph_spec]

/-- The actual self-delimiting token graph. Failure returns zero exactly. -/
def lexStepGraph : ArithmeticSemisentence 4 :=
  “z s m a. ∃ t, ∃ k, ∃ p, ∃ name, ∃ nameless,
    !frontFieldGraph t s m a 4 ∧ !firstStopGraph k s m (a+4) ∧
    !frontFieldGraph p s m (a+4+k+1) k ∧ !pairDef name t p ∧ !pairDef nameless t 0 ∧
    (¬ (a+4 ≤ m ∧ t ≤ 10) → z = 0) ∧
    (a+4 ≤ m ∧ t ≤ 10 ∧ ¬ !nameTagGraph t → !pairDef z (a+4) nameless) ∧
    (a+4 ≤ m ∧ t ≤ 10 ∧ !nameTagGraph t ∧ !nameLengthOK s m (a+4) k →
      !pairDef z (a+4+k+1+k) name) ∧
    (a+4 ≤ m ∧ t ≤ 10 ∧ !nameTagGraph t ∧ ¬ !nameLengthOK s m (a+4) k → z = 0)”

omit [V↓[ℒₒᵣ] ⊧* 𝗘𝗔] in
private theorem tagSplit (A B C : Prop) [Decidable A] [Decidable B] [Decidable C]
    (z t u : V) :
    ((¬ A → z = 0) ∧ (A ∧ ¬ B → z = t) ∧ (A ∧ B ∧ C → z = u) ∧
        (A ∧ B ∧ ¬ C → z = 0)) ↔
        z = (if A then if B then if C then u else 0 else t else 0) := by
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;> simp [ha,hb,hc]

theorem lexStepGraph_spec (v : Fin 4 → V) :
    (V ⊧/v lexStepGraph) ↔ v 0 = lexStep (v 1) (v 2) (v 3) := by
  classical
  let t := frontField (v 1) (v 2) (v 3) 4
  let k := firstStop (v 1) (v 2) (v 3+4)
  let A := v 3+4 ≤ v 2 ∧ t ≤ 10
  let B := nameTag t
  let C := k < v 2-(v 3+4) ∧ v 3+4+k+1+k ≤ v 2 ∧
    (k=0 ∨ frontBit (v 1) (v 2) (v 3+4+k+1))
  let simple := ⟪v 3+4,⟪t,0⟫⟫
  let named := ⟪v 3+4+k+1+k,⟪t,frontField (v 1) (v 2) (v 3+4+k+1) k⟫⟫
  have read : (V ⊧/v lexStepGraph) ↔
      (¬ A → v 0 = 0) ∧ (A ∧ ¬ B → v 0 = simple) ∧ (A ∧ B ∧ C → v 0 = named) ∧
        (A ∧ B ∧ ¬ C → v 0 = 0) := by
    simp [A,B,C,t,k,simple,named,lexStepGraph,frontFieldGraph_spec,firstStopGraph_spec,
      nameTagGraph_spec,nameLengthOK_spec,pair_defined.iff,numeral_eq_natCast]
    by_cases hh : v 3+4 ≤ v 2
    · simp [hh,not_lt_of_ge hh]
    · simp [hh,lt_of_not_ge hh]
  exact read.trans (tagSplit A B C (v 0) simple named)

private def scanStepGraph : ArithmeticSemisentence 5 :=
  “z s m i t. ∃ j, ∃ p, ∃ a,
    !subDef j i 1 ∧ !znthDef p t j ∧ !pi₁Def a p ∧
    (i = 0 → !lexStepGraph z s m 0) ∧
    (i ≠ 0 ∧ a = 0 → z = 0) ∧
    (i ≠ 0 ∧ a ≠ 0 → !lexStepGraph z s m a)”

private theorem scanStepGraph_spec (v : Fin 5 → V) :
    (V ⊧/v scanStepGraph) ↔ v 0 =
      (if v 3 = 0 then lexStep (v 1) (v 2) 0
       else if π₁ (znth (v 4) (v 3-1)) = 0 then 0
       else lexStep (v 1) (v 2) (π₁ (znth (v 4) (v 3-1)))) := by
  by_cases h : v 3 = 0
  · simp [scanStepGraph, sub_defined.iff, EA.znth_defined.iff, pi₁_defined.iff, lexStepGraph_spec,h]
  · by_cases hh : π₁ (znth (v 4) (v 3-1)) = 0
    · simp [scanStepGraph, sub_defined.iff, EA.znth_defined.iff, pi₁_defined.iff,
        lexStepGraph_spec,h,hh]
    · simp [scanStepGraph, sub_defined.iff, EA.znth_defined.iff, pi₁_defined.iff,
        lexStepGraph_spec,h,hh]

/-- Uniform object-language graph of the whole scanner table. The proof
constructs it by actual bounded EA recursion and proves uniqueness in EA
models, independently of any truth or satisfaction predicate. -/
def lexTableGraph : ArithmeticSemisentence 4 :=
  “t s m n. !seqDef t ∧ !lhDef n t ∧
     ∀ i < n, ∃ z, !znthDef z t i ∧ !scanStepGraph z s m i t”

theorem lexTableGraph_spec (v : Fin 4 → V) :
    (V ⊧/v lexTableGraph) ↔ v 0 = lexTable (v 1) (v 2) (v 3) := by
  have he : (V ⊧/v lexTableGraph) ↔ EA.Seq (v 0) ∧ EA.lh (v 0) = v 3 ∧
      ∀ i < v 3, znth (v 0) i =
        if i=0 then lexStep (v 1) (v 2) 0
        else if π₁ (znth (v 0) (i-1)) = 0 then 0
        else lexStep (v 1) (v 2) (π₁ (znth (v 0) (i-1))) := by
    simp [lexTableGraph, EA.seq_defined.iff, EA.lh_defined.iff, EA.znth_defined.iff,
      scanStepGraph_spec, eq_comm]
  rw [he]
  constructor
  · rintro ⟨hs,hl,hr⟩
    have h := lexTable_spec (v 1) (v 2) (v 3)
    apply seq_eq_of_entries hs h.1 (hl.trans h.2.symm)
    intro i hi
    rw [hl] at hi
    exact (lexTable_rows_unique _ _ _ _ hr _ hi).trans (lexTable_entry hi).symm
  · intro eq
    rw [eq]
    exact ⟨(lexTable_spec (v 1) (v 2) (v 3)).1,
      (lexTable_spec (v 1) (v 2) (v 3)).2, lexTable_rows _ _ _⟩

def tokenizeGraph : ArithmeticSemisentence 4 :=
  “w s m n. !seqDef w ∧ !lhDef n w ∧ ∃ t, !lexTableGraph t s m n ∧
      ∀ i < n, ∃ j, ∃ k, ∃ token,
        !subDef j n (1+i) ∧ !znthDef k t j ∧ !pi₂Def token k ∧ !znthDef token w i”

theorem tokenizeGraph_spec (v : Fin 4 → V) :
    (V ⊧/v tokenizeGraph) ↔ v 0 = tokenize (v 1) (v 2) (v 3) := by
  have he : (V ⊧/v tokenizeGraph) ↔ EA.Seq (v 0) ∧ EA.lh (v 0) = v 3 ∧
      ∀ i < v 3, znth (v 0) i =
        π₂ (znth (lexTable (v 1) (v 2) (v 3)) (v 3-(1+i))) := by
    simp [tokenizeGraph, EA.seq_defined.iff, EA.lh_defined.iff, EA.znth_defined.iff,
      lexTableGraph_spec, sub_defined.iff, pi₂_defined.iff,eq_comm]
  have image (i : V) (hi : i < v 3) :
      znth (tokenize (v 1) (v 2) (v 3)) i =
        π₂ (znth (lexTable (v 1) (v 2) (v 3)) (v 3-(1+i))) := by
    rw [←tsub_tsub,
      lexTable_entry (lt_of_le_of_lt tsub_le_self (pred_lt_self_of_pos (lt_of_le_of_lt zero_le hi)))]
    exact tokenize_entry hi
  rw [he]
  constructor
  · rintro ⟨hs,hl,hr⟩
    have h := tokenize_table (v 1) (v 2) (v 3)
    apply seq_eq_of_entries hs h.1 (hl.trans h.2.symm)
    intro i hi
    rw [hl] at hi
    exact (hr i hi).trans (image i hi).symm
  · intro eq
    rw [eq]
    exact ⟨(tokenize_table (v 1) (v 2) (v 3)).1,(tokenize_table (v 1) (v 2) (v 3)).2,image⟩

def completePacketGraph : ArithmeticSemisentence 2 :=
  “s n. 0 < s ∧ ∃ m, ∃ t, !logDef m s ∧ !lexTableGraph t s m n ∧
      (∀ i < n, ¬ !znthDef 0 t i) ∧
      ((n = 0 ∧ m = 0) ∨ (0 < n ∧ ∃ last, ∃ row, !subDef last n 1 ∧
          !znthDef row t last ∧ !pi₁Def m row))”

theorem completePacketGraph_spec (v : Fin 2 → V) :
    (V ⊧/v completePacketGraph) ↔ RawComplete (v 0) (v 1) := by
  have entry {i : V} (hi : i < v 1) :
      znth (lexTable (v 0) (log (v 0)) (v 1)) i = lexRow (v 0) (log (v 0)) i :=
    lexTable_entry hi
  have nz :
      (∀ i < v 1, 0 ≠ znth (lexTable (v 0) (log (v 0)) (v 1)) i) ↔
      (∀ i < v 1, lexRow (v 0) (log (v 0)) i ≠ 0) := by
    constructor
    · intro h i hi he
      exact h i hi ((entry hi).trans he).symm
    · intro h i hi he
      exact h i hi ((entry hi).symm.trans he.symm)
  have last : 0 < v 1 →
      znth (lexTable (v 0) (log (v 0)) (v 1)) (v 1-1) =
        lexRow (v 0) (log (v 0)) (v 1-1) :=
    fun h => entry (pred_lt_self_of_pos h)
  by_cases hn : 0 < v 1
  · simp [completePacketGraph,log_defined.iff,lexTableGraph_spec,EA.znth_defined.iff,
      sub_defined.iff,pi₁_defined.iff,RawComplete,ScanComplete,nz,last hn,hn,eq_comm]
  · simp [completePacketGraph,log_defined.iff,lexTableGraph_spec,EA.znth_defined.iff,
      sub_defined.iff,pi₁_defined.iff,RawComplete,ScanComplete,nz,hn,eq_comm]

/-- Uniform arithmetic graph of accepted lexical output, with zero
as the default on rejection. The existence search is bounded by width. -/
def rawTokensGraph : ArithmeticSemisentence 2 :=
  “t s. ∃ m, !logDef m s ∧
    ((∃ n ≤ m, !completePacketGraph s n ∧ !tokenizeGraph t s m n) ∨
      (¬ (∃ n ≤ m, !completePacketGraph s n) ∧ t = 0))”

theorem rawTokensGraph_spec (v : Fin 2 → V) :
    (V ⊧/v rawTokensGraph) ↔ v 0 = rawTokens (v 1) := by
  have hnot : (∀ n ≤ log (v 1), ¬ RawComplete (v 1) n) ↔
      ∀ n, ¬ RawComplete (v 1) n :=
    ⟨fun h n hn => h n (rawComplete_le hn) hn,fun h n _ => h n⟩
  have hread : (V ⊧/v rawTokensGraph) ↔
      (∃ n ≤ log (v 1), RawComplete (v 1) n ∧ v 0 = tokenize (v 1) (log (v 1)) n) ∨
        (¬(∃ n, RawComplete (v 1) n) ∧ v 0=0) := by
    simp [rawTokensGraph,log_defined.iff,completePacketGraph_spec,tokenizeGraph_spec,hnot]
  rw [hread]
  by_cases hex : ∃ n, RawComplete (v 1) n
  · obtain ⟨n,hn⟩ := hex
    rw [rawTokens_of_complete hn]
    constructor
    · rintro (⟨j,_,hj,eq⟩ | ⟨bad,_⟩)
      · exact eq.trans (congrArg (tokenize (v 1) (log (v 1))) (complete_count_unique hj.2 hn.2))
      · exact (bad ⟨n,hn⟩).elim
    · intro ht
      exact Or.inl ⟨n,rawComplete_le hn,hn,ht⟩
  · rw [rawTokens,dite_eq_right hex]
    constructor
    · rintro (⟨n,_,hn,_⟩ | ⟨_,ht⟩)
      · exact (hex ⟨n,hn⟩).elim
      · exact ht
    · exact fun ht => Or.inr ⟨hex,ht⟩

end TruthLib.EAFieldLexer
