import PropSnd.NumeralRule.WitnessOmega

namespace PropSnd.NumeralRule.CountableWitness
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Reflection PropSnd.Witness
open Code
open private bname_ne from PropSnd.Witness.Generator

variable {V : Type} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

private theorem one_ne_two : (1:V) ≠ 2 := by exact_mod_cast (by decide : (1:ℕ) ≠ 2)

private theorem on_qf_one (r : V) (a : Fin d → V) (φ : Semisentence ℒₒᵣ d) :
    replace 1 r (qf 3 a φ) = qf 3 (fun i => replaceTerm 1 r (a i)) φ :=
  replace_qf_slot 3 (fun m => by simpa using bname_ne (V := V) 1 (by decide) m) r a φ

private theorem on_qf_two (r : V) (a : Fin d → V) (φ : Semisentence ℒₒᵣ d) :
    replace 2 r (qf 3 a φ) = qf 3 (fun i => replaceTerm 2 r (a i)) φ :=
  replace_qf_slot 3 (fun m => by simpa using bname_ne (V := V) 2 (by decide) m) r a φ

private theorem graph_read {T : V → Prop} (cl : Clauses T) {d : ℕ}
    (φ : Semisentence ℒₒᵣ d) (a : Fin d → V) :
    T (qf 3 (fun i => num (a i)) φ) ↔ Semiformula.Evalbm V a φ := by
  simpa only [val_num] using truth_qf_num cl 3 φ (fun i => num (a i)) (fun i => num_closed _)

private noncomputable def extensionOpen (ext : Semisentence ℒₒᵣ 4) (k b : V) : V :=
  qf 3 ![num k,num b,variableTerm 1,variableTerm 2] ext

private theorem extensionOpen_instance (ext : Semisentence ℒₒᵣ 4) (k b v z : V) :
    replace 2 (num z) (replace 1 (num v) (extensionOpen ext k b)) =
      qf 3 (fun i => num (![k,b,v,z] i)) ext := by
  rw [extensionOpen, on_qf_one, on_qf_two]
  congr 1
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [sub_variableTerm]

private theorem extensionOpen_fixed (ext : Semisentence ℒₒᵣ 4) (k b : V) {z r : V}
    (h1 : z ≠ 1) (h2 : z ≠ 2) :
    replace z r (extensionOpen ext k b) = extensionOpen ext k b := by
  unfold extensionOpen
  apply replace_qf_fixed
  intro j
  match j with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ => simp [sub_variableTerm, Ne.symm h1, Ne.symm h2]

noncomputable def graphOmega (base : Semisentence ℒₒᵣ 2)
    (ext : Semisentence ℒₒᵣ 4) (k b i w : V) : V :=
  exQ 2 (Code.and (extensionOpen ext k b) (omegaOpen base i w))

theorem graphOmega_only (base : Semisentence ℒₒᵣ 2) (ext : Semisentence ℒₒᵣ 4)
    (k b i w : V) : Only 1 (graphOmega base ext k b i w) := by
  intro z r h1
  unfold graphOmega exQ
  simp only [Code.sub_neg, Code.sub_allQ]
  split
  · rfl
  · next h2 =>
    rw [Code.sub_and, extensionOpen_fixed ext k b h1 (Ne.symm h2),
      omegaOpen_only base i w z r (Ne.symm h2)]

/-- The actual consistency syntax after supplying the finite extension
through a fixed arithmetic graph. Its code can be nonstandard. -/
theorem truth_graphOmega {T : V → Prop} (cl : Clauses T) (base : Semisentence ℒₒᵣ 2)
    (ext : Semisentence ℒₒᵣ 4) (k b i w v : V) :
    T (replace 1 (num v) (graphOmega base ext k b i w)) ↔
      ∃ z, Semiformula.Evalbm V ![k,b,v,z] ext ∧ ¬T (Internal.atCode base i z w) := by
  have heq : replace 1 (num v) (graphOmega base ext k b i w) =
      exQ 2 (Code.and (replace 1 (num v) (extensionOpen ext k b)) (omegaOpen base i w)) := by
    simp [graphOmega, exQ, Code.sub_neg, Code.sub_allQ, Code.sub_and,
      omegaOpen_only base i w 1 (num v) one_ne_two]
  have hlegal : Sent (replace 1 (num v) (graphOmega base ext k b i w)) :=
    sentInstance (sent_all (graphOmega_only base ext k b i w)) v
  rw [heq] at hlegal ⊢
  rw [((wclauses_num_iff T).mpr cl).truth_exQ witnessClass_num hlegal]
  have localEq (z : V) : T (replace 2 (num z)
        (Code.and (replace 1 (num v) (extensionOpen ext k b)) (omegaOpen base i w))) ↔
       Semiformula.Evalbm V ![k,b,v,z] ext ∧ ¬T (Internal.atCode base i z w) := by
    rw [Code.sub_and, extensionOpen_instance, omegaOpen_instance]
    rw [cl.and _ _ (sent_qf 3 (fun j => num_closed _) ext)
      (sentNeg _ (Internal.sent_atCode base i z w))]
    rw [graph_read cl ext ![k,b,v,z], cl.neg _ (Internal.sent_atCode base i z w)]
  constructor
  · rintro ⟨_,⟨z,rfl⟩,hz⟩
    exact ⟨z,(localEq z).mp hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨num z,⟨z,rfl⟩,(localEq z).mpr hz⟩


-- Input is ⟪⟪K,⟪b,w⟫⟫,j⟫. First row is Valid, then Ω₀, Ω₁, …
private def kArg : Program := .fst (.fst .arg)
private def bArg : Program := .fst (.snd (.fst .arg))
private def wArg : Program := .snd (.snd (.fst .arg))
private def vArg : Program := .varTerm .one
private def listArg : Program := .varTerm (.constant 2)

def choiceRowsP (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3)
    (ext : Semisentence ℒₒᵣ 4) : Program :=
  .condEq (.snd .arg) .zero (qfP 3 ![.num kArg,.num bArg,vArg] valid)
    (.exQ (.constant 2) (.conj (qfP 3 ![.num kArg,.num bArg,vArg,listArg] ext)
      (.call (omegaOpenP base) (.pair (.minus (.snd .arg) .one) wArg))))

private noncomputable def validOpen (valid : Semisentence ℒₒᵣ 3) (k b : V) : V :=
  qf 3 ![num k,num b,variableTerm 1] valid

theorem choiceRows_eval_zero (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3)
    (ext : Semisentence ℒₒᵣ 4) (k b w : V) :
    (choiceRowsP base valid ext).eval ⟪⟪k,⟪b,w⟫⟫,0⟫ = validOpen valid k b := by
  unfold choiceRowsP validOpen
  simp only [Program.eval_condEq, Program.eval_snd, Program.eval_arg, pi₂_pair, Program.eval_zero, if_true, eval_qfP]
  congr 1
  funext i
  match i with
  | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp [kArg,bArg,vArg]

theorem choiceRows_eval_succ (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3)
    (ext : Semisentence ℒₒᵣ 4) (k b w i : V) :
    (choiceRowsP base valid ext).eval ⟪⟪k,⟪b,w⟫⟫,i+1⟫ = graphOmega base ext k b i w := by
  have hext : (qfP 3 ![.num kArg,.num bArg,vArg,listArg] ext).eval
      ⟪⟪k,⟪b,w⟫⟫,i+1⟫ = extensionOpen ext k b := by
    rw [eval_qfP, extensionOpen]
    congr 1
    funext j
    match j with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ =>
        simp [kArg,bArg,vArg,listArg,Program.constant,one_add_one_eq_two]
  simp [choiceRowsP, graphOmega, hext, wArg, omegaOpen, Program.exQ, Program.conj,
    Program.allQ, Program.neg, Program.tag, Program.constant, one_add_one_eq_two,
    Code.exQ, Code.and, Code.allQ, Code.neg,
    show (3:V)+1=4 from by exact_mod_cast (by decide : (3:ℕ)+1=4),
    show (2:V)+1=3 from by exact_mod_cast (by decide : (2:ℕ)+1=3)]

theorem choiceRows_only (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3)
    (ext : Semisentence ℒₒᵣ 4) (k b w j : V) :
    Only 1 ((choiceRowsP base valid ext).eval ⟪⟪k,⟪b,w⟫⟫,j⟫) := by
  rcases zero_or_succ j with rfl | ⟨i,rfl⟩
  · rw [choiceRows_eval_zero, validOpen]
    intro z r hz
    apply replace_qf_fixed
    intro a
    match a with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp [sub_variableTerm, Ne.symm hz]
  · rw [choiceRows_eval_succ]
    exact graphOmega_only base ext k b i w

theorem choiceRows_valid {T : V → Prop} (cl : Clauses T)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3)
    (ext : Semisentence ℒₒᵣ 4) (k b w v : V) :
    T (replace 1 (num v) ((choiceRowsP base valid ext).eval ⟪⟪k,⟪b,w⟫⟫,0⟫)) ↔
      Semiformula.Evalbm V ![k,b,v] valid := by
  rw [choiceRows_eval_zero, validOpen, on_qf_one]
  have he : (fun i => replaceTerm 1 (num v) (![num k,num b,variableTerm 1] i)) =
      (fun i => num (![k,b,v] i)) := by
    funext i
    match i with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ => simp [sub_variableTerm]
  rw [he, graph_read cl valid ![k,b,v]]


private theorem eq_standard_of_le (n : ℕ) (j : V) (hj : j ≤ (n : V)) :
    ∃ i : ℕ, j = (i : V) := by
  induction n generalizing j with
  | zero => exact ⟨0, le_antisymm hj (by simp)⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hj
    rcases lt_or_eq_of_le hj with hl | he
    · exact ih j (lt_succ_iff_le.mp hl)
    · exact ⟨n+1, by simpa using he⟩

/-- Given actual standard-level finite satisfiability of the arithmetic
choice problem, one common witness realizes all standard consistency
levels while retaining the same fixed finite-extension graph. This is a
narrower theorem than recursive saturation. Its finite-satisfiability
premise still has to be proved by the choice lemma for the concrete graph. -/
theorem realizeChoiceRows {T : V → Prop} (cl : Clauses T) (ind : ThetaInduction T)
    (base : Semisentence ℒₒᵣ 2) (valid : Semisentence ℒₒᵣ 3)
    (ext : Semisentence ℒₒᵣ 4) (k b w big : V) (hbig : Nonstandard big)
    (single : ∀ v z z', Semiformula.Evalbm V ![k,b,v,z] ext →
      Semiformula.Evalbm V ![k,b,v,z'] ext → z = z')
    (finite : ∀ n : ℕ, ∃ v z, Semiformula.Evalbm V ![k,b,v] valid ∧
      Semiformula.Evalbm V ![k,b,v,z] ext ∧
      ∀ i : ℕ, i < n → ¬ Level (fun a c => Semiformula.Evalbm V ![a,c] base) i z w) :
    ∃ v z, Semiformula.Evalbm V ![k,b,v] valid ∧
      Semiformula.Evalbm V ![k,b,v,z] ext ∧
      ∀ i : ℕ, ¬ Level (fun a c => Semiformula.Evalbm V ![a,c] base) i z w := by
  let row := choiceRowsP base valid ext
  let q := (⟪k,⟪b,w⟫⟫ : V)
  have closedRows : ∀ i, Only 1 (row.eval ⟪q,i⟫) := choiceRows_only base valid ext k b w
  have validAt (v : V) : T (replace 1 (num v) (row.eval ⟪q,0⟫)) ↔
      Semiformula.Evalbm V ![k,b,v] valid := choiceRows_valid cl base valid ext k b w v
  have omegaAt (v : V) (i : ℕ) : T (replace 1 (num v) (row.eval ⟪q,(i:V)+1⟫)) ↔
      ∃ z, Semiformula.Evalbm V ![k,b,v,z] ext ∧
        ¬ Level (fun a c => Semiformula.Evalbm V ![a,c] base) i z w := by
    dsimp [row,q]
    rw [choiceRows_eval_succ, truth_graphOmega cl]
    exact exists_congr (fun z => and_congr_right' ((Internal.truth_atCode_standard cl base i z w).not))
  have finiteRows : ∀ n : ℕ, ∃ v, ∀ i < (n:V), T (replace 1 (num v) (row.eval ⟪q,i⟫)) := by
    intro n
    obtain ⟨v,z,hv,hz,hlevel⟩ := finite n
    refine ⟨v,?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ := eq_standard_of_le n i (le_of_lt hi)
    cases j with
    | zero => simpa using (validAt v).mpr hv
    | succ j =>
      rw [Nat.cast_succ]
      have hlt : j < n := by
        have hln : j+1 < n := by exact_mod_cast hi
        exact lt_trans (Nat.lt_succ_self j) hln
      exact (omegaAt v j).mpr ⟨z,hz,hlevel j hlt⟩
  obtain ⟨v,hv⟩ := realizeOpenProgramRows cl ind row 1 q big hbig closedRows finiteRows
  obtain ⟨z,hz,_⟩ := (omegaAt v 0).mp (by simpa using hv 1)
  refine ⟨v,z,(validAt v).mp (by simpa using hv 0),hz,?_⟩
  intro i
  obtain ⟨z',hz',hf⟩ := (omegaAt v i).mp (by simpa [Nat.cast_succ] using hv (i+1))
  rwa [single v z' z hz' hz] at hf

end PropSnd.NumeralRule.CountableWitness
