import TruthLib.EAFixedTemplateTyping
import TruthLib.EARawConstructorFV

/-! Free names of the actual F/G raw formulas. All support tests used
in the internal induction are locally bounded over EA. -/
namespace TruthLib.EAFixedGraphWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAFieldLexer TruthLib.EAStrings TruthLib.EAFormulaTemplates
open TruthLib.EAFixedGraphDisquotation TruthLib.EATypedPrefix TruthLib.EATypedFormulaTemplates
open TruthLib.EAWordConstructors

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem fixedHead_small {t a : V} (ht : t ≤ 10) (hn : ¬nameTag t)
    (ha : (if t ≤ 1 then 0 else if t=2 ∨ t=6 ∨ t=9 ∨ t=10 then 1
      else if t=3 ∨ t=4 ∨ t=5 ∨ t=7 ∨ t=8 then 2 else 3)=a) :
    HeadPacket (fixedToken t) a t :=
  headFixed t a ht (by rw [exp_four]; exact ht.trans_lt (by exact_mod_cast (by decide : (10:ℕ)<16))) hn ha

private theorem namedHead_small {t a : V} (x : V) (ht : t ≤ 10) (hn : nameTag t)
    (ha : (if t ≤ 1 then 0 else if t=2 ∨ t=6 ∨ t=9 ∨ t=10 then 1
      else if t=3 ∨ t=4 ∨ t=5 ∨ t=7 ∨ t=8 then 2 else 3)=a) :
    HeadPacket (variableToken t x) a t :=
  headNamed t x a ht (by rw [exp_four]; exact ht.trans_lt (by exact_mod_cast (by decide : (10:ℕ)<16))) hn ha

private theorem fv_fixedUnary {t p x : V} (hh : HeadPacket (fixedToken t) 1 t)
    (hnot : t ≠ 1 ∧ t ≠ 9 ∧ t ≠ 10)
    {n k : V} (hp : ParsedPacket p n k) (hkn : k ≠ 0) :
    HasFree (node t p) x ↔ HasFree p x := by
  have hc := rawConcat_complete hh.1 hp.1
  unfold node
  rw [HasFree.atCount hc,HasFree.atCount hp.1,rawFV_unary hh hp hkn hnot.1]
  simp [BindsAt,hh.2.2,hnot.2.1,hnot.2.2]

private theorem fv_binder {t y p x n : V} (ht : t = 9 ∨ t = 10)
    (hp : ParsedPacket p n 2) : HasFree (bind t y p) x ↔ HasFree p x ∧ y ≠ x := by
  have ha : (if t ≤ 1 then (0:V) else if t=2 ∨ t=6 ∨ t=9 ∨ t=10 then 1
      else if t=3 ∨ t=4 ∨ t=5 ∨ t=7 ∨ t=8 then 2 else 3)=1 := by
    rcases ht with he | he <;> norm_num [he]
  have hle : t ≤ 10 := by
    rcases ht with rfl | rfl
    · exact_mod_cast (by decide : (9:ℕ) ≤ 10)
    · exact le_rfl
  have hnamed : nameTag t := .inr ht
  have hh := namedHead_small y hle hnamed ha
  have hname := (namedHeader t y hle (by rw [exp_four]; exact hle.trans_lt (by exact_mod_cast (by decide : (10:ℕ)<16))) hnamed).2.2
  have hne : t ≠ 1 := by rcases ht with he | he <;> norm_num [he]
  have hc := rawConcat_complete hh.1 hp.1
  unfold bind
  rw [HasFree.atCount hc, HasFree.atCount hp.1, rawFV_unary hh hp (by norm_num) hne]
  simp [BindsAt,hh.2.2,hname,ht]

private theorem fv_fixedBinary {t p q x u v k : V} (hh : HeadPacket (fixedToken t) 2 t)
    (hn : t ≠ 1 ∧ t ≠ 9 ∧ t ≠ 10) (hp : ParsedPacket p u k) (hq : ParsedPacket q v k) (hk : k ≠ 0) :
    HasFree (fork t p q) x ↔ HasFree p x ∨ HasFree q x := by
  have hp0 := hp.1.1
  have hq0 := hq.1.1
  unfold fork
  rw [append_assoc (fixedToken_pos t) hp0 hq0]
  have hc := rawConcat_complete hh.1 (rawConcat_complete hp.1 hq.1)
  rw [HasFree.atCount hc,HasFree.atCount hp.1,HasFree.atCount hq.1,rawFV_binary hh hp hq hk hn.1 hn.2]

private theorem fv_zero {x : V} : ¬ HasFree (zero : V) x := by
  have h := fixedHead_small (t := (0:V)) (a := 0) (by norm_num) (by norm_num [nameTag]) (by norm_num)
  unfold zero
  rw [HasFree.atCount h.1,rawFV_leaf h]
  simp

private theorem fv_var {x y : V} : HasFree (var y) x ↔ y=x := by
  have h := namedHead_small (t := (1:V)) (a := 0) y (by norm_num) (by norm_num [nameTag]) (by norm_num)
  have hn := (namedHeader 1 y (by norm_num) (by rw [exp_four]; norm_num) (by simp [nameTag])).2.2
  unfold var
  rw [HasFree.atCount h.1,rawFV_leaf h,hn]
  simp

private theorem fv_next {p x : V} (hp : TermWord p) :
    HasFree (next p) x ↔ HasFree p x := by
  obtain ⟨n,hn⟩ := hp
  exact fv_fixedUnary (fixedHead_small (t := 2) (a := 1) (by exact_mod_cast (by decide : (2:ℕ)≤10)) (by norm_num [nameTag])
      (by norm_num)) (by norm_num) hn (by norm_num)

private theorem fv_neg {p x : V} (hp : FormulaWord p) :
    HasFree (neg p) x ↔ HasFree p x := by
  obtain ⟨n,hn⟩ := hp
  exact fv_fixedUnary (fixedHead_small (t := 6) (a := 1) (by exact_mod_cast (by decide : (6:ℕ)≤10)) (by norm_num [nameTag])
      (by norm_num)) (by norm_num) hn (by norm_num)

private theorem fv_formulaBinary {l r x t : V} (h : t=7 ∨ t=8)
    (hl : FormulaWord l) (hr : FormulaWord r) :
    HasFree (fork t l r) x ↔ HasFree l x ∨ HasFree r x := by
  obtain ⟨n,hn⟩ := hl
  obtain ⟨m,hm⟩ := hr
  rcases h with rfl | rfl
  · exact fv_fixedBinary (fixedHead_small (t := 7) (a := 2) (by exact_mod_cast (by decide : (7:ℕ)≤10)) (by norm_num [nameTag])
      (by norm_num)) (by norm_num) hn hm (by norm_num)
  · exact fv_fixedBinary (fixedHead_small (t := 8) (a := 2) (by exact_mod_cast (by decide : (8:ℕ)≤10)) (by norm_num [nameTag])
      (by norm_num)) (by norm_num) hn hm (by norm_num)

private theorem fv_termBinary {l r x t : V} (h : t=3 ∨ t=4 ∨ t=5)
    (hl : TermWord l) (hr : TermWord r) :
    HasFree (fork t l r) x ↔ HasFree l x ∨ HasFree r x := by
  obtain ⟨n,hn⟩ := hl
  obtain ⟨m,hm⟩ := hr
  rcases h with rfl | rfl | rfl
  · exact fv_fixedBinary (fixedHead_small (t := 3) (a := 2) (by exact_mod_cast (by decide : (3:ℕ)≤10)) (by norm_num [nameTag])
      (by norm_num)) (by norm_num) hn hm (by norm_num)
  · exact fv_fixedBinary (fixedHead_small (t := 4) (a := 2) (by exact_mod_cast (by decide : (4:ℕ)≤10)) (by norm_num [nameTag])
      (by norm_num)) (by norm_num) hn hm (by norm_num)
  · exact fv_fixedBinary (fixedHead_small (t := 5) (a := 2) (by exact_mod_cast (by decide : (5:ℕ)≤10)) (by norm_num [nameTag])
      (by norm_num)) (by norm_num) hn hm (by norm_num)

private theorem fv_ex {p x y : V} (h : FormulaWord p) :
    HasFree (ex y p) x ↔ HasFree p x ∧ y≠x := by
  obtain ⟨_,hn⟩ := h
  exact fv_binder (.inl rfl) hn

private theorem fv_all {p x y : V} (h : FormulaWord p) :
    HasFree (all y p) x ↔ HasFree p x ∧ y≠x := by
  obtain ⟨_,hn⟩ := h
  exact fv_binder (.inr rfl) hn

end TruthLib.EAFixedGraphWords

namespace TruthLib.EAFixedGraphWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAFieldLexer TruthLib.EAStrings TruthLib.EAFormulaTemplates
open TruthLib.EAFixedGraphDisquotation TruthLib.EATypedPrefix TruthLib.EATypedFormulaTemplates

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

theorem termCode_free {n : ℕ} (t : ClosedSemiterm ℒₒᵣ n) (v : Fin n → ℕ) {x : V} :
    HasFree (termCode t v) x → ∃ i, (v i : V) = x := by
  induction t with
  | bvar i => exact fun h => ⟨i,fv_var.mp h⟩
  | fvar y => exact y.elim
  | func f ts ih =>
    cases f
    · exact fun h => (fv_zero h).elim
    · exact fun h => (fv_zero ((fv_next legal_zero).mp h)).elim
    · intro h
      rcases (fv_termBinary (.inl rfl) (legal_termCode (ts 0) v) (legal_termCode (ts 1) v)).mp h with hl | hr
      · exact ih 0 hl
      · exact ih 1 hr
    · intro h
      rcases (fv_termBinary (.inr (.inl rfl)) (legal_termCode (ts 0) v) (legal_termCode (ts 1) v)).mp h with hl | hr
      · exact ih 0 hl
      · exact ih 1 hr

private theorem legal_relation {n m : ℕ} (r : (ℒₒᵣ).Rel m)
    (ts : Fin m → ClosedSemiterm ℒₒᵣ n) (v : Fin n → ℕ) (a : ℕ) :
    FormulaWord (relationCode (V := V) r ts v a) := by
  cases r
  · exact legal_eql (legal_termCode ..) (legal_termCode ..)
  · exact legal_ex _ (legal_eql (legal_next (legal_sum (legal_termCode ..) (legal_var _))) (legal_termCode ..))

private theorem relationCode_free {n m : ℕ} (r : (ℒₒᵣ).Rel m)
    (ts : Fin m → ClosedSemiterm ℒₒᵣ n) (v : Fin n → ℕ) (a : ℕ) {x : V} :
    HasFree (relationCode r ts v a) x → ∃ i, (v i : V) = x := by
  have h (i : Fin m) : TermWord (termCode (V := V) (ts i) v) := legal_termCode .. 
  cases r
  · intro hf
    rcases (fv_termBinary (.inr (.inr rfl)) (h 0) (h 1)).mp hf with hl | hr
    · exact termCode_free (ts 0) v hl
    · exact termCode_free (ts 1) v hr
  · intro hf
    obtain ⟨hf,hna⟩ := (fv_ex (legal_eql (legal_next (legal_sum (h 0) (legal_var (a:V)))) (h 1))).mp hf
    rcases (fv_termBinary (.inr (.inr rfl)) (legal_next (legal_sum (h 0) (legal_var (a:V)))) (h 1)).mp hf with hl | hr
    · have hl' := (fv_next (legal_sum (h 0) (legal_var (a:V)))).mp hl
      rcases (fv_termBinary (.inl rfl) (h 0) (legal_var (a:V))).mp hl' with hL | hR
      · exact termCode_free (ts 0) v hL
      · exact (hna (fv_var.mp hR)).elim
    · exact termCode_free (ts 1) v hr

/-- The fixed arithmetic serializer (including encoded order) never
introduces an uncaptured free name outside the specified argument list. -/
theorem code_free {n : ℕ} (p : ArithmeticSemisentence n) :
    ∀ (v : Fin n → ℕ) (fresh : ℕ) {x : V}, HasFree (code p v fresh) x → ∃ i, (v i : V) = x := by
  induction p using Semiformula.rec'
  case hverum =>
    intro v fresh x hx
    have h := (fv_termBinary (.inr (.inr rfl)) legal_zero legal_zero).mp hx
    exact (h.elim fv_zero fv_zero).elim
  case hfalsum =>
    intro v fresh x hx
    have hx' := (fv_neg (legal_eql legal_zero legal_zero)).mp hx
    have h := (fv_termBinary (.inr (.inr rfl)) legal_zero legal_zero).mp hx'
    exact (h.elim fv_zero fv_zero).elim
  case hrel r ts => exact fun v a _ h => relationCode_free r ts v a h
  case hnrel r ts =>
    exact fun v a _ h => relationCode_free r ts v a ((fv_neg (legal_relation r ts v a)).mp h)
  case hand p q ihp ihq =>
    intro v a x h
    rcases (fv_formulaBinary (.inl rfl) (legal_code p v a) (legal_code q v a)).mp h with hp | hq
    · exact ihp v a hp
    · exact ihq v a hq
  case hor p q ihp ihq =>
    intro v a x h
    rcases (fv_formulaBinary (.inr rfl) (legal_code p v a) (legal_code q v a)).mp h with hp | hq
    · exact ihp v a hp
    · exact ihq v a hq
  case hall p ih =>
    intro v a x hx
    obtain ⟨h,hn⟩ := (fv_all (legal_code p (a :> v) (a+1))).mp hx
    obtain ⟨i,hi⟩ := ih (a :> v) (a+1) h
    refine Fin.cases ?_ (fun j => ?_) i hi
    · exact fun he => (hn he).elim
    · exact fun he => ⟨j,he⟩
  case hexs p ih =>
    intro v a x hx
    obtain ⟨h,hn⟩ := (fv_ex (legal_code p (a :> v) (a+1))).mp hx
    obtain ⟨i,hi⟩ := ih (a :> v) (a+1) h
    refine Fin.cases ?_ (fun j => ?_) i hi
    · exact fun he => (hn he).elim
    · exact fun he => ⟨j,he⟩

end TruthLib.EAFixedGraphWords

namespace TruthLib.EAFixedGraphWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA Bounding
open TruthLib.EAFieldLexer TruthLib.EAStrings TruthLib.EAFormulaTemplates
open TruthLib.EAFixedGraphDisquotation TruthLib.EATypedPrefix TruthLib.EATypedFormulaTemplates

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

private theorem u_free {b f x : V} (hb : FormulaWord b) (hf : FormulaWord f)
    (hc : HasFree f x → x=0) (h : HasFree (ex 0 (meet b f)) x) :
    HasFree b x ∧ x ≠ 0 := by
  obtain ⟨hh,hn⟩ := (fv_ex (legal_meet hb hf)).mp h
  have hn' : x ≠ 0 := Ne.symm hn
  exact ⟨((fv_formulaBinary (.inl rfl) hb hf).mp hh).resolve_right (fun he => hn' (hc he)),hn'⟩

private theorem binaryGraph_free (p : ArithmeticSemisentence 2) {x : V}
    (h : HasFree (code p ![1,0] 3) x) : x=1 ∨ x=0 := by
  obtain ⟨i,hi⟩ := code_free p ![1,0] 3 h
  rcases (show ∀ i : Fin 2, i=0 ∨ i=1 from by decide) i with rfl | rfl
  · exact .inl (by simpa using hi.symm)
  · exact .inr hi.symm

private theorem ternaryGraph_free (p : ArithmeticSemisentence 3) {x : V}
    (h : HasFree (code p ![1,2,0] 3) x) : x=1 ∨ x=2 ∨ x=0 := by
  obtain ⟨i,hi⟩ := code_free p ![1,2,0] 3 h
  rcases (show ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 from by decide) i with rfl | rfl | rfl
  · exact .inl (by simpa using hi.symm)
  · exact .inr (.inl hi.symm)
  · exact .inr (.inr hi.symm)

private theorem namedG_free (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3)
    {k l r x : V}
    (hc : k = 0 ∨
      ((k=1 ∨ k=4 ∨ k=5) ∧ FormulaWord l ∧ (HasFree l x → x=0)) ∨
      ((k=2 ∨ k=3) ∧ FormulaWord l ∧ FormulaWord r ∧
        (HasFree l x → x=0) ∧ (HasFree r x → x=0))) :
    HasFree (namedG E Ln L0 L1 J k l r) x → x=1 := by
  let bN : V := code Ln ![1,0] 3
  let b0 : V := code L0 ![1,0] 3
  let b1 : V := code L1 ![1,0] 3
  let bJ : V := code J ![1,2,0] 3
  have hN : FormulaWord bN := legal_code ..
  have h0 : FormulaWord b0 := legal_code ..
  have h1 : FormulaWord b1 := legal_code ..
  have hJ : FormulaWord bJ := legal_code ..
  have lift (b : V) (hB : FormulaWord b) (hF : FormulaWord l) :
      FormulaWord (ex 0 (meet b l)) := legal_ex _ (legal_meet hB hF)
  rcases hc with rfl | ⟨h,hL,hfl⟩ | ⟨h,hL,hR,hfl,hfr⟩
  · intro hx
    obtain ⟨i,hi⟩ := code_free E ![1] 3 (by simpa [namedG] using hx)
    have h : i=0 := Subsingleton.elim _ _
    subst i
    simpa using hi.symm
  · rcases h with rfl | rfl | rfl
    · intro hx
      have h := (fv_neg (lift bN hN hL)).mp (by simpa [namedG] using hx)
      obtain ⟨hf,hn⟩ := u_free hN hL hfl h
      exact (binaryGraph_free Ln hf).resolve_right hn
    · intro hx
      obtain ⟨hf,h2⟩ := (fv_ex (lift bJ hJ hL)).mp (by simpa [namedG] using hx)
      obtain ⟨hj,hn⟩ := u_free hJ hL hfl hf
      exact (ternaryGraph_free J hj).resolve_right (fun h => h.elim (Ne.symm h2) hn)
    · intro hx
      have hm : FormulaWord (ex 0 (meet bJ (neg l))) := legal_ex _ (legal_meet hJ (legal_neg hL))
      have hx' := (fv_neg (legal_ex _ hm)).mp (by simpa [namedG] using hx)
      obtain ⟨hf,h2⟩ := (fv_ex hm).mp hx'
      obtain ⟨hj,hn⟩ := u_free hJ (legal_neg hL) (fun h => hfl ((fv_neg hL).mp h)) hf
      exact (ternaryGraph_free J hj).resolve_right (fun h => h.elim (Ne.symm h2) hn)
  · have hl := lift b0 h0 hL
    have hr : FormulaWord (ex 0 (meet b1 r)) := legal_ex _ (legal_meet h1 hR)
    have finish : HasFree (ex 0 (meet b0 l)) x ∨ HasFree (ex 0 (meet b1 r)) x → x=1 := by
      rintro (h | h)
      · obtain ⟨hf,hn⟩ := u_free h0 hL hfl h
        exact (binaryGraph_free L0 hf).resolve_right hn
      · obtain ⟨hf,hn⟩ := u_free h1 hR hfr h
        exact (binaryGraph_free L1 hf).resolve_right hn
    rcases h with rfl | rfl
    · intro hx
      have hx' : HasFree (meet (ex 0 (meet b0 l)) (ex 0 (meet b1 r))) x := by
        simpa [namedG,b0,b1] using hx
      exact finish ((fv_formulaBinary (.inl rfl) hl hr).mp hx')
    · intro hx
      have hx' : HasFree (join (ex 0 (meet b0 l)) (ex 0 (meet b1 r))) x := by
        simpa [namedG,b0,b1] using hx
      exact finish ((fv_formulaBinary (.inr rfl) hl hr).mp hx')

private theorem g_free_step (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3) {s i x : V}
    (hi : sort s i = 2) (ih : ∀ j < i, sort s j = 2 →
      HasFree (F (templates E Ln L0 L1 J) skeleton s j) x → x=0) :
    HasFree (G (templates E Ln L0 L1 J) skeleton s i) x → x=1 := by
  rw [G_named]
  apply namedG_free E Ln L0 L1 J
  rcases formulaChildCases hi with h | ⟨h,hl,hs⟩ | ⟨h,hl,hr,hsl,hsr⟩
  · exact .inl h
  · exact .inr (.inl ⟨h,F_legal E Ln L0 L1 J s _ hs,ih _ hl hs⟩)
  · exact .inr (.inr ⟨h,F_legal E Ln L0 L1 J s _ hsl,F_legal E Ln L0 L1 J s _ hsr,
      ih _ hl hsl,ih _ hr hsr⟩)

/-- No variable other than x=0 is free in F, including at internal rows. -/
theorem F_free (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3) (s x : V) :
    ∀ i, sort s i=2 → HasFree (F (templates E Ln L0 L1 J) skeleton s i) x → x=0 := by
  let t := templates (V := V) E Ln L0 L1 J
  let P (i : V) := sort s i = 2 → HasFree (F t skeleton s i) x → x=0
  have hP : LocallyDelta0Pred P := by
    let i := LocallyDelta0Function.var (V := V) (0 : Fin 1)
    let sc := sort_locallyDelta0.comp₂ (.const s) i
    have hF : LocallyDelta0Function₁ (F t skeleton s) :=
      ((construction t skeleton).result_locallyDelta0).comp
        (f := ![(· 0),fun _ => s])
        (Fin.forall_fin_succ.mpr ⟨i,Fin.forall_fin_succ.mpr ⟨.const s,finZeroElim⟩⟩)
    exact (LocallyDelta0.eq sc (.const 2)).imp
      ((HasFree.locallyDelta0 (x := x) |>.pred_comp hF).imp (LocallyDelta0.eq (.const x) (.const 0)))
  apply LocallyDelta0Pred.order_induction hP
  intro i ih hi h
  change HasFree (F t skeleton s i) x at h
  rw [F_named_wrapper E Ln L0 L1 J hi] at h
  let g := G t skeleton s i
  have hg : FormulaWord g := G_legal E Ln L0 L1 J hi
  have he := legal_eql (legal_var (1:V)) (legal_var (0:V))
  obtain ⟨hh,h1⟩ := (fv_ex (legal_meet he hg)).mp h
  rcases (fv_formulaBinary (.inl rfl) he hg).mp hh with hEq | hG
  · rcases (fv_termBinary (.inr (.inr rfl)) (legal_var (1:V)) (legal_var (0:V))).mp hEq with hL | hR
    · exact (h1 (fv_var.mp hL)).elim
    · exact (fv_var.mp hR).symm
  · exact (h1 (g_free_step E Ln L0 L1 J hi ih hG).symm).elim

/-- No variable other than y=1 is free in G at every accepted raw row. -/
theorem G_free (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3) {s i x : V}
    (hi : sort s i = 2) :
    HasFree (G (templates E Ln L0 L1 J) skeleton s i) x → x=1 :=
  g_free_step E Ln L0 L1 J hi (fun j _ => F_free E Ln L0 L1 J s x j)

/-- The equality in the wrapper ensures that its only permissible
free name x=0 actually occurs, regardless of the inserted graph formulas. -/
theorem F_free_exact (E : ArithmeticSemisentence 1)
    (Ln L0 L1 : ArithmeticSemisentence 2) (J : ArithmeticSemisentence 3)
    {s i x : V} (hi : sort s i = 2) :
    HasFree (F (templates E Ln L0 L1 J) skeleton s i) x ↔ x=0 := by
  refine ⟨F_free E Ln L0 L1 J s x i hi,?_⟩
  rintro rfl
  rw [F_named_wrapper E Ln L0 L1 J hi]
  let g := G (templates E Ln L0 L1 J) skeleton s i
  have hg : FormulaWord g := G_legal E Ln L0 L1 J hi
  have h1 := legal_var (1:V)
  have h0 := legal_var (0:V)
  have he := legal_eql h1 h0
  exact (fv_ex (legal_meet he hg)).mpr
    ⟨(fv_formulaBinary (.inl rfl) he hg).mpr
      (.inl ((fv_termBinary (.inr (.inr rfl)) h1 h0).mpr (.inr (fv_var.mpr rfl)))),by simp⟩

end TruthLib.EAFixedGraphWords
