import PropSnd.Hilbert.PAInductionRecognizer
import PropSnd.Definability.StandardSyntax

namespace PropSnd.Hilbert.PAInductionRecognizer
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open LO.FirstOrder.Arithmetic.Bootstrapping

private abbrev reopen {m : ℕ} (β : SyntacticSemiformula ℒₒᵣ m) : SyntacticFormula ℒₒᵣ :=
  β ⇜ (fun i : Fin m => (&i.val : SyntacticSemiterm ℒₒᵣ 0))

/-- Reopening the bound variables by distinct free names and then binding
those same indexed names reverses itself on a free-variable-free body. -/
theorem fixitr_reopen {m : ℕ} (β : SyntacticSemiformula ℒₒᵣ m)
    (hfree : β.freeVariables = ∅) :
    Rew.fixitr 0 m ▹ reopen β = Rew.castLE (Nat.le_add_left m 0) ▹ β := by
  unfold reopen
  rw [← TransitiveRewriting.comp_app]
  apply Semiformula.rew_eq_of_funEqOn
  · intro x
    simp [Rew.comp_app, Rew.fixitr_fvar, Fin.ext_iff]
  · intro x hx
    simp [Semiformula.FVar?, hfree] at hx

theorem reopen_fixitr (χ : SyntacticFormula ℒₒᵣ) :
    reopen (Rew.fixitr 0 χ.fvSup ▹ χ) = χ := by
  change Rew.subst (fun i : Fin (0 + χ.fvSup) => (&i.val : SyntacticSemiterm ℒₒᵣ 0)) ▹
    (Rew.fixitr 0 χ.fvSup ▹ χ) = χ
  rw [← TransitiveRewriting.comp_app]
  apply Semiformula.rew_eq_self_of
  · intro x
    exact Fin.elim0 x
  · intro x hx
    simp [Rew.comp_app, Rew.fixitr_fvar, Semiformula.lt_fvSup_of_fvar? hx]

variable {M : Type*} [ORingStructure M] [M ⊧ₘ* 𝗜𝚺₁]

private lemma term_bound_of_rew {n m} (ω : Rew ℒₒᵣ ℕ n ℕ m)
    (t : SyntacticSemiterm ℒₒᵣ n) (x : ℕ) (j : Fin m) (hx : t.FVar? x)
    (hw : ω (&x) = #j) :
    (j.val : M) + 1 ≤ termBV ℒₒᵣ (⌜ω t⌝ : M) := by
  induction t with
  | bvar => simp [Semiterm.FVar?] at hx
  | fvar y =>
    have : x = y := by simpa [Semiterm.FVar?] using hx
    subst y
    rw [hw, FirstOrder.Semiterm.quote_bvar (L := ℒₒᵣ), termBV_bvar (L := ℒₒᵣ)]
  | func f v ih =>
    obtain ⟨i, hi⟩ : ∃ i, (v i).FVar? x := by
      simpa [Semiterm.FVar?, Semiterm.freeVariables_func] using hx
    let vs : SemitermVec M ℒₒᵣ _ m := fun i ↦ ⌜ω (v i)⌝
    have hs := vs.isSemitermVec.isUTerm
    rw [Rew.func, FirstOrder.Semiterm.quote_func (L := ℒₒᵣ)]
    change (j.val : M) + 1 ≤ termBV ℒₒᵣ (^func _ ⌜f⌝ vs.val)
    rw [termBV_func (codeIn_func_quote (V := M) f) hs]
    apply (ih i hi).trans
    have hn := nth_le_listMax (v := termBVVec ℒₒᵣ _ vs.val) (i := (i.val : M))
      (by rw [len_termBVVec hs]; exact_mod_cast i.isLt)
    rw [nth_termBVVec hs (i := (i.val : M)) (by exact_mod_cast i.isLt), vs.val_nth_eq i] at hn
    exact hn

/-- If a free name is sent to a particular de Bruijn slot, occurrence
of the name forces the rewritten code's true minimum bound past that slot. -/
theorem formula_bound_of_rew {n m} (ω : Rew ℒₒᵣ ℕ n ℕ m)
    (φ : SyntacticSemiformula ℒₒᵣ n) (x : ℕ) (j : Fin m) (hx : φ.FVar? x)
    (hw : ω (&x) = #j) :
    (j.val : M) + 1 ≤ bv ℒₒᵣ (⌜ω ▹ φ⌝ : M) := by
  induction φ using Semiformula.rec' generalizing m with
  | hverum => simp [Semiformula.FVar?] at hx
  | hfalsum => simp [Semiformula.FVar?] at hx
  | hrel r v =>
    obtain ⟨i, hi⟩ := Semiformula.fvar?_rel.mp hx
    let vs : SemitermVec M ℒₒᵣ _ m := fun i ↦ ⌜ω (v i)⌝
    have hs := vs.isSemitermVec.isUTerm
    change (j.val : M) + 1 ≤ bv ℒₒᵣ (^rel _ ⌜r⌝ vs.val)
    rw [bv_rel (codeIn_rel_quote (V := M) r) hs]
    apply (term_bound_of_rew ω (v i) x j hi hw).trans
    have hn := nth_le_listMax (v := termBVVec ℒₒᵣ _ vs.val) (i := (i.val : M))
      (by rw [len_termBVVec hs]; exact_mod_cast i.isLt)
    rw [nth_termBVVec hs (i := (i.val : M)) (by exact_mod_cast i.isLt), vs.val_nth_eq i] at hn
    exact hn
  | hnrel r v =>
    obtain ⟨i, hi⟩ := Semiformula.fvar?_nrel.mp hx
    let vs : SemitermVec M ℒₒᵣ _ m := fun i ↦ ⌜ω (v i)⌝
    have hs := vs.isSemitermVec.isUTerm
    change (j.val : M) + 1 ≤ bv ℒₒᵣ (^nrel _ ⌜r⌝ vs.val)
    rw [bv_nrel (codeIn_rel_quote (V := M) r) hs]
    apply (term_bound_of_rew ω (v i) x j hi hw).trans
    have hn := nth_le_listMax (v := termBVVec ℒₒᵣ _ vs.val) (i := (i.val : M))
      (by rw [len_termBVVec hs]; exact_mod_cast i.isLt)
    rw [nth_termBVVec hs (i := (i.val : M)) (by exact_mod_cast i.isLt), vs.val_nth_eq i] at hn
    exact hn
  | hand p q ihp ihq =>
    rw [LogicalConnective.HomClass.map_and, FirstOrder.Semiformula.quote_and (L := ℒₒᵣ),
        bv_and (FirstOrder.Semiformula.quote_isSemiformula (L := ℒₒᵣ) (V := M) (ω ▹ p)).isUFormula
          (FirstOrder.Semiformula.quote_isSemiformula (L := ℒₒᵣ) (V := M) (ω ▹ q)).isUFormula]
    rcases (show p.FVar? x ∨ q.FVar? x by simpa [Semiformula.FVar?] using hx) with hp | hq
    · exact (ihp ω j hp hw).trans (le_sup_left)
    · exact (ihq ω j hq hw).trans (le_sup_right)
  | hor p q ihp ihq =>
    rw [LogicalConnective.HomClass.map_or, FirstOrder.Semiformula.quote_or (L := ℒₒᵣ),
        bv_or (FirstOrder.Semiformula.quote_isSemiformula (L := ℒₒᵣ) (V := M) (ω ▹ p)).isUFormula
          (FirstOrder.Semiformula.quote_isSemiformula (L := ℒₒᵣ) (V := M) (ω ▹ q)).isUFormula]
    rcases (show p.FVar? x ∨ q.FVar? x by simpa [Semiformula.FVar?] using hx) with hp | hq
    · exact (ihp ω j hp hw).trans (le_sup_left)
    · exact (ihq ω j hq hw).trans (le_sup_right)
  | hall p ih =>
    rw [Rewriting.app_all, FirstOrder.Semiformula.quote_all (L := ℒₒᵣ),
        bv_all (FirstOrder.Semiformula.quote_isSemiformula (L := ℒₒᵣ) (V := M) (ω.q ▹ p)).isUFormula]
    have h := ih ω.q j.succ (by simpa using hx) (by simp [hw])
    simp only [Fin.val_succ, Nat.cast_succ] at h
    exact le_tsub_of_add_le_right h
  | hex p ih =>
    rw [Rewriting.app_ex, FirstOrder.Semiformula.quote_ex (L := ℒₒᵣ),
        bv_ex (FirstOrder.Semiformula.quote_isSemiformula (L := ℒₒᵣ) (V := M) (ω.q ▹ p)).isUFormula]
    have h := ih ω.q j.succ (by simpa using hx) (by simp [hw])
    simp only [Fin.val_succ, Nat.cast_succ] at h
    exact le_tsub_of_add_le_right h

private theorem quote_term_castLE {n m} (h : n ≤ m) (t : SyntacticSemiterm ℒₒᵣ n) :
    (⌜(Rew.castLE h : Rew ℒₒᵣ ℕ n ℕ m) t⌝ : ℕ) = ⌜t⌝ := by
  induction t with
  | bvar => rfl
  | fvar => rfl
  | func f v ih =>
    rw [Rew.func, FirstOrder.Semiterm.quote_func (L := ℒₒᵣ),
      FirstOrder.Semiterm.quote_func (L := ℒₒᵣ)]
    congr 1
    rw [FirstOrder.Semiterm.quote_eq_encode' (L := ℒₒᵣ), FirstOrder.Semiterm.quote_eq_encode' (L := ℒₒᵣ)]
    simp only [natCast_nat]
    apply congrArg Matrix.vecToNat
    funext i
    simpa [FirstOrder.Semiterm.quote_eq_encode_standard] using ih i

theorem quote_formula_castLE {n m} (h : n ≤ m) (φ : SyntacticSemiformula ℒₒᵣ n) :
    (⌜(Rew.castLE h : Rew ℒₒᵣ ℕ n ℕ m) ▹ φ⌝ : ℕ) = ⌜φ⌝ := by
  induction φ using Semiformula.rec' generalizing m with
  | hrel r v =>
    rw [Semiformula.rew_rel, FirstOrder.Semiformula.quote_rel (L := ℒₒᵣ),
      FirstOrder.Semiformula.quote_rel (L := ℒₒᵣ)]
    congr 1
    rw [FirstOrder.Semiterm.quote_eq_encode' (L := ℒₒᵣ), FirstOrder.Semiterm.quote_eq_encode' (L := ℒₒᵣ)]
    simp only [natCast_nat]
    apply congrArg Matrix.vecToNat
    funext i
    simpa [FirstOrder.Semiterm.quote_eq_encode_standard] using quote_term_castLE h (v i)
  | hnrel r v =>
    rw [Semiformula.rew_nrel, FirstOrder.Semiformula.quote_nrel (L := ℒₒᵣ),
      FirstOrder.Semiformula.quote_nrel (L := ℒₒᵣ)]
    congr 1
    rw [FirstOrder.Semiterm.quote_eq_encode' (L := ℒₒᵣ), FirstOrder.Semiterm.quote_eq_encode' (L := ℒₒᵣ)]
    simp only [natCast_nat]
    apply congrArg Matrix.vecToNat
    funext i
    simpa [FirstOrder.Semiterm.quote_eq_encode_standard] using quote_term_castLE h (v i)
  | hverum => rfl
  | hfalsum => rfl
  | hand p q ihp ihq => simp [ihp h, ihq h]
  | hor p q ihp ihq => simp [ihp h, ihq h]
  | hall p ih => simp [ih (Nat.add_le_add_right h 1)]
  | hex p ih => simp [ih (Nat.add_le_add_right h 1)]

private theorem generic_cast_le (a b : ℕ) (h : (a : M) ≤ (b : M)) : a ≤ b := Nat.cast_le.mp h

private theorem standard_le {a b : ℕ} (h : @LE.le ℕ instLE_foundation a b) : a ≤ b := by
  apply generic_cast_le (M := ℕ)
  simpa only [natCast_nat] using h

theorem exact_bv_fixitr (χ : SyntacticFormula ℒₒᵣ) :
    bv ℒₒᵣ (⌜(Rew.fixitr 0 χ.fvSup ▹ χ : SyntacticSemiformula ℒₒᵣ (0 + χ.fvSup))⌝ : ℕ) =
      χ.fvSup := by
  apply le_antisymm
  · exact standard_le (by
      simpa only [natCast_nat, zero_add] using (FirstOrder.Semiformula.quote_isSemiformula (V := ℕ)
        (Rew.fixitr 0 χ.fvSup ▹ χ : SyntacticSemiformula ℒₒᵣ (0 + χ.fvSup))).bv_le)
  · generalize hx : χ.freeVariables.max = a
    cases a using WithBot.recBotCoe with
    | bot => simp [Semiformula.fvSup, hx]
    | coe k =>
      have hsup : χ.fvSup = k + 1 := by simp [Semiformula.fvSup, hx, WithBot.recBotCoe]
      have hk : χ.FVar? k := Finset.mem_of_max hx
      have hlt : k < χ.fvSup := by omega
      let j : Fin (0 + χ.fvSup) := ⟨k, by simpa using hlt⟩
      apply le_trans (b := k + 1) hsup.le
      apply standard_le
      simpa only [j, natCast_nat] using formula_bound_of_rew (M := ℕ) (Rew.fixitr 0 χ.fvSup) χ k j hk
        (by simp [Rew.fixitr_fvar, hlt, j])

private theorem fvSup_reopen_le {m} (β : SyntacticSemiformula ℒₒᵣ m)
    (hfree : β.freeVariables = ∅) : (reopen β).fvSup ≤ m := by
  generalize hx : (reopen β).freeVariables.max = a
  cases a using WithBot.recBotCoe with
  | bot => simp [Semiformula.fvSup, hx]
  | coe k =>
    have hk : (reopen β).FVar? k := Finset.mem_of_max hx
    rcases Semiformula.fvar?_rew hk with ⟨i, hi⟩ | ⟨z, hz, _⟩
    · have hki : k = i.val := by simpa [Rew.subst_bvar, Semiterm.FVar?] using hi
      simp only [Semiformula.fvSup, hx, WithBot.recBotCoe, hki]; exact Nat.succ_le_of_lt i.isLt
    · simp [Semiformula.FVar?, hfree] at hz

theorem allPrefix_reopen_eq_univCl {m} (β : SyntacticSemiformula ℒₒᵣ m)
    (hfree : β.freeVariables = ∅) (hbv : bv ℒₒᵣ (⌜β⌝ : ℕ) = m) :
    allPrefix (⌜β⌝ : ℕ) m = (⌜(reopen β).univCl'⌝ : ℕ) := by
  let χ := reopen β
  have hle : χ.fvSup ≤ m := fvSup_reopen_le β hfree
  have h0 : (⌜(Rew.fixitr 0 m ▹ χ : SyntacticSemiformula ℒₒᵣ (0+m))⌝ : ℕ) = ⌜β⌝ := by
    rw [fixitr_reopen β hfree, quote_formula_castLE]
  have h1 : (⌜(Rew.fixitr 0 m ▹ χ : SyntacticSemiformula ℒₒᵣ (0+m))⌝ : ℕ) =
      ⌜(Rew.fixitr 0 χ.fvSup ▹ χ : SyntacticSemiformula ℒₒᵣ (0+χ.fvSup))⌝ := by
    have heq : (Rew.fixitr 0 m ▹ χ : SyntacticSemiformula ℒₒᵣ (0+m)) =
        Rew.castLE (by omega : 0+χ.fvSup ≤ 0+m) ▹ (Rew.fixitr 0 χ.fvSup ▹ χ) := by
      conv_rhs => rw [← TransitiveRewriting.comp_app]
      apply Semiformula.rew_eq_of_funEqOn₀
      intro x hx
      have hsmall := Semiformula.lt_fvSup_of_fvar? hx
      simp [Rew.comp_app, Rew.fixitr_fvar, hsmall, show x < m by omega]
    rw [heq, quote_formula_castLE]
  have hm : m = χ.fvSup := by rw [← hbv, ← h0, h1, exact_bv_fixitr]
  unfold Semiformula.univCl'
  change allPrefix (⌜β⌝ : ℕ) m =
    (⌜∀* (Rew.fixitr 0 χ.fvSup ▹ χ : SyntacticSemiformula ℒₒᵣ (0+χ.fvSup))⌝ : ℕ)
  rw [← allPrefix_quote (M := ℕ), natCast_nat, ← h1, h0]
  exact congrArg (allPrefix (⌜β⌝ : ℕ)) (hm.trans (zero_add _).symm)

end PropSnd.Hilbert.PAInductionRecognizer
