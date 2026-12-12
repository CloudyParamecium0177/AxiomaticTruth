module
public import Foundation.FirstOrder.Arithmetic.Collection.Basic
public import Foundation.FirstOrder.Tarski.Elementary
@[expose] public section

namespace TruthLib.NonprimeSkolem
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

def box : (n : ℕ) → {k : ℕ} → ArithmeticSemiformula ξ (k+n+1) → ArithmeticSemiformula ξ (k+1)
  | 0, _, φ => φ
  | n+1, k, φ => box n (φ.ballLT (#(Fin.last (k+n))))

variable {M : Type*} [ORingStructure M]

def prepend : (n : ℕ) → (Fin n → M) → (Fin (k+1) → M) → Fin (k+n+1) → M
  | 0, _, e => e
  | n+1, v, e => v 0 :> prepend n (v ·.succ) e

omit [ORingStructure M] in
@[simp] theorem prepend_last {n k : ℕ} (v : Fin n → M) (e : Fin (k+1) → M) :
    prepend n v e (Fin.last (k+n)) = e (Fin.last k) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (v ·.succ)

theorem box_eval {n k : ℕ} (φ : ArithmeticSemiformula ξ (k+n+1))
    (f : ξ → M) (e : Fin (k+1) → M) :
    (box n φ).Eval e f ↔ ∀ v : Fin n → M,
      (∀ i, v i < e (Fin.last k)) → φ.Eval (prepend n v e) f := by
  induction n with
  | zero => simp [box, prepend]
  | succ n ih =>
    rw [box, ih]
    simp only [Semiformula.eval_ballLT, Semiterm.val_bvar, prepend_last]
    constructor
    · intro h v hv
      exact h (v ·.succ) (fun i => hv i.succ) (v 0) (hv 0)
    · intro h v hv a ha
      apply h (a :> v)
      intro i
      cases i using Fin.cases
      · exact ha
      · exact hv _

/-- Unrestricted arithmetic collection in every PA model. The numerical
bound and all arguments are internal; the parameter assignment is external. -/
theorem pa_collect [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (φ : ArithmeticSemiformula ℕ 2) (f : ℕ → M) (a : M)
    (h : ∀ x < a, ∃ y, φ.Eval ![x,y] f) :
    ∃ b, ∀ x < a, ∃ y < b, φ.Eval ![x,y] f := by
  have : M↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (fun _ => True) := models_of_subtheory ‹M↓[ℒₒᵣ] ⊧* 𝗣𝗔›
  suffices key : ∀ d : M, d ≤ a → ∃ b, ∀ x < d, ∃ y < b, φ.Eval ![x,y] f from key a le_rfl
  refine InductionScheme.succ_induction (C := fun _ => True) ?_ ?_ ?_
  ·
    let φ' : ArithmeticSemiformula ℕ 2 := (Rew.rewriteMap Nat.succ) ▹ φ
    let ψ' : ArithmeticSemiformula ℕ 1 :=
      “d. d ≤ &0 → ∃ b, ∀ x < d, ∃ y < b, !φ' x y”
    exact ⟨fun j => Nat.casesOn j a f, ψ', trivial, fun d => by
      simp [ψ', φ', Semiformula.eval_rewriteMap]⟩
  · intro _
    exact ⟨0, by simp⟩
  · intro d ih hda
    obtain ⟨b, hb⟩ := ih ((le_of_lt (lt_add_one d)).trans hda)
    obtain ⟨y, hy⟩ := h d ((lt_add_one d).trans_le hda)
    refine ⟨max b (y+1), fun x hx => ?_⟩
    rcases le_iff_lt_or_eq.mp (Arithmetic.lt_succ_iff_le.mp hx) with hl | rfl
    · obtain ⟨z,hz,hφ⟩ := hb x hl
      exact ⟨z,hz.trans_le (le_max_left _ _),hφ⟩
    · exact ⟨y,(lt_add_one y).trans_le (le_max_right _ _),hy⟩

omit [ORingStructure M] in
theorem prepend_snoc {n k : ℕ} (v : Fin n → M) (x : M) (e : Fin (k+1) → M) :
    prepend (n+1) (Fin.snoc v x) e = prepend n v (x :> e) ∘ Fin.cast (by omega) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    cases i using Fin.cases with
    | zero => simp [prepend]
    | succ i =>
      have hTail : (fun j : Fin (n+1) => (Fin.snoc v x : Fin (n+2) → M) j.succ) = (Fin.snoc (fun q : Fin n => v q.succ) x : Fin (n+1) → M) := by
        funext j
        refine Fin.lastCases ?_ (fun q => ?_) j
        · simp
        · simp only [Fin.snoc_castSucc]
          calc
            (Fin.snoc v x : Fin (n+2) → M) q.castSucc.succ =
                (Fin.snoc v x : Fin (n+2) → M) q.succ.castSucc := congrArg _ (Fin.ext rfl)
            _ = v q.succ := @Fin.snoc_castSucc (n+1) (fun _ => M) x v q.succ
      change prepend (n+1) (fun j : Fin (n+1) => (Fin.snoc v x : Fin (n+2) → M) j.succ) e i =
        prepend n (v ·.succ) (x :> e) (Fin.cast (by omega) i)
      rw [hTail]
      exact congrFun (ih (v ·.succ)) i

omit [ORingStructure M] in
theorem prepend_cons {n k : ℕ} (v : Fin n → M) (x : M) (e : Fin (k+1) → M) :
    prepend (n+1) (x :> v) e = x :> prepend n v e := rfl

private def withParameter {n : ℕ} (φ : ArithmeticSemiformula ℕ (1+(n+1)+1)) :
    ArithmeticSemiformula ℕ (1+n+1) :=
  ((Rew.rewriteMap Nat.succ) ▹ φ) ⇜
    (prepend n (fun i : Fin n => #⟨i.val, by omega⟩)
      ![&0, #⟨n, by omega⟩, #⟨n+1, by omega⟩] ∘ Fin.cast (by omega))

private theorem val_prepend {n k l : ℕ} {ξ : Type*}
    (v : Fin n → ArithmeticSemiterm ξ l) (e : Fin (k+1) → ArithmeticSemiterm ξ l)
    (bv : Fin l → M) (fv : ξ → M) :
    (fun i => Semiterm.val bv fv (prepend n v e i)) =
      prepend n (fun i => Semiterm.val bv fv (v i)) (fun i => Semiterm.val bv fv (e i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prepend]
    funext i
    cases i using Fin.cases
    · rfl
    · exact congrFun (ih (v ·.succ)) _

omit [ORingStructure M] in
private theorem prepend_front {n k : ℕ} (v : Fin n → M) (e : Fin (k+1) → M) (i : Fin n) :
    prepend n v e ⟨i.val, by omega⟩ = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases
    · rfl
    · exact ih (v ·.succ) _

omit [ORingStructure M] in
private theorem prepend_tail {n k : ℕ} (v : Fin n → M) (e : Fin (k+1) → M) (i : Fin (k+1)) :
    prepend n v e ⟨n+i.val, by omega⟩ = e i := by
  induction n with
  | zero => simp [prepend]
  | succ n ih =>
    have he : (⟨n+1+i.val, by omega⟩ : Fin (k+(n+1)+1)) =
        (⟨n+i.val, by omega⟩ : Fin (k+n+1)).succ := by ext; simp; omega
    rw [he]
    exact ih (v ·.succ)

private theorem eval_withParameter {n : ℕ} (φ : ArithmeticSemiformula ℕ (1+(n+1)+1))
    (f : ℕ → M) (v : Fin n → M) (x m b : M) :
    (withParameter φ).Eval (prepend n v ![m,b]) (fun j => Nat.casesOn j x f) ↔
      φ.Eval (prepend n v ![x,m,b] ∘ Fin.cast (by omega)) f := by
  simp only [withParameter, Semiformula.eval_substs, Semiformula.eval_rewriteMap]
  have he : (fun i : Fin (1+(n+1)+1) => Semiterm.val (prepend n v ![m,b])
        (fun j => Nat.casesOn j x f)
        ((prepend n (fun i : Fin n => (#⟨i.val, by omega⟩ : ArithmeticSemiterm ℕ (1+n+1)))
          (![&0,#⟨n,by omega⟩,#⟨n+1,by omega⟩] : Fin 3 → ArithmeticSemiterm ℕ (1+n+1)) ∘ Fin.cast (by omega)) i)) =
        (prepend n v ![x,m,b] ∘ Fin.cast (by omega)) := by
    simp only [Function.comp_apply]
    have hx := val_prepend (fun i : Fin n => (#⟨i.val, by omega⟩ : ArithmeticSemiterm ℕ (1+n+1)))
      (![&0,#⟨n,by omega⟩,#⟨n+1,by omega⟩] : Fin 3 → ArithmeticSemiterm ℕ (1+n+1)) (prepend n v ![m,b]) (fun j => Nat.casesOn j x f)
    funext i
    rw [congrFun hx (Fin.cast (by omega) i)]
    congr 1
    · funext j; exact prepend_front v ![m,b] j
    · funext j
      match j with
      | ⟨0,_⟩ => rfl
      | ⟨1,_⟩ => exact prepend_tail v ![m,b] 0
      | ⟨2,_⟩ => exact prepend_tail v ![m,b] 1
  simp only [Function.comp_def] at he ⊢
  rw [he]

/-- PA bounds the output of any total monotone arithmetic relation on an
internal box of standard dimension. The controlling bound is the last slot;
the proposed output bound is the next-to-last slot. -/
theorem pa_box_collect [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : ℕ}
    (φ : ArithmeticSemiformula ℕ (1+n+1)) (f : ℕ → M) (b : M)
    (h : ∀ v : Fin n → M, (∀ i, v i < b) →
      ∃ m, φ.Eval (prepend n v ![m,b]) f)
    (mono : ∀ (v : Fin n → M) (m m' : M), m ≤ m' →
      φ.Eval (prepend n v ![m,b]) f → φ.Eval (prepend n v ![m',b]) f) :
    ∃ m, (box n φ).Eval ![m,b] f := by
  induction n generalizing f with
  | zero =>
    obtain ⟨m, hm⟩ := h ![] (fun i => Fin.elim0 i)
    exact ⟨m, hm⟩
  | succ n ih =>
    let φ₃ : ArithmeticSemiformula ℕ (2+n+1) := φ ⇜ (fun i => #(Fin.cast (by omega) i))
    have hφ₃ (e : Fin (2+n+1) → M) :
        φ₃.Eval e f ↔ φ.Eval (e ∘ Fin.cast (by omega)) f := by
      simp [φ₃, Function.comp_def]
    let ψ : ArithmeticSemiformula ℕ 3 := box n φ₃
    let θ : ArithmeticSemiformula ℕ 2 :=
      ((Rew.rewriteMap Nat.succ) ▹ ψ) ⇜ ![#0, #1, &0]
    have hθ (x m : M) : θ.Eval ![x,m] (fun j => Nat.casesOn j b f) ↔
        ψ.Eval ![x,m,b] f := by
      simp [θ, Semiformula.eval_rewriteMap]
    have hx (x : M) (hxb : x < b) : ∃ m, ψ.Eval ![x,m,b] f := by
      obtain ⟨m, hm⟩ := ih (withParameter φ) (fun j => Nat.casesOn j x f)
        (fun v hv => by
          obtain ⟨m, hm⟩ := h (Fin.snoc v x) (by
            intro i; refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa using hxb
            · simpa using hv j)
          exact ⟨m, (eval_withParameter φ f v x m b).mpr (by
            simpa only [prepend_snoc] using hm)⟩)
        (fun v m m' hle hv => (eval_withParameter φ f v x m' b).mpr (by
          simpa only [prepend_snoc] using
            mono (Fin.snoc v x) m m' hle (by
              simpa only [prepend_snoc] using (eval_withParameter φ f v x m b).mp hv)))
      refine ⟨m, (box_eval φ₃ f ![x,m,b]).mpr ?_⟩
      intro v hv
      apply (hφ₃ _).mpr
      exact (eval_withParameter φ f v x m b).mp ((box_eval _ _ _).mp hm v hv)
    obtain ⟨c, hc⟩ := pa_collect θ (fun j => Nat.casesOn j b f) b (fun x hb => by
      obtain ⟨m, hm⟩ := hx x hb
      exact ⟨m, (hθ x m).mpr hm⟩)
    refine ⟨c, (box_eval φ f ![c,b]).mpr ?_⟩
    intro v hv
    let x := v (Fin.last n)
    let w := fun i : Fin n => v i.castSucc
    have hv' : Fin.snoc w x = v := by
      funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [w,x]
    obtain ⟨m, hm, hml⟩ := hc x (hv _)
    have hh := (box_eval φ₃ f ![x,m,b]).mp ((hθ x m).mp hml) w (fun i => hv _)
    apply mono v m c hm.le
    rw [← hv', prepend_snoc]
    exact (hφ₃ _).mp hh

end TruthLib.NonprimeSkolem
