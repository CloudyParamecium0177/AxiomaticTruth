import InductionUnion
import Foundation.FirstOrder.Arithmetic.HFS.PRF

/-!
An arithmetic test for a whole truth table. The primitive recursive
scheme is a parameter so distinct codings of syntax can use the result.
-/

namespace BooleanTruth
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open TruthLib.Arithmetic.LocalCoding InductionUnion
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem bound (g : M → M) (hg : 𝚺ᴬ₁-Function₁ g) (b : M) :
    ∃ z, ∀ i < b, g i < z := by
  induction b using ISigma1.sigma1_succ_induction
  · definability
  case zero => exact ⟨0, by simp⟩
  case succ b ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨z + (g b + 1),?_⟩
    intro i hi
    rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi : i ≤ b) with h|rfl
    · exact lt_of_lt_of_le (hz i h) le_self_add
    · exact lt_of_lt_of_le (by simp : g i < g i + 1) le_add_self

theorem test_exact {T : M → Prop} (h : InductiveAt T)
    (d : M) (g : M → M) (hg : 𝚺ᴬ₁-Function₁ g)
    (hz : T (g 0))
    (hs : ∀ i, T (g (i+1)) ↔ T (g i) ∧ (i ∈ d ↔ T i))
    (b : M) : T (g b) ↔ ∀ i < b, (i ∈ d ↔ T i) := by
  have ht := (coded_iff_native_induction T).mpr h
  obtain ⟨z,hz'⟩ := bound g hg (b+1)
  obtain ⟨u,hu⟩ := ht z
  obtain ⟨v,hv⟩ := ht b
  have H (i : M) (hi : i ≤ b) : g i ∈ u ↔ T (g i) :=
    hu _ (hz' _ (le_iff_lt_succ.mp hi))
  have step (i : M) (hi : i < b) :
      g (i+1) ∈ u ↔ g i ∈ u ∧ (i ∈ d ↔ i ∈ v) := by
    rw [H _ (lt_iff_succ_le.mp hi), H _ (le_of_lt hi), hv i hi, hs]
  have aux (j : M) : j ≤ b → (g j ∈ u ↔ ∀ i < j, (i ∈ d ↔ i ∈ v)) := by
    induction j using ISigma1.sigma1_succ_induction
    · clear step H hv hu hs hz ht h T
      definability
    case zero => exact fun _ => iff_of_true ((H 0 (by simp)).mpr hz) (by simp)
    case succ j ih =>
      intro hj
      have h' : j < b := lt_iff_succ_le.mpr hj
      rw [step j h', ih (le_of_lt h')]
      constructor
      · rintro ⟨a,c⟩ i hi
        rcases lt_or_eq_of_le (lt_succ_iff_le.mp hi : i ≤ j) with h0|rfl
        · exact a i h0
        · exact c
      · intro h0
        exact ⟨fun i hi => h0 i (le_iff_lt_succ.mp (le_of_lt hi)),h0 j (by simp)⟩
  rw [← H b le_rfl,aux b le_rfl]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [hv i hi]

variable {p : PR.Blueprint 1}
noncomputable def test (c : PR.Construction M p) (b d : M) := c.result ![d] b

theorem test_defined (c : PR.Construction M p) (z b d : M) :
    (M ⊧/![z,b,d] p.resultDef.val) ↔ z = test c b d := by
  simp [test, c.result_defined_iff, Matrix.constant_eq_singleton]

instance test_definable (c : PR.Construction M p) :
    𝚺ᴬ₁-Function₂ (test c) := by
  have hd : 𝚺ᴬ₁-Function₂ (test c) via p.resultDef :=
    .mk fun v => by
      simp [test,c.result_defined_iff, Matrix.constant_eq_singleton]
  exact hd.to_definable


/-- Syntax parameters for a typed Boolean interpretation. The last three
fields specify just the rows of the syntax recursion, including its action
on a nonsentence. There is no semantic condition on an iterated conjunction. -/
structure Clauses (c : PR.Construction M p) (T : M → Prop) where
  sent : M → Prop
  definable : 𝚺ᴬ₁-Predicate sent
  neg : M → M
  conj : M → M → M
  unit : M
  typed : ∀ i, T i → sent i
  top : T unit
  negSent : ∀ i, sent i → sent (neg i)
  conjSent : ∀ u v, sent u → sent v → sent (conj u v)
  negTrue : ∀ i, sent i → (T (neg i) ↔ ¬ T i)
  conjTrue : ∀ u v, sent u → sent v → (T (conj u v) ↔ T u ∧ T v)
  zero : ∀ d, c.zero ![d] = unit
  positive : ∀ d i r, i ∈ d →
    c.succ ![d] i r = conj r (@ite M (sent i) (Classical.propDecidable _) i (neg unit))
  negative : ∀ d i r, i ∉ d →
    c.succ ![d] i r = conj r (@ite M (sent i) (Classical.propDecidable _) (neg i) unit)

theorem table_test (c : PR.Construction M p) (T : M → Prop)
    (cl : Clauses c T) (ht : InductiveAt T) (b d : M) :
    T (test c b d) ↔ ∀ i < b, (i ∈ d ↔ T i) := by
  classical
  have hs : cl.sent cl.unit := cl.typed _ cl.top
  have first : test c 0 d = cl.unit := by simp [test,cl.zero]
  have legal (j : M) : cl.sent (test c j d) := by
    induction j using ISigma1.sigma1_succ_induction
    · have := cl.definable
      definability
    case zero => exact first.symm ▸ hs
    case succ i ih =>
      change cl.sent (c.result ![d] (i+1))
      rw [PR.Construction.result_succ]
      by_cases hi : i ∈ d
      · rw [cl.positive _ _ _ hi]
        apply cl.conjSent _ _ ih
        split
        · assumption
        · exact cl.negSent _ hs
      · rw [cl.negative _ _ _ hi]
        apply cl.conjSent _ _ ih
        split
        · exact cl.negSent _ ‹_›
        · exact hs
  refine test_exact ht d (fun i => test c i d) (by definability)
    (by simpa only [first] using cl.top) ?_ b
  intro i
  change T (c.result ![d] (i+1)) ↔ _
  rw [PR.Construction.result_succ, show c.result ![d] i = test c i d from rfl]
  by_cases hi : i ∈ d
  · rw [cl.positive _ _ _ hi]
    by_cases h : cl.sent i
    · rw [ite_eq_left h, cl.conjTrue _ _ (legal i) h]
      simp only [hi,true_iff,test]
    · rw [ite_eq_right h,cl.conjTrue _ _ (legal i) (cl.negSent _ hs),cl.negTrue _ hs]
      simp [hi,cl.top,show ¬ T i from mt (cl.typed i) h]
  · rw [cl.negative _ _ _ hi]
    by_cases h : cl.sent i
    · rw [ite_eq_left h,cl.conjTrue _ _ (legal i) (cl.negSent _ h),cl.negTrue _ h]
      simp [hi,test]
    · rw [ite_eq_right h,cl.conjTrue _ _ (legal i) hs]
      simp [hi,cl.top,show ¬ T i from mt (cl.typed i) h,test]

variable {B : Type} [ORingStructure B] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔]
private theorem transport (f : M ↪ₛ[ℒₒᵣ] B)
    (el : IsElementary (fun {_} _ => True) f)
    (c : PR.Construction M p) (v : PR.Construction B p) (b d : M) :
    f (test c b d) = test v (f b) (f d) := by
  apply (test_defined v _ _ _).mp
  have h : (B ⊧/(f ∘ ![test c b d,b,d]) p.resultDef.val) ↔
      (M ⊧/![test c b d,b,d] p.resultDef.val) := by
    simpa [FirstOrder.Semiformula.Evalb] using
      el (φ:=Rewriting.emb p.resultDef.val) trivial ![test c b d,b,d] (fun _ => 0)
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using
    h.mpr ((test_defined c _ _ _).mpr rfl)


private theorem in_image (f : M ↪ₛ[ℒₒᵣ] B)
    (el : IsElementary (fun {_} _ => True) f)
    (c : PR.Construction M p) (v : PR.Construction B p)
    (T : B → Prop) (cl : Clauses c (T ∘ f)) (ht : InductiveAt (T ∘ f))
    {b d : B} (hb : ∃ i, f i = b) (hd : ∃ i, f i = d) :
    T (test v b d) ↔ ∀ x, (∃ i, f i = x) → x < b → (x ∈ d ↔ T x) := by
  obtain ⟨a,rfl⟩ := hb
  obtain ⟨e,rfl⟩ := hd
  have transfer (φ : ArithmeticSemisentence 2) (x y : M) :
      (B ⊧/(f ∘ ![x,y]) φ) ↔ (M ⊧/![x,y] φ) := by
    simpa [FirstOrder.Semiformula.Evalb] using
      el (φ:=Rewriting.emb φ) trivial ![x,y] (fun _ => 0)
  have bit (x : M) : f x ∈ f e ↔ x ∈ e := by
    simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using transfer bitDef.val x e
  have less (x : M) : f x < f a ↔ x < a := by
    simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using
      transfer (“x b. x < b” : ArithmeticSemisentence 2) x a
  rw [← transport f el c v]
  refine (table_test c (T ∘ f) cl ht a e).trans ?_
  constructor
  · rintro h _ ⟨i,rfl⟩ hi
    exact (bit i).trans (h i ((less i).mp hi))
  · intro h i hi
    exact (bit i).symm.trans (h _ ⟨i,rfl⟩ ((less i).mpr hi))

variable {D : ℕ → Type} [∀ i, ORingStructure (D i)] [∀ i, (D i)↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (j : ∀ i, D i ↪ₛ[ℒₒᵣ] B)
    (el : ∀ i, IsElementary (fun {_} _ => True) (j i))
    (inc : ∀ {m n}, m ≤ n → ∀ a, ∃ z, j n z = j m a)
    (ex : ∀ x : B, ∃ n a, j n a = x)
    (v : PR.Construction B p) (c : ∀ n, PR.Construction (D n) p)
    (T : B → Prop) (cl : ∀ n, Clauses (c n) (T ∘ j n))
    (ht : ∀ n, InductiveAt (T ∘ j n))

include el inc ex v cl ht in
theorem persistence (n : ℕ) {b d : B}
    (hb : ∃ a, j n a = b) (hd : ∃ a, j n a = d)
    (h : ∀ x, (∃ a, j n a = x) → x < b → (x ∈ d ↔ T x)) :
    ∀ x < b, x ∈ d ↔ T x := by
  have Q := (in_image _ (el n) _ v _ (cl n) (ht n) hb hd).mpr h
  intro x hx
  obtain ⟨m,a,ha⟩ := ex x
  let k := max m n
  let s := images j el inc ex
  exact (in_image _ (el k) _ v _ (cl k) (ht k)
    (s.mono (Nat.le_max_right m n) hb) (s.mono (Nat.le_max_right m n) hd)).mp
    Q x (s.mono (Nat.le_max_left m n) ⟨a,ha⟩) hx

include el inc ex v cl ht in
theorem induction_union : InductiveAt T := by
  apply (coded_iff_native_induction T).mp
  intro b
  obtain ⟨n,a,ha⟩ := ex b
  obtain ⟨d,hd,h⟩ := (stages j el inc ex T).mpr ht n b ⟨a,ha⟩
  exact ⟨d,persistence j el inc ex v c T cl ht n ⟨a,ha⟩ hd h⟩

end BooleanTruth

#check BooleanTruth.induction_union
#print axioms BooleanTruth.table_test
#print axioms BooleanTruth.persistence
#print axioms BooleanTruth.induction_union
