import NativeBoolean

/-! Every bounded formula in the expansion by the predicate is absolute
between each stage and the union. No initiality assumption is used. -/
namespace BooleanTruth
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open InductionUnion TruthLib.Arithmetic.LocalCoding
open TruthLib.Arithmetic.PredicateLanguage TruthLib.Arithmetic.BoundedPredicate
open ATPortableBounded

variable {A B : Type} [ORingStructure A] [ORingStructure B]
    [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔] {f : A ↪ₛ[ℒₒᵣ] B}
    (el : IsElementary (fun {_} _ => True) f)

include el in
omit [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem eval {k : ℕ} (φ : ArithmeticSemisentence k) (w : Fin k → A) :
    (B ⊧/(f ∘ w) φ) ↔ (A ⊧/w φ) := by
  simpa [FirstOrder.Semiformula.Evalb] using el (φ:=Rewriting.emb φ) trivial w (fun _ => 0)

include el in
omit [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem plus (a b : A) : f (a+b) = f a + f b := by
  have e := (eval el (“x y z. z = x + y” : ArithmeticSemisentence 3) ![a,b,a+b]).mpr (by simp)
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using e

include el in
omit [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem order (a b : A) : f a < f b ↔ a < b := by
  simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using
    eval el (“x y. x < y” : ArithmeticSemisentence 2) ![a,b]

include el in
omit [A↓[ℒₒᵣ] ⊧* 𝗣𝗔] [B↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem term_map {n : ℕ} (t : ATPortableBounded.Term n) (a : A) :
    f (t.val (fun _ => a)) = t.val (fun _ => f a) := by
  induction t with
  | var => rfl
  | zero =>
    have e := (eval el (“x. x = 0” : ArithmeticSemisentence 1) ![0]).mpr (by simp)
    simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons'',ATPortableBounded.Term.val] using e
  | one =>
    have e := (eval el (“x. x = 1” : ArithmeticSemisentence 1) ![1]).mpr (by simp)
    simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons'',ATPortableBounded.Term.val] using e
  | add _ _ h k => simp only [ATPortableBounded.Term.val, plus el, h,k]
  | mul _ _ h k =>
    have mul (x y : A) : f (x*y) = f x * f y := by
      have e := (eval el (“x y z. z = x * y” : ArithmeticSemisentence 3)
        ![x,y,x*y]).mpr (by simp)
      simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using e
    simp only [ATPortableBounded.Term.val, mul,h,k]

include el in
private theorem old_bound {n : ℕ} (p : PredFormula n) (a : A) :
    ∃ r : A, ∀ T U : B → Prop, (∀ x < f r, T x ↔ U x) →
      ∀ e : Fin n → B, (∀ i, e i ≤ f a) → (p.holds T e ↔ p.holds U e) := by
  induction p generalizing a with
  | eq _ _ | less _ _ => exact ⟨0,fun _ _ _ _ _ => Iff.rfl⟩
  | pred t =>
    refine ⟨t.val (fun _ => a) + 1,?_⟩
    intro T U h e he
    have hr := (order el _ _).mpr (lt_add_one (t.val (fun _ => a)))
    rw [term_map el t a] at hr
    exact h _ ((term_uniform_bound t _ _ he).trans_lt hr)
  | neg p ih =>
    obtain ⟨r,hr⟩ := ih a
    exact ⟨r,fun T U h e he => not_congr (hr T U h e he)⟩
  | conj p q ih ih' =>
    obtain ⟨r,hr⟩ := ih a
    obtain ⟨s,hs⟩ := ih' a
    refine ⟨r+s,?_⟩
    intro T U h e he
    rw [plus el] at h
    exact and_congr (hr T U (fun x hx => h x (hx.trans_le le_self_add)) e he)
      (hs T U (fun x hx => h x (hx.trans_le le_add_self)) e he)
  | exLt t p ih =>
    obtain ⟨r,hr⟩ := ih (a + t.val (fun _ => a))
    rw [plus el,term_map el] at hr
    refine ⟨r,?_⟩
    intro T U h e he
    simp only [PredFormula.holds]
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    apply hr T U h
    intro i
    cases i using Fin.cases with
    | zero => exact (hx.le.trans (term_uniform_bound t _ _ he)).trans le_add_self
    | succ j => exact (he j).trans le_self_add


/- An elementary arithmetic embedding is bounded elementary for the
expanded predicate if every old interval has a persistent old table. -/
include el in
theorem bounded_of_persistent (T : B → Prop)
    (tab : ∀ r : A, ∃ d : A, ∀ x < f r, x ∈ f d ↔ T x)
    {n : ℕ} {φ : Semiformula (Expanded 1) ℕ n}
    (hφ : ℬ[<, Expanded 1].Closure φ) (b : Fin n → A) (a : ℕ → A) :
    φ.Eval (s := expansion T) (f ∘ b) (f ∘ a) ↔
    φ.Eval (s := expansion (T ∘ f)) b a := by
  obtain ⟨p,hp⟩ := of_native hφ
  let w := Fin.append b (fun i : Fin φ.fvSup => a i.val)
  obtain ⟨l,hl⟩ := finite_tuple_bound w
  obtain ⟨r,hr⟩ := old_bound el p l
  obtain ⟨s,hs⟩ := query_bound p l
  obtain ⟨d,hd⟩ := tab (r+s)
  have Z (i : A) : f i ∈ f d ↔ i ∈ d := by
    simpa [FirstOrder.Semiformula.Evalb,Matrix.comp_vecCons''] using eval el bitDef.val ![i,d]
  have small := hs (fun i => i ∈ d) (T ∘ f) (fun x hx =>
    (Z x).symm.trans (hd (f x) ((order el _ _).mpr (hx.trans_le le_add_self)))) w hl
  have hw : ∀ i, (f ∘ w) i ≤ f l := by
    intro i
    exact le_of_not_gt fun h => not_lt_of_ge (hl i) ((order el _ _).mp h)
  have large := hr (fun i => i ∈ f d) T (fun x hx =>
    hd x (hx.trans_le (by rw [plus el]; exact le_self_add))) (f ∘ w) hw
  have hw' : f ∘ w = Fin.append (f ∘ b) (fun i : Fin φ.fvSup => (f ∘ a) i.val) := by
    funext i
    cases i using Fin.addCases <;> simp [w]
  rw [hw',hp,hp] at large
  unfold w at small
  rw [hp,hp] at small
  obtain ⟨ψ,_,he⟩ := arithmetic_bit_replacement hφ
  refine large.symm.trans ((he B (f d) _ _).trans (Iff.trans ?_
    ((he A d b a).symm.trans small)))
  have upd : Function.update (f ∘ a) φ.fvSup (f d) =
      f ∘ Function.update a φ.fvSup d := by
    funext i
    by_cases h : i = φ.fvSup <;> simp [h]
  rw [upd]
  exact el (φ:=ψ) trivial b (Function.update a φ.fvSup d)

variable {D : ℕ → Type} [∀ i, ORingStructure (D i)] [∀ i, (D i)↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (j : ∀ i, D i ↪ₛ[ℒₒᵣ] B)
    (elementary : ∀ i, IsElementary (fun {_} _ => True) (j i))
    (inc : ∀ {m n}, m ≤ n → ∀ a, ∃ z, j n z = j m a)
    (ex : ∀ x : B, ∃ n a, j n a = x)
    (T : B → Prop) (cl : ∀ n, Native.Truth (T ∘ j n))
    (ht : ∀ n, InductiveAt (T ∘ j n))

include elementary inc ex cl ht in
theorem Native.bounded_elementary (k : ℕ)
    {n : ℕ} {φ : Semiformula (Expanded 1) ℕ n}
    (hφ : ℬ[<, Expanded 1].Closure φ) (b : Fin n → D k) (a : ℕ → D k) :
    φ.Eval (s := expansion T) (j k ∘ b) (j k ∘ a) ↔
    φ.Eval (s := expansion (T ∘ j k)) b a := by
  apply bounded_of_persistent (elementary k) T _ hφ
  intro r
  obtain ⟨_,⟨d,rfl⟩,h⟩ := (stages j elementary inc ex T).mpr ht k (j k r) ⟨r,rfl⟩
  exact ⟨d, Native.persistence j elementary inc ex T cl ht k ⟨r,rfl⟩ ⟨d,rfl⟩ h⟩

end BooleanTruth

#check BooleanTruth.Native.bounded_elementary
#print axioms BooleanTruth.bounded_of_persistent
#print axioms BooleanTruth.Native.bounded_elementary
