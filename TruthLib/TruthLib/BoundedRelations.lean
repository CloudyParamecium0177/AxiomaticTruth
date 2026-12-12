import TruthLib.BoundedArithmetic

/-!
# Bounded relational expansions of PA

A standard formula may use any collection of external relation symbols, of arbitrary
standard arities. Each *symbol* has its own internal bound, not required to be
definable; the interpretation can be an arbitrary subset of the corresponding box.
A quantifier is evaluated by coding the arithmetic image of its fibres, **not** by
coding the external predicate. Parameters are arbitrary model elements.
-/

namespace TruthLib.DefinableElements
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

namespace BoundedRelations

/-- No new function symbols. -/
abbrev relational (R : ℕ → Type) : Language := ⟨fun _ => Empty, R⟩

variable {R : ℕ → Type} {ξ : Type*} {n k : ℕ}

private noncomputable def tuple : {k : ℕ} → (Fin k → M) → M
  | 0, _ => 0
  | _+1, v => ⟪v 0, tuple (fun i => v i.succ)⟫

private noncomputable def read : {k : ℕ} → M → (Fin k → M)
  | 0, _ => ![]
  | _+1, a => π₁ a :> read (π₂ a)

private theorem read_cons (y e : M) :
    read (k := k+1) ⟪y,e⟫ = y :> read e := by
  simp only [read, pi₁_pair, pi₂_pair]

private theorem read_tuple (v : Fin k → M) : read (tuple v) = v := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    rw [tuple, read_cons, ih]
    funext i
    cases i using Fin.cases <;> rfl

private theorem read_def (i : Fin k) :
    Language.DefinableFunction₁ ℒₒᵣ (fun a : M => read a i) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      change Language.DefinableFunction₁ ℒₒᵣ (fun a : M => π₁ a)
      definability
    | succ i =>
      let g (a : M) := read a i
      have : Language.DefinableFunction₁ ℒₒᵣ g := ih i
      exact Language.DefinableFunction₁.comp (L := ℒₒᵣ) (F := g)
        (f := fun a : Fin 1 → M => π₂ (a 0)) (by definability)

private theorem tuple_def (t : Fin k → M → M)
    (ht : ∀ i, Language.DefinableFunction₁ ℒₒᵣ (t i)) :
    Language.DefinableFunction₁ ℒₒᵣ (fun e => tuple (fun i => t i e)) := by
  induction k with
  | zero =>
    change Language.DefinableFunction₁ ℒₒᵣ (fun _ : M => (0 : M))
    definability
  | succ k ih =>
    have h₀ := ht 0
    have h₁ := ih (fun i => t i.succ) (fun i => ht i.succ)
    change Language.DefinableFunction₁ ℒₒᵣ
      (fun e => ⟪t 0 e, tuple (fun i : Fin k => t i.succ e)⟫)
    definability

private theorem tuple_bound (c : M) (k : ℕ) :
    ∃ b : M, ∀ v : Fin k → M, (∀ i, v i < c) → tuple v < b := by
  induction k with
  | zero => exact ⟨1, fun _ _ => Arithmetic.zero_lt_one⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨⟪c,b⟫, fun v hv => pair_lt_pair (hv 0) (hb (fun i => v i.succ) (fun i => hv i.succ))⟩

private theorem boundedRelation {A : (Fin k → M) → Prop} {c : M}
    (hb : ∀ v, A v → ∀ i, v i < c)
    (t : Fin k → M → M) (ht : ∀ i, Language.DefinableFunction₁ ℒₒᵣ (t i)) :
    Factors (fun e => A (fun i => t i e)) := by
  let P (z : M) := ∃ v, A v ∧ tuple v = z
  obtain ⟨b, h⟩ := tuple_bound c k
  have hp : ∀ z, P z → z < b := by
    rintro _ ⟨v, hv, rfl⟩
    exact h _ (hb _ hv)
  have := tuple_def t ht
  apply (Factors.boundedAtom hp (fun e => tuple (fun i => t i e))).congr
  intro e
  constructor
  · rintro ⟨v,hv,eq⟩
    have heq := congrArg (read (k := k)) eq
    rw [read_tuple, read_tuple] at heq
    exact heq ▸ hv
  · exact fun hA => ⟨_,hA,rfl⟩

variable (A : Tarski.Structure (relational R) M)

abbrev expand : Tarski.Structure ((ℒₒᵣ).add (relational R)) M :=
  let _ := A
  Tarski.Structure.add ℒₒᵣ (relational R) M

private noncomputable def term (p : ξ → M)
    (t : Semiterm ((ℒₒᵣ).add (relational R)) ξ n) (e : M) : M :=
  t.val (s := expand A) (read e) p

private theorem term_def (p : ξ → M) (t : Semiterm ((ℒₒᵣ).add (relational R)) ξ n) :
    Language.DefinableFunction₁ ℒₒᵣ (term A p t) := by
  induction t with
  | bvar i => exact read_def i
  | fvar x =>
    change Language.DefinableFunction₁ ℒₒᵣ (fun _ : M => p x)
    definability
  | func f v ih =>
    cases f with
    | inr a => exact a.elim
    | inl f =>
      cases f with
      | zero => change Language.DefinableFunction₁ ℒₒᵣ (fun _ : M => (0 : M)); definability
      | one => change Language.DefinableFunction₁ ℒₒᵣ (fun _ : M => (1 : M)); definability
      | add =>
        change Language.DefinableFunction₁ ℒₒᵣ (fun e => term A p (v 0) e + term A p (v 1) e)
        have h₀ := ih 0; have h₁ := ih 1; definability
      | mul =>
        change Language.DefinableFunction₁ ℒₒᵣ (fun e => term A p (v 0) e * term A p (v 1) e)
        have h₀ := ih 0; have h₁ := ih 1; definability

/-- The bounds are allowed to vary from one symbol to another. -/
def Bounded : Prop :=
  ∀ (k : ℕ) (r : R k), ∃ c : M, ∀ v, A.rel r v → ∀ i, v i < c

private theorem rel_factors (hb : Bounded A) (p : ξ → M)
    (r : ((ℒₒᵣ).add (relational R)).Rel k)
    (ts : Fin k → Semiterm ((ℒₒᵣ).add (relational R)) ξ n) :
    Factors (fun e => Semiformula.Eval (s := expand A) (read e) p (.rel r ts)) := by
  cases r with
  | inr r =>
    obtain ⟨c, hc⟩ := hb _ r
    exact boundedRelation hc (fun i => term A p (ts i)) (fun i => term_def A p (ts i))
  | inl r =>
    cases r with
    | eq =>
      change Factors (fun e => term A p (ts 0) e = term A p (ts 1) e)
      have h := term_def A p (ts 0); have h' := term_def A p (ts 1)
      exact @Factors.arithmetic M _ _ _ (by definability)
    | lt =>
      change Factors (fun e => term A p (ts 0) e < term A p (ts 1) e)
      have h := term_def A p (ts 0); have h' := term_def A p (ts 1)
      exact @Factors.arithmetic M _ _ _ (by definability)

private theorem factors (hb : Bounded A) (p : ξ → M)
    (θ : Semiformula ((ℒₒᵣ).add (relational R)) ξ n) :
    Factors (fun e => θ.Eval (s := expand A) (read e) p) := by
  induction θ with
  | verum => exact Factors.arithmetic (fun _ : M => True)
  | falsum => exact Factors.arithmetic (fun _ : M => False)
  | rel r ts => exact rel_factors A hb p r ts
  | nrel r ts => exact (rel_factors A hb p r ts).not
  | and _ _ hp hq => exact hp.and hq
  | or _ _ hp hq => exact hp.or hq
  | exs θ ih =>
    apply ih.ex.congr
    intro e
    change _ ↔ ∃ y, θ.Eval (s := expand A) (y :> read e) p
    simp only [read_cons]
  | all θ ih =>
    apply ih.all.congr
    intro e
    change _ ↔ ∀ y, θ.Eval (s := expand A) (y :> read e) p
    simp only [read_cons]

/-- Factor evaluation along every arithmetically definable tuple of inputs.
No parameter restriction other than being values for a standard formula.
The map assigning the bounded index is definable in arithmetic alone. -/
theorem boundedFactor (hb : Bounded A) (p : ξ → M)
    (θ : Semiformula ((ℒₒᵣ).add (relational R)) ξ n)
    (t : Fin n → M → M) (ht : ∀ i, Language.DefinableFunction₁ ℒₒᵣ (t i)) :
    Factors (fun e => θ.Eval (s := expand A) (fun i => t i e) p) := by
  obtain ⟨B,h,dh,bh,U,hr⟩ := factors A hb p θ
  let pack (e : M) := tuple (fun i => t i e)
  have : Language.DefinableFunction₁ ℒₒᵣ pack := tuple_def t ht
  refine ⟨B,fun e => h (pack e),by definability,fun _ => bh _,U,fun e => ?_⟩
  simpa only [pack,read_tuple] using hr (pack e)

/-- Paper I, §3. No formula, even with parameters, gives uniform satisfaction in
an expansion by bounded relations. In fact no choice at all of a code assignment
to the standard formulas can make it do so. -/
theorem noUSB (hb : Bounded A) (p : ξ → M)
    (θ : Semiformula ((ℒₒᵣ).add (relational R)) ξ 2) (q : ArithmeticSemisentence 1 → M) :
    ¬ ∀ (φ : ArithmeticSemisentence 1) (a : M),
      θ.Eval (s := expand A) ![q φ,a] p ↔ M ⊧/![a] φ := by
  intro usb
  let coords : Fin 2 → M → M := ![fun z => π₁ z, fun z => π₂ z]
  have coord_def : ∀ i, Language.DefinableFunction₁ ℒₒᵣ (coords i) := by
    intro i
    match i with
    | ⟨0, _⟩ => change Language.DefinableFunction₁ ℒₒᵣ (fun z : M => π₁ z); definability
    | ⟨1, _⟩ => change Language.DefinableFunction₁ ℒₒᵣ (fun z : M => π₂ z); definability
  obtain ⟨B,h,dh,bh,U,hr⟩ := boundedFactor A hb p θ coords coord_def
  have read₀ (u z : M) : θ.Eval (s := expand A) ![u,z] p ↔ U (h ⟪u,z⟫) := by
    have e : (fun i => coords i ⟪u,z⟫) = ![u,z] := by
      funext i
      match i with
      | ⟨0, _⟩ => exact pi₁_pair u z
      | ⟨1, _⟩ => exact pi₂_pair u z
    simpa only [e] using hr ⟪u,z⟫
  let test (v : Fin 3 → M) := h ⟪v 0,v 1⟫ ∉ v 2
  have dt : Language.Definable ℒₒᵣ test := by unfold test; definability
  obtain ⟨r,ψ,hψ⟩ := packParameters dt
  let δ : ArithmeticSemisentence 1 :=
    “z. ∃ a w u x, !pairDef z a w ∧ !pairDef w u x ∧ !ψ a u z x”
  have diag (u x : M) :
      M ⊧/![⟪r,⟪u,x⟫⟫] δ ↔ h ⟪u,⟪r,⟪u,x⟫⟫⟫ ∉ x := by
    simp [δ, pair_ext_iff, Matrix.comp_vecCons'', Matrix.empty_eq]
    exact hψ ![u,⟪r,⟪u,x⟫⟫,x]
  let u := q δ
  let z (x : M) := ⟪r,⟪u,x⟫⟫
  let f (x : M) := h ⟪u,z x⟫
  have : Language.DefinableFunction₁ ℒₒᵣ f := by unfold f z; definability
  have selected (x : M) : U (f x) ↔ f x ∉ x :=
    (read₀ u (z x)).symm.trans ((usb δ (z x)).trans (diag u x))
  obtain ⟨x,_,y,_,eqn,yes,no⟩ := oppositeBits (f := f) B (fun _ _ => bh _)
  have uy : U (f y) := (selected y).mpr (eqn ▸ no)
  exact (selected x).mp (eqn ▸ uy) yes

end BoundedRelations
end TruthLib.DefinableElements
