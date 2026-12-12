/-! Paper III Theorem 4: the semantic side of the CS⁻ → CT⁻ transfer
through the exact one-hole F/G templates. -/
namespace TruthLib.EASatisfactionTransfer

inductive Node (I : Type) where
  | leaf
  | neg (p : I)
  | conj (p q : I)
  | disj (p q : I)
  | ex (p : I)
  | all (p : I)

/-- C is the sort of *legal* formula codes, not all raw codes. -/
structure Syntax (A C : Type) where
  x : A
  y : A
  w : A
  eq : A → A → C
  neg : C → C
  conj : C → C → C
  disj : C → C → C
  ex : A → C → C

/-- R reads the canonical restriction of the environment, not arbitrary
assignment arguments of the binary satisfaction predicate. -/
structure LocalClauses {A C Env : Type} (S : Syntax A C)
    (R : C → Env → Prop) (val : Env → A → A) (put : Env → A → A → Env) : Prop where
  eq : ∀ e x y, (R (S.eq x y) e ↔ val e x = val e y)
  neg : ∀ e p, (R (S.neg p) e ↔ ¬ R p e)
  conj : ∀ e p q, (R (S.conj p q) e ↔ R p e ∧ R q e)
  disj : ∀ e p q, (R (S.disj p q) e ↔ R p e ∨ R q e)
  ex : ∀ e x p, (R (S.ex x p) e ↔ ∃ a, R p (put e x a))

structure Graphs (A C : Type) where
  E : C
  Ln : C
  L₀ : C
  L₁ : C
  J : C
  eqVal : A → Prop
  negChild : A → A → Prop
  leftChild : A → A → Prop
  rightChild : A → A → Prop
  instanceOf : A → A → A → Prop

/-- Only fixed-standard-formula disquotation is requested here.
The possibly nonstandard F/G formulas do not occur in these fields. -/
structure FixedGraphs {A C Env : Type} (S : Syntax A C) (K : Graphs A C)
    (R : C → Env → Prop) (val : Env → A → A) : Prop where
  eq : ∀ e, R K.E e ↔ K.eqVal (val e S.y)
  neg : ∀ e, R K.Ln e ↔ K.negChild (val e S.y) (val e S.x)
  left : ∀ e, R K.L₀ e ↔ K.leftChild (val e S.y) (val e S.x)
  right : ∀ e, R K.L₁ e ↔ K.rightChild (val e S.y) (val e S.x)
  inst : ∀ e, R K.J e ↔ K.instanceOf (val e S.y) (val e S.w) (val e S.x)

def child {A C : Type} (S : Syntax A C) (F L : C) : C :=
  S.ex S.x (S.conj L F)

def instanceBranch {A C : Type} (S : Syntax A C) (J F : C) : C :=
  S.ex S.w (S.ex S.x (S.conj J F))

/-- Exact code identities. The universal node is generated as a negated
counterinstance search, and each child is copied once per hole. -/
structure Templates {A C I : Type} (S : Syntax A C) (K : Graphs A C)
    (tag : I → Node I) (F G : I → C) : Prop where
  wrap : ∀ i, F i = S.ex S.y (S.conj (S.eq S.y S.x) (G i))
  node : ∀ i, G i = match tag i with
    | .leaf => K.E
    | .neg p => S.neg (child S (F p) K.Ln)
    | .conj p q => S.conj (child S (F p) K.L₀) (child S (F q) K.L₁)
    | .disj p q => S.disj (child S (F p) K.L₀) (child S (F q) K.L₁)
    | .ex p => instanceBranch S K.J (F p)
    | .all p => S.neg (instanceBranch S K.J (S.neg (F p)))

/-- Consequence of the exact free-variable table for the F wrapper:
its canonical restriction depends only on the x value. -/
def FSupport {A C I Env : Type} (S : Syntax A C) (F : I → C)
    (R : C → Env → Prop) (val : Env → A → A) : Prop :=
  ∀ i e e', val e S.x = val e' S.x → (R (F i) e ↔ R (F i) e')

section
variable {A C I Env : Type} {S : Syntax A C} {K : Graphs A C}
variable {tag : I → Node I} {F G : I → C} {R : C → Env → Prop}
variable {val : Env → A → A} {put : Env → A → A → Env}
variable (cl : LocalClauses S R val put) (fg : FixedGraphs S K R val)
variable (tm : Templates S K tag F G) (sup : FSupport S F R val)
variable (seed : A → Env) (hseed : ∀ a, val (seed a) S.x = a)
variable (rd : ∀ e x a, val (put e x a) x = a)
variable (keep : ∀ e x y a, x ≠ y → val (put e x a) y = val e y)
variable (hxy : S.x ≠ S.y) (hxw : S.x ≠ S.w) (hyw : S.y ≠ S.w)

def H (F : I → C) (R : C → Env → Prop) (seed : A → Env) (i : I) (a : A) : Prop :=
  R (F i) (seed a)

include sup hseed in
private theorem read_F (i : I) (e : Env) :
    R (F i) e ↔ H F R seed i (val e S.x) :=
  sup i _ _ (hseed _).symm

include cl tm rd keep hxy in
private theorem read_wrap (i : I) (e : Env) :
    R (F i) e ↔ R (G i) (put e S.y (val e S.x)) := by
  rw [tm.wrap, cl.ex]
  constructor
  · rintro ⟨a,ha⟩
    rw [cl.conj, cl.eq, rd, keep _ _ _ _ hxy.symm] at ha
    simpa [ha.1] using ha.2
  · intro h
    refine ⟨val e S.x,?_⟩
    rw [cl.conj, cl.eq, rd, keep _ _ _ _ hxy.symm]
    exact ⟨rfl,h⟩

include cl sup hseed rd keep hxy in
private theorem read_child {L : C} {rel : A → A → Prop}
    (l : ∀ e, R L e ↔ rel (val e S.y) (val e S.x)) (i : I) (e : Env) :
    R (child S (F i) L) e ↔ ∃ a, rel (val e S.y) a ∧ H F R seed i a := by
  unfold child
  simp only [cl.ex, cl.conj]
  apply exists_congr
  intro a
  rw [l, read_F sup seed hseed, rd, keep _ _ _ _ hxy]

include cl fg sup hseed rd keep hxy hxw hyw in
private theorem read_instance_pos (i : I) (e : Env) :
    R (instanceBranch S K.J (F i)) e ↔
      ∃ n a, K.instanceOf (val e S.y) n a ∧ H F R seed i a := by
  unfold instanceBranch
  simp only [cl.ex, cl.conj]
  apply exists_congr
  intro n
  apply exists_congr
  intro a
  rw [fg.inst, read_F sup seed hseed, rd, keep _ _ _ _ hxw,
    rd, keep _ _ _ _ hxy, keep _ _ _ _ hyw.symm]

include cl fg sup hseed rd keep hxy hxw hyw in
private theorem read_instance_neg (i : I) (e : Env) :
    R (instanceBranch S K.J (S.neg (F i))) e ↔
      ∃ n a, K.instanceOf (val e S.y) n a ∧ ¬ H F R seed i a := by
  unfold instanceBranch
  simp only [cl.ex, cl.conj, cl.neg]
  apply exists_congr
  intro n
  apply exists_congr
  intro a
  rw [fg.inst, read_F sup seed hseed, rd, keep _ _ _ _ hxw,
    rd, keep _ _ _ _ hxy, keep _ _ _ _ hyw.symm]

include cl fg tm sup hseed rd keep hxy hxw hyw in
/-- Exact one-node model-side reading of all six F/G templates: no
internal induction or supposition about the translated predicate. -/
theorem readout_one_node (i : I) (a : A) :
    H F R seed i a ↔ match tag i with
    | .leaf => K.eqVal a
    | .neg p => ¬ ∃ b, K.negChild a b ∧ H F R seed p b
    | .conj p q => (∃ b, K.leftChild a b ∧ H F R seed p b) ∧
                    (∃ b, K.rightChild a b ∧ H F R seed q b)
    | .disj p q => (∃ b, K.leftChild a b ∧ H F R seed p b) ∨
                    (∃ b, K.rightChild a b ∧ H F R seed q b)
    | .ex p => ∃ n b, K.instanceOf a n b ∧ H F R seed p b
    | .all p => ∀ n b, K.instanceOf a n b → H F R seed p b := by
  classical
  change R (F i) (seed a) ↔ _
  rw [read_wrap cl tm rd keep hxy, tm.node]
  cases tag i with
  | leaf => rw [fg.eq, rd, hseed]
  | neg p => rw [cl.neg, read_child cl sup seed hseed rd keep hxy fg.neg, rd, hseed]
  | conj p q =>
    rw [cl.conj, read_child cl sup seed hseed rd keep hxy fg.left,
      read_child cl sup seed hseed rd keep hxy fg.right, rd, hseed]
  | disj p q =>
    rw [cl.disj, read_child cl sup seed hseed rd keep hxy fg.left,
      read_child cl sup seed hseed rd keep hxy fg.right, rd, hseed]
  | ex p => rw [read_instance_pos cl fg sup seed hseed rd keep hxy hxw hyw, rd, hseed]
  | all p =>
    rw [cl.neg, read_instance_neg cl fg sup seed hseed rd keep hxy hxw hyw, rd, hseed]
    simp only [not_exists, not_and, Classical.not_not]

end

/-- Actual target-side constructors, its sentence and closed term tests,
and choice of witness convention. Witness indices are values for numeral
witnesses, and closed term codes for closed-term witnesses. -/
structure Target (A : Type) where
  sent : A → Prop
  closedTerm : A → Prop
  termValue : A → A
  quantified : A → A → Prop
  witness : A → Prop
  inst : A → A → A → A
  eq : A → A → A
  neg : A → A
  conj : A → A → A
  disj : A → A → A
  ex : A → A → A
  all : A → A → A

/-- No truth predicates occur here. Most fields are one-node arithmetic
typing or graph checks. The last two require closed substitution to
preserve the skeleton of the matrix, even at nonstandard depth. -/
structure TargetSyntax {A C I : Type} (U : Target A) (K : Graphs A C)
    (sk : A → I) (tag : I → Node I) : Prop where
  eqSent : ∀ l r, U.closedTerm l → U.closedTerm r → U.sent (U.eq l r)
  eqTag : ∀ l r, U.closedTerm l → U.closedTerm r → tag (sk (U.eq l r)) = .leaf
  eqVal : ∀ l r, U.closedTerm l → U.closedTerm r →
    (K.eqVal (U.eq l r) ↔ U.termValue l = U.termValue r)
  negSent : ∀ p, U.sent p → U.sent (U.neg p)
  negTag : ∀ p, U.sent p → tag (sk (U.neg p)) = .neg (sk p)
  negGraph : ∀ p b, U.sent p → (K.negChild (U.neg p) b ↔ b = p)
  conjSent : ∀ p q, U.sent p → U.sent q → U.sent (U.conj p q)
  conjTag : ∀ p q, U.sent p → U.sent q → tag (sk (U.conj p q)) = .conj (sk p) (sk q)
  conjGraph : ∀ p q b, U.sent p → U.sent q →
    (K.leftChild (U.conj p q) b ↔ b = p) ∧ (K.rightChild (U.conj p q) b ↔ b = q)
  disjSent : ∀ p q, U.sent p → U.sent q → U.sent (U.disj p q)
  disjTag : ∀ p q, U.sent p → U.sent q → tag (sk (U.disj p q)) = .disj (sk p) (sk q)
  disjGraph : ∀ p q b, U.sent p → U.sent q →
    (K.leftChild (U.disj p q) b ↔ b = p) ∧ (K.rightChild (U.disj p q) b ↔ b = q)
  exSent : ∀ x p, U.quantified x p → U.sent (U.ex x p)
  exTag : ∀ x p, U.quantified x p → tag (sk (U.ex x p)) = .ex (sk p)
  exGraph : ∀ x p n b, U.quantified x p →
    (K.instanceOf (U.ex x p) n b ↔ U.witness n ∧ b = U.inst x p n)
  allSent : ∀ x p, U.quantified x p → U.sent (U.all x p)
  allTag : ∀ x p, U.quantified x p → tag (sk (U.all x p)) = .all (sk p)
  allGraph : ∀ x p n b, U.quantified x p →
    (K.instanceOf (U.all x p) n b ↔ U.witness n ∧ b = U.inst x p n)
  instSent : ∀ x p n, U.quantified x p → U.witness n → U.sent (U.inst x p n)
  instSk : ∀ x p n, U.quantified x p → U.witness n → sk (U.inst x p n) = sk p

structure CTClauses {A : Type} (U : Target A) (P : A → Prop) : Prop where
  typed : ∀ e, P e → U.sent e
  atom : ∀ l r, U.closedTerm l → U.closedTerm r →
    (P (U.eq l r) ↔ U.termValue l = U.termValue r)
  neg : ∀ p, U.sent p → (P (U.neg p) ↔ ¬ P p)
  conj : ∀ p q, U.sent p → U.sent q → (P (U.conj p q) ↔ P p ∧ P q)
  disj : ∀ p q, U.sent p → U.sent q → (P (U.disj p q) ↔ P p ∨ P q)
  ex : ∀ x p, U.quantified x p →
    (P (U.ex x p) ↔ ∃ n, U.witness n ∧ P (U.inst x p n))
  all : ∀ x p, U.quantified x p →
    (P (U.all x p) ↔ ∀ n, U.witness n → P (U.inst x p n))

def translated {A C I Env : Type} (U : Target A) (sk : A → I) (F : I → C)
    (R : C → Env → Prop) (seed : A → Env) (e : A) : Prop :=
  U.sent e ∧ H F R seed (sk e) e

section
variable {A C I Env : Type} {S : Syntax A C} {K : Graphs A C}
variable {tag : I → Node I} {F G : I → C} {R : C → Env → Prop}
variable {val : Env → A → A} {put : Env → A → A → Env}

/-- Arithmetic transport from the exact one-node semantics to the six
typed target truth clauses. Children and quantifier instances are identified
only by the explicit arithmetic graph and skeleton identities. -/
theorem ct_of_one_node {U : Target A} {sk : A → I}
    (seed : A → Env) (hs : TargetSyntax U K sk tag)
    (recu : ∀ i a, H F R seed i a ↔ match tag i with
      | .leaf => K.eqVal a
      | .neg p => ¬ ∃ b, K.negChild a b ∧ H F R seed p b
      | .conj p q => (∃ b, K.leftChild a b ∧ H F R seed p b) ∧
                      (∃ b, K.rightChild a b ∧ H F R seed q b)
      | .disj p q => (∃ b, K.leftChild a b ∧ H F R seed p b) ∨
                      (∃ b, K.rightChild a b ∧ H F R seed q b)
      | .ex p => ∃ n b, K.instanceOf a n b ∧ H F R seed p b
      | .all p => ∀ n b, K.instanceOf a n b → H F R seed p b) :
    CTClauses U (translated U sk F R seed) := by
  refine ⟨fun _ he => he.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l r hl hr
    have h := recu (sk (U.eq l r)) (U.eq l r)
    rw [hs.eqTag _ _ hl hr] at h
    simpa [translated,hs.eqSent _ _ hl hr,hs.eqVal _ _ hl hr] using h
  · intro p hp
    have h := recu (sk (U.neg p)) (U.neg p)
    rw [hs.negTag _ hp] at h
    simpa [translated,hs.negSent _ hp,hp,hs.negGraph _ _ hp] using h
  · intro p q hp hq
    have h := recu (sk (U.conj p q)) (U.conj p q)
    rw [hs.conjTag _ _ hp hq] at h
    have hL (b : A) := (hs.conjGraph p q b hp hq).1
    have hR (b : A) := (hs.conjGraph p q b hp hq).2
    simpa [translated,hs.conjSent _ _ hp hq,hp,hq,hL,hR] using h
  · intro p q hp hq
    have h := recu (sk (U.disj p q)) (U.disj p q)
    rw [hs.disjTag _ _ hp hq] at h
    have hL (b : A) := (hs.disjGraph p q b hp hq).1
    have hR (b : A) := (hs.disjGraph p q b hp hq).2
    simpa [translated,hs.disjSent _ _ hp hq,hp,hq,hL,hR] using h
  · intro x p hp
    have h := recu (sk (U.ex x p)) (U.ex x p)
    rw [hs.exTag _ _ hp] at h
    unfold translated
    simp only [hs.exSent _ _ hp, true_and]
    rw [h]
    constructor
    · rintro ⟨n,b,hn,hb⟩
      obtain ⟨hw,heq⟩ := (hs.exGraph _ _ _ _ hp).mp hn
      subst b
      exact ⟨n,hw,hs.instSent _ _ _ hp hw,by simpa [hs.instSk _ _ _ hp hw] using hb⟩
    · rintro ⟨n,hn,_,hv⟩
      exact ⟨n, U.inst x p n, (hs.exGraph _ _ _ _ hp).mpr ⟨hn,rfl⟩,
        by simpa [hs.instSk _ _ _ hp hn] using hv⟩
  · intro x p hp
    have h := recu (sk (U.all x p)) (U.all x p)
    rw [hs.allTag _ _ hp] at h
    unfold translated
    simp only [hs.allSent _ _ hp, true_and]
    rw [h]
    constructor
    · intro h' n hn
      refine ⟨hs.instSent _ _ _ hp hn, ?_⟩
      have hv := h' n (U.inst x p n) ((hs.allGraph _ _ _ _ hp).mpr ⟨hn,rfl⟩)
      simpa [hs.instSk _ _ _ hp hn] using hv
    · intro h' n b hb
      obtain ⟨hn,rfl⟩ := (hs.allGraph _ _ _ _ hp).mp hb
      simpa [hs.instSk _ _ _ hp hn] using (h' n hn).2

/-- All arithmetic realization duties are carried by the syntax, exact
code templates, and fixed graph disquotation. In particular no satisfaction
or truth induction and no regularity of the original predicate is used. -/
theorem cs_to_ct (cl : LocalClauses S R val put) (fg : FixedGraphs S K R val)
    (tm : Templates S K tag F G) (sup : FSupport S F R val)
    (seed : A → Env) (hseed : ∀ a, val (seed a) S.x = a)
    (rd : ∀ e x a, val (put e x a) x = a)
    (keep : ∀ e x y a, x ≠ y → val (put e x a) y = val e y)
    (hxy : S.x ≠ S.y) (hxw : S.x ≠ S.w) (hyw : S.y ≠ S.w)
    {U : Target A} {sk : A → I} (hs : TargetSyntax U K sk tag) :
    CTClauses U (translated U sk F R seed) :=
  ct_of_one_node seed hs (readout_one_node cl fg tm sup seed hseed rd keep hxy hxw hyw)

end
end TruthLib.EASatisfactionTransfer
