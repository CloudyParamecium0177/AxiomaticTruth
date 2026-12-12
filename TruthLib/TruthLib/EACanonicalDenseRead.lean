import TruthLib.EAFixedGraphDisquotation
import TruthLib.EASyntax.Assignments

/-! The coded assignment operations used by the binary satisfaction
predicate, in the same raw lexer and free-variable rank coding. -/
namespace TruthLib.EACanonicalDenseRead
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL.FirstOrder.Arithmetic.EA
open TruthLib.EAFieldLexer TruthLib.EATypedPrefix TruthLib.EACanonicalRank
open TruthLib.EAPaperInstanceGraphClosing TruthLib.EAPaperInstanceGraphAssignments
open TruthLib.EAFixedGraphDisquotation

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗘𝗔]

/-- Dense readout of a binary predicate; on a legal assignment the
round trip is an equality of actual assignment codes. -/
noncomputable def read (D : V → V → Prop) (s e : V) : Prop := D s (assign s e)

theorem read_inflate {D : V → V → Prop} {s a : V} (h : Legal s a (root s)) :
    read D s (inflateRaw s a) ↔ D s a := by
  unfold read
  rw [assign_inflate ⟨h.2.2.2.1,h.2.2.2.2⟩]

open TruthLib.EAFixedGraphWords TruthLib.EAStrings TruthLib.EAWordConstructors

/-- The binary compositional predicate on its canonical coded assignments.
The evaluator and assignment operations are concrete, not law-bearing parameters. -/
structure CanonicalCS (D : V → V → Prop) : Prop where
  eql : ∀ {s t a}, TermWord s → TermWord t → Legal (eql s t) a (root (eql s t)) →
    (D (eql s t) a ↔ wordValue s (inflateRaw (eql s t) a) = wordValue t (inflateRaw (eql s t) a))
  neg : ∀ {p a}, FormulaWord p → Legal (neg p) a (root (neg p)) →
    (D (neg p) a ↔ ¬D p (assign p (inflateRaw (neg p) a)))
  meet : ∀ {p q a}, FormulaWord p → FormulaWord q → Legal (meet p q) a (root (meet p q)) →
    (D (meet p q) a ↔ D p (assign p (inflateRaw (meet p q) a)) ∧ D q (assign q (inflateRaw (meet p q) a)))
  join : ∀ {p q a}, FormulaWord p → FormulaWord q → Legal (join p q) a (root (join p q)) →
    (D (join p q) a ↔ D p (assign p (inflateRaw (join p q) a)) ∨ D q (assign q (inflateRaw (join p q) a)))
  ex : ∀ {x p a}, FormulaWord p → Legal (ex x p) a (root (ex x p)) →
    (D (ex x p) a ↔ ∃ b, D p (assign p (densePut (inflateRaw (ex x p) a) x b)))
  all : ∀ {x p a}, FormulaWord p → Legal (all x p) a (root (all x p)) →
    (D (all x p) a ↔ ∀ b, D p (assign p (densePut (inflateRaw (all x p) a) x b)))

set_option maxHeartbeats 2000000 in
theorem CanonicalCS.toRawCS {D : V → V → Prop} (H : CanonicalCS D) :
    RawCS (read D) wordValue densePut := by
  constructor
  · intro s t e hs ht
    have hf (x : V) := rawMask_fork (headFixed 5 2 (by exact_mod_cast (by decide : (5:ℕ)≤10))
      (by rw [exp_four]; exact_mod_cast (by decide : (5:ℕ)<16)) (by norm_num [nameTag]) (by norm_num))
      hs ht (by norm_num) (by norm_num) (by norm_num) x
    unfold read
    rw [H.eql hs ht (assign_legal (legal_eql hs ht)),
      value_child (p := EAFixedGraphWords.eql s t) (e := e) hs (fun x hx => (hf x).mpr (.inl hx)),
      value_child (p := EAFixedGraphWords.eql s t) (e := e) ht (fun x hx => (hf x).mpr (.inr hx))]
  · intro p e hp
    unfold read
    rw [H.neg hp (assign_legal (legal_neg hp)), assign_child (fun x hx => (rawMask_neg hp x).mpr hx)]
  · intro p q e hp hq
    have hf (x : V) := rawMask_fork (headFixed 7 2 (by exact_mod_cast (by decide : (7:ℕ)≤10))
      (by rw [exp_four]; exact_mod_cast (by decide : (7:ℕ)<16)) (by norm_num [nameTag]) (by norm_num))
      hp hq (by norm_num) (by norm_num) (by norm_num) x
    unfold read
    rw [H.meet hp hq (assign_legal (legal_meet hp hq)),
      assign_child (p := EAFixedGraphWords.meet p q) (e := e) (fun x hx => (hf x).mpr (.inl hx)),
      assign_child (p := EAFixedGraphWords.meet p q) (e := e) (fun x hx => (hf x).mpr (.inr hx))]
  · intro p q e hp hq
    have hf (x : V) := rawMask_fork (headFixed 8 2 (by exact_mod_cast (by decide : (8:ℕ)≤10))
      (by rw [exp_four]; exact_mod_cast (by decide : (8:ℕ)<16)) (by norm_num [nameTag]) (by norm_num))
      hp hq (by norm_num) (by norm_num) (by norm_num) x
    unfold read
    rw [H.join hp hq (assign_legal (legal_join hp hq)),
      assign_child (p := EAFixedGraphWords.join p q) (e := e) (fun x hx => (hf x).mpr (.inl hx)),
      assign_child (p := EAFixedGraphWords.join p q) (e := e) (fun x hx => (hf x).mpr (.inr hx))]
  · intro x p e hp
    unfold read
    rw [H.ex hp (assign_legal (legal_ex x hp))]
    exact exists_congr (fun b => by rw [assign_binder (p := EAFixedGraphWords.ex x p) (e := e) (a := b)
      (fun y hy he => (rawMask_bind (.inl rfl) hp x y).mpr ⟨hy,he⟩)])
  · intro x p e hp
    unfold read
    rw [H.all hp (assign_legal (legal_all x hp))]
    exact forall_congr' (fun b => by rw [assign_binder (p := EAFixedGraphWords.all x p) (e := e) (a := b)
      (fun y hy he => (rawMask_bind (.inr rfl) hp x y).mpr ⟨hy,he⟩)])

theorem canonical_code_disquotation {D : V → V → Prop} (H : CanonicalCS D)
    {n} (p : ArithmeticSemisentence n) (v : Fin n → ℕ) (f : ℕ)
    (hf : ∀ i, v i < f) (e : V) :
    D (code p v f) (assign (code p v f) e) ↔ V ⊧/(fun i => EA.znth e (v i : V)) p :=
  actual_code_disquotation H.toRawCS p v f hf e

end TruthLib.EACanonicalDenseRead
