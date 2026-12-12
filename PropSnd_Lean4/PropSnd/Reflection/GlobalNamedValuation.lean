import PropSnd.Reflection.GlobalNamedChart

namespace PropSnd.Reflection
open LO LO.FirstOrder LO.FirstOrder.Arithmetic
open PropSnd.Arithmetic PropSnd.Hilbert PropSnd.Witness
open Code
open PropSnd.Hilbert.Simul
variable {V : Type*} [ORingStructure V] [V ⊧ₘ* 𝗣𝗔]

def namedVector (b g e : V) : Prop := len e = g ∧ ∀ i < g, nth e i ≤ b

def namedExtension (b g k e w : V) : Prop :=
  namedVector b g w ∧ (∀ i < g, i < k → nth w i < b) ∧
    ∀ i < g, k ≤ i → nth w i = nth e i

theorem namedVector_le {b g e : V} (h : namedVector b g e) : e ≤ repeatVec b g := by
  rw [← h.1]
  exact len_repeatVec_of_nth_le (fun i hi => h.2 i (h.1 ▸ hi))

private def updateRow : Program :=
  .condEq Program.k (.fst Program.par) (.fst (.snd Program.par))
    (.entry (.snd (.snd Program.par)) Program.k)

noncomputable def vectorUpdate (e k a : V) : V := Program.tab updateRow (len e) ⟪k,⟪a,e⟫⟫

@[simp] theorem vectorUpdate_len (e k a : V) : len (vectorUpdate e k a) = len e := by
  simp [vectorUpdate]

theorem vectorUpdate_nth {e k a i : V} (hi : i < len e) :
    nth (vectorUpdate e k a) i = if i = k then a else nth e i := by
  unfold vectorUpdate
  rw [Program.tab_entry _ _ _ _ hi]
  simp [updateRow, Program.k, Program.par]

theorem namedVector_update {b g e k a : V} (he : namedVector b g e) (ha : a ≤ b) :
    namedVector b g (vectorUpdate e k a) := by
  refine ⟨by simp [he.1], ?_⟩
  intro i hi
  rw [vectorUpdate_nth (he.1.symm ▸ hi)]
  split
  · exact ha
  · exact he.2 i hi

private def nameSeqP (g : Program) : Program :=
  .loop g .zero .zero (.snoc Program.acc Program.k)

private noncomputable def nameSeq (g : V) : V := (nameSeqP .arg).eval g

private theorem nameSeq_eq (g : V) : nameSeq g = Program.tab Program.k g 0 := by
  simp [nameSeq, nameSeqP, Program.loop, Program.tab]

@[simp] private theorem nameSeq_len (g : V) : len (nameSeq g) = g := by simp [nameSeq_eq]

private theorem nameSeq_nth {g i : V} (hi : i < g) : nth (nameSeq g) i = i := by
  rw [nameSeq_eq, Program.tab_entry _ _ _ _ hi]
  simp [Program.k]

private theorem nameSeq_distinct (g : V) : DistinctUpTo (len (nameSeq g)) (nameSeq g) := by
  intro i hi j hj he
  simp only [nameSeq_len] at hi hj
  simpa only [nameSeq_nth hi, nameSeq_nth hj] using he

noncomputable def namedEnv (g e : V) : V := zipEnv (nameSeq g) e

theorem namedEnv_lookup_lt {g e i : V} (h : i < g) :
    lookupE (namedEnv g e) i = nth e i := by
  have hi : i < len (nameSeq g) := by simpa
  simpa only [namedEnv, nameSeq_nth h] using lookup_zip (nameSeq_distinct g) (α := e) hi

theorem namedEnv_lookup_ge {g e i : V} (h : g ≤ i) :
    lookupE (namedEnv g e) i = 0 := by
  apply lookup_zip_fresh (nameSeq_distinct g)
  intro j hj
  have h' : j < g := by simpa using hj
  rw [nameSeq_nth h']
  exact ne_of_lt (lt_of_lt_of_le h' h)

theorem namedEnv_lookup_update {g e k a : V} (hl : len e = g) (hk : k < g) (i : V) :
    lookupE (namedEnv g (vectorUpdate e k a)) i =
      lookupE (concat (namedEnv g e) ⟪k,a⟫) i := by
  rw [lookupE_concat]
  by_cases hi : i < g
  · rw [namedEnv_lookup_lt hi, namedEnv_lookup_lt hi, vectorUpdate_nth (hl.symm ▸ hi)]
    by_cases h : i = k
    · simp [h]
    · simp [h, Ne.symm h]
  · have hge := le_of_not_gt hi
    rw [namedEnv_lookup_ge hge, namedEnv_lookup_ge hge, if_neg (ne_of_lt (lt_of_lt_of_le hk hge))]

theorem namedExtension_zero {b g e w : V} (he : namedVector b g e) :
    namedExtension b g 0 e w ↔ w = e := by
  constructor
  · intro hw
    exact nth_ext' g hw.1.1 he.1 (fun i hi => hw.2.2 i hi (zero_le _))
  · rintro rfl
    exact ⟨he, by intro i _ h; simp at h, fun _ _ _ => rfl⟩

/-- Strong enough for the induction step even with the empty bound. The
unused entries of e are bounded by b, not by the strict inequality < b. -/
theorem namedExtension_succ {b g k e w : V} (he : namedVector b g e) (hk : k < g) :
    namedExtension b g (k+1) e w ↔
      (∃ a < b, namedExtension b g k (vectorUpdate e k a) w) := by
  constructor
  · intro hw
    refine ⟨nth w k, hw.2.1 k hk (by simp), hw.1, ?_, ?_⟩
    · intro i hi h
      exact hw.2.1 i hi (lt_trans h (by simp))
    · intro i hi hki
      rw [vectorUpdate_nth (he.1.symm ▸ hi)]
      rcases eq_or_lt_of_le hki with rfl | hil
      · simp
      · simp [ne_of_gt hil, hw.2.2 i hi (lt_iff_succ_le.mp hil)]
  · rintro ⟨a,ha,hw⟩
    refine ⟨hw.1, ?_, ?_⟩
    · intro i hi hik
      rcases lt_or_eq_of_le (lt_succ_iff_le.mp hik) with h | heq
      · exact hw.2.1 i hi h
      · subst i
        have hv := hw.2.2 k hi le_rfl
        rw [vectorUpdate_nth (he.1.symm ▸ hi), if_pos rfl] at hv
        rwa [hv]
    · intro i hi hik
      have hl : k < i := lt_of_lt_of_le (by simp) hik
      rw [hw.2.2 i hi hl.le, vectorUpdate_nth (he.1.symm ▸ hi)]
      simp [ne_of_gt hl]

def namedEnvP (g e : Program) : Program :=
  .loop g e .zero (.snoc Program.acc (.pair Program.k (.entry Program.par Program.k)))

theorem namedEnvP_eval (g e : Program) (u : V) :
    (namedEnvP g e).eval u = namedEnv (g.eval u) (e.eval u) := by
  let r := Program.pair Program.k (Program.entry Program.par Program.k)
  change Program.tab r (g.eval u) (e.eval u) = namedEnv (g.eval u) (e.eval u)
  unfold namedEnv
  apply nth_ext' (g.eval u)
  · simp
  · simp
  · intro i hi
    rw [Program.tab_entry _ _ _ _ hi, nth_zipEnv (by simpa using hi), nameSeq_nth hi]
    simp [r, Program.par, Program.k]

end PropSnd.Reflection
