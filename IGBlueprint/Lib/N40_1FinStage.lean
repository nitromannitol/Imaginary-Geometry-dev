import IGBlueprint.Lib.N40_1FinFamily

/-!
# Node 40.1: the tips of the dictionary programs are dense

Stage one replaces the letters of a program from the last to the first by constant times from a countable
dense set. Stage two replaces these times from the first to the last by letters of the dictionary.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin
open TopologicalSpace (denseSeq denseRange_denseSeq)

variable {k : ℝ} {b : Steps} {x₀ α : ℝ} {A : Set ℝ} {D : ChordDictionary}

/-! ### Angles of a half-turn window -/

theorem sm_of (hk : flowing k) (hw : A ⊆ Ioo α (α + π)) {θ : ℝ} (hθ : θ ∈ A) {l : List (ℝ × ℝ≥0)}
    (hl : ∀ i ∈ l, i.1 ∈ A) : sm k θ l := by
  induction l generalizing θ with
  | nil => exact trivial
  | cons i l ih =>
    obtain ⟨θ', q⟩ := i
    have h1 : θ' ∈ A := hl (θ', q) (by simp)
    refine ⟨?_, ih h1 fun i hi => hl i (by simp [hi])⟩
    have h2 := hw hθ
    have h3 := hw h1
    have h4 : |θ' - θ| < π := by rw [abs_lt]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    have h5 : π * (chi k / lam k) = 2 - k / 2 := by
      rw [← mul_div_assoc, lam_chi hk.1]; unfold avoid; ring
    have h6 : 0 < chi k / lam k := by
      have h7 : 0 < π * (chi k / lam k) := by rw [h5]; linarith [hk.2]
      exact (mul_pos_iff_of_pos_left Real.pi_pos).1 h7
    rw [mul_div_assoc, abs_mul, abs_of_pos h6]
    calc |θ' - θ| * (chi k / lam k) < π * (chi k / lam k) := mul_lt_mul_of_pos_right h4 h6
      _ < 2 := by rw [h5]; linarith [hk.1]

/-! ### Programs indexed by angles and integers -/

/-- Constant times from the dense sequence. -/
def qs (l : List (A × ℕ)) : List (ℝ × ℝ≥0) := l.map fun i => ((i.1 : ℝ), denseSeq ℝ≥0 i.2)

/-- Letters of the dictionary. -/
def ds (D : ChordDictionary) (l : List (A × ℕ)) : List Switch := l.map fun i => ((i.1 : ℝ), D i.1 i.2)

theorem mem_qs {l : List (A × ℕ)} : ∀ i ∈ qs l, i.1 ∈ A := by
  intro i hi
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
  exact j.1.2

theorem mem_ds {l : List (A × ℕ)} : ∀ i ∈ ds D l, i ∈ D.letters A := by
  intro i hi
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
  exact ⟨j.1.2, j.2, rfl⟩

theorem valid_ds (hd : D.valid A) {l : List (A × ℕ)} : ∀ i ∈ ds D l, OwnTest.valid i.2 := by
  intro i hi
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
  exact hd _ j.1.2 _

/-- The tips after nonempty programs of constant times. -/
def Tq (k : ℝ) (b : Steps) (x₀ : ℝ) (A : Set ℝ) (ω : HField) : Set Sph :=
  {z | ∃ l : List (A × ℕ), l ≠ [] ∧ ω ∈ AV k b x₀ (cs (qs l)) ∧ z = tip (ct k b x₀ (cs (qs l)) ω)}

/-- The tips after nonempty programs of the dictionary. -/
def Td (k : ℝ) (b : Steps) (x₀ : ℝ) (D : ChordDictionary) (A : Set ℝ) (ω : HField) : Set Sph :=
  {z | ∃ l : List (A × ℕ), l ≠ [] ∧ ω ∈ AV k b x₀ (ds D l) ∧ z = tip (ct k b x₀ (ds D l) ω)}

/-- **Stage one.** -/
theorem stage_one (hk : flowing k) (hb : b.valid) (hw : A ⊆ Ioo α (α + π)) (u : List Switch) :
    (∀ i ∈ u, i.1 ∈ A ∧ OwnTest.valid i.2) → ∀ l : List (A × ℕ), u ++ cs (qs l) ≠ [] →
      ∀ᵐ ω ∂b.law, ω ∈ AV k b x₀ (u ++ cs (qs l)) →
        tip (ct k b x₀ (u ++ cs (qs l)) ω) ∈ closure (Tq k b x₀ A ω) := by
  induction u using List.reverseRecOn with
  | nil =>
    intro _ l hl
    refine ae_of_all _ fun ω hω => subset_closure ⟨l, ?_, hω, rfl⟩
    rintro rfl
    exact hl rfl
  | append_singleton u i ih =>
    intro hu l _
    obtain ⟨θ, T⟩ := i
    have hi := hu (θ, T) (by simp)
    have hu' : ∀ i ∈ u, i.1 ∈ A ∧ OwnTest.valid i.2 := fun i hi => hu i (by simp [hi])
    have h1 := limit_family (E := fun m _ _ => ((denseSeq ℝ≥0 m : ℝ≥0) : ℝ≥0∞)) (x₀ := x₀) (θ := θ) hk hb
      (fun i hi => (hu' i hi).2) hi.2 (fun m => ⟨measurable_const, fun _ _ _ _ _ => Iff.rfl⟩)
      (ae_of_all _ fun ω _ _ v hv _ => by
        obtain ⟨r, h2, h3⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hv
        obtain ⟨s, h4, h5⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h3
        have h6 : r < s := by exact_mod_cast h4
        obtain ⟨t, ht⟩ := exists_between h6
        obtain ⟨m, hm⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo ⟨t, ht⟩
        exact ⟨m, h2.trans (ENNReal.coe_lt_coe.2 hm.1), (ENNReal.coe_lt_coe.2 hm.2).trans h5⟩)
      (qs l) (sm_of hk hw hi.1 mem_qs)
    have h2 : ∀ᵐ ω ∂b.law, ∀ m : ℕ, ω ∈ AV k b x₀ (u ++ cs (qs ((⟨θ, hi.1⟩, m) :: l))) →
        tip (ct k b x₀ (u ++ cs (qs ((⟨θ, hi.1⟩, m) :: l))) ω) ∈ closure (Tq k b x₀ A ω) :=
      ae_all_iff.2 fun m => ih hu' _ (by simp [qs, cs])
    filter_upwards [h1, h2] with ω h3 h4 hω
    have e : u ++ [(θ, T)] ++ cs (qs l) = u ++ (θ, T) :: cs (qs l) := by simp
    rw [e] at hω ⊢
    refine closure_minimal ?_ isClosed_closure (h3 hω)
    rintro _ ⟨m, h5, rfl⟩
    exact h4 m h5

/-- **Stage two.** -/
theorem stage_two (hk : flowing k) (hb : b.valid) (hw : A ⊆ Ioo α (α + π)) (hd : D.valid A)
    (hr : ∀ᵐ ω ∂b.law, D.dense (SwitchState.start k b x₀ ω) k A) (l : List (ℝ × ℝ≥0)) :
    (∀ i ∈ l, i.1 ∈ A) → ∀ v : List (A × ℕ), ds D v ++ cs l ≠ [] →
      ∀ᵐ ω ∂b.law, ω ∈ AV k b x₀ (ds D v ++ cs l) →
        tip (ct k b x₀ (ds D v ++ cs l) ω) ∈ closure (Td k b x₀ D A ω) := by
  induction l with
  | nil =>
    intro _ v hv
    have e : ds D v ++ cs [] = ds D v := List.append_nil _
    rw [e] at hv ⊢
    refine ae_of_all _ fun ω hω => subset_closure ⟨v, ?_, hω, rfl⟩
    rintro rfl
    exact hv rfl
  | cons i l ih =>
    intro hl v _
    obtain ⟨θ, q⟩ := i
    have hi : θ ∈ A := hl (θ, q) (by simp)
    have hl' : ∀ i ∈ l, i.1 ∈ A := fun i hi => hl i (by simp [hi])
    have h1 := limit_family (E := fun m => D θ m) (T := fun _ _ => (q : ℝ≥0∞)) (u := ds D v) (x₀ := x₀)
      (θ := θ) hk hb (valid_ds hd) ⟨measurable_const, fun _ _ _ _ _ => Iff.rfl⟩ (fun m => hd θ hi m)
      (by
        filter_upwards [hr] with ω h2 h3 h4 w hw1 hw2
        obtain ⟨m, hm, -⟩ := h2 (ds D v) mem_ds (al_iff.1 h3) θ hi h4.1 _ w hw1 hw2
        exact ⟨m, hm⟩)
      l (sm_of hk hw hi hl')
    have e : ∀ m : ℕ, ds D (v ++ [(⟨θ, hi⟩, m)]) ++ cs l = ds D v ++ (θ, D θ m) :: cs l := fun m => by
      simp [ds]
    have h2 : ∀ᵐ ω ∂b.law, ∀ m : ℕ, ω ∈ AV k b x₀ (ds D v ++ (θ, D θ m) :: cs l) →
        tip (ct k b x₀ (ds D v ++ (θ, D θ m) :: cs l) ω) ∈ closure (Td k b x₀ D A ω) :=
      ae_all_iff.2 fun m => by
        have h3 := ih hl' (v ++ [(⟨θ, hi⟩, m)]) (by rw [e]; simp)
        rwa [e] at h3
    filter_upwards [h1, h2] with ω h3 h4 hω
    refine closure_minimal ?_ isClosed_closure (h3 hω)
    rintro _ ⟨m, h5, rfl⟩
    exact h4 m h5

/-- **The tip after any program of own tests is a limit of tips after programs of the dictionary.** -/
theorem tip_mem (hk : flowing k) (hb : b.valid) (hA : A.Countable) (hw : A ⊆ Ioo α (α + π))
    (hd : D.valid A) (hr : ∀ᵐ ω ∂b.law, D.dense (SwitchState.start k b x₀ ω) k A) {u : List Switch}
    (hu : ∀ i ∈ u, i.1 ∈ A ∧ OwnTest.valid i.2) (hne : u ≠ []) :
    ∀ᵐ ω ∂b.law, ω ∈ AV k b x₀ u → tip (ct k b x₀ u ω) ∈ closure (Td k b x₀ D A ω) := by
  have : Countable A := hA.to_subtype
  have h1 := stage_one (x₀ := x₀) hk hb hw u hu [] (by rwa [show u ++ cs (qs ([] : List (A × ℕ))) = u from List.append_nil _])
  have h2 : ∀ᵐ ω ∂b.law, ∀ l : List (A × ℕ), l ≠ [] → ω ∈ AV k b x₀ (cs (qs l)) →
      tip (ct k b x₀ (cs (qs l)) ω) ∈ closure (Td k b x₀ D A ω) := by
    refine ae_all_iff.2 fun l => ?_
    by_cases hl : l = []
    · exact ae_of_all _ fun ω h => absurd hl h
    · refine (stage_two (x₀ := x₀) hk hb hw hd hr (qs l) mem_qs [] ?_).mono fun ω h _ => h
      cases l with
      | nil => exact absurd rfl hl
      | cons i l => simp [ds, qs, cs]
  have e : u ++ cs (qs ([] : List (A × ℕ))) = u := List.append_nil _
  rw [e] at h1
  filter_upwards [h1, h2] with ω h3 h4 hω
  refine closure_minimal ?_ isClosed_closure (h3 hω)
  rintro _ ⟨l, h5, h6, rfl⟩
  exact h4 l h5 h6

end IGBlueprint.Lib.N40_1Fin
