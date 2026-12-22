import IGBlueprint.Arrivals

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem real_window {a : Passage} {s T : ℝ} (h : a.isolatedIn (a.I ∩ Iic T) s)
    (ht : s < T) {F : Flattening} (hf : F.straight a s) :
    ∀ᶠ z in 𝓝 (a.pos s), z ∈ a.earlier T ↔ (F.F z).im = 0 := by
  obtain ⟨⟨d, hd0, hdI, hcont, -, -⟩, hsJ, hiso⟩ := h
  obtain ⟨-, h0, N, hN, hmono, him⟩ := hf
  obtain ⟨e, he0, heN⟩ := Metric.mem_nhds_iff.1 hN
  set ε : ℝ := min (min (e/2) d) ((T - s)/2) with hε
  have hε0 : 0 < ε := lt_min (lt_min (half_pos he0) hd0) (half_pos (sub_pos.2 ht))
  have hεe : ε ≤ e/2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεd : ε ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hεT : ε ≤ (T - s)/2 := min_le_right _ _
  set l : ℝ := s - ε with hl
  set r : ℝ := s + ε with hr
  have hlr : l ≤ r := by rw [hl, hr]; linarith
  have hsub : Icc l r ⊆ Icc (s-d) (s+d) := Icc_subset_Icc (by rw [hl]; linarith) (by rw [hr]; linarith)
  have hsubN : Icc l r ⊆ N := by
    intro w hw
    apply heN
    rw [mem_ball, Real.dist_eq, abs_lt]
    have h1 := hw.1
    have h2 := hw.2
    rw [hl] at h1
    rw [hr] at h2
    constructor <;> linarith
  have hcl : ContinuousOn a.pos (Icc l r) := hcont.mono hsub
  have hlm : l ∈ Icc l r := left_mem_Icc.2 hlr
  have hrm : r ∈ Icc l r := right_mem_Icc.2 hlr
  have hsm : s ∈ Icc l r := ⟨by rw [hl]; linarith, by rw [hr]; linarith⟩
  have hKc : IsClosed (a.pos '' Icc l r) := (isCompact_Icc.image_of_continuousOn hcl).isClosed
  have hIoo : Ioo l r ∈ 𝓝 s := Ioo_mem_nhds (by rw [hl]; linarith) (by rw [hr]; linarith)
  have hold : ∀ᶠ z in 𝓝 (a.pos s), z ∉ closure (a.pos '' ((a.I ∩ Iic T) \ Ioo l r)) :=
    isClosed_closure.isOpen_compl.mem_nhds (hiso _ hIoo)
  set g : ℝ → ℝ := fun t => (F.F (a.pos t)).re with hg
  have hgs : g s = 0 := by rw [hg]; simp [h0]
  have hgl : g l < 0 := by
    rw [← hgs]
    exact hmono (hsubN hlm) (hsubN hsm) (by rw [hl]; linarith)
  have hgr : 0 < g r := by
    rw [← hgs]
    exact hmono (hsubN hsm) (hsubN hrm) (by rw [hr]; linarith)
  have hre : ∀ᶠ z in 𝓝 (a.pos s), (F.F z).re ∈ Ioo (g l) (g r) := by
    have hc : ContinuousAt (fun z => (F.F z).re) (a.pos s) :=
      (Complex.continuous_re.comp F.F.continuous).continuousAt
    have h00 : (F.F (a.pos s)).re = 0 := by rw [h0]; rfl
    exact hc.preimage_mem_nhds (by rw [h00]; exact Ioo_mem_nhds hgl hgr)
  filter_upwards [hold, hre] with z hz hzre
  constructor
  · intro hzT
    have hsplit : a.pos '' (a.I ∩ Iic T) ⊆
        a.pos '' ((a.I ∩ Iic T) \ Ioo l r) ∪ a.pos '' Icc l r := by
      rintro _ ⟨w, hw, rfl⟩
      by_cases hwl : w ∈ Ioo l r
      · exact Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hwl))
      · exact Or.inl (mem_image_of_mem _ ⟨hw, hwl⟩)
    have h1 := closure_mono hsplit hzT
    rw [closure_union, hKc.closure_eq] at h1
    rcases h1 with h1 | ⟨w, hw, rfl⟩
    · exact absurd h1 hz
    · exact him w (hsubN hw)
  · intro hzim
    have hgc : ContinuousOn g (Icc l r) :=
      (Complex.continuous_re.comp F.F.continuous).comp_continuousOn hcl
    obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc hlr hgc (Ioo_subset_Icc_self hzre)
    have hFz : F.F (a.pos w) = F.F z :=
      Complex.ext hwz (by rw [him w (hsubN hw), hzim])
    rw [← F.F.injective hFz]
    refine subset_closure (mem_image_of_mem _ ⟨hdI (hsub hw), ?_⟩)
    have h2 := hw.2
    rw [hr] at h2
    show w ≤ T
    linarith

end IGBlueprint.Lib.N27_3

