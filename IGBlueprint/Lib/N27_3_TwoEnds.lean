import IGBlueprint.Arrivals
import IGBlueprint.Lib.N27_3_MovePair

/-! 27.3/02: two straightenings of the same local arc. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem two_ends {a : Passage} {s : ℝ} (h : a.localArc s)
    {F G : Flattening} (hf : F.straight a s) (hg : G.straight a s) :
    ∃ l r : ℝ, l < s ∧ s < r ∧ ContinuousOn a.pos (Icc l r) ∧
      (∀ u ∈ Icc l r, (F.F (a.pos u)).im = 0 ∧ (G.F (a.pos u)).im = 0) ∧
      ∃ C : ℝ, (∀ᶠ u in 𝓝[>] s, G.L (a.pos s) (a.pos u) - F.L (a.pos s) (a.pos u) = C) ∧
      ∀ᶠ z in 𝓝 (a.pos s),
        let D := fun p q => G.L p q - F.L p q -
          ((G.F q - G.F p).arg - (F.F q - F.F p).arg)
        D (a.pos l) z = C ∧ D z (a.pos r) = C ∧
        ((F.F z).im = 0 ↔ (G.F z).im = 0) := by
  obtain ⟨d, hd, -, hcont, -, -⟩ := h
  obtain ⟨hfP, hf0, Nf, hNf, hfm, hfr⟩ := hf
  obtain ⟨hgP, hg0, Ng, hNg, hgm, hgr⟩ := hg
  have hN : Nf ∩ Ng ∩ Ioo (s-d) (s+d) ∈ 𝓝 s :=
    inter_mem (inter_mem hNf hNg) (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  set l := s - ε/2 with hl
  set r := s + ε/2 with hr
  have hls : l < s := by rw [hl]; linarith
  have hsr : s < r := by rw [hr]; linarith
  have hsub : Icc l r ⊆ Nf ∩ Ng ∩ Ioo (s-d) (s+d) := fun u hu => by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    rw [hl, hr] at hu
    constructor <;> linarith [hu.1, hu.2]
  have hlm : l ∈ Icc l r := ⟨le_rfl, (hls.trans hsr).le⟩
  have hsm : s ∈ Icc l r := ⟨hls.le, hsr.le⟩
  have hrm : r ∈ Icc l r := ⟨(hls.trans hsr).le, le_rfl⟩
  have hac : ContinuousOn a.pos (Icc l r) :=
    hcont.mono fun u hu => ⟨(hsub hu).2.1.le, (hsub hu).2.2.le⟩
  have key : ∀ H : Flattening, H.F (a.pos s) = 0 → ∀ N : Set ℝ,
      StrictMonoOn (fun t => (H.F (a.pos t)).re) N → Icc l r ⊆ N →
      (H.F (a.pos l)).re < 0 ∧ 0 < (H.F (a.pos r)).re := by
    intro H h0 N hm hs
    have h1 := hm (hs hlm) (hs hsm) hls
    have h2 := hm (hs hsm) (hs hrm) hsr
    simp only [h0, Complex.zero_re] at h1 h2
    exact ⟨h1, h2⟩
  have hFN : Icc l r ⊆ Nf := fun u hu => (hsub hu).1.1
  have hGN : Icc l r ⊆ Ng := fun u hu => (hsub hu).1.2
  have hFe := key F hf0 Nf hfm hFN
  have hGe := key G hg0 Ng hgm hGN
  set C := G.L (a.pos l) (a.pos r) - F.L (a.pos l) (a.pos r) with hC
  -- the ordered pairs of the real arc
  have real : ∀ H : Flattening, ∀ N : Set ℝ,
      StrictMonoOn (fun t => (H.F (a.pos t)).re) N → Icc l r ⊆ N →
      (∀ t ∈ N, (H.F (a.pos t)).im = 0) → ∀ i ∈ Icc l r, ∀ j ∈ Icc l r, i < j →
      H.F (a.pos j) - H.F (a.pos i) ∈ Complex.slitPlane ∧
        (H.F (a.pos j) - H.F (a.pos i)).arg = 0 := by
    intro H N hm hs him i hi j hj hij
    have hre : 0 < (H.F (a.pos j) - H.F (a.pos i)).re := by
      rw [Complex.sub_re]
      have := hm (hs hi) (hs hj) hij
      linarith
    have hi0 : (H.F (a.pos j) - H.F (a.pos i)).im = 0 := by
      rw [Complex.sub_im, him j (hs hj), him i (hs hi), sub_zero]
    exact ⟨Complex.mem_slitPlane_iff.2 (Or.inl hre),
      Complex.arg_eq_zero_iff.2 ⟨hre.le, hi0⟩⟩
  have tri : ∀ i ∈ Icc l r, ∀ j ∈ Icc l r, i < j →
      G.L (a.pos i) (a.pos j) - F.L (a.pos i) (a.pos j) = C := by
    intro i hi j hj hij
    have hx : ∀ θ : unitInterval, l + (θ : ℝ) * (i - l) ∈ Icc l r := fun θ => by
      have h0 := θ.2.1
      have h1 := θ.2.2
      constructor
      · have := mul_nonneg h0 (sub_nonneg.2 hi.1)
        linarith
      · nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hi.1), hi.2]
    have hy : ∀ θ : unitInterval, r + (θ : ℝ) * (j - r) ∈ Icc l r := fun θ => by
      have h0 := θ.2.1
      have h1 := θ.2.2
      constructor
      · nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hj.2), hj.1]
      · have := mul_nonpos_of_nonneg_of_nonpos h0 (sub_nonpos.2 hj.2)
        linarith
    have hlt : ∀ θ : unitInterval, l + (θ : ℝ) * (i - l) < r + (θ : ℝ) * (j - r) := by
      intro θ
      have h0 := θ.2.1
      have h1 := θ.2.2
      rcases eq_or_lt_of_le h1 with h | h
      · rw [h]; linarith
      · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 (hls.trans hsr)),
          mul_nonneg h0 (sub_nonneg.2 hij.le)]
    have cx : Continuous fun θ : unitInterval => a.pos (l + (θ : ℝ) * (i - l)) :=
      hac.comp_continuous (by fun_prop) hx
    have cy : Continuous fun θ : unitInterval => a.pos (r + (θ : ℝ) * (j - r)) :=
      hac.comp_continuous (by fun_prop) hy
    have m := move_pair hfP hgP cx cy
      (fun θ => (real F Nf hfm hFN hfr _ (hx θ) _ (hy θ) (hlt θ)).1)
      (fun θ => (real G Ng hgm hGN hgr _ (hx θ) _ (hy θ) (hlt θ)).1)
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, one_mul, zero_mul, add_zero,
      add_sub_cancel] at m
    rw [(real F Nf hfm hFN hfr i hi j hj hij).2, (real G Ng hgm hGN hgr i hi j hj hij).2,
      (real F Nf hfm hFN hfr l hlm r hrm (hls.trans hsr)).2,
      (real G Ng hgm hGN hgr l hlm r hrm (hls.trans hsr)).2] at m
    simpa [hC] using m
  refine ⟨l, r, hls, hsr, hac, fun u hu => ⟨hfr u (hFN hu), hgr u (hGN hu)⟩, C, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hsr] with u hu
    exact tri s hsm u ⟨(hls.trans hu.1).le, hu.2.le⟩ hu.1
  have hU : {z : ℂ | (F.F (a.pos l)).re < (F.F z).re ∧ (F.F z).re < (F.F (a.pos r)).re ∧
      (G.F (a.pos l)).re < (G.F z).re ∧ (G.F z).re < (G.F (a.pos r)).re} ∈ 𝓝 (a.pos s) := by
    have cF : Continuous fun z => (F.F z).re := Complex.continuous_re.comp F.F.continuous
    have cG : Continuous fun z => (G.F z).re := Complex.continuous_re.comp G.F.continuous
    refine IsOpen.mem_nhds ?_ ?_
    · exact (isOpen_lt continuous_const cF).inter ((isOpen_lt cF continuous_const).inter
        ((isOpen_lt continuous_const cG).inter (isOpen_lt cG continuous_const)))
    · simp only [mem_setOf_eq, hf0, hg0, Complex.zero_re]
      exact ⟨hFe.1, hFe.2, hGe.1, hGe.2⟩
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  filter_upwards [Metric.ball_mem_nhds (a.pos s) hρ] with z hz
  intro D
  have hw : ∀ θ : unitInterval, a.pos s + (θ : ℝ) • (z - a.pos s) ∈ ball (a.pos s) ρ :=
    fun θ => by
    have h1 : ‖(θ : ℝ) • (z - a.pos s)‖ ≤ ‖z - a.pos s‖ := by
      rw [norm_smul, Real.norm_of_nonneg θ.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) θ.2.2
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact h1.trans_lt (by rwa [← dist_eq_norm])
  have cw : Continuous fun θ : unitInterval => a.pos s + (θ : ℝ) • (z - a.pos s) := by
    fun_prop
  have sl : ∀ H : Flattening, ∀ p q : ℂ, (H.F p).re < (H.F q).re →
      H.F q - H.F p ∈ Complex.slitPlane := fun H p q hpq =>
    Complex.mem_slitPlane_iff.2 (Or.inl (by rw [Complex.sub_re]; linarith))
  have base : ∀ i ∈ Icc l r, ∀ j ∈ Icc l r, i < j → D (a.pos i) (a.pos j) = C := by
    intro i hi j hj hij
    simp only [D]
    rw [(real F Nf hfm hFN hfr i hi j hj hij).2, (real G Ng hgm hGN hgr i hi j hj hij).2,
      sub_zero, sub_zero]
    exact tri i hi j hj hij
  refine ⟨?_, ?_, ?_⟩
  · have m := move_pair hfP hgP (x := fun _ => a.pos l)
      (y := fun θ => a.pos s + (θ : ℝ) • (z - a.pos s)) continuous_const cw
      (fun θ => sl F _ _ (hρU (hw θ)).1) (fun θ => sl G _ _ (hρU (hw θ)).2.2.1)
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, one_smul, zero_smul, add_zero,
      add_sub_cancel] at m
    exact m.trans (base l hlm s hsm hls)
  · have m := move_pair hfP hgP (y := fun _ => a.pos r)
      (x := fun θ => a.pos s + (θ : ℝ) • (z - a.pos s)) cw continuous_const
      (fun θ => sl F _ _ (hρU (hw θ)).2.1) (fun θ => sl G _ _ (hρU (hw θ)).2.2.2)
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, one_smul, zero_smul, add_zero,
      add_sub_cancel] at m
    exact m.trans (base s hsm r hrm hsr)
  have back : ∀ H H' : Flattening, ∀ N N' : Set ℝ,
      StrictMonoOn (fun t => (H.F (a.pos t)).re) N → Icc l r ⊆ N →
      (∀ t ∈ N, (H.F (a.pos t)).im = 0) → (∀ t ∈ N', (H'.F (a.pos t)).im = 0) →
      Icc l r ⊆ N' → (H.F (a.pos l)).re < (H.F z).re → (H.F z).re < (H.F (a.pos r)).re →
      (H.F z).im = 0 → (H'.F z).im = 0 := by
    intro H H' N N' _ hs him him' hs' h1 h2 h0
    have cH : ContinuousOn (fun t => (H.F (a.pos t)).re) (Icc l r) :=
      (Complex.continuous_re.comp H.F.continuous).comp_continuousOn hac
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (hls.trans hsr).le cH ⟨h1.le, h2.le⟩
    have : H.F (a.pos t) = H.F z :=
      Complex.ext hte (by rw [him t (hs ht), h0])
    rw [← H.F.injective this]
    exact him' t (hs' ht)
  have hz' := hρU hz
  exact ⟨back F G Nf Ng hfm hFN hfr hgr hGN hz'.1 hz'.2.1,
    back G F Ng Nf hgm hGN hgr hfr hFN hz'.2.2.1 hz'.2.2.2⟩

end IGBlueprint.Lib.N27_3
