import IGBlueprint.Lib.N72_7FinAbdDom
import IGBlueprint.Lib.N72_7FinAbkRpt
import IGBlueprint.Lib.N72_7FinAbkJoi
import IGBlueprint.Lib.N10_8FinSep

/-!
# Node 72.7, `AbkDom`: the pocket

`near_place`: points of the disc near `y` come from places near `η`. `pocket`: after the cut the places joined to `η` off all turns of the lifted path are a small set `M`, and its
image is the whole part of the disc at `y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_7Fin.Abk
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_3Fin.Lap (em_cont em_int em_near)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {r : Radial} {τ σ : ℝ≥0} {α g η y : ℝ}

theorem trace_cl (hw : Whole r) (s : ℝ≥0) : IsClosed (r.trace s) := (N64_8Fin.trace_closed hw s).isClosed

/-- The disc near `y` belongs to the domain at the time `τ`. -/
theorem near_dom (hw : Whole r) (h : Fr r.W τ α g) (hy : y ∈ Ioc α g) : ∃ θ > 0, ∀ p ∈ D, ‖p - cis y‖ < θ → p ∈ r.dom τ := by
  have h1 : cis y ∈ (r.trace τ)ᶜ := fun ⟨u, hu, e⟩ => h.clear y hy u hu.2 e
  obtain ⟨θ, hθ, h2⟩ := Metric.isOpen_iff.1 (trace_cl hw τ).isOpen_compl _ h1
  refine ⟨θ, hθ, fun p hp hpy => ?_⟩
  obtain ⟨q, hq, hqy⟩ := Metric.mem_closure_iff.1 (h.alive y hy) θ hθ
  have h3 : IsPreconnected (ball (cis y) θ ∩ D) := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hq' : q ∈ connectedComponentIn (D \ r.trace τ) 0 := by rw [← N64_8Fin.dom_comp hw]; exact hq
  rw [N64_8Fin.dom_comp hw, connectedComponentIn_eq hq']
  have h4 : q ∈ ball (cis y) θ ∩ D := ⟨by rwa [mem_ball, dist_comm], (dom_off hw hq).1⟩
  have h5 : ball (cis y) θ ∩ D ⊆ D \ r.trace τ := fun z hz => ⟨hz.2, h2 hz.1⟩
  have h6 : p ∈ ball (cis y) θ ∩ D := ⟨by rwa [mem_ball, dist_eq_norm], hp⟩
  exact h3.subset_connectedComponentIn h4 h5 h6

/-- **Points of the disc near `y` come from places near `η`.** -/
theorem near_place (hw : Whole r) (h : Fr r.W τ α g) (hy : y ∈ Ioc α g) (e : N72_3Fin.Lap.em r.W τ η = y) {κ : ℝ} (hκ : 0 < κ) :
    ∃ θ > 0, ∀ p ∈ D, ‖p - cis y‖ < θ → ∃ z : ℂ, 0 < z.im ∧ ‖z - η‖ < κ ∧ gg r τ z = p := by
  have hA := h.gen
  obtain ⟨θ₀, hθ₀, h0⟩ := near_dom hw h hy
  by_contra! hno
  have hcis : ‖cis y‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hm : ∀ n : ℕ, 0 < min (1 / ((n : ℝ) + 1)) (min θ₀ (1 / 2)) := fun n => lt_min (by positivity) (lt_min hθ₀ (by norm_num))
  choose p hpD hpy hp using fun n : ℕ => hno _ (hm n)
  have hpn : ∀ n, 1 / 2 < ‖p n‖ := fun n => by
    have h1 := (hpy n).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := norm_sub_norm_le (cis y) (p n)
    rw [norm_sub_rev, hcis] at h2; linarith
  choose z hz hzr hzp using fun n => gg_surj hA (h0 _ (hpD n) ((hpy n).trans_le ((min_le_right _ _).trans (min_le_left _ _)))) (norm_pos_iff.1 (by linarith [hpn n])) (η - 1 / 2)
  obtain ⟨C, hC⟩ := em_near (T := τ) hA
  have him : ∀ n, (z n).im ≤ (C + Real.log 2) / (2 * π) := fun n => by
    have h1 := (Complex.abs_im_le_norm _).trans (hC (z n) (hz n).le)
    have h3 : (N72_3Fin.Lap.em r.W τ (z n) - 2 * π * z n).im = (N72_3Fin.Lap.em r.W τ (z n)).im - 2 * π * (z n).im := by simp [Complex.mul_im]
    rw [h3] at h1
    have h4 : -Real.log 2 < -(N72_3Fin.Lap.em r.W τ (z n)).im := by
      have h5 := hpn n
      rw [← hzp n] at h5
      unfold gg at h5
      rw [Complex.norm_exp, ← Real.log_lt_iff_lt_exp (by norm_num), one_div, Real.log_inv] at h5
      simpa using h5
    rw [le_div_iff₀ Real.two_pi_pos]
    have := (abs_le.1 h1).1
    linarith
  have hK : IsCompact (closedBall (0 : ℂ) (|η| + 1 / 2 + (C + Real.log 2) / (2 * π)) ∩ ({z | 0 ≤ z.im} ∩ {z | z.re ∈ Icc (η - 1 / 2) (η + 1 / 2)})) :=
    (isCompact_closedBall _ _).inter_right ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_Icc.preimage Complex.continuous_re))
  obtain ⟨w, ⟨-, hw1, hw2⟩, φ, hφ, hl⟩ := hK.tendsto_subseq (x := z) fun n => by
    have h1 := hzr n
    have h2 : (z n).re ∈ Icc (η - 1 / 2) (η + 1 / 2) := ⟨h1.1, by linarith [h1.2]⟩
    refine ⟨?_, (hz n).le, h2⟩
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (by rw [abs_of_pos (hz n)]; exact him n))
    rw [abs_le]
    constructor
    · linarith [h2.1, neg_abs_le η]
    · linarith [h2.2, le_abs_self η]
  have h4 : Tendsto (fun n => gg r τ (z (φ n))) atTop (𝓝 (gg r τ w)) :=
    ((gg_cont hA) w hw1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun n => (hz _).le⟩)
  have h5 : Tendsto (fun n => gg r τ (z (φ n))) atTop (𝓝 (cis y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [hzp]; exact (hpy _).le.trans (min_le_left _ _)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have h6 := tendsto_nhds_unique h4 h5
  rw [cis_exp] at h6
  obtain ⟨n, h7⟩ := exp_eq h6
  have h8 : N72_3Fin.Lap.em r.W τ (w + (-n : ℤ)) = y := by rw [em_int hA, h7]; push_cast; ring
  have h9 := h.uniq hy (nn_int hw1 _) (by simp) h8 e
  have h10 : w.re - n = η := by have := congrArg Complex.re h9; simpa [sub_eq_add_neg] using this
  have hn : n = 0 := by
    have h11 := hw2.1
    have h12 := hw2.2
    have : (n : ℝ) < 1 := by linarith
    have a1 : n < 1 := by exact_mod_cast this
    have : (-1 : ℝ) < n := by linarith
    have a2 : -1 < n := by exact_mod_cast this
    omega
  rw [hn] at h9
  have h11 : w = η := by simpa using h9
  have h12 : Tendsto (fun n => ‖z (φ n) - η‖) atTop (𝓝 0) := by rw [← tendsto_iff_norm_sub_tendsto_zero, ← h11]; exact hl
  obtain ⟨n, hn⟩ := (h12.eventually_lt_const hκ).exists
  exact hp _ _ (hz _) hn (hzp _)

/-- The free places at the time `τ + σ`. -/
def Fp (r : Radial) (τ σ : ℝ≥0) : Set ℂ := {z | 0 < z.im} ∩ gg r τ ⁻¹' (r.trace (τ + σ))ᶜ

theorem fp_open (hw : Whole r) (hA : AllGen r.W) : IsOpen (Fp r τ σ) :=
  ((gg_cont hA).mono fun _ hz => le_of_lt hz).isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_im) (trace_cl hw _).isOpen_compl

theorem fp_int (hA : AllGen r.W) {z : ℂ} (hz : z ∈ Fp r τ σ) (n : ℤ) : z + n ∈ Fp r τ σ :=
  ⟨by have : 0 < z.im := hz.1
      show 0 < (z + n).im; simpa using this, by show gg r τ (z + n) ∉ _; rw [gg_int hA]; exact hz.2⟩

theorem fp_cv (hA : AllGen r.W) {z : ℂ} (hz : z ∈ Fp r τ σ) {u : ℝ≥0} (hu : u ≤ σ) : cv (r.rest τ) u ≠ z := fun e => hz.2 (by
  rw [← e, ← tip_gg hA]; exact ⟨τ + u, ⟨bot_le, add_le_add_right hu τ⟩, rfl⟩)

/-- `y` is not met up to `τ + σ`. -/
theorem off_y (h : Fr r.W τ α g) (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hy : y ∈ Ioc α g) (e : N72_3Fin.Lap.em r.W τ η = y)
    (hn : ∀ u ≤ σ, ‖cv (r.rest τ) u‖ < 1 / 2) (hf : ∀ u ≤ σ, cv (r.rest τ) u ≠ (η : ℂ)) : cis y ∉ r.trace (τ + σ) := fun ht => by
  have hA := h.gen
  rcases trace_cases ht with ⟨u, hu, h1⟩ | ⟨u, hu, h1⟩
  · exact h.clear y hy u hu.2 h1
  · rw [tip_gg hA, cis_exp] at h1
    obtain ⟨n, h2⟩ := exp_eq h1.symm
    have h3 : N72_3Fin.Lap.em r.W τ (cv (r.rest τ) u + (-n : ℤ)) = y := by rw [em_int hA, h2]; push_cast; ring
    have h4 := h.uniq hy (nn_int (cv_nn' hA u) _) (by simp) h3 e
    have h5 : (cv (r.rest τ) u).re - n = η := by have := congrArg Complex.re h4; simpa [sub_eq_add_neg] using this
    have h6 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (hn u hu))
    have hn0 : n = 0 := by
      have : (n : ℝ) < 1 := by linarith [hη.1, h6.2]
      have a1 : n < 1 := by exact_mod_cast this
      have : (-1 : ℝ) < n := by linarith [hη.2, h6.1]
      have a2 : -1 < n := by exact_mod_cast this
      omega
    rw [hn0] at h4
    exact hf u hu (by simpa using h4)

/-- **The pocket.** -/
theorem pocket (hw : Whole r) (h : Fr r.W τ α g) {ρ : ℝ} (hρ : ρ ≤ 1 / 12) (hη : η ∈ Ioo 0 ρ) (hy : y ∈ Ioc α g) (e : N72_3Fin.Lap.em r.W τ η = y)
    (hn : ∀ u ≤ σ, ‖cv (r.rest τ) u‖ < ρ) (hf : ∀ u ≤ σ, cv (r.rest τ) u ≠ (η : ℂ)) {ξ : ℝ} (hξ : η < ξ) (hl : cv (r.rest τ) σ = (ξ : ℂ)) :
    ∃ M : Set ℂ, Mp r τ η σ M ∧ (∀ z ∈ M, ‖z‖ ≤ 3 * ρ) ∧
      ∀ V : Set Sph, IsPreconnected V → V ⊆ disc \ (r.arc (τ + σ)).trace → cpt y ∈ closure V → V ⊆ Gg r τ '' M := by
  have hA := h.gen
  have hη2 : η ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hη.1, by linarith [hη.2]⟩
  have hoff := off_y h hη2 hy e (fun u hu => (hn u hu).trans_le (by linarith)) hf
  have hop := fp_open (τ := τ) (σ := σ) hw hA
  have hgη : gg r τ η = cis y := by unfold gg; rw [e, cis_exp]
  -- a half disc about `η`
  obtain ⟨κ, hκ, hB⟩ : ∃ κ > 0, ∀ z : ℂ, 0 < z.im → ‖z - η‖ < κ → z ∈ Fp r τ σ := by
    have h1 := ((gg_cont (τ := τ) hA) (η : ℂ) (by simp)).tendsto.eventually ((trace_cl hw (τ + σ)).isOpen_compl.mem_nhds (by rw [hgη]; exact hoff))
    obtain ⟨κ, hκ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨κ, hκ, fun z hz hzη => ⟨hz, h2 ⟨by rwa [mem_ball, dist_eq_norm], le_of_lt hz⟩⟩⟩
  set B : Set ℂ := ball (η : ℂ) κ ∩ {z | 0 < z.im} with hBd
  have hBF : B ⊆ Fp r τ σ := fun z hz => hB z hz.2 (by have := hz.1; rwa [mem_ball, dist_eq_norm] at this)
  have hBp : IsPreconnected B := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hupB : ∀ t ∈ Ioo 0 κ, (⟨η, t⟩ : ℂ) ∈ B := fun t ht => by
    refine ⟨?_, ht.1⟩
    rw [mem_ball, dist_eq_norm]
    have : (⟨η, t⟩ : ℂ) - η = (t : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
  have hm₀ := hupB (κ / 2) ⟨by positivity, by linarith⟩
  set M := connectedComponentIn (Fp r τ σ) ⟨η, κ / 2⟩ with hM
  have hMF : M ⊆ Fp r τ σ := connectedComponentIn_subset _ _
  have hBM : B ⊆ M := hBp.subset_connectedComponentIn hm₀ hBF
  have hMp : IsPreconnected M := isPreconnected_connectedComponentIn
  have hadh : (η : ℂ) ∈ closure M := by
    refine mem_closure_of_tendsto (tendsto_nhdsWithin_iff.1 (up_tend η)).1 ?_
    filter_upwards [Ioo_mem_nhdsGT hκ] with t ht using hBM (hupB t ht)
  -- it is small
  have hsm : ∀ z ∈ M, ‖z - η‖ ≤ 2 * ρ := fun z hz => by
    by_contra hbig
    have hcs : ContinuousOn (fun w : ℂ => w - η) univ := by fun_prop
    have hJc : Continuous fun u => cv (r.rest τ) u - η := (Fnr.cv_cont (N28_1Fin.allGen_shift hA τ)).sub continuous_const
    obtain ⟨w, ⟨m, hm, e1⟩, ⟨u, hu, e2⟩⟩ := N10_8Fin.cross_far (J := (fun u => cv (r.rest τ) u - η) '' Icc 0 σ) (K := (fun w : ℂ => w - η) '' insert (η : ℂ) M)
      (isCompact_Icc.image hJc) (isPreconnected_Icc.image _ hJc.continuousOn)
      (by rintro _ ⟨u, -, rfl⟩; simpa using cv_nn' hA u) (xL := -η) (xR := ξ - η) (by linarith [hη.1]) (by linarith)
      ⟨0, ⟨le_rfl, bot_le⟩, by show cv _ 0 - _ = _; rw [cv_zero (N28_1Fin.allGen_shift hA τ)]; push_cast; ring⟩ ⟨σ, ⟨bot_le, le_rfl⟩, by show cv _ σ - _ = _; rw [hl]; push_cast; ring⟩
      ((hMp.subset_closure (subset_insert _ _) (insert_subset hadh subset_closure)).image _ (hcs.mono (subset_univ _)))
      (by
        rintro _ ⟨w, rfl | hw, rfl⟩
        · simp
        · have : 0 < w.im := (hMF hw).1
          simpa using this.le) ⟨η, mem_insert _ _, sub_self _⟩ ⟨z, Or.inr hz, rfl⟩ (by
        rintro _ ⟨u, hu, rfl⟩
        have h1 := norm_sub_le (cv (r.rest τ) u) (η : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη.1] at h1
        have := hn u hu.2
        have := not_le.1 hbig
        show ‖_ - _‖ < ‖z - η‖
        linarith [hη.2])
    have h3 : cv (r.rest τ) u = m := sub_left_injective (e2.trans e1.symm)
    rcases hm with rfl | hm
    · exact hf u hu.2 h3
    · exact fp_cv hA (hMF hm) hu.2 h3
  have hsm3 : ∀ z ∈ M, ‖z‖ ≤ 3 * ρ := fun z hz => by
    have h1 := norm_add_le (z - η) (η : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη.1] at h1
    linarith [hsm z hz, hη.2]
  refine ⟨M, ⟨hMp, fun z hz => ⟨(hMF hz).1, ?_⟩, fun z hz u hu => fp_cv hA (hMF hz) hu, hadh⟩, hsm3, fun V hV hVs hVy => ?_⟩
  · -- the bound with room
    have h1 := hsm z hz
    have h2 := norm_add_le (z - η) (η : ℂ)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη.1] at h2
    linarith [hη.2]
  -- the image is open, and closed in the disc without the path
  have hGg : Gg r τ '' M = pt '' (gg r τ '' M) := by rw [image_image]; rfl
  have hMo : IsOpen M := hop.connectedComponentIn
  have hOo : IsOpen (Gg r τ '' M) := by
    rw [hGg]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (gg_open hA hMo fun z hz => (hMF hz).1)
  refine hV.subset_of_closure_inter_subset hOo ?_ ?_
  · obtain ⟨θ, hθ, h1⟩ := near_place hw h hy e hκ
    obtain ⟨_, ⟨p, hp, rfl⟩, hpV⟩ := mem_closure_iff.1 hVy (pt '' ball (cis y) θ) (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball) ⟨_, mem_ball_self hθ, rfl⟩
    have hpD : p ∈ D := by obtain ⟨p', hp', e'⟩ := (hVs hpV).1; rwa [← OnePoint.coe_injective e']
    obtain ⟨z, hz, hzη, hzp⟩ := h1 p hpD (by rwa [mem_ball, dist_eq_norm] at hp)
    exact ⟨pt p, hpV, z, hBM ⟨by rwa [mem_ball, dist_eq_norm], hz⟩, by show pt (gg r τ z) = _; rw [hzp]⟩
  · rintro q ⟨hq, hqV⟩
    obtain ⟨⟨p, hp, rfl⟩, hpt⟩ := hVs hqV
    have hpt' : p ∉ r.trace (τ + σ) := fun h1 => hpt (by rw [hw.arc_trace]; exact ⟨p, h1, rfl⟩)
    have hpτ : p ∉ r.trace τ := fun ⟨u, hu, h1⟩ => hpt' ⟨u, ⟨hu.1, hu.2.trans le_self_add⟩, h1⟩
    have hsub : Gg r τ '' M ⊆ pt '' r.dom τ := by rw [hGg]; exact image_mono (by rintro _ ⟨z, hz, rfl⟩; exact gg_mem hA (hMF hz).1)
    obtain ⟨p', hp', e'⟩ := dom_adh hw τ (u := pt p) ⟨⟨p, hp, rfl⟩, fun h1 => hpτ (by rw [hw.arc_trace] at h1; obtain ⟨p', h2, e'⟩ := h1; rwa [← OnePoint.coe_injective e'])⟩
      (closure_mono hsub hq)
    obtain rfl : p' = p := OnePoint.coe_injective e'
    -- `p` is not the centre
    have hK : IsCompact (closedBall (0 : ℂ) (3 * ρ) ∩ {z | 0 ≤ z.im}) := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    have hKc : IsClosed (Gg r τ '' (closedBall (0 : ℂ) (3 * ρ) ∩ {z | 0 ≤ z.im})) :=
      (hK.image_of_continuousOn (OnePoint.continuous_coe.comp_continuousOn ((gg_cont hA).mono inter_subset_right))).isClosed
    have h0 : p' ≠ 0 := by
      have hMK : M ⊆ closedBall (0 : ℂ) (3 * ρ) ∩ {z | 0 ≤ z.im} := fun z hz => ⟨by rw [mem_closedBall_zero_iff]; exact hsm3 z hz, by have h5 : 0 < z.im := (hMF hz).1; exact h5.le⟩
      obtain ⟨z, -, hz⟩ := closure_minimal (image_mono hMK) hKc hq
      rw [← OnePoint.coe_injective hz]; exact Complex.exp_ne_zero _
    obtain ⟨z, hz, -, hzp⟩ := gg_surj hA hp' h0 0
    have hzF : z ∈ Fp r τ σ := ⟨hz, by show gg r τ z ∉ _; rw [hzp]; exact hpt'⟩
    obtain ⟨δ, hδ, hδF⟩ := Metric.isOpen_iff.1 hop z hzF
    have h3 : IsOpen (pt '' (gg r τ '' ball z δ)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (gg_open hA isOpen_ball fun w hw => (hδF hw).1)
    obtain ⟨_, ⟨_, ⟨w, hw', rfl⟩, rfl⟩, ⟨m, hm, e3⟩⟩ := mem_closure_iff.1 hq _ h3 ⟨p', ⟨z, mem_ball_self hδ, hzp⟩, rfl⟩
    obtain ⟨n, hn'⟩ := gg_eq hA (hMF hm).1 (hδF hw').1.le (OnePoint.coe_injective e3 : gg r τ m = gg r τ w)
    have h4 : ball (z + n) δ ⊆ Fp r τ σ := fun q hq' => by
      have h5 := fp_int hA (hδF (show q + (-n : ℤ) ∈ ball z δ by
        rw [mem_ball, dist_eq_norm] at hq' ⊢
        have : q + ((-n : ℤ) : ℂ) - z = q - (z + n) := by push_cast; ring
        rwa [this])) n
      have h6 : q + ((-n : ℤ) : ℂ) + n = q := by push_cast; ring
      rwa [h6] at h5
    have hmb : m ∈ ball (z + (n : ℂ)) δ := by
      rw [hn', mem_ball, dist_eq_norm, add_sub_add_right_eq_sub, ← dist_eq_norm]; exact hw'
    have h7 : ball (z + (n : ℂ)) δ ⊆ M := by
      rw [hM, connectedComponentIn_eq hm]
      exact (convex_ball _ _).isPreconnected.subset_connectedComponentIn hmb h4
    exact ⟨z + n, h7 (mem_ball_self hδ), by show pt (gg r τ (z + n)) = _; rw [gg_int hA, hzp]⟩

end IGBlueprint.Lib.N72_7Fin.Abd
