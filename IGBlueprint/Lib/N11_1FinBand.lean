import IGBlueprint.Lib.N11_1FinTop
import IGBlueprint.Lib.N11_1FinMax
import IGBlueprint.Lib.N4_1CorrA

/-! # Node 11.1: two charts of one gate in a band -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric InnerProductSpace
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open IGBlueprint.Lib.N11_1FinMax (band_max)
open QuantumZipper (H)

namespace IGBlueprint.Lib.N11_1FinRail

/-- The maximum principle with two barriers: one blows up, the other covers a small tail. -/
theorem band_pair {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) {l R B : ℝ} (hB : 0 ≤ B)
    {v W₀ W₁ : ℂ → ℝ} (hv : HarmonicOnNhd v O) (hband : ∀ z ∈ O, |Real.log ‖z‖ - l| < R)
    (hb : ∀ z ∈ O, v z ≤ B) (h0 : HarmonicOnNhd W₀ O) (h00 : ∀ z ∈ O, 0 ≤ W₀ z)
    (h1 : HarmonicOnNhd W₁ O) (h10 : ∀ z ∈ O, 0 ≤ W₁ z)
    (hbd : ∀ p ∈ frontier O, |Real.log ‖p‖ - l| < R → (∀ᶠ z in 𝓝[O] p, 1 ≤ W₁ z) ∨
      ∀ η > 0, ∀ ε > 0, ∀ᶠ z in 𝓝[O] p, v z ≤ ε * W₀ z + η) :
    ∀ z ∈ O, v z ≤ B * W₁ z + √2 * B * Real.cosh ((Real.log ‖z‖ - l) / 2) / Real.cosh (R / 2) := by
  intro z hz
  have key : ∀ ε > 0, v z ≤ ε * W₀ z + (B * W₁ z +
      √2 * B * Real.cosh ((Real.log ‖z‖ - l) / 2) / Real.cosh (R / 2)) := fun ε hε => by
    have hW : HarmonicOnNhd (fun z => ε * W₀ z + B * W₁ z) O := fun p hp =>
      ((h0 p hp).const_smul (c := ε)).add ((h1 p hp).const_smul (c := B))
    have := band_max hO hOH hB hv hband hb hW
      (fun w hw => add_nonneg (mul_nonneg hε.le (h00 w hw)) (mul_nonneg hB (h10 w hw)))
      (fun p hp hpb η hη => ?_) z hz
    · linarith
    · rcases hbd p hp hpb with h | h
      · filter_upwards [h, self_mem_nhdsWithin] with w hw hwO
        have e1 := hb w hwO
        have e2 := mul_nonneg hε.le (h00 w hwO)
        have e3 := mul_le_mul_of_nonneg_left hw hB
        linarith
      · filter_upwards [h η hη ε hε, self_mem_nhdsWithin] with w hw hwO
        have e3 := mul_nonneg hB (h10 w hwO)
        linarith
  have hlim : Tendsto (fun ε : ℝ => ε * W₀ z + (B * W₁ z +
      √2 * B * Real.cosh ((Real.log ‖z‖ - l) / 2) / Real.cosh (R / 2))) (𝓝[>] 0)
      (𝓝 (0 * W₀ z + (B * W₁ z +
      √2 * B * Real.cosh ((Real.log ‖z‖ - l) / 2) / Real.cosh (R / 2)))) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _).add_const _
  rw [zero_mul, zero_add] at hlim
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

/-- A conformal chart onto the upper half plane, as far as it is needed. -/
structure Cht (D : Set ℂ) (N : ℂ → ℂ) : Prop where
  op : IsOpen D
  diff : DifferentiableOn ℂ N D
  inj : InjOn N D
  up : ∀ z ∈ D, 0 < (N z).im
  prop : ∀ K ⊆ H, IsCompact K → ∃ K' ⊆ D, IsCompact K' ∧ ∀ z ∈ D, N z ∈ K → z ∈ K'

variable {D D' : Set ℂ} {N N' F P P' : ℂ → ℂ}

theorem Cht.leave (h : Cht D N) {p : ℂ} (hp : p ∉ D) {K : Set ℂ} (hK : K ⊆ H) (hKc : IsCompact K) :
    ∀ᶠ z in 𝓝[D] p, N z ∉ K := by
  obtain ⟨K', h1, h2, h3⟩ := h.prop K hK hKc
  filter_upwards [nhdsWithin_le_nhds (h2.isClosed.isOpen_compl.mem_nhds fun h => hp (h1 h)),
    self_mem_nhdsWithin] with z hz hzD
  exact fun h => hz (h3 z hzD h)

/-- The gate read in the chart. -/
structure Gt (D : Set ℂ) (N F P : ℂ → ℂ) : Prop where
  ch : Cht D N
  maps : MapsTo F (box J 0 1) D
  Fd : DifferentiableOn ℂ F (box J 0 1)
  eq : ∀ z ∈ box J 0 1, P z = N (F z)
  rail : Rail P

theorem mv_im (h : Rail P) {ζ : ℂ} : (mv P ζ).im = (cf P).re * ζ.im / ‖ζ - P q‖ ^ 2 := by
  have h1 : (P q).im = 0 := h.real0 q (by simpa [q] using q_mem) (by simp [q])
  have h2 : (cf P).im = 0 := by
    rw [h.cf_real]
    simp
  rw [mv, Complex.div_im, Complex.normSq_eq_norm_sq, Complex.neg_im, Complex.neg_re, Complex.sub_im,
    h1, h2]
  ring

/-- Away from the pole the moved coordinate has small height near the boundary. -/
theorem mv_small (h : Rail P) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ K ⊆ H, IsCompact K ∧ ∀ ζ : ℂ, 0 < ζ.im → ζ ∉ K → ρ ≤ ‖ζ - P q‖ → (mv P ζ).im ≤ η := by
  have hc := h.cf_pos
  have h1 : (P q).im = 0 := h.real0 q (by simpa [q] using q_mem) (by simp [q])
  set R : ℝ := (cf P).re / η + ρ with hR
  set e : ℝ := η * ρ ^ 2 / (cf P).re with he
  have hR0 : 0 < R := by positivity
  have he0 : 0 < e := by positivity
  refine ⟨closedBall (P q) R ∩ {ζ | e ≤ ζ.im}, fun ζ hζ => lt_of_lt_of_le he0 hζ.2,
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im),
    fun ζ hζ hn hρζ => ?_⟩
  rw [mv_im h]
  have hpos : 0 < ‖ζ - P q‖ := hρ.trans_le hρζ
  rw [div_le_iff₀ (by positivity)]
  by_cases h2 : ζ ∈ closedBall (P q) R
  · have h3 : ζ.im < e := not_le.1 fun h => hn ⟨h2, h⟩
    have h4 : (cf P).re * ζ.im ≤ (cf P).re * e := by gcongr
    have h5 : (cf P).re * e = η * ρ ^ 2 := by
      rw [he]
      field_simp
    calc _ ≤ η * ρ ^ 2 := h4.trans_eq h5
      _ ≤ _ := by gcongr
  · rw [mem_closedBall, dist_eq_norm, not_le] at h2
    have h3 : ζ.im ≤ ‖ζ - P q‖ := by
      have := Complex.im_le_norm (ζ - P q)
      rwa [Complex.sub_im, h1, sub_zero] at this
    have h4 : (cf P).re ≤ η * ‖ζ - P q‖ := by
      have : (cf P).re / η ≤ ‖ζ - P q‖ := by linarith
      rwa [div_le_iff₀ hη, mul_comm] at this
    calc _ ≤ (η * ‖ζ - P q‖) * ‖ζ - P q‖ := by gcongr
      _ = _ := by ring

theorem mv_im_nonneg (h : Rail P) {ζ : ℂ} (hζ : 0 < ζ.im) : 0 ≤ (mv P ζ).im := by
  rw [mv_im h]
  have := h.cf_pos
  positivity

theorem mv_le' (h : Rail P) {ζ : ℂ} (hb : koebeCovConst * (1 / 10) * ‖cf P‖ ≤ ‖ζ - P q‖) :
    ‖mv P ζ‖ ≤ 5 / 2 * CT := by
  have hk := koebeCovConst_pos
  have hc : 0 < ‖cf P‖ := norm_pos_iff.2 h.cf_ne
  have h1 : 0 < ‖ζ - P q‖ := lt_of_lt_of_le (by positivity) hb
  rw [mv, norm_div, norm_neg, div_le_iff₀ h1, CT]
  calc ‖cf P‖ = 5 / 2 * (4 / koebeCovConst) * (koebeCovConst * (1 / 10) * ‖cf P‖) := by
        field_simp
        ring
    _ ≤ _ := by gcongr

/-- The part of the gate near the pole. -/
def qb : Set ℂ := box J 0 1 ∩ ball q (1 / 10)

theorem Gt.far (h : Gt D N F P) {z : ℂ} (hz : z ∈ D) (hn : z ∉ F '' qb) :
    koebeCovConst * (1 / 10) * ‖cf P‖ ≤ ‖N z - P q‖ := by
  refine h.rail.far_up (by norm_num) (by norm_num) (h.ch.up z hz) ?_
  rintro ⟨w, hw, he⟩
  refine hn ⟨w, hw, ?_⟩
  rw [h.eq w hw.1] at he
  exact h.ch.inj (h.maps hw.1) hz he

/-- The difference of the two moved coordinates is bounded. -/
theorem Gt.diff_le (h : Gt D N F P) (h' : Gt D' N' F P') {z : ℂ} (hz : z ∈ D) (hz' : z ∈ D') :
    ‖mv P (N z) - mv P' (N' z)‖ ≤ 5 * CT := by
  by_cases hn : z ∈ F '' qb
  · obtain ⟨w, hw, rfl⟩ := hn
    rw [← h.eq w hw.1, ← h'.eq w hw.1, ← th_box h.rail h'.rail hw.1]
    refine (th_norm h.rail h'.rail (box_wide hw.1)).trans ?_
    linarith [CT_pos]
  · refine (norm_sub_le _ _).trans ?_
    have e1 := mv_le' h.rail (h.far hz hn)
    have e2 := mv_le' h'.rail (h'.far hz' hn)
    linarith

/-- **The boundary values of the difference of the heights.** -/
theorem Gt.diff_bd (h : Gt D N F P) (h' : Gt D' N' F P') {O : Set ℂ} (hO : O ⊆ D ∩ D') {p : ℂ}
    (hp : p ∉ D) (hp' : p ∉ D') {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z in 𝓝[O] p, |(mv P (N z) - mv P' (N' z)).im| ≤ η := by
  have hCT := CT_pos
  have hc : 0 < koebeCovConst * (1 / 10) * ‖cf P‖ :=
    mul_pos (mul_pos koebeCovConst_pos (by norm_num)) (norm_pos_iff.2 h.rail.cf_ne)
  have hc' : 0 < koebeCovConst * (1 / 10) * ‖cf P'‖ :=
    mul_pos (mul_pos koebeCovConst_pos (by norm_num)) (norm_pos_iff.2 h'.rail.cf_ne)
  obtain ⟨K, hKH, hKc, hK⟩ := mv_small h.rail hc hη
  obtain ⟨K', hKH', hKc', hK'⟩ := mv_small h'.rail hc' hη
  -- a compact part of the gate
  set e : ℝ := min (η / (2 * CT * 3)) (1 / 2) with he
  have he0 : 0 < e := by positivity
  set C : Set ℂ := closedBall q (1 / 10) ∩ {z | e ≤ z.im} with hC
  have hCb : C ⊆ box J 0 1 := fun z hz => by
    have h1 := hz.1
    rw [mem_closedBall, dist_eq_norm] at h1
    have h2 := (Complex.abs_re_le_norm _).trans h1
    have h3 := (Complex.abs_im_le_norm _).trans h1
    rw [Complex.sub_re, q, Complex.ofReal_re, abs_le] at h2
    rw [Complex.sub_im, q, Complex.ofReal_im, sub_zero, abs_le] at h3
    exact ⟨⟨by linarith, by linarith⟩, lt_of_lt_of_le he0 hz.2, by linarith⟩
  have hCc : IsCompact C :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hFC : IsCompact (F '' C) := hCc.image_of_continuousOn (h.Fd.continuousOn.mono hCb)
  have hpC : p ∉ F '' C := fun ⟨w, hw, he⟩ => hp (he ▸ h.maps (hCb hw))
  have hOD : 𝓝[O] p ≤ 𝓝[D] p := nhdsWithin_mono _ fun z hz => (hO hz).1
  have hOD' : 𝓝[O] p ≤ 𝓝[D'] p := nhdsWithin_mono _ fun z hz => (hO hz).2
  filter_upwards [hOD (h.ch.leave hp hKH hKc), hOD' (h'.ch.leave hp' hKH' hKc'),
    nhdsWithin_le_nhds (hFC.isClosed.isOpen_compl.mem_nhds hpC), self_mem_nhdsWithin]
    with z hz1 hz2 hz3 hzO
  have hzD := (hO hzO).1
  have hzD' := (hO hzO).2
  by_cases hn : z ∈ F '' qb
  · obtain ⟨w, hw, rfl⟩ := hn
    rw [← h.eq w hw.1, ← h'.eq w hw.1, ← th_box h.rail h'.rail hw.1]
    have h1 : w.im < e := not_le.1 fun hle => hz3 ⟨w, ⟨ball_subset_closedBall hw.2, hle⟩, rfl⟩
    have h2 : |w.re| ≤ 18 / 5 := by
      have h3 := hw.2
      rw [mem_ball, dist_eq_norm] at h3
      have h4 := (Complex.abs_re_le_norm _).trans_lt h3
      rw [Complex.sub_re, q, Complex.ofReal_re, abs_lt] at h4
      rw [abs_le]
      constructor <;> linarith
    have h3 := im_small (C := 2 * CT) ((th_diff h.rail h'.rail).continuousOn.mono fun v hv =>
      ⟨hv.1, by linarith [hv.2.1], hv.2.2⟩) ((th_diff h.rail h'.rail).mono box_wide)
      (th_real h.rail h'.rail) (fun v hv => th_norm h.rail h'.rail ⟨hv.1, by linarith [hv.2.1], hv.2.2⟩)
      h2 hw.1.2.1.le (h1.le.trans (min_le_right _ _))
    refine h3.trans ?_
    have h4 : w.im ≤ η / (2 * CT * 3) := h1.le.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h4
    linarith
  · have e1 := hK (N z) (h.ch.up z hzD) hz1 (h.far hzD hn)
    have e2 := hK' (N' z) (h'.ch.up z hzD') hz2 (h'.far hzD' hn)
    have e3 := mv_im_nonneg h.rail (h.ch.up z hzD)
    have e4 := mv_im_nonneg h'.rail (h'.ch.up z hzD')
    rw [Complex.sub_im, abs_le]
    constructor <;> linarith

end IGBlueprint.Lib.N11_1FinRail
