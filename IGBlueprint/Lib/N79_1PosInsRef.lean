import IGBlueprint.Lib.N79_1PosInsCvp
import IGBlueprint.Lib.N79_1PosIds
import IGBlueprint.Lib.N79_1PosFldShf
import IGBlueprint.Lib.N79_1PosLanWrd
import IGBlueprint.Lib.N10_7FinAwl
import IGBlueprint.Lib.N7_3FinTrav
import IGBlueprint.Lib.N63_1FinCvd
import IGBlueprint.Lib.N11_3FinStpB
import IGBlueprint.Lib.N27_4_MapArc

/-!
# `InsideStep`: the reference chord in the band is locally a disc ray

`Inner`: a curve which is simple and, near each interior time in the strip, a piece of a disc ray of the field of the window.
`ae_inner`: the reference path of the band has this property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N79_1Pos.Fld (wide wide_adm win_le isOpen_band band_coe band_mono band_bounded band_nonempty)
open IGBlueprint.Lib.N80_3Fin (RibbonFits)

variable {p : PairParameters} {I : AnnularCut} {m : Bool → ℝ} {η : ℝ} {j : Bool} {T : Tube}

/-- Near each interior time in the strip the curve is a piece of a disc ray of the field of the window. -/
def Inner (p : PairParameters) (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) (z : ℕ → ℂ) (h : Fld (bandWin I m η j)) (G : Curve) : Prop :=
  ∀ u ∈ Ioo (0:ℝ) 1, G.run u ∈ I.strip → G.Simple ∧ ∃ (i : ℕ) (c : ℂ) (δ η' ε : ℚ), ratPoint c ∧ z i ∈ ball c (δ:ℝ) ∧ (δ:ℝ) < η' ∧
    (η':ℝ) < ε ∧ 2 * (ε:ℝ) < π ∧ closedBall c (ε:ℝ) ⊆ points (bandWin I m η j) ∧
      ∃ x y : ℝ, 0 ≤ x ∧ x < u ∧ u < y ∧ y ≤ 1 ∧ (G.part x y).subarc (discRay p.q c (z i) δ η' ε h)

theorem small_ball {c w : ℂ} {ε : ℝ} (h0 : 0 < ε) (h : closedBall c ε ⊆ ball w 1) : 2 * ε < π := by
  have h1 : c + (ε:ℂ) ∈ ball w 1 := h (by simp [abs_of_pos h0])
  have h2 : c - (ε:ℂ) ∈ ball w 1 := h (by simp [abs_of_pos h0])
  have h3 := dist_triangle_right (c + (ε:ℂ)) (c - (ε:ℂ)) w
  have h4 : dist (c + (ε:ℂ)) (c - (ε:ℂ)) = 2 * ε := by
    rw [dist_eq_norm, show c + (ε:ℂ) - (c - (ε:ℂ)) = ((2 * ε : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [mem_ball] at h1 h2
  linarith [Real.pi_gt_three]

theorem points_wide : points (wide I m η j) = band I m j (2 * η) := band_coe I m j _

theorem points_win : points (bandWin I m η j) = band I m j (3 / 2 * η) := band_coe I m j _

/-- The chart and the two readings of one field. -/
theorem tube_conf (hT : T.fits p I m η j) :
    Extended T.chart half (onSphere (wide I m η j)) ∧
      Conf hWin (wide I m η j) (localCoord T.chart) (localCoord (InverseOn T.chart half)) T.arg := by
  have h : Extended T.chart half (onSphere (wide I m η j)) := by
    show Extended _ _ (pt '' points _); rw [points_wide]; exact hT.1.1
  exact ⟨h, (conf_window h.1 hT.2.1).2⟩

theorem read_restrict (hs : 0 < I.modulus) (hη : 0 < η) (hT : T.fits p I m η j) {O : Window} (hO : O ≤ wide I m η j) (h : HField) :
    restrictField O (T.read p (wide I m η j) h) = T.read p O h := by
  have C := (tube_conf hT).2
  exact N21_2.restrictField_pullAdd hO C.gd C.gi C.gmaps
    (continuousOn_const.mul (C.acont.comp C.gd.continuousOn C.gmaps)) h

/-- Cut a subarc at a time. -/
theorem subarc_cut {K R : Curve} {σ x y u : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hx : 0 ≤ x) (hxu : x < σ * u) (huy : σ * u < y) (hy : y ≤ 1)
    (hu : u < 1) (h : (K.part x y).subarc R) :
    ∃ x' y', 0 ≤ x' ∧ x' < u ∧ u < y' ∧ y' ≤ 1 ∧ ((K.part 0 σ).part x' y').subarc R := by
  have hxy : x < y := hxu.trans huy
  have hxσ : x < σ := hxu.trans (by nlinarith)
  have h1 : x < min y σ := lt_min hxy hxσ
  have h2 : σ * u < min y σ := lt_min huy (by nlinarith)
  have hm : 0 < min y σ := hx.trans_lt h1
  refine ⟨x / σ, min y σ / σ, div_nonneg hx hσ.le, by rwa [div_lt_iff₀' hσ], by rwa [lt_div_iff₀' hσ],
    (div_le_one hσ).2 (min_le_right _ _), ?_⟩
  rw [N50_2Fin.TailE.part_part K ⟨hσ.le, hσ1⟩ ⟨div_nonneg hx hσ.le, (div_le_one hσ).2 hxσ.le⟩
    ⟨div_nonneg hm.le hσ.le, (div_le_one hσ).2 (min_le_right _ _)⟩, mul_div_cancel₀ _ hσ.ne', mul_div_cancel₀ _ hσ.ne']
  refine N63_1Fin.subarc_trans ?_ h
  obtain ⟨κ, -, -, -, kma, kmo, hk⟩ := N63_1Fin.sub_clock K x y
  have hd : 0 < y - x := by linarith
  set b := (min y σ - x) / (y - x) with hb
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hd.le
  have hb1 : b ≤ 1 := (div_le_one hd).2 (by linarith [min_le_left y σ])
  have he := hk 0 b le_rfl hb0 hb1
  rw [mul_zero, add_zero, hb, mul_div_cancel₀ _ hd.ne', add_sub_cancel] at he
  have m0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have mb : b ∈ Icc (0:ℝ) 1 := ⟨hb0, hb1⟩
  exact ⟨κ 0, kma m0, κ b, ⟨kmo m0 mb hb0, (kma mb).2⟩, he⟩

/-- **The reference path.** -/
theorem ae_inner (hp : p.good) (hs : 0 < I.modulus) (hη : 0 < η) (hT : T.fits p I m η j) {z : ℕ → ℂ} (hz : denseList (wide I m η j) z) :
    ∀ᵐ x ∂paired p.q T.word, Inner p I m η j z (T.read p (bandWin I m η j) x.2) (T.path I m η j x.1) := by
  have hq : flowing p.q := hp.1
  have hw := hT.2.2.2.1
  obtain ⟨hf, C⟩ := tube_conf hT
  have hWt : wide I m η j ≠ ⊤ := fun e => by
    have h1 : points (wide I m η j) = univ := by rw [e]; rfl
    rw [points_wide] at h1
    have h2 : (0:ℂ) ∈ band I m j (2 * η) := h1 ▸ mem_univ _
    exact lt_irrefl _ h2.1.1
  have h1 := ae_cover hq hw hf hT.2.1 wide_adm hWt hz
  have h2 : ∀ᵐ c ∂chordal p.q T.word, (c.map T.chart).Simple ∧ (c.map T.chart).start = I.start j := by
    have h3 := N79_1PosLan.cht_of hs hη hT
    have hinj : InjOn T.chart (closure half) := N79_1PosLan.inj_ext h3.chart (fun ⟨w, hw, e⟩ => by
        have e1 := OnePoint.coe_injective e
        have h4 := hw.1.2
        rw [e1] at h4; simp at h4) N79_1PosLan.band_convex band_bounded fun w hw => hw.1.1
    filter_upwards [N5_2.ae_chordal_simple_ready hq hw, N11_3Fin.ae_trace_half ⟨hq.1, by linarith [hq.2]⟩ hw,
      N15_1.ae_start_ready hq.1 hw] with c c1 c2 c3
    refine ⟨N7_3Fin.simple_map c1 c2 hf.2 hinj, ?_⟩
    rw [N27_4.start_map_eq isClosed_closure.isCompact c2 hf.2, c3]; exact hT.1.2.1
  rw [← N4_5ZT.paired_fst hq.1 hw.1] at h2
  filter_upwards [h1, ae_of_ae_map measurable_fst.aemeasurable h2] with x x1 x2'
  obtain ⟨x2, x3⟩ := x2'
  have hcov := x1 x2
  set K := x.1.map T.chart with hK
  set σ := K.firstTime (pt '' mouth I m j η)ᶜ with hσ
  have hσI : σ ∈ Icc (0:ℝ) 1 := N15_3G1Cut.firstTime_mem K _
  intro u hu hus
  have hG : T.path I m η j x.1 = K.part 0 σ := rfl
  rw [hG] at hus ⊢
  have hrun : (K.part 0 σ).run u = K.run (σ * u) := N1_1.part_run K hσI ⟨hu.1.le, hu.2.le⟩
  rw [hrun] at hus
  have hσ0 : 0 < σ := by
    refine lt_of_le_of_ne hσI.1 fun e => ?_
    rw [← e, zero_mul] at hus
    obtain ⟨w, hw, e1⟩ := hus
    have h4 : K.run 0 = I.start j := x3
    rw [h4] at e1
    have e2 := OnePoint.coe_injective e1
    have h5 := hw.1
    rw [e2] at h5; simp at h5
  have hlt : σ * u < σ := by nlinarith [hu.2]
  have h0 : 0 < σ * u := mul_pos hσ0 hu.1
  have hmo : K.run (σ * u) ∈ pt '' mouth I m j η := by
    by_contra h
    exact absurd (N15_3G1Cut.firstTime_le ⟨h0.le, hlt.le.trans hσI.2⟩ h) (not_le.2 hlt)
  obtain ⟨w, hw, hw'⟩ := hmo
  have hwr : 0 < w.re := by
    obtain ⟨w', h5, h6⟩ := hus
    rw [← hw'] at h6
    rw [← OnePoint.coe_injective h6]; exact h5.1
  have hwb : w ∈ points (bandWin I m η j) := by
    rw [points_win]
    exact band_mono hs (by linarith) (⟨⟨hwr, hw.1.2⟩, hw.2⟩ : w ∈ band I m j η)
  obtain ⟨i, c, δ, η', ε, a1, a2, a3, a4, a5, a, b, b1, b2, b3, b4, b5⟩ := hcov (σ * u) ⟨h0, hlt.trans_le hσI.2⟩
    (points (bandWin I m η j) ∩ ball w 1) ((bandWin I m η j).2.inter isOpen_ball) (fun v hv => win_le hη hs hv.1) w
    ⟨hwb, mem_ball_self one_pos⟩ hw'.symm
  have hε : (0:ℝ) < ε := ((pos_of_mem_ball a2).trans a3).trans a4
  refine ⟨N4_5B.simple_part x2 le_rfl hσ0 hσI.2, i, c, δ, η', ε, a1, a2, a3, a4, small_ball hε (a5.trans inter_subset_right),
    a5.trans inter_subset_left, subarc_cut hσ0 hσI.2 b1 b2 b3 b4 hu.2 ?_⟩
  have hO : win (ball c (η':ℝ)) ≤ bandWin I m η j := by
    change points _ ⊆ points _
    rw [N79_1.points_disc]
    exact ((ball_subset_ball a4.le).trans ball_subset_closedBall).trans (a5.trans inter_subset_left)
  have e : discRay p.q c (z i) δ η' ε (T.read p (bandWin I m η j) x.2) = discRay p.q c (z i) δ η' ε (T.read p (wide I m η j) x.2) := by
    unfold discRay
    rw [read_restrict hs hη hT (hO.trans (win_le hη hs)), ← read_restrict hs hη hT (win_le hη hs), N21_2Fin.restrict_restrict hO (win_le hη hs),
      read_restrict hs hη hT (hO.trans (win_le hη hs))]
  rw [e]; exact b5

end IGBlueprint.Lib.N79_1Pos
