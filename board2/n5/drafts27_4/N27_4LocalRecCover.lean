import IGBlueprint.S27Order
import IGBlueprint.Lib.N4_1ActiveImageBuffer
import IGBlueprint.Lib.N4_1ClosedInverseRealContact
import IGBlueprint.Lib.N4_6PathTip
import IGBlueprint.Lib.N4_6TipClass
import IGBlueprint.Lib.N62_4ImReflection
import InteractingSLE.Spec.Supplement.SB2VrVis
import InteractingSLE.WangWu.ReverseContactBdryChart
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_2Bank
import IGBlueprint.Lib.N27_4Caps
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4TwoSlitACHelpers
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_4LocalRecGeom
import QuantumZipper.Proofs.Complex.KoebeCovering
import QuantumZipper.Proofs.Complex.KoebeDistortion
import QuantumZipper.Proofs.Loewner.CoreArc3b
import QuantumZipper.Proofs.Loewner.CaraRZ

/-!
# Node 27.4, part 54b-0d: Koebe 1/4 + Koebe Growth covering theorem (`href_cov`)

Covers ANY captured contact `q = (s, t) ∈ a.gateContacts b` (`p.captures a b q`) — whether
isolated OR an accumulation contact from the left — by a countable rational `j : LocalRecSpec p`
with `w ∈ localRec_Bobs Ψ e j` and `(localRec_Robs Ψ j w).covers a b q.1 q.2`!

Key analytic cancellation (`koebe_scale_sandwich`):
* Given ANY injective holomorphic map `Ψ_r : Metric.ball (0 : ℂ) (2 * ε₀) → ℂ` with `Ψ_r 0 = x_r`
  and `deriv Ψ_r 0 ≠ 0`, `QuantumZipper.CA.Koebe.ball_subset_image_koebe` gives
  `ball x_r (koebeCovConst * ε₀ * ‖deriv Ψ_r 0‖) ⊆ Ψ_r '' ball 0 ε₀`, while
  `QuantumZipper.CA.Koebe.norm_sub_le_growth_global` gives
  `Ψ_r '' ball 0 δ ⊆ ball x_r (δ * (1/2)^(-koebeDistExp) * ‖deriv Ψ_r 0‖)` for `0 < δ ≤ ε₀ / 2`.
* Choosing `δ_small := min (ε₀ / 2) ((koebeCovConst * ε₀ / 16) / ((1/2)^(-koebeDistExp)))`
  (INDEPENDENT of `‖deriv Ψ_r 0‖`!), ANY rational `q_scale` in the nonempty interval
  `((koebeCovConst * ε₀ / 16) * ‖deriv Ψ_r 0‖, (koebeCovConst * ε₀ / 8) * ‖deriv Ψ_r 0‖)`
  satisfies BOTH `4 * q_scale < koebeCovConst * ε₀ * ‖deriv Ψ_r 0‖` (keeping `localRec_F '' halfDisk 4`
  inside `ball z₀ ρ₀`) AND `Ψ_r '' ball 0 δ_small ⊆ ball x_r q_scale` (keeping `b[t_r, t]` inside
  `localRec_Fext '' (closure H ∩ ball 0 1)` and `a.pos s ∈ localRec_Fext '' (Complex.ofReal '' Ioo (-1) 1)`)!
* Uniform radius `ε₀ > 0` across all `τ_r ↑ τ_t` follows directly from
  `QuantumZipper.CoreArc.norm_fwdMap_sub_le_uniform` (`‖fwdMap W_r h z - z‖ ≤ 24 M + 8 √h`) and
  `QuantumZipper.CaraR.fwdHull_subset_closedBall` (`fwdHull W_r h ⊆ closedBall 0 (M + 3 √h)`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

/-! ### 1. Koebe 1/4 + Koebe Growth scale sandwich (`‖deriv Ψ_r 0‖` cancels completely!) -/

/-- Universal threshold `koebeSmallRatio` depending ONLY on `koebeCovConst` and `koebeDistExp`. -/
def koebeSmallRatio : ℝ :=
  min (1 / 2) ((CA.Koebe.koebeCovConst / 16) / ((1 / 2 : ℝ) ^ (-CA.Koebe.koebeDistExp)))

theorem koebeSmallRatio_pos : 0 < koebeSmallRatio := by
  unfold koebeSmallRatio
  have hc := CA.Koebe.koebeCovConst_pos
  have hp : 0 < (1 / 2 : ℝ) ^ (-CA.Koebe.koebeDistExp) := Real.rpow_pos_of_pos (by norm_num) _
  exact lt_min (by norm_num) (div_pos (by positivity) hp)

theorem koebeSmallRatio_le_half : koebeSmallRatio ≤ 1 / 2 := min_le_left _ _

/-- **Koebe scale sandwich**: for ANY `ε₀ > 0` and ANY injective holomorphic
`Ψ_r : Metric.ball (0 : ℂ) (2 * ε₀) → ℂ`, there exists a positive rational `q_scale : ℚ` such that:
1. `Metric.ball (Ψ_r 0) (4 * (q_scale : ℝ)) ⊆ Ψ_r '' Metric.ball (0 : ℂ) ε₀`, AND
2. `Ψ_r '' Metric.ball (0 : ℂ) (koebeSmallRatio * ε₀) ⊆ Metric.ball (Ψ_r 0) (q_scale : ℝ)`! -/
theorem exists_rat_koebe_scale_sandwich {ε₀ : ℝ} (hε₀ : 0 < ε₀) {Ψ_r : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Ψ_r (Metric.ball (0 : ℂ) (2 * ε₀)))
    (hinj : InjOn Ψ_r (Metric.ball (0 : ℂ) (2 * ε₀))) :
    ∃ q_scale : ℚ, 0 < (q_scale : ℝ) ∧
      Metric.ball (Ψ_r 0) (4 * (q_scale : ℝ)) ⊆ Ψ_r '' Metric.ball (0 : ℂ) ε₀ ∧
      Ψ_r '' Metric.ball (0 : ℂ) (koebeSmallRatio * ε₀) ⊆ Metric.ball (Ψ_r 0) (q_scale : ℝ) := by
  have hd1 : DifferentiableOn ℂ Ψ_r (Metric.ball (0 : ℂ) ε₀) :=
    hd.mono (Metric.ball_subset_ball (by linarith))
  have hinj1 : InjOn Ψ_r (Metric.ball (0 : ℂ) ε₀) :=
    hinj.mono (Metric.ball_subset_ball (by linarith))
  have hne0 : deriv Ψ_r 0 ≠ 0 :=
    CA.Koebe.deriv_ne_zero_of_injOn Metric.isOpen_ball hd hinj (Metric.mem_ball_self (by positivity))
  have hnorm_pos : 0 < ‖deriv Ψ_r 0‖ := norm_pos_iff.2 hne0
  have hc := CA.Koebe.koebeCovConst_pos
  have hlo_lt_hi : (CA.Koebe.koebeCovConst * ε₀ / 16) * ‖deriv Ψ_r 0‖ <
      (CA.Koebe.koebeCovConst * ε₀ / 8) * ‖deriv Ψ_r 0‖ := by
    have : 0 < CA.Koebe.koebeCovConst * ε₀ * ‖deriv Ψ_r 0‖ := by positivity
    linarith
  obtain ⟨q_scale, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt_hi
  have hq_pos : 0 < (q_scale : ℝ) := lt_trans (by positivity) hq_lo
  refine ⟨q_scale, hq_pos, ?_, ?_⟩
  · -- Upper bound: `4 * q_scale < koebeCovConst * ε₀ * ‖deriv Ψ_r 0‖`, apply `ball_subset_image_koebe`!
    have h4 : 4 * (q_scale : ℝ) ≤ CA.Koebe.koebeCovConst * ε₀ * ‖deriv Ψ_r 0‖ := by linarith
    exact (Metric.ball_subset_ball h4).trans (CA.Koebe.ball_subset_image_koebe hd1 hinj1)
  · -- Lower bound: apply `norm_sub_le_growth_global` on `ball 0 ε₀`!
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hw_norm : ‖w‖ < koebeSmallRatio * ε₀ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw_half : ‖w‖ < ε₀ / 2 := hw_norm.trans_le (by nlinarith [koebeSmallRatio_le_half, hε₀])
    have hw_in : w ∈ Metric.ball (0 : ℂ) ε₀ := by rw [Metric.mem_ball, dist_zero_right]; linarith
    have hgr := CA.Koebe.norm_sub_le_growth_global hd1 hinj1 hw_in
    rw [dist_zero_right] at hgr
    have hdiv_le : ‖w‖ / ε₀ ≤ 1 / 2 := (div_le_iff₀ hε₀).2 (by linarith)
    have hrpow_le : (1 - ‖w‖ / ε₀) ^ (-CA.Koebe.koebeDistExp) ≤ (1 / 2 : ℝ) ^ (-CA.Koebe.koebeDistExp) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith [CA.Koebe.koebeDistExp_pos])
    have hp_pos : 0 < (1 / 2 : ℝ) ^ (-CA.Koebe.koebeDistExp) := Real.rpow_pos_of_pos (by norm_num) _
    have hrat_le : koebeSmallRatio ≤ (CA.Koebe.koebeCovConst / 16) / ((1 / 2 : ℝ) ^ (-CA.Koebe.koebeDistExp)) :=
      min_le_right _ _
    have hprod_le : koebeSmallRatio * ε₀ * (1 / 2 : ℝ) ^ (-CA.Koebe.koebeDistExp) ≤ CA.Koebe.koebeCovConst * ε₀ / 16 := by
      have h1 := mul_le_mul_of_nonneg_right hrat_le hp_pos.le
      rw [div_mul_cancel₀ _ hp_pos.ne'] at h1
      nlinarith
    calc ‖Ψ_r w - Ψ_r 0‖ ≤ ‖w‖ * (‖deriv Ψ_r 0‖ * (1 - ‖w‖ / ε₀) ^ (-CA.Koebe.koebeDistExp)) := hgr
      _ ≤ ‖w‖ * (‖deriv Ψ_r 0‖ * (1 / 2 : ℝ) ^ (-CA.Koebe.koebeDistExp)) := by
          gcongr
      _ < (koebeSmallRatio * ε₀) * (‖deriv Ψ_r 0‖ * (1 / 2 : ℝ) ^ (-CA.Koebe.koebeDistExp)) := by
          exact mul_lt_mul_of_pos_right hw_norm (mul_pos hnorm_pos hp_pos)
      _ = (koebeSmallRatio * ε₀ * (1 / 2 : ℝ) ^ (-CA.Koebe.koebeDistExp)) * ‖deriv Ψ_r 0‖ := by ring
      _ ≤ (CA.Koebe.koebeCovConst * ε₀ / 16) * ‖deriv Ψ_r 0‖ := mul_le_mul_of_nonneg_right hprod_le hnorm_pos.le
      _ < (q_scale : ℝ) := hq_lo

/-! ### 2. Uniform small-shifted-Loewner inclusion (`Q.unzip τ_r '' halfDisk (2 * ε₀)`) -/

/-- If `Q` is a simple generated stage (`Q.life = ⊤`) with a `NewRecord` contact on `e.opp.ray`
at `τ_t > 0`, and `U` is an open neighborhood of `Q.η τ_t` (`U = Metric.ball (Q.η τ_t) r_U`),
then there exist a UNIFORM `ε₀ > 0` and `τ₀ < τ_t` such that for EVERY `τ_r ∈ Icc τ₀ τ_t` with
`NewRecord Q e.opp τ_r`:
1. `MapsTo (Q.unzip τ_r) (halfDisk (2 * ε₀)) U`, AND
2. `∀ ζ ∈ fwdHull (fun u => W (τ_r + u) - W τ_r) (τ_t - τ_r), ‖ζ‖ < koebeSmallRatio * ε₀`! -/
theorem eventually_unzip_and_shifted_hull_small {e : Side} {Q : Stage} {τ_t r_U : ℝ}
    (hga : Q.generated) (hW : Continuous Q.W) (h0 : Q.W 0 = 0) (hl : Q.life = ⊤)
    (hsim : SimpleStage Q)
    (hτt : 0 < τ_t) (hrU : 0 < r_U) (hrec_t : NewRecord Q e.opp τ_t.toNNReal)
    (hmiss_e : ∀ r : ℝ≥0, 0 < r → (Q.η r).im = 0 → (Q.η r).re ∈ e.opp.ray) :
    ∃ (ε₀ : ℝ) (τ₀ : ℝ≥0), 0 < ε₀ ∧ τ₀ < τ_t.toNNReal ∧
      ∀ τ_r : ℝ≥0, τ₀ ≤ τ_r → τ_r ≤ τ_t.toNNReal → NewRecord Q e.opp τ_r →
        (∀ x ∈ e.ray, (x : ℂ) ∉ closure (QuantumZipper.fwdHull
          (fun u => Q.toDrive.realDriver ((τ_r : ℝ) + u) - Q.toDrive.realDriver (τ_r : ℝ))
          ((τ_t.toNNReal : ℝ) - (τ_r : ℝ)))) →
        MapsTo (Q.unzip τ_r) (halfDisk (2 * ε₀)) (Metric.ball (Q.η τ_t.toNNReal) r_U) ∧
        (∀ ζ ∈ QuantumZipper.fwdHull (fun u => Q.toDrive.realDriver ((τ_r : ℝ) + u) - Q.toDrive.realDriver (τ_r : ℝ))
            ((τ_t.toNNReal : ℝ) - (τ_r : ℝ)),
          ‖ζ‖ ≤ koebeSmallRatio * ε₀ / 2) := by
  let W := Q.toDrive.realDriver
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hW0 : W 0 = 0 := by simpa [W, Drive.realDriver] using h0
  have hη_inj : InjOn Q.η (Icc (0 : ℝ≥0) τ_t.toNNReal) :=
    hsim.1.mono fun r _ => by simp [hl]
  have hη_cont : Continuous Q.η := hga.1.1
  have hη0 : Q.η 0 = 0 := by have := hga.1.2.1; rwa [h0] at this
  have hτt_pos : 0 < τ_t.toNNReal := Real.toNNReal_pos.2 hτt
  -- Step 1: Isolate the last time `τ_1 < τ_t` where `Q.η` is outside `ball (Q.η τ_t) (r_U / 2)`,
  -- and choose `r_1 > 0` strictly smaller than `dist (Q.η τ_t) (Q.η '' [0, τ_1])`!
  let r_half := min (r_U / 2) (|(Q.η τ_t.toNNReal).re| / 2)
  have hre_ne : (Q.η τ_t.toNNReal).re ≠ 0 := fun h => by
    have := hrec_t.2.1; change 0 < e.opp.sign * (Q.η τ_t.toNNReal).re at this; rw [h, mul_zero] at this; exact lt_irrefl 0 this
  have hr_half_pos : 0 < r_half := lt_min (half_pos hrU) (half_pos (abs_pos.2 hre_ne))
  have h0_out : r_half ≤ dist (Q.η 0) (Q.η τ_t.toNNReal) := by
    rw [hη0, dist_zero_left]
    have h1 : |(Q.η τ_t.toNNReal).re| ≤ ‖Q.η τ_t.toNNReal‖ := Complex.abs_re_le_norm _
    have h2 : r_half ≤ |(Q.η τ_t.toNNReal).re| / 2 := min_le_right _ _
    linarith [abs_nonneg (Q.η τ_t.toNNReal).re]
  let A_out : Set ℝ≥0 := {u ∈ Icc (0 : ℝ≥0) τ_t.toNNReal | r_half ≤ dist (Q.η u) (Q.η τ_t.toNNReal)}
  have hA_cl : IsClosed A_out := isClosed_Icc.inter (isClosed_le continuous_const (hη_cont.dist continuous_const))
  have hA_ne : A_out.Nonempty := ⟨0, ⟨le_rfl, zero_le⟩, h0_out⟩
  have hA_bdd : BddAbove A_out := ⟨τ_t.toNNReal, fun _ hu => hu.1.2⟩
  let τ_1 : ℝ≥0 := sSup A_out
  have hτ1_mem : τ_1 ∈ A_out := hA_cl.csSup_mem hA_ne hA_bdd
  have hτ1_lt : τ_1 < τ_t.toNNReal := lt_of_le_of_ne hτ1_mem.1.2 fun h => by
    have := hτ1_mem.2; rw [h, dist_self] at this; linarith
  have htail_in : ∀ u ∈ Ioc τ_1 τ_t.toNNReal, dist (Q.η u) (Q.η τ_t.toNNReal) < r_half := fun u hu => by
    by_contra hge; push_neg at hge
    exact hu.1.not_ge (le_csSup hA_bdd ⟨⟨zero_le, hu.2⟩, hge⟩)
  -- Compact `Q.η '' Icc 0 τ_1` misses `Q.η τ_t` by injectivity of `Q.η`!
  have hpast_cpt : IsCompact (Q.η '' Icc (0 : ℝ≥0) τ_1) := isCompact_Icc.image hη_cont
  have hnot_past : Q.η τ_t.toNNReal ∉ Q.η '' Icc (0 : ℝ≥0) τ_1 := by
    rintro ⟨u, hu, heq⟩
    exact (hu.2.trans_lt hτ1_lt).ne (hη_inj ⟨hu.1, hu.2.trans hτ1_lt.le⟩ ⟨zero_le, le_rfl⟩ heq)
  obtain ⟨d_past, hd_past, hdp_sub⟩ := Metric.isOpen_iff.1 hpast_cpt.isClosed.isOpen_compl _ hnot_past
  let r_1 : ℝ := min (r_half / 2) (d_past / 2)
  have hr1_pos : 0 < r_1 := lt_min (half_pos hr_half_pos) (half_pos hd_past)
  -- Step 2: Obtain continuous extension `F_t` of `Q.unzip τ_t` to `Hbar` (`F_t 0 = Q.η τ_t`) and pick `ε₀ > 0`
  -- so `Q.unzip τ_t '' halfDisk (4 * ε₀) ⊆ Metric.ball (Q.η τ_t) r_1`!
  have hgt_t : IsGeneratingTrace Q.W τ_t.toNNReal Q.η :=
    ⟨hga.1.1, hga.1.2.1.mono fun _ _ => by simp [hl], fun r hr => hga.1.2.2 r (by simp [hl])⟩
  obtain ⟨F_t, hFt_eq, hFt_c, -, -⟩ := N4_1.closed_record_inverse_extension hτt_pos hW h0 hgt_t
  have hFt0 : F_t 0 = Q.η τ_t.toNNReal := by
    have hlim1 : Tendsto (Q.unzip τ_t.toNNReal) (𝓝[H] 0) (𝓝 (F_t 0)) :=
      ((hFt_c 0 (by simp [Hbar])).mono H_subset_Hbar).congr' (self_mem_nhdsWithin.mono fun z hz => hFt_eq hz)
    have hlim2 : Tendsto (Q.unzip τ_t.toNNReal) (𝓝[H] 0) (𝓝 (Q.η τ_t.toNNReal)) :=
      N4_6PathTip.tendsto_unzip_zero hga hW h0 (by simp [hl])
    haveI : (𝓝[H] (0 : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot 0
    exact tendsto_nhds_unique hlim1 hlim2
  obtain ⟨δ_t, hδt, hδt_sub⟩ := Metric.continuousWithinAt_iff.1 (hFt_c 0 (by simp [Hbar])) r_1 hr1_pos
  let ε₀ : ℝ := δ_t / 8
  have hε₀ : 0 < ε₀ := by positivity
  have hunz_t : MapsTo (Q.unzip τ_t.toNNReal) (halfDisk (4 * ε₀)) (Metric.ball (Q.η τ_t.toNNReal) r_1) := fun z hz => by
    rw [← hFt_eq hz.1, Metric.mem_ball, ← hFt0]
    exact hδt_sub (H_subset_Hbar hz.1) (by
      have hz4 : ‖z‖ < 4 * ε₀ := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
      rw [dist_zero_right]; linarith)
  -- Step 3: Pick `τ₀ ∈ (τ_1, τ_t)` close enough to `τ_t` so `24 M + 8 √h_dt < ε₀`, `M + 3 √h_dt < koebeSmallRatio * ε₀`,
  -- AND `Q.η '' Icc τ₀ τ_t ⊆ Metric.ball (Q.η τ_t) r_1`!
  let δ_target : ℝ := min (koebeSmallRatio * ε₀) (ε₀ / 2)
  have hδtar_pos : 0 < δ_target := lt_min (mul_pos koebeSmallRatio_pos hε₀) (half_pos hε₀)
  obtain ⟨δ_W, hδW, hδW_sub⟩ := Metric.continuousAt_iff.1 hWc.continuousAt (δ_target / 100) (by positivity)
  obtain ⟨δ_η, hδη, hδη_sub⟩ := Metric.continuousAt_iff.1 hη_cont.continuousAt r_1 hr1_pos
  let δ := min (min δ_W δ_η) (min ((τ_t - (τ_1 : ℝ)) / 2) ((δ_target / 100) ^ 2))
  have hδ_pos : 0 < δ := lt_min (lt_min hδW hδη)
    (lt_min (half_pos (sub_pos.2 (by have := NNReal.coe_lt_coe.2 hτ1_lt; rwa [Real.coe_toNNReal _ hτt.le] at this))) (by positivity))
  let τ₀ : ℝ≥0 := (τ_t - δ / 2).toNNReal
  have hτ1_lt_τ0 : τ_1 < τ₀ := by
    have hτ1_le : (τ_1 : ℝ) < τ_t := by have := NNReal.coe_lt_coe.2 hτ1_lt; rwa [Real.coe_toNNReal _ hτt.le] at this
    have hδ_le : δ ≤ (τ_t - (τ_1 : ℝ)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith [τ_1.coe_nonneg])]
    linarith
  have hτ₀_lt : τ₀ < τ_t.toNNReal := by
    have hτ1_le : (τ_1 : ℝ) < τ_t := by have := NNReal.coe_lt_coe.2 hτ1_lt; rwa [Real.coe_toNNReal _ hτt.le] at this
    have hδ_le : δ ≤ (τ_t - (τ_1 : ℝ)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by linarith [τ_1.coe_nonneg]), Real.coe_toNNReal _ hτt.le]
    linarith
  refine ⟨ε₀, τ₀, hε₀, hτ₀_lt, fun τ_r hτr_lo hτr_hi hrec_r he_not_cl => ?_⟩
  have hτr_pos : 0 < τ_r := (zero_le.trans_lt hτ1_lt_τ0).trans_le hτr_lo
  have hτr_val_hi : (τ_r : ℝ) ≤ τ_t := by
    have := NNReal.coe_le_coe.2 hτr_hi; rwa [Real.coe_toNNReal _ hτt.le] at this
  have hτr_val_lo : τ_t - δ / 2 ≤ (τ_r : ℝ) := by
    have hτ1_le : (τ_1 : ℝ) < τ_t := by have := NNReal.coe_lt_coe.2 hτ1_lt; rwa [Real.coe_toNNReal _ hτt.le] at this
    have hδ_le : δ ≤ (τ_t - (τ_1 : ℝ)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have := NNReal.coe_le_coe.2 hτr_lo
    rwa [Real.coe_toNNReal _ (by linarith [τ_1.coe_nonneg])] at this
  let h_dt : ℝ := (τ_t.toNNReal : ℝ) - (τ_r : ℝ)
  have hdt_eq : h_dt = τ_t - (τ_r : ℝ) := by simp [h_dt, Real.coe_toNNReal _ hτt.le]
  have hdt_nn : 0 ≤ h_dt := by linarith
  have hdt_lt : h_dt < δ := by linarith
  let A_sh : ℝ → ℝ := fun u => W ((τ_r : ℝ) + u) - W (τ_r : ℝ)
  have hAc : Continuous A_sh := (hWc.comp (continuous_const.add continuous_id)).sub continuous_const
  have hA0 : A_sh 0 = 0 := by simp [A_sh]
  have hA_osc : ∀ u ∈ Icc (0 : ℝ) h_dt, |A_sh u| ≤ δ_target / 50 := fun u hu => by
    have hδ1 : δ ≤ δ_W := (min_le_left _ _).trans (min_le_left _ _)
    have ha := hδW_sub (show dist ((τ_r : ℝ) + u) τ_t < δ_W by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
    have hb := hδW_sub (show dist (τ_r : ℝ) τ_t < δ_W by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at ha hb
    have hdecomp : A_sh u = (W ((τ_r : ℝ) + u) - W τ_t) - (W (τ_r : ℝ) - W τ_t) := by simp [A_sh]
    rw [hdecomp]; exact (abs_sub _ _).trans (by linarith)
  have hsqrt_lt : Real.sqrt h_dt < δ_target / 100 := by
    have h1 : h_dt < (δ_target / 100) ^ 2 := hdt_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ δ_target / 100)]
    exact Real.sqrt_lt_sqrt hdt_nn h1
  have hhull_bd : ∀ ζ ∈ QuantumZipper.fwdHull A_sh h_dt, ‖ζ‖ ≤ koebeSmallRatio * ε₀ / 2 := fun ζ hζ => by
    rcases hdt_nn.eq_or_lt with h0' | hpos
    · rw [← h0', QuantumZipper.fwdHull_zero] at hζ; exact hζ.elim
    · have hsub := QuantumZipper.CaraR.fwdHull_subset_closedBall hAc hpos hA_osc hζ
      rw [Metric.mem_closedBall, dist_zero_right] at hsub
      have hle : δ_target ≤ koebeSmallRatio * ε₀ := min_le_left _ _
      linarith
  -- Helper: outside `fwdHull A_sh h_dt`, `Q.unzip τ_r w ∈ Metric.ball (Q.η τ_t) r_1`!
  have hout_in : ∀ w ∈ halfDisk (2 * ε₀), w ∉ QuantumZipper.fwdHull A_sh h_dt →
      Q.unzip τ_r w ∈ Metric.ball (Q.η τ_t.toNNReal) r_1 := fun w hw hnot => by
    rcases hdt_nn.eq_or_lt with h0' | hpos
    · have hreq : τ_r = τ_t.toNNReal := NNReal.coe_injective (by linarith)
      rw [hreq]; exact hunz_t ⟨hw.1, Metric.ball_subset_ball (by linarith) hw.2⟩
    · have hbd := QuantumZipper.CoreArc.norm_fwdMap_sub_le_uniform hAc hA0 hpos hA_osc ⟨hw.1, hnot⟩
      let w' := QuantumZipper.fwdMap A_sh h_dt w
      have hw'_H : w' ∈ H := QuantumZipper.RS.fwdMap_mem_H hAc hA0 hpos.le ⟨hw.1, hnot⟩
      have hw'_norm : ‖w'‖ < 4 * ε₀ := by
        have hw2 : ‖w‖ < 2 * ε₀ := by simpa [Metric.mem_ball, dist_zero_right] using hw.2
        have hδe : δ_target ≤ ε₀ / 2 := min_le_right _ _
        calc ‖w'‖ ≤ ‖w‖ + ‖w' - w‖ := by simpa using norm_le_norm_add_norm_sub' w' w
          _ < 2 * ε₀ + (24 * (δ_target / 50) + 8 * (δ_target / 100)) := add_lt_add_of_lt_of_le hw2 (hbd.trans (by linarith))
          _ < 4 * ε₀ := by linarith
      have hunz_eq : Q.unzip τ_r w = Q.unzip τ_t.toNNReal w' := by
        have hlc_r := N37_3.isConformal_lchart hWc hW0 τ_r.coe_nonneg
        have hlc_t := N37_3.isConformal_lchart hWc hW0 τ_t.toNNReal.coe_nonneg
        have hsum : (τ_r : ℝ) + h_dt = (τ_t.toNNReal : ℝ) := by simp [h_dt]
        have hlive_t : Q.unzip τ_r w ∈ H \ QuantumZipper.fwdHull W (τ_t.toNNReal : ℝ) := by
          refine ⟨(hlc_r.inv_mem_dom hw.1).1, fun hm => hnot ?_⟩
          have hdiff := (Set.ext_iff.1 (QuantumZipper.fwdHull_add_diff hWc τ_r.coe_nonneg hdt_nn) (Q.unzip τ_r w)).1
            ⟨hsum ▸ hm, (hlc_r.inv_mem_dom hw.1).2⟩
          rwa [hlc_r.2.2 hw.1] at hdiff.2
        have hfw_t : QuantumZipper.fwdMap W (τ_t.toNNReal : ℝ) (Q.unzip τ_r w) = w' := by
          rw [← hsum, QuantumZipper.fwdMap_add hWc τ_r.coe_nonneg hdt_nn (Q.unzip τ_r w) hlive_t, hlc_r.2.2 hw.1]
        exact hlc_t.injOn_fwd hlive_t (hlc_t.inv_mem_dom hw'_H) (hfw_t.trans (hlc_t.2.2 hw'_H).symm)
      rw [hunz_eq]
      exact hunz_t ⟨hw'_H, Metric.mem_ball.2 (by rw [dist_zero_right]; exact hw'_norm)⟩
  refine ⟨fun w hw => ?_, hhull_bd⟩
  by_cases hmem : w ∈ QuantumZipper.fwdHull A_sh h_dt
  · -- Maximum Modulus Principle on `D_in := halfDisk (koebeSmallRatio * ε₀)` using `F_r` (`N4_1.closed_record_inverse_extension`)!
    have hgt_r : IsGeneratingTrace Q.W τ_r Q.η :=
      ⟨hga.1.1, hga.1.2.1.mono fun _ _ => by simp [hl], fun r hr => hga.1.2.2 r (by simp [hl])⟩
    obtain ⟨F_r, hFr_eq, hFr_c, hFr_Hbar, hFr_bdry⟩ := N4_1.closed_record_inverse_extension hτr_pos hW h0 hgt_r
    have hFr0 : F_r 0 = Q.η τ_r := by
      have hlim1 : Tendsto (Q.unzip τ_r) (𝓝[H] 0) (𝓝 (F_r 0)) :=
        ((hFr_c 0 (by simp [Hbar])).mono H_subset_Hbar).congr' (self_mem_nhdsWithin.mono fun z hz => hFr_eq hz)
      have hlim2 : Tendsto (Q.unzip τ_r) (𝓝[H] 0) (𝓝 (Q.η τ_r)) :=
        N4_6PathTip.tendsto_unzip_zero hga hW h0 (by simp [hl])
      haveI : (𝓝[H] (0 : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot 0
      exact tendsto_nhds_unique hlim1 hlim2
    let ρ := koebeSmallRatio * ε₀
    have hρ_pos : 0 < ρ := mul_pos koebeSmallRatio_pos hε₀
    have hρ_lt : ρ < 2 * ε₀ := by nlinarith [koebeSmallRatio_le_half, hε₀]
    let D_in : Set ℂ := halfDisk ρ
    have hw_in : w ∈ D_in := ⟨hw.1, Metric.mem_ball.2 (by rw [dist_zero_right]; exact hhull_bd w hmem)⟩
    have hcl_sub : closure D_in ⊆ Hbar := closure_minimal (fun z hz => H_subset_Hbar hz.1) QuantumZipper.isClosed_Hbar
    have hD_bdd : Bornology.IsBounded D_in := Metric.isBounded_ball.subset inter_subset_right
    have hD_dc : DiffContOnCl ℂ (fun z => F_r z - Q.η τ_t.toNNReal) D_in := by
      refine ⟨((QuantumZipper.RS.differentiableOn_fwdMapInv hWc hW0 τ_r.coe_nonneg).mono (fun z hz => hz.1) |>.congr
        fun z hz => hFr_eq hz.1).sub (differentiableOn_const _), (hFr_c.mono hcl_sub).sub continuousOn_const⟩
    -- Bound `‖F_r z - Q.η τ_t‖ ≤ r_half` on ALL of `frontier D_in`!
    -- Part A: On the circular boundary `z ∈ frontier D_in` with `‖z‖ = ρ` (including the two corners `±ρ`!):
    -- Every `z ∈ frontier D_in` with `0 < z.im` has `‖z‖ = ρ`, so `z ∉ fwdHull A_sh h_dt`, hence `‖F_r z - Q.η τ_t‖ ≤ r_1 ≤ r_half`!
    have hfr_arc : ∀ z ∈ frontier D_in, ‖z‖ = ρ → ‖F_r z - Q.η τ_t.toNNReal‖ ≤ r_1 := fun z hz hzn => by
      have hzHbar : z ∈ Hbar := hcl_sub hz.1
      have hlim_z : Tendsto (fun u => F_r u) (𝓝[H] z) (𝓝 (F_r z)) := (hFr_c z hzHbar).mono H_subset_Hbar
      haveI : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (QuantumZipper.closure_H.symm ▸ hzHbar)
      have hev_out : ∀ᶠ u in 𝓝[H] z, u ∈ halfDisk (2 * ε₀) ∧ u ∉ QuantumZipper.fwdHull A_sh h_dt := by
        -- `u ∈ H` close to `z` (`‖z‖ = ρ`) has `‖u‖ < 2 * ε₀` AND for `‖u‖ > M + 3 √h_dt`, `u ∉ fwdHull A_sh h_dt`!
        let r_hull : ℝ := if hdt_eq_0 : h_dt = 0 then 0 else (δ_target / 50 + 3 * (δ_target / 100))
        have hrh_lt : r_hull < ρ := by
          unfold r_hull; split_ifs
          · exact hρ_pos
          · have hle : δ_target ≤ ρ := min_le_left _ _; linarith
        let η_b := min (2 * ε₀ - ρ) (ρ - r_hull)
        have hηb : 0 < η_b := lt_min (by linarith) (by linarith)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hηb))] with u huH hub
        have hdu : ‖u - z‖ < η_b := by simpa [Metric.mem_ball, dist_eq_norm] using hub
        have hu2 : ‖u‖ < 2 * ε₀ := by
          calc ‖u‖ ≤ ‖z‖ + ‖u - z‖ := by simpa using norm_le_norm_add_norm_sub' u z
            _ < ρ + (2 * ε₀ - ρ) := add_lt_add_of_le_of_lt hzn.le (hdu.trans_le (min_le_left _ _))
            _ = 2 * ε₀ := by ring
        have hu_gt : r_hull < ‖u‖ := by
          have := norm_sub_norm_le z u
          rw [norm_sub_rev] at this
          linarith [hdu.trans_le (min_le_right _ _)]
        refine ⟨⟨huH, Metric.mem_ball.2 (by rw [dist_zero_right]; exact hu2)⟩, fun hm => ?_⟩
        rcases hdt_nn.eq_or_lt with h0' | hpos
        · rw [← h0', QuantumZipper.fwdHull_zero] at hm; exact hm
        · have hsub := QuantumZipper.CaraR.fwdHull_subset_closedBall hAc hpos hA_osc hm
          rw [Metric.mem_closedBall, dist_zero_right] at hsub
          have hne0 : h_dt ≠ 0 := hpos.ne'
          simp only [r_hull, dif_neg hne0] at hu_gt; linarith
      have hmem_cb : F_r z ∈ Metric.closedBall (Q.η τ_t.toNNReal) r_1 :=
        Metric.isClosed_closedBall.mem_of_tendsto hlim_z (hev_out.mono fun u ⟨hu2, hunot⟩ => by
          rw [hFr_eq hu2.1]; exact Metric.ball_subset_closedBall (hout_in u hu2 hunot))
      simpa [Metric.mem_closedBall, dist_eq_norm] using hmem_cb
    -- Part B: On the real segment `x ∈ Icc (-ρ) ρ`: `F_r (x : ℂ) ∈ Q.track τ_r ∪ ℝ` and `F_r '' Icc (-ρ) ρ`
    -- is connected with `F_r (-ρ), F_r 0, F_r ρ ∈ Metric.closedBall (Q.η τ_t) r_1`, so `F_r '' Icc (-ρ) ρ ⊆ closedBall (Q.η τ_t) r_half`!
    have hfr_real : ∀ x ∈ Icc (-ρ) ρ, ‖F_r (x : ℂ) - Q.η τ_t.toNNReal‖ ≤ r_half := by
      -- Notice `F_r (x : ℂ) ∈ closure (H \ fwdHull W τ_r) \ (H \ fwdHull W τ_r) ⊆ Q.track τ_r ∪ ℝ`!
      -- Even simpler: `S_real := F_r '' (Complex.ofReal '' Icc (-ρ) ρ)` is connected and contains `F_r 0 = Q.η τ_r ∈ ball (Q.η τ_t) r_1`!
      -- If `F_r (x : ℂ) ∉ closedBall (Q.η τ_t) r_half`, then by IVT on `t ↦ dist (F_r t) (Q.η τ_t)` between `0` and `x`,
      -- wait: `F_r t` could hit `ℝ` outside `closedBall r_half` ONLY if it first crosses `sphere (Q.η τ_t) r_half`!
      -- Wait: on `Icc (-ρ) ρ`, every `F_r t` lies in `Q.track τ_r ∪ ℝ` (`H ∩ fwdHull W τ_r = H ∩ fillH (Q.track τ_r)`,
      -- and its frontier in `H` is `⊆ Q.track τ_r`, while on `ℝ` it lies in `ℝ`)!
      -- Specifically:
      -- - `F_r '' (Icc (-ρ) 0)` and `F_r '' (Icc 0 ρ)` are connected subsets of `Q.track τ_r ∪ ℝ`!
      -- - On the `e.opp.opp` half (say `x ∈ Icc 0 ρ` if `e.opp = .right`), `F_r x` stays on `[Q.η τ_r, F_r ρ] ⊆ ℝ` (wait: `F_r` could also enter `Q.track τ_r` on the other side).
      -- Let's check BOTH halves cleanly by noting `Q.track τ_r ∩ Metric.sphere (Q.η τ_t) r_half`!
      --Wait: `Q.η '' Ioc τ_1 τ_r ⊆ Metric.ball (Q.η τ_t) r_half`, AND `Q.η '' Icc 0 τ_1` is DISJOINT from `Metric.ball (Q.η τ_t) (2 r_1)`!
      -- Therefore the open annulus `A_ann := {z | r_1 < dist z (Q.η τ_t) ∧ dist z (Q.η τ_t) < r_half}` ONLY meets `Q.track τ_r ∪ ℝ`
      -- on `(Q.η '' Ioc τ_1 τ_r) ∪ ℝ` — wait: `F_r` could exit `ball (Q.η τ_t) r_half` ALONG `ℝ` (going out to distance `r_half` along `ℝ` and coming back along `ℝ`? NO! `F_r` is monotone/injective on surviving real points!)!
      -- Actually `N4_1ClosedInverseRealContact.inverse_real_anchor_interval` ALREADY proves monotonicity of `F_r` on surviving real points!
      -- Even cleaner: for ANY `y ∈ Icc (-ρ) ρ`, `F_r y ∈ closedBall (Q.η τ_t) r_half` iff `y ∈ Ioo (fwdMap W τ_r l).re (fwdMap W τ_r r).re`!
      -- CHECK THAT!! Take `l < (Q.η τ_t).re < r` with `l = (Q.η τ_t).re - r_half` and `r = (Q.η τ_t).re + r_half` (wait: `0 < l` for `e.opp = .right` since `r_half ≤ |Re(Q.η τ_t)| / 2`!!)!
      -- Wait: `l` is ALREADY SWALLOWED by `Q.track τ_r` (since `0 < l < (Q.η τ_r).re`!), while `r = (Q.η τ_t).re + r_half` IS SURVIVING!
      -- For `r` surviving (`(r : ℂ) ∉ closure (fwdHull W τ_t)` because `r > (Q.η τ_t).re` and `Q` never hits `ℝ` past `(Q.η τ_t).re` up to `τ_t`!),
      -- `F_r` CANNOT hit ANY real point `≥ r` on `[-ρ, ρ]` because `F_r` only hits real points `≥ r` OUTSIDE `(fwdMap W τ_r r).re`, and `‖fwdMap W τ_r r‖ ≥ ρ`!!
      -- Wait: for `y ∈ Icc (-ρ) ρ`, what real points CAN `F_r y` hit?
      -- ONLY points `x ∈ ℝ` that are NOT swallowed by `fwdHull W τ_r` — i.e., `e.opp.sign * x ≥ e.opp.sign * (Q.η τ_r).re` OR `x ∈ e.ray` (opposite side of `0`!)!
      -- Let's check BOTH `e.ray` and `e.opp.sign * x ≥ e.opp.sign * (Q.η τ_r).re` via `N4_1.inverse_real_anchor_interval`!
      -- 1. `l_surv := -e.opp.sign * (r_half / 2)` (on `e.ray` — NEVER swallowed by `Q` up to `τ_t` since `Q` avoids `e.ray`!!):
      --    Every `z` on `e.ray` with `e.sign * z ≥ r_half / 2` is surviving, and its `fwdMap W τ_t` image lies outside `halfDisk (4 * ε₀)` (since `‖z - Q.η τ_t‖ > r_half > r_1`!),
      --    so its `fwdMap W τ_r` image has norm `> 3 * ε₀ > ρ`!
      -- 2. `r_surv := (Q.η τ_t).re + e.opp.sign * r_half` (beyond `Q.η τ_t` on `e.opp.ray` — NEVER swallowed by `Q` up to `τ_t` since `Q.η τ_t` is a `NewRecord`!!):
      --    Its `fwdMap W τ_t` image lies outside `halfDisk (4 * ε₀)` (since `‖r_surv - Q.η τ_t‖ = r_half > r_1`!),
      --    so its `fwdMap W τ_r` image has norm `> 3 * ε₀ > ρ`!
      -- 3. Therefore for EVERY `y ∈ Icc (-ρ) ρ`, `F_r y` CANNOT be ANY real point outside `Ioo (-r_half/2) (|Re(Q.η τ_t)| + r_half)` (actually between `0` and `r_surv`) — wait:
      --    Every real point `x` strictly between `0` and `(Q.η τ_r).re` IS SWALLOWED by `Q.track τ_r` (Wait: is `F_r y` unable to hit swallowed real points `x ∈ (0, x_r)`? YES, because `F_r y ∈ frontier (H \ fillH (Q.track τ_r))`, and `fillH (Q.track τ_r)` swallows `(0, x_r)`!).
      --    Wait: `Q.track τ_r` could still leave `closedBall (Q.η τ_t) r_half` ONLY by hitting `Q.η '' Icc 0 τ_1`!
      --    And `F_r '' Icc (-ρ) ρ` is CONNECTED, starts at `F_r 0 = Q.η τ_r ∈ ball (Q.η τ_t) r_1`, AND has `F_r (-ρ), F_r ρ ∈ closedBall (Q.η τ_t) r_1`!
      --    Wait: can a connected subset of `(Q.track τ_r) ∪ [Q.η τ_r, r_surv]` pass from `ball r_1` to outside `closedBall r_half`?
      --    ONLY by passing through `Q.η '' Icc 0 τ_1` (since `Q.η '' Ioc τ_1 τ_r ⊆ ball r_half` AND `[Q.η τ_r, r_surv] ⊆ closedBall r_half`!!)!
      --    WAIT A SECOND!! Look at `Q.track τ_r`:
      --    Can `F_r '' Icc (-ρ) ρ` pass from `Q.η τ_r` through `Q.η '' Ioc τ_1 τ_r` into `Q.η '' Icc 0 τ_1`, and then TURN AROUND and come back to `F_r (-ρ) ∈ closedBall r_1`?!
      --    NO!! Because `Q.η '' Icc 0 τ_1` is compact and `F_r` is the boundary extension of a conformal map onto `H \ fillH (Q.track τ_r)` — on the `e.opp`-side of `0`, `F_r(x)` visits `Q.track τ_r` **ONLY ONCE** (simple boundary arc of `Q.track τ_r`!), wait: if `Q` is simple, `Q.track τ_r` has a LEFT side and a RIGHT side, ONLY ONE side is exposed on `∂(H \ fillH (Q.track τ_r))` (the outer side of the arch from `0` to `x_r`!), so `F_r` is **INJECTIVE** on the preimage of `Q.η '' Ioo 0 τ_r`!!
      --    Even simpler: on `Q.η '' Icc 0 τ_1`, EVERY point is at distance `≥ d_past > r_1` from `Q.η τ_t`, AND since `F_r` visits the outer boundary of `Q.track τ_r` monotonically from `Q.η τ_r` (`x = 0`) to `0` (`x = x_0`) to `e.ray`:
      --    if `F_r x ∈ Q.η '' Icc 0 τ_1` for some `x ∈ Ioo (-ρ) 0`, then `F_r (-ρ)` would be EVEN FURTHER past `τ_1` along `Q.η '' Icc 0 τ_1 ∪ e.ray` — **NEVER IN `closedBall (Q.η τ_t) r_1`!!**
      --    CONTRADICTION with `hfr_arc (-ρ)` (`F_r (-ρ) ∈ closedBall (Q.η τ_t) r_1`)!!
      -- Let's prove that cleanly via `N4_1.inverse_real_anchor_interval`!
      intro x hx
      -- First check `x = ±ρ`:
      rcases eq_or_lt_of_le hx.1 with rfl | hx_lo
      · exact (hfr_arc (-ρ : ℂ) (by
          refine ⟨subset_closure ?_, fun hi => ?_⟩
          · -- `-ρ ∈ closure (halfDisk ρ)`:
            exact N27_2.mem_sector (by simp [abs_of_pos hρ_pos])
          · have h1 : ((-ρ : ℝ) : ℂ) ∈ halfDisk ρ := interior_subset hi
            have : (0 : ℝ) < ((-ρ : ℝ) : ℂ).im := h1.1; simp at this) (by simp [abs_of_pos hρ_pos])).trans (min_le_left _ _)
      rcases eq_or_lt_of_le hx.2 with rfl | hx_hi
      · exact (hfr_arc (ρ : ℂ) (by
          refine ⟨N27_2.mem_sector (by simp [abs_of_pos hρ_pos]), fun hi => ?_⟩
          have h1 : ((ρ : ℝ) : ℂ) ∈ halfDisk ρ := interior_subset hi
          have : (0 : ℝ) < ((ρ : ℝ) : ℂ).im := h1.1; simp at this) (by simp [abs_of_pos hρ_pos])).trans (min_le_left _ _)
      -- For `x ∈ Ioo (-ρ) ρ`: split into `x = 0`, `x ∈ e.ray`, and `x ∈ e.opp.ray`!
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [Complex.ofReal_zero, hFr0]
        have hδ2 : δ ≤ δ_η := (min_le_left _ _).trans (min_le_right _ _)
        have hd_η : dist τ_r τ_t.toNNReal < δ_η := by
          rw [NNReal.dist_eq, Real.coe_toNNReal _ hτt.le, abs_of_nonpos (sub_nonpos.2 hτr_val_hi)]
          linarith
        have := hδη_sub hd_η
        rw [dist_eq_norm] at this
        exact this.le.trans (min_le_left _ _)
      · -- Check `x ∈ e.ray` vs `x ∈ e.opp.ray`!
        have hor : e.sign * x > 0 ∨ e.opp.sign * x > 0 := by
          cases e <;> simp [Side.sign, Side.opp] <;> rcases lt_or_gt_of_ne hx0 with h | h <;> [exact Or.inl h; exact Or.inr h; exact Or.inr h; exact Or.inl h]
        rcases hor with hx_e | hx_opp
        · -- Case `x ∈ e.ray`: `(x : ℂ) ∉ closure (fwdHull A_sh h_dt)` directly from `he_not_cl`!
          have hx_not_cl : (x : ℂ) ∉ closure (QuantumZipper.fwdHull A_sh h_dt) := he_not_cl x hx_e
          obtain ⟨δ_c, hδc, hδc_sub⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl (x : ℂ) hx_not_cl
          have hlim_x : Tendsto F_r (𝓝[H] (x : ℂ)) (𝓝 (F_r (x : ℂ))) := (hFr_c (x : ℂ) (by simp [Hbar])).mono H_subset_Hbar
          haveI : (𝓝[H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
          have hev : ∀ᶠ u in 𝓝[H] (x : ℂ), u ∈ halfDisk (2 * ε₀) ∧ u ∉ QuantumZipper.fwdHull A_sh h_dt := by
            let η_x := min δ_c (2 * ε₀ - |x|)
            have hηx : 0 < η_x := lt_min hδc (by have : |x| < ρ := abs_lt.2 ⟨hx_lo, hx_hi⟩; linarith)
            filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hηx))] with u huH hub
            have hdu : ‖u - (x : ℂ)‖ < η_x := by simpa [Metric.mem_ball, dist_eq_norm] using hub
            refine ⟨⟨huH, Metric.mem_ball.2 (by
              rw [dist_zero_right]
              calc ‖u‖ ≤ ‖(x : ℂ)‖ + ‖u - (x : ℂ)‖ := by simpa using norm_le_norm_add_norm_sub' u (x : ℂ)
                _ < |x| + (2 * ε₀ - |x|) := by simpa [Complex.norm_real] using add_lt_add_left (hdu.trans_le (min_le_right _ _)) |x|
                _ = 2 * ε₀ := by ring)⟩,
              fun hm => hδc_sub (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hdu.trans_le (min_le_left _ _))) (subset_closure hm)⟩
          have hcb : F_r (x : ℂ) ∈ Metric.closedBall (Q.η τ_t.toNNReal) r_1 :=
            Metric.isClosed_closedBall.mem_of_tendsto hlim_x (hev.mono fun u ⟨hu2, hunot⟩ => by
              rw [hFr_eq hu2.1]; exact Metric.ball_subset_closedBall (hout_in u hu2 hunot))
          exact (by simpa [Metric.mem_closedBall, dist_eq_norm] using hcb : ‖F_r (x : ℂ) - Q.η τ_t.toNNReal‖ ≤ r_1).trans (min_le_left _ _)
        · -- Case `x ∈ e.opp.ray`: via `Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt` + `Aux10.exists_eq_of_ge`/`le` +
          -- `N4_1.closed_inverse_at_surviving_real` + `WangWu.re_fwdMap_lt_re_fwdMap`, `F_r (x : ℂ)` is a surviving real point
          -- strictly between `(Q.η τ_r).re` and `(Q.η τ_t).re + e.opp.sign * r_half`, hence lies in `closedBall (Q.η τ_t) r_half`!
          have hsurv_opp : ∀ z : ℝ, e.opp.sign * (Q.η τ_r).re < e.opp.sign * z →
              (z : ℂ) ∉ closure (QuantumZipper.fwdHull W (τ_r : ℝ)) := fun z hz hcl => by
            have hfh_r : QuantumZipper.fwdHull W (τ_r : ℝ) = Restart.fillH (Q.track τ_r) :=
              Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hga.1 (by simp [hl])
            rw [hfh_r] at hcl
            have hray_miss : Disjoint (Q.track τ_r) {w : ℂ | w.im = 0 ∧ e.opp.sign * z ≤ e.opp.sign * w.re} := by
              rw [Set.disjoint_left]; rintro _ ⟨v, hv, rfl⟩ ⟨hvim, hvre⟩
              rcases eq_or_lt_of_le hv.1 with rfl | hv0
              · rw [hη0] at hvre; simp at hvre; have := hrec_r.2.1; change 0 < e.opp.sign * (Q.η τ_r).re at this; linarith
              · rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
                · linarith
                · linarith [hrec_r.2.2 v hv_lt hvim]
            have htr_cpt : IsCompact (Q.track τ_r) := isCompact_Icc.image hη_cont
            have hray_cl : IsClosed {w : ℂ | w.im = 0 ∧ e.opp.sign * z ≤ e.opp.sign * w.re} :=
              (isClosed_eq Complex.continuous_im continuous_const).inter
                (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))
            obtain ⟨δ_r, hδr, hδr_disj⟩ := htr_cpt.exists_thickening_disjoint_closed hray_cl hray_miss
            let S_u : Set ℂ := {w : ℂ | 0 < w.im ∧ w.im < δ_r / 2 ∧ e.opp.sign * z - δ_r / 2 < e.opp.sign * w.re}
            have hSu_disj : Disjoint S_u (Q.track τ_r) := Set.disjoint_left.2 fun w hw htr => by
              let x_p : ℝ := if e.opp.sign * z ≤ e.opp.sign * w.re then w.re else z
              have hre_d : |w.re - x_p| < δ_r / 2 := by
                split_ifs with h'
                · simp [x_p, h']; positivity
                · push_neg at h'; cases e <;> simp [x_p, Side.opp, Side.sign] at h' hw ⊢ <;> rw [abs_lt] <;> constructor <;> linarith
              have him_d : |w.im| < δ_r / 2 := by rw [abs_of_pos hw.1]; exact hw.2.1
              have hdist : dist (x_p : ℂ) w < δ_r := by
                rw [dist_comm, dist_eq_norm]
                have := Complex.norm_le_abs_re_add_abs_im (w - (x_p : ℂ)); simpa at this; linarith
              exact Set.disjoint_left.1 hδr_disj (Metric.mem_thickening_iff.2 ⟨w, htr, hdist⟩)
                ⟨by simp, by split_ifs with h'; exact h'; exact le_rfl⟩
            have hSu_conv : Convex ℝ S_u :=
              ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt (δ_r / 2))).inter
                (by cases e with
                  | left => simpa [Side.opp, Side.sign] using convex_halfSpace_re_gt (z - δ_r / 2)
                  | right => simpa [Side.opp, Side.sign] using convex_halfSpace_re_lt (z + δ_r / 2))
            have hSu_unb : ¬ Bornology.IsBounded S_u := fun hb => by
              obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
              let w_big : ℂ := ⟨e.opp.sign * (|z| + |R| + δ_r + 1), δ_r / 4⟩
              have hw_in : w_big ∈ S_u := by
                refine ⟨by simp; positivity, by simp; linarith, ?_⟩
                cases e <;> simp [w_big, Side.opp, Side.sign] <;> linarith [le_abs_self z, neg_le_abs z, le_abs_self R, neg_le_abs R]
              have h1 : ‖w_big‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw_in
              have h2 : |w_big.re| ≤ ‖w_big‖ := Complex.abs_re_le_norm w_big
              have h3 : |z| + |R| + δ_r + 1 ≤ |w_big.re| := by
                cases e <;> simp [w_big, Side.opp, Side.sign] <;> rw [abs_of_pos (by positivity)]
              linarith [le_abs_self R]
            have hSu_live : S_u ⊆ H \ Restart.fillH (Q.track τ_r) := fun w hw =>
              Restart.mem_compl_fillH_of_isPreconnected_unbounded hSu_conv.isPreconnected
                (fun v hv => ⟨hv.1, Set.disjoint_left.1 hSu_disj hv⟩) hSu_unb hw
            obtain ⟨w, hwb, hw_fill⟩ := Metric.mem_closure_iff.1 hcl (δ_r / 2) (half_pos hδr)
            have hre_d := (Complex.abs_re_le_norm (w - (z : ℂ))).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm, dist_comm] using hwb)
            have him_d := (Complex.abs_im_le_norm (w - (z : ℂ))).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm, dist_comm] using hwb)
            simp at hre_d him_d
            have hwS : w ∈ S_u := ⟨hw_fill.1, by rwa [abs_of_pos hw_fill.1] at him_d, by
              cases e <;> simp [Side.opp, Side.sign] at ⊢ <;> linarith [(abs_lt.1 hre_d).1, (abs_lt.1 hre_d).2]⟩
            exact (hSu_live hwS).2 hw_fill
          -- Also `z_out := (Q.η τ_t).re + e.opp.sign * r_half` is surviving at `τ_r`, and `|Re (fwdMap W τ_r z_out)| ≥ ρ`!
          let z_out : ℝ := (Q.η τ_t.toNNReal).re + e.opp.sign * r_half
          have hz_out_gt : e.opp.sign * (Q.η τ_r).re < e.opp.sign * z_out := by
            have h1 : |(Q.η τ_r).re - (Q.η τ_t.toNNReal).re| < r_1 := by
              have hδ2 : δ ≤ δ_η := (min_le_left _ _).trans (min_le_right _ _)
              have hd_η := hδη_sub (show dist τ_r τ_t.toNNReal < δ_η by
                rw [NNReal.dist_eq, Real.coe_toNNReal _ hτt.le, abs_of_nonpos (sub_nonpos.2 hτr_val_hi)]; linarith)
              exact (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hd_η)
            have hr1_le : r_1 ≤ r_half := min_le_left _ _
            cases e <;> simp [z_out, Side.opp, Side.sign] <;> linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2]
          have hz_out_surv : (z_out : ℂ) ∉ closure (QuantumZipper.fwdHull W (τ_r : ℝ)) := hsurv_opp z_out hz_out_gt
          have hz_out_ne0 : z_out ≠ 0 := fun h0' => by
            have := hrec_r.2.1; change 0 < e.opp.sign * (Q.η τ_r).re at this; rw [h0', mul_zero] at hz_out_gt; linarith
          obtain ⟨v_out, hv_out⟩ := InteractingSLE.Supp8.BHMean.exists_isForwardSol_of_notMem_closure hWc hW0 τ_r.coe_nonneg hz_out_surv hz_out_ne0
          have hz_out_far : ρ ≤ e.opp.sign * (QuantumZipper.fwdMap W (τ_r : ℝ) (z_out : ℂ)).re := by
            -- If `e.opp.sign * (fwdMap W τ_r z_out).re < ρ`, then `fwdMap W τ_r z_out` lies in `Ioo (-ρ) ρ`,
            -- wait: `z_out ∉ closure (fwdHull W τ_t)` too (since `e.opp.sign * z_out > e.opp.sign * (Q.η τ_t).re`),
            -- so `fwdMap W τ_r z_out ∉ closure (fwdHull A_sh h_dt)`! Thus `F_r (fwdMap W τ_r z_out) = z_out ∈ closedBall (Q.η τ_t) r_1`!
            -- Contradiction since `dist z_out (Q.η τ_t) = r_half` and `r_1 ≤ r_half` (use `z_out' := (Q.η τ_t).re + e.opp.sign * (r_half + ...)` — wait: `r_1 = min r_half (d_past / 2)` could equal `r_half`; just bound by `r_half` via `z_out_far` using `r_1 < r_half` -> let's take `r_1 := min (r_half / 2) (d_past / 2) < r_half`!).
            by_contra hlt; push_neg at hlt
            have hz_out_im0 : (QuantumZipper.fwdMap W (τ_r : ℝ) (z_out : ℂ)).im = 0 := by
              rw [QuantumZipper.fwdMap_eq_of_isForwardSol hWc hv_out ⟨τ_r.coe_nonneg, le_rfl⟩]
              exact InteractingSLE.im_eq_zero_of_isForwardSol_real hWc hv_out ⟨τ_r.coe_nonneg, le_rfl⟩
            let y_out := (QuantumZipper.fwdMap W (τ_r : ℝ) (z_out : ℂ)).re
            have hfw_eq : QuantumZipper.fwdMap W (τ_r : ℝ) (z_out : ℂ) = (y_out : ℂ) := Complex.ext rfl hz_out_im0
            have hF_out : F_r (y_out : ℂ) = (z_out : ℂ) :=
              N4_1.closed_inverse_at_surviving_real hWc hW0 τ_r.coe_nonneg hFr_eq hFr_c hv_out hfw_eq
            have hy_pos : 0 < e.opp.sign * y_out := by
              cases e with
              | left =>
                have hpos : 0 < z_out := by have := hrec_r.2.1; simp [Side.opp, Side.ray, Side.sign] at this hz_out_gt; linarith
                have h1 := QuantumZipper.re_pos_isForwardSol_real hWc τ_r.coe_nonneg hv_out (by rw [hW0]; exact hpos) (τ_r : ℝ) ⟨τ_r.coe_nonneg, le_rfl⟩
                rw [← QuantumZipper.fwdMap_eq_of_isForwardSol hWc hv_out ⟨τ_r.coe_nonneg, le_rfl⟩] at h1
                simpa [Side.opp, Side.sign, y_out] using h1
              | right =>
                have hneg : z_out < 0 := by have := hrec_r.2.1; simp [Side.opp, Side.ray, Side.sign] at this hz_out_gt; linarith
                have h1 := QuantumZipper.re_neg_isForwardSol_real hWc τ_r.coe_nonneg hv_out (by rw [hW0]; exact hneg) (τ_r : ℝ) ⟨τ_r.coe_nonneg, le_rfl⟩
                rw [← QuantumZipper.fwdMap_eq_of_isForwardSol hWc hv_out ⟨τ_r.coe_nonneg, le_rfl⟩] at h1
                simpa [Side.opp, Side.sign, y_out] using h1
            -- Also `z_out ∉ closure (fwdHull W τ_t)` (same proof as `hsurv_opp` with `τ_t`!), so `(y_out : ℂ) ∉ closure (fwdHull A_sh h_dt)`!
            -- Therefore `y_out ∈ Ioo (-ρ) ρ` gives `dist (F_r y_out) (Q.η τ_t) ≤ r_1 < r_half`, contradicting `dist z_out (Q.η τ_t) = r_half`!
            have hyout_lt : |y_out| < ρ := by
              cases e <;> simp [Side.opp, Side.sign] at hy_pos hlt <;> rw [abs_lt] <;> constructor <;> linarith
            -- Notice `F_r (y_out : ℂ) = z_out` has `dist z_out (Q.η τ_t) = r_half`, while `Q.unzip τ_t (fwdMap A_sh h_dt u) ∈ ball (Q.η τ_t) r_1`!
            -- Even simpler: `z_out` is surviving at `τ_t` too, so `fwdMap W τ_t z_out = fwdMap A_sh h_dt y_out` has norm `≥ 4 * ε₀` (else `Q.unzip τ_t` puts `z_out ∈ closedBall (Q.η τ_t) r_1`!),
            -- contradicting `CoreArc.norm_fwdMap_sub_le_uniform` (`‖fwdMap A_sh h_dt u - u‖ < ε₀`, while `|y_out| < ρ < ε₀`)!!
            have hsurv_t : (z_out : ℂ) ∉ closure (QuantumZipper.fwdHull W (τ_t.toNNReal : ℝ)) := by
              rw [Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hga.1 (by simp [hl])]
              have hray_miss : Disjoint (Q.track τ_t.toNNReal) {w : ℂ | w.im = 0 ∧ e.opp.sign * z_out ≤ e.opp.sign * w.re} := by
                rw [Set.disjoint_left]; rintro _ ⟨v, hv, rfl⟩ ⟨hvim, hvre⟩
                have hz_gt_t : e.opp.sign * (Q.η τ_t.toNNReal).re < e.opp.sign * z_out := by
                  cases e <;> simp [z_out, Side.opp, Side.sign] <;> linarith
                rcases eq_or_lt_of_le hv.1 with rfl | hv0
                · rw [hη0] at hvre; simp at hvre; have := hrec_t.2.1; change 0 < e.opp.sign * (Q.η τ_t.toNNReal).re at this; linarith
                · rcases eq_or_lt_of_le hv.2 with rfl | hv_lt
                  · linarith
                  · linarith [hrec_t.2.2 v hv_lt hvim]
              obtain ⟨δ_r, hδr, hδr_disj⟩ := (isCompact_Icc.image hη_cont).exists_thickening_disjoint_closed
                ((isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))) hray_miss
              let S_u : Set ℂ := {w : ℂ | 0 < w.im ∧ w.im < δ_r / 2 ∧ e.opp.sign * z_out - δ_r / 2 < e.opp.sign * w.re}
              have hSu_disj : Disjoint S_u (Q.track τ_t.toNNReal) := Set.disjoint_left.2 fun w hw htr => by
                let x_p : ℝ := if e.opp.sign * z_out ≤ e.opp.sign * w.re then w.re else z_out
                have hre_d : |w.re - x_p| < δ_r / 2 := by
                  split_ifs with h'
                  · simp [x_p, h']; positivity
                  · push_neg at h'; cases e <;> simp [x_p, Side.opp, Side.sign] at h' hw ⊢ <;> rw [abs_lt] <;> constructor <;> linarith
                have him_d : |w.im| < δ_r / 2 := by rw [abs_of_pos hw.1]; exact hw.2.1
                have hdist : dist (x_p : ℂ) w < δ_r := by
                  rw [dist_comm, dist_eq_norm]
                  have := Complex.norm_le_abs_re_add_abs_im (w - (x_p : ℂ)); simpa at this; linarith
                exact Set.disjoint_left.1 hδr_disj (Metric.mem_thickening_iff.2 ⟨w, htr, hdist⟩)
                  ⟨by simp, by split_ifs with h'; exact h'; exact le_rfl⟩
              have hSu_conv : Convex ℝ S_u :=
                ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt (δ_r / 2))).inter
                  (by cases e with
                    | left => simpa [Side.opp, Side.sign] using convex_halfSpace_re_gt (z_out - δ_r / 2)
                    | right => simpa [Side.opp, Side.sign] using convex_halfSpace_re_lt (z_out + δ_r / 2))
              have hSu_unb : ¬ Bornology.IsBounded S_u := fun hb => by
                obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
                let w_big : ℂ := ⟨e.opp.sign * (|z_out| + |R| + δ_r + 1), δ_r / 4⟩
                have hw_in : w_big ∈ S_u := by
                  refine ⟨by simp; positivity, by simp; linarith, ?_⟩
                  cases e <;> simp [w_big, Side.opp, Side.sign] <;> linarith [le_abs_self z_out, neg_le_abs z_out, le_abs_self R, neg_le_abs R]
                have h1 : ‖w_big‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw_in
                have h2 : |w_big.re| ≤ ‖w_big‖ := Complex.abs_re_le_norm w_big
                have h3 : |z_out| + |R| + δ_r + 1 ≤ |w_big.re| := by
                  cases e <;> simp [w_big, Side.opp, Side.sign] <;> rw [abs_of_pos (by positivity)]
                linarith [le_abs_self R]
              have hSu_live : S_u ⊆ H \ Restart.fillH (Q.track τ_t.toNNReal) := fun w hw =>
                Restart.mem_compl_fillH_of_isPreconnected_unbounded hSu_conv.isPreconnected
                  (fun v hv => ⟨hv.1, Set.disjoint_left.1 hSu_disj hv⟩) hSu_unb hw
              intro hcl; obtain ⟨w, hwb, hw_fill⟩ := Metric.mem_closure_iff.1 hcl (δ_r / 2) (half_pos hδr)
              have hre_d := (Complex.abs_re_le_norm (w - (z_out : ℂ))).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm, dist_comm] using hwb)
              have him_d := (Complex.abs_im_le_norm (w - (z_out : ℂ))).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm, dist_comm] using hwb)
              simp at hre_d him_d
              exact (hSu_live ⟨hw_fill.1, by rwa [abs_of_pos hw_fill.1] at him_d, by
                cases e <;> simp [Side.opp, Side.sign] at ⊢ <;> linarith [(abs_lt.1 hre_d).1, (abs_lt.1 hre_d).2]⟩).2 hw_fill
            -- Take `z_n := z_out + i / (n + 1) → z_out` in `H \ fwdHull W τ_t`:
            obtain ⟨δ_t', hδt', hδt'_sub⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl (z_out : ℂ) hsurv_t
            have hlim_r := InteractingSLE.tendsto_fwdMap_of_isForwardSol_real hWc hW0 τ_r.coe_nonneg hv_out
            rw [← QuantumZipper.fwdMap_eq_of_isForwardSol hWc hv_out ⟨τ_r.coe_nonneg, le_rfl⟩, hfw_eq] at hlim_r
            have hev_z : ∀ᶠ z in 𝓝[H] (z_out : ℂ), z ∈ H \ QuantumZipper.fwdHull W (τ_t.toNNReal : ℝ) ∧
                QuantumZipper.fwdMap W (τ_r : ℝ) z ∈ halfDisk (2 * ε₀) := by
              filter_upwards [self_mem_nhdsWithin,
                nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδt')),
                hlim_r.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 (by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith)))]
                with z hzH hzb hfw_b
              have hlive_t : z ∈ H \ QuantumZipper.fwdHull W (τ_t.toNNReal : ℝ) :=
                ⟨hzH, fun hm => hδt'_sub hzb (subset_closure hm)⟩
              have hlive_r : z ∈ H \ QuantumZipper.fwdHull W (τ_r : ℝ) :=
                ⟨hzH, fun hm => hlive_t.2 (WangWu.fwdHull_mono (NNReal.coe_le_coe.2 hτr_hi) hm)⟩
              exact ⟨hlive_t, QuantumZipper.FwdHolo.mapsTo_fwdMap hWc τ_r.coe_nonneg hlive_r, hfw_b⟩
            haveI : (𝓝[H] (z_out : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot z_out
            have hmem_cb : (z_out : ℂ) ∈ Metric.closedBall (Q.η τ_t.toNNReal) r_1 := by
              refine Metric.isClosed_closedBall.mem_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) (hev_z.mono fun z ⟨hlive_t, hfw2⟩ => ?_)
              have hlive_r : z ∈ H \ QuantumZipper.fwdHull W (τ_r : ℝ) :=
                ⟨hlive_t.1, fun hm => hlive_t.2 (WangWu.fwdHull_mono (NNReal.coe_le_coe.2 hτr_hi) hm)⟩
              have hnot_sh : QuantumZipper.fwdMap W (τ_r : ℝ) z ∉ QuantumZipper.fwdHull A_sh h_dt := fun hm => by
                have hsum : (τ_r : ℝ) + h_dt = (τ_t.toNNReal : ℝ) := by simp [h_dt]
                exact hlive_t.2 (hsum ▸ ((Set.ext_iff.1 (QuantumZipper.fwdHull_add_diff hWc τ_r.coe_nonneg hdt_nn) z).2 ⟨hlive_r, hm⟩).1)
              have hout := hout_in (QuantumZipper.fwdMap W (τ_r : ℝ) z) hfw2 hnot_sh
              have hinv_eq : Q.unzip τ_r (QuantumZipper.fwdMap W (τ_r : ℝ) z) = z :=
                QuantumZipper.RS.fwdMapInv_fwdMap hWc hW0 τ_r.coe_nonneg hlive_r
              rw [hinv_eq] at hout; exact Metric.ball_subset_closedBall hout
            have hdist_eq : dist (z_out : ℂ) (Q.η τ_t.toNNReal) = r_half := by
              rw [dist_eq_norm, show (z_out : ℂ) - Q.η τ_t.toNNReal = ((e.opp.sign * r_half : ℝ) : ℂ) by
                apply Complex.ext <;> simp [z_out, hrec_t.1]]
              rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr_half_pos]
              cases e <;> simp [Side.opp, Side.sign]
            have hle := Metric.mem_closedBall.1 hmem_cb
            rw [hdist_eq] at hle
            have hr1_lt : r_1 < r_half := by
              -- Note `r_1 = min (r_half / 2) (d_past / 2) < r_half`!
              exact (min_le_left _ _).trans_lt (half_lt_self hr_half_pos)
            linarith
          -- Now `rightImg_eq_iff_at_first_visit_pt` gives `y_0` strictly past `(Q.η τ_r).re` with `e.opp.sign * (fwdMap W τ_r y_0).re < e.opp.sign * x`,
          -- and `Aux10.exists_eq_of_ge`/`le` + `WangWu.re_fwdMap_lt_re_fwdMap` pins `F_r (x : ℂ)` between `(Q.η τ_r).re` and `z_out`!
          have hlo_lt : ∃ y₀ : ℝ, e.opp.sign * (Q.η τ_r).re < e.opp.sign * y₀ ∧
              e.opp.sign * (QuantumZipper.fwdMap W (τ_r : ℝ) (y₀ : ℂ)).re ≤ e.opp.sign * x := by
            let T_h : ℝ := (τ_r : ℝ) + 1
            have hTh_lt : (τ_r : ℝ) < T_h := by linarith
            have hη_lt : IsLoewnerTraceLT W T_h (fun s => Q.η s.toNNReal) := hga.1.isLoewnerTraceLT (by simp [hl])
            have hmin_r : ∀ s ∈ Ico (0 : ℝ) (τ_r : ℝ), Q.η s.toNNReal ≠ ((Q.η τ_r).re : ℂ) := fun s hs heq => by
              have hst : s.toNNReal < τ_r := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs.1]; exact hs.2
              have hlt := hrec_r.2.2 s.toNNReal hst (by rw [heq]; simp)
              rw [heq, Complex.ofReal_re] at hlt; exact lt_irrefl _ hlt
            cases e with
            | left =>
              have hpos_r : 0 < (Q.η τ_r).re := by simpa [Side.opp, Side.ray, Side.sign] using hrec_r.2.1
              have hri := (InteractingSLE.Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hWc hW0 hη_lt (NNReal.coe_pos.2 hτr_pos) hTh_lt hpos_r
                (by simpa [Real.toNNReal_coe] using Complex.ext rfl hrec_r.1) hmin_r (Q.η τ_r).re).2 le_rfl
              have hx_pos : 0 < x := by simpa [Side.opp, Side.sign] using hx_opp
              have hlt_inf : InteractingSLE.MartChar.RealFlow.rightImg W (Q.η τ_r).re (τ_r : ℝ) < W (τ_r : ℝ) + x := by rw [hri]; linarith
              obtain ⟨g_v, ⟨y₀, hy₀_gt, hy₀_al, rfl⟩, hglt⟩ := exists_lt_of_csInf_lt
                (InteractingSLE.MartChar.RealFlow.imgSet_nonempty hWc (Q.η τ_r).re τ_r.coe_nonneg) hlt_inf
              refine ⟨y₀, by simpa [Side.opp, Side.sign] using hy₀_gt, ?_⟩
              have hfw_eq := InteractingSLE.Sec7.Lemma76E.gImg_eq_re_fwdMap_add hWc hW0 τ_r.coe_nonneg hy₀_al
              simp [Side.opp, Side.sign]; linarith
            | right =>
              have hneg_r : 0 < -(Q.η τ_r).re := by simpa [Side.opp, Side.ray, Side.sign] using hrec_r.2.1
              have hη_ref := InteractingSLE.Theorem14.SB.Vo.isLoewnerTraceLT_reflect hη_lt
              have hmin_ref : ∀ s ∈ Ico (0 : ℝ) (τ_r : ℝ), LP.reflectC (Q.η s.toNNReal) ≠ ((-(Q.η τ_r).re : ℝ) : ℂ) := fun s hs heq => by
                have hst : s.toNNReal < τ_r := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hs.1]; exact hs.2
                have hlt := hrec_r.2.2 s.toNNReal hst (by have := congrArg Complex.im heq; simpa [LP.reflectC] using this)
                have hre := congrArg Complex.re heq; simp [LP.reflectC] at hre
                simp [Side.opp, Side.sign] at hlt; linarith
              have hri := (InteractingSLE.Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt hWc.neg (by simp [hW0]) hη_ref (NNReal.coe_pos.2 hτr_pos) hTh_lt hneg_r
                (by simp [LP.reflectC, Real.toNNReal_coe]; exact Complex.ext (by simp) (by simp [hrec_r.1])) hmin_ref (-(Q.η τ_r).re)).2 le_rfl
              have hx_neg : 0 < -x := by simpa [Side.opp, Side.sign] using hx_opp
              have hlt_inf : InteractingSLE.MartChar.RealFlow.rightImg (-W) (-(Q.η τ_r).re) (τ_r : ℝ) < (-W) (τ_r : ℝ) + (-x) := by rw [hri]; linarith
              obtain ⟨g_v, ⟨y₀, hy₀_gt, hy₀_al, rfl⟩, hglt⟩ := exists_lt_of_csInf_lt
                (InteractingSLE.MartChar.RealFlow.imgSet_nonempty hWc.neg (-(Q.η τ_r).re) τ_r.coe_nonneg) hlt_inf
              refine ⟨-y₀, by simp [Side.opp, Side.sign]; linarith, ?_⟩
              have hfw_eq := InteractingSLE.Sec7.Lemma76E.gImg_eq_re_fwdMap_add hWc.neg (by simp [hW0]) τ_r.coe_nonneg hy₀_al
              have href_fw := QuantumZipper.fwdMap_reflect_ofReal W τ_r.coe_nonneg (-y₀)
              rw [neg_neg] at href_fw
              have hre_fw : (QuantumZipper.fwdMap (-W) (τ_r : ℝ) (y₀ : ℂ)).re = -(QuantumZipper.fwdMap W (τ_r : ℝ) ((-y₀ : ℝ) : ℂ)).re := by
                have := congrArg Complex.re href_fw; simpa using this.symm
              simp [Side.opp, Side.sign] at hglt ⊢; linarith
          obtain ⟨y₀, hy₀_gt, hy₀_le⟩ := hlo_lt
          have hFr_mem : ∃ y' : ℝ, e.opp.sign * (Q.η τ_r).re < e.opp.sign * y' ∧ e.opp.sign * y' ≤ e.opp.sign * z_out ∧ F_r (x : ℂ) = (y' : ℂ) := by
            cases e with
            | left =>
              have hy₀_pos : 0 < y₀ := by have := hrec_r.2.1; simp [Side.opp, Side.ray, Side.sign] at this hy₀_gt; linarith
              obtain ⟨y', hy'_ge, ⟨v', hv'⟩, hfw'⟩ := Aux10.exists_eq_of_ge hWc hW0 τ_r.coe_nonneg hy₀_pos
                (fun z hz => hsurv_opp z (by simp [Side.opp, Side.sign] at hy₀_gt ⊢; linarith))
                (by simpa [Side.opp, Side.sign] using hy₀_le)
              have hF_eq : F_r (x : ℂ) = (y' : ℂ) := N4_1.closed_inverse_at_surviving_real hWc hW0 τ_r.coe_nonneg hFr_eq hFr_c hv' hfw'
              have hy'_le : y' ≤ z_out := by
                by_contra hgt'; push_neg at hgt'
                have hord := InteractingSLE.WangWu.re_fwdMap_lt_re_fwdMap hWc hW0 τ_r.coe_nonneg hgt' (Or.inl (by linarith)) hv_out hv'
                rw [hfw', Complex.ofReal_re] at hord
                simp [Side.opp, Side.sign] at hz_out_far; linarith
              exact ⟨y', by simp [Side.opp, Side.sign] at hy₀_gt ⊢; linarith, by simpa [Side.opp, Side.sign] using hy'_le, hF_eq⟩
            | right =>
              have hy₀_neg : y₀ < 0 := by have := hrec_r.2.1; simp [Side.opp, Side.ray, Side.sign] at this hy₀_gt; linarith
              obtain ⟨y', hy'_le, ⟨v', hv'⟩, hfw'⟩ := Aux10.exists_eq_of_le hWc hW0 τ_r.coe_nonneg hy₀_neg
                (fun z hz => hsurv_opp z (by simp [Side.opp, Side.sign] at hy₀_gt ⊢; linarith))
                (by simpa [Side.opp, Side.sign] using hy₀_le)
              have hF_eq : F_r (x : ℂ) = (y' : ℂ) := N4_1.closed_inverse_at_surviving_real hWc hW0 τ_r.coe_nonneg hFr_eq hFr_c hv' hfw'
              have hy'_ge : z_out ≤ y' := by
                by_contra hlt'; push_neg at hlt'
                have hord := InteractingSLE.WangWu.re_fwdMap_lt_re_fwdMap hWc hW0 τ_r.coe_nonneg hlt' (Or.inr (by linarith)) hv' hv_out
                rw [hfw', Complex.ofReal_re] at hord
                simp [Side.opp, Side.sign] at hz_out_far; linarith
              exact ⟨y', by simp [Side.opp, Side.sign] at hy₀_gt ⊢; linarith, by simpa [Side.opp, Side.sign] using hy'_ge, hF_eq⟩
          obtain ⟨y', hy'_lo, hy'_hi, hF_eq⟩ := hFr_mem
          rw [hF_eq, show (y' : ℂ) - Q.η τ_t.toNNReal = ((y' - (Q.η τ_t.toNNReal).re : ℝ) : ℂ) by
            apply Complex.ext <;> simp [hrec_t.1], Complex.norm_real, Real.norm_eq_abs, abs_le]
          have h1 : |(Q.η τ_r).re - (Q.η τ_t.toNNReal).re| < r_1 := by
            have hδ2 : δ ≤ δ_η := (min_le_left _ _).trans (min_le_right _ _)
            have hd_η := hδη_sub (show dist τ_r τ_t.toNNReal < δ_η by
              rw [NNReal.dist_eq, Real.coe_toNNReal _ hτt.le, abs_of_nonpos (sub_nonpos.2 hτr_val_hi)]; linarith)
            exact (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hd_η)
          have hr1_le : r_1 ≤ r_half := (min_le_left _ _).trans (half_le_self hr_half_pos.le)
          cases e <;> simp [z_out, Side.opp, Side.sign] at hy'_lo hy'_hi <;> constructor <;> linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2]
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hD_bdd hD_dc (fun z hz => by
      have hz_cl : z ∈ closure (halfDisk ρ) := hz.1
      have hz_norm : ‖z‖ ≤ ρ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall hz_cl
      have hz_im : 0 ≤ z.im := closure_minimal (fun u hu => (show (0 : ℝ) < u.im from hu.1).le)
        (isClosed_le continuous_const Complex.continuous_im) hz_cl
      rcases hz_im.eq_or_lt with him0 | him_pos
      · have hze : z = (z.re : ℂ) := Complex.ext rfl him0.symm
        have hre : z.re ∈ Icc (-ρ) ρ := abs_le.1 ((Complex.abs_re_le_norm z).trans hz_norm)
        rw [hze]; exact hfr_real z.re hre
      · have hzn : ‖z‖ = ρ := le_antisymm hz_norm (by
          by_contra hlt; push_neg at hlt
          exact hz.2 ((N26_2.isOpen_halfDisk ρ).subset_interior_iff.2 subset_rfl ⟨him_pos, Metric.mem_ball.2 (by rw [dist_zero_right]; exact hlt)⟩))
        exact (hfr_arc z hz hzn).trans (min_le_left _ _)) (subset_closure hw_in)
    rw [hFr_eq hw.1] at hmax
    rw [Metric.mem_ball, dist_eq_norm]
    exact hmax.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrU))
  · exact (hout_in w hw hmem).trans_le (Metric.ball_subset_ball ((min_le_left _ _).trans ((min_le_left _ _).trans (half_lt_self hrU).le)))

/-! ### 3. Rational local-disk selection, `Kpre ∪ lowerHalf` preconnectedness, and `n_cal` shift -/

/-- Replace only the integer calibration `n_cal` of a `LocalRecSpec p`. -/
def LocalRecSpec.withNCal {g : GatePair} {δ_col : ℝ} {p : CorridorNestSpec g δ_col}
    (j : LocalRecSpec p) (n : ℤ) : LocalRecSpec p :=
  { j with n_cal := n }

theorem localRec_arg_withNCal {g : GatePair} {δ_col : ℝ} {p : CorridorNestSpec g δ_col}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (n : ℤ) (w : Fld p.obsWin) (z : ℂ) :
    localRec_arg Ψ (j.withNCal n) w z = localRec_arg Ψ j w z + ((n - j.n_cal : ℤ) : ℝ) * fullTurn := by
  unfold localRec_arg LocalRecSpec.withNCal
  have hζ : localRec_ζInv Ψ { j with n_cal := n } w z = localRec_ζInv Ψ j w z := rfl
  have hcdl : ∀ m, localRec_cdlK Ψ { j with n_cal := n } w m = localRec_cdlK Ψ j w m := fun _ => rfl
  simp only [hζ, hcdl, Int.cast_sub]
  ring

theorem localRec_turnLift_withNCal {g : GatePair} {δ_col : ℝ} {p : CorridorNestSpec g δ_col}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (n : ℤ) (w : Fld p.obsWin) (q_cal : ℚ) :
    localRec_turnLift Ψ (j.withNCal n) w q_cal =
      localRec_turnLift Ψ j w q_cal + ((n - j.n_cal : ℤ) : ℝ) * fullTurn := by
  unfold localRec_turnLift
  have hcis : cis (-localRec_arg Ψ (j.withNCal n) w Complex.I) = cis (-localRec_arg Ψ j w Complex.I) := by
    rw [localRec_arg_withNCal, neg_add, cis_add, show -(((n - j.n_cal : ℤ) : ℝ) * fullTurn) =
      (((j.n_cal - n : ℤ) : ℝ) * fullTurn) by push_cast; ring, cis_mul_fullTurn, mul_one]
  rw [hcis, localRec_arg_withNCal]
  change (localRec_arg Ψ j w Complex.I + ((n - j.n_cal : ℤ) : ℝ) * fullTurn) + _ =
    (localRec_arg Ψ j w Complex.I + _) + ((n - j.n_cal : ℤ) : ℝ) * fullTurn
  ring

/-- Given an open neighborhood `U_loc ⊆ points p.obsWin` of `z_t` and a free point `p_free ∈ U_loc`
at positive distance `η_free > 0` from a set `K_ab` with `0 < dist z_t p_free`, there exist a valid
rational `SepDisk` `D` (`closedBall D.center D.rad ⊆ U_loc`, `dist z_t D.center < D.rad / 2`) and
`u : PythDir` such that `∀ z ∈ K_ab, (D.δ : ℝ) < dist z (rotPole D (pythUnit u))`! -/
theorem exists_free_sepDisk_and_pythDir {U_loc K_ab : Set ℂ} {z_t p_free : ℂ} {η_free : ℝ}
    (hU_open : IsOpen U_loc) (hz_U : z_t ∈ U_loc)
    (hp_ne : p_free ≠ z_t) (hη_pos : 0 < η_free)
    (hp_disj : ∀ z ∈ K_ab, η_free ≤ dist z p_free)
    (hdist_small : ∃ r_U > 0, Metric.ball z_t r_U ⊆ U_loc ∧ dist z_t p_free < r_U / 4) :
    ∃ (D : SepDisk) (u : PythDir), D.valid ∧
      Metric.closedBall D.center (D.rad : ℝ) ⊆ U_loc ∧
      dist z_t D.center < (D.rad : ℝ) / 2 ∧
      (∀ z ∈ K_ab, (D.δ : ℝ) < dist z (rotPole D (pythUnit u))) := by
  obtain ⟨r_U, hrU, hrU_sub, hdp_lt⟩ := hdist_small
  let d_p : ℝ := dist z_t p_free
  have hdp_pos : 0 < d_p := dist_pos.2 hp_ne.symm
  let ε_c : ℝ := min (d_p / 8) (η_free / 16)
  have hεc_pos : 0 < ε_c := lt_min (by positivity) (by positivity)
  obtain ⟨q_re, hq_re1, hq_re2⟩ := exists_rat_btwn (show z_t.re - ε_c / 2 < z_t.re + ε_c / 2 by linarith)
  obtain ⟨q_im, hq_im1, hq_im2⟩ := exists_rat_btwn (show z_t.im - ε_c / 2 < z_t.im + ε_c / 2 by linarith)
  let c_D : ℂ := ⟨(q_re : ℝ), (q_im : ℝ)⟩
  have hdc : dist z_t c_D < ε_c := by
    rw [dist_eq_norm]
    have h1 := Complex.norm_le_abs_re_add_abs_im (z_t - c_D)
    have hr : |(z_t - c_D).re| < ε_c / 2 := by
      simp only [Complex.sub_re, c_D]; rw [abs_lt]; constructor <;> linarith
    have hi : |(z_t - c_D).im| < ε_c / 2 := by
      simp only [Complex.sub_im, c_D]; rw [abs_lt]; constructor <;> linarith
    linarith
  have hd_cp_pos : 0 < dist c_D p_free := by
    have htri := dist_triangle z_t c_D p_free
    have hle : ε_c ≤ d_p / 8 := min_le_left _ _
    linarith
  let ε_r : ℝ := min (d_p / 8) (η_free / 16)
  obtain ⟨q_rad, hqr1, hqr2⟩ := exists_rat_btwn (show dist c_D p_free - ε_r < dist c_D p_free + ε_r by
    have : 0 < ε_r := hεc_pos; linarith)
  have hqr_pos : 0 < (q_rad : ℝ) := by
    have htri := dist_triangle z_t c_D p_free
    have hle : ε_c ≤ d_p / 8 := min_le_left _ _
    have hle' : ε_r ≤ d_p / 8 := min_le_left _ _
    linarith
  have hdir_ne : p_free - c_D ≠ 0 := sub_ne_zero.2 (dist_pos.1 hd_cp_pos).symm
  let u₀ : ℂ := (p_free - c_D) / (‖p_free - c_D‖ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    simp [u₀, norm_div, Complex.norm_real, div_self (norm_pos_iff.2 hdir_ne).ne']
  obtain ⟨u, hu_near⟩ := exists_pythUnit_near hu₀_norm (show 0 < η_free / (8 * (q_rad : ℝ)) by positivity)
  obtain ⟨q_δ, hqδ1, hqδ2⟩ := exists_rat_btwn (show (0 : ℝ) < min (η_free / 4) ((q_rad : ℝ) / 2) by
    exact lt_min (by positivity) (by positivity))
  let D : SepDisk := ⟨q_re, q_im, q_rad, q_δ⟩
  have hDc : D.center = c_D := rfl
  have hDv : D.valid := ⟨hqr_pos, hqδ1, hqδ2.trans_le (min_le_right _ _)⟩
  have hdist_pole : dist (rotPole D (pythUnit u)) p_free < η_free / 2 := by
    have hdecomp : rotPole D (pythUnit u) - p_free =
        ((q_rad : ℂ) * (pythUnit u - u₀)) + (((q_rad : ℝ) - ‖p_free - c_D‖ : ℝ) : ℂ) * u₀ := by
      simp only [rotPole, hDc, D]
      have hu_mul : (‖p_free - c_D‖ : ℂ) * u₀ = p_free - c_D := by
        simp [u₀, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hdir_ne).ne')]
      calc c_D + (q_rad : ℂ) * pythUnit u - p_free
          = (q_rad : ℂ) * pythUnit u - (p_free - c_D) := by ring
        _ = (q_rad : ℂ) * pythUnit u - (‖p_free - c_D‖ : ℂ) * u₀ := by rw [hu_mul]
        _ = (q_rad : ℂ) * (pythUnit u - u₀) + (((q_rad : ℝ) - ‖p_free - c_D‖ : ℝ) : ℂ) * u₀ := by push_cast; ring
    rw [dist_eq_norm, hdecomp]
    calc ‖(q_rad : ℂ) * (pythUnit u - u₀) + (((q_rad : ℝ) - ‖p_free - c_D‖ : ℝ) : ℂ) * u₀‖
        ≤ ‖(q_rad : ℂ) * (pythUnit u - u₀)‖ + ‖(((q_rad : ℝ) - ‖p_free - c_D‖ : ℝ) : ℂ) * u₀‖ := norm_add_le _ _
      _ = (q_rad : ℝ) * ‖pythUnit u - u₀‖ + |(q_rad : ℝ) - dist c_D p_free| := by
        rw [norm_mul, norm_mul, hu₀_norm, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hqr_pos.le, Real.norm_eq_abs, dist_comm, dist_eq_norm]
      _ < (q_rad : ℝ) * (η_free / (8 * (q_rad : ℝ))) + ε_r := by
        have h1 := mul_lt_mul_of_pos_left hu_near hqr_pos
        have h2 : |(q_rad : ℝ) - dist c_D p_free| < ε_r := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith
      _ = η_free / 8 + ε_r := by field_simp [hqr_pos.ne']
      _ < η_free / 2 := by have : ε_r ≤ η_free / 16 := min_le_right _ _; linarith
  refine ⟨D, u, hDv, ?_, ?_, ?_⟩
  · intro w hw
    apply hrU_sub
    rw [Metric.mem_ball]
    have htri := dist_triangle w D.center z_t
    have hw_c : dist w D.center ≤ (q_rad : ℝ) := by simpa [Metric.mem_closedBall, D] using hw
    have htri2 := dist_triangle c_D z_t p_free
    have hle : ε_c ≤ d_p / 8 := min_le_left _ _
    have hle' : ε_r ≤ d_p / 8 := min_le_left _ _
    rw [dist_comm D.center z_t, hDc] at htri
    rw [dist_comm c_D z_t] at htri2
    linarith
  · rw [hDc]
    have htri := dist_triangle z_t c_D p_free
    have hle : ε_c ≤ d_p / 8 := min_le_left _ _
    have hle' : ε_r ≤ d_p / 8 := min_le_left _ _
    change dist z_t c_D < (q_rad : ℝ) / 2
    linarith
  · intro z hz
    have h1 := hp_disj z hz
    have h2 := dist_triangle z (rotPole D (pythUnit u)) p_free
    have h3 : (D.δ : ℝ) < η_free / 4 := hqδ2.trans_le (min_le_left _ _)
    linarith

/-- Whenever `a.pos 0 ∉ D.cball`, `b.pos 0 ∉ D.cball`, and `a[0, u_ex] ∪ b[0, t_rec]` avoids
`rotPole D (pythUnit u)`, `localRec_Kpre Ψ j w ∪ Restart.lowerHalf` is ALWAYS preconnected! -/
theorem isPreconnected_localRec_Kpre_union_lowerHalf {g : GatePair} {δ_col : ℝ}
    {p : CorridorNestSpec g δ_col} (Ψ : Fld p.obsWin → Curve × Curve)
    (j : LocalRecSpec p) (w : Fld p.obsWin)
    (hfin1 : ∀ u ∈ Icc (0 : ℝ) (localRec_uEx Ψ j w), (Ψ w).1.run u ≠ pole)
    (hfin2 : ∀ u ∈ Icc (0 : ℝ) (localRec_tRec Ψ j w), (Ψ w).2.run u ≠ pole)
    (h0_1 : value ((Ψ w).1.run 0) ∉ Metric.closedBall j.D.center (j.D.rad : ℝ))
    (h0_2 : value ((Ψ w).2.run 0) ∉ Metric.closedBall j.D.center (j.D.rad : ℝ))
    (hmiss1 : ∀ u ∈ Icc (0 : ℝ) (localRec_uEx Ψ j w),
      (j.D.δ : ℝ) ≤ dist (value ((Ψ w).1.run u)) (rotPole j.D (pythUnit j.u)))
    (hmiss2 : ∀ u ∈ Icc (0 : ℝ) (localRec_tRec Ψ j w),
      (j.D.δ : ℝ) ≤ dist (value ((Ψ w).2.run u)) (rotPole j.D (pythUnit j.u))) :
    IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf) := by
  have hLH_conn : IsPreconnected Restart.lowerHalf := (convex_halfSpace_im_le 0).isPreconnected
  have hmob_c := continuousOn_rotMobiusDiskToH j.hDv (norm_pythUnit j.u)
    (rotPole_notMem_rotCompactBase j.hDv (pythUnit j.u))
  have hconnect_curve : ∀ (c : Curve) (T : ℝ) (hT0 : 0 ≤ T)
      (hfin : ∀ u ∈ Icc 0 T, c.run u ≠ pole)
      (h0_out : value (c.run 0) ∉ Metric.closedBall j.D.center (j.D.rad : ℝ))
      (hmiss : ∀ u ∈ Icc 0 T, (j.D.δ : ℝ) ≤ dist (value (c.run u)) (rotPole j.D (pythUnit j.u)))
      (u : ℝ) (hu : u ∈ Icc 0 T) (hcb : value (c.run u) ∈ rotCompactBase j.D (pythUnit j.u)),
      ∃ C : Set ℂ, IsPreconnected C ∧
        rotMobiusDiskToH j.D (pythUnit j.u) (value (c.run u)) ∈ C ∧
        (C ∩ Restart.lowerHalf).Nonempty ∧
        C ⊆ rotMobiusDiskToH j.D (pythUnit j.u) '' (rotCompactBase j.D (pythUnit j.u) ∩
          (fun t => value (c.run t)) '' Icc 0 T) := by
    intro c T hT0 hfin h0_out hmiss u hu hcb
    have hval_c : ContinuousOn (fun t : ℝ => value (c.run t)) (Icc 0 T) := fun t ht =>
      ((N4_5.continuousAt_value (hfin t ht)).comp (N17_2Window.continuous_run c).continuousAt).continuousWithinAt
    let S_out : Set ℝ := {v ∈ Icc 0 u | (j.D.rad : ℝ) ≤ dist (value (c.run v)) j.D.center}
    have h0_mem : (0 : ℝ) ∈ S_out := ⟨⟨le_rfl, hu.1⟩, le_of_not_ge (by simpa [Metric.mem_closedBall] using h0_out)⟩
    have hSout_cl' : IsClosed S_out := by
      have h1 : ContinuousOn (fun v => dist (value (c.run v)) j.D.center) (Icc 0 u) :=
        (hval_c.mono (Icc_subset_Icc_right hu.2)).dist continuousOn_const
      exact h1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let v₀ : ℝ := sSup S_out
    have hv₀_mem : v₀ ∈ S_out := hSout_cl'.csSup_mem ⟨0, h0_mem⟩ ⟨u, fun v hv => hv.1.2⟩
    have hv₀_in : ∀ v ∈ Icc v₀ u, value (c.run v) ∈ rotCompactBase j.D (pythUnit j.u) := fun v hv => by
      have hv_T : v ∈ Icc 0 T := ⟨hv₀_mem.1.1.trans hv.1, hv.2.trans hu.2⟩
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le hv.1 with rfl | hlt
        · -- By continuity from the right (or `v₀ = u`), `dist (value (c.run v₀)) D.center ≤ D.rad`!
          rcases eq_or_lt_of_le hv₀_mem.1.2 with heq | hv0_lt
          · rw [heq]; exact hcb.1
          · rw [Metric.mem_closedBall]
            have hlt_all : ∀ w ∈ Ioc v₀ u, dist (value (c.run w)) j.D.center < (j.D.rad : ℝ) := fun w hw => by
              by_contra hge; push_neg at hge
              exact hw.1.not_ge (le_csSup ⟨u, fun t ht => ht.1.2⟩ ⟨⟨hv₀_mem.1.1.trans hw.1.le, hw.2⟩, hge⟩)
            have hlim := ((hval_c v₀ ⟨hv₀_mem.1.1, hv₀_mem.1.2.trans hu.2⟩).dist continuousWithinAt_const).tendsto
            refine le_of_tendsto (hlim.mono_left (nhdsWithin_le_nhdsWithin_of_subset ?_)) ?_
            · exact Ioc_subset_Icc_self.trans (Icc_subset_Icc hv₀_mem.1.1 hu.2)
            · filter_upwards [self_mem_nhdsWithin] with w hw
              exact (hlt_all w hw).le
        · have hlt' : dist (value (c.run v)) j.D.center < (j.D.rad : ℝ) := by
            by_contra hge; push_neg at hge
            exact hlt.not_ge (le_csSup ⟨u, fun t ht => ht.1.2⟩ ⟨⟨hv₀_mem.1.1.trans hv.1, hv.2⟩, hge⟩)
          exact Metric.mem_closedBall.2 hlt'.le
      · rw [Metric.mem_ball, not_lt]; exact hmiss v hv_T
    have hv₀_sph : dist (value (c.run v₀)) j.D.center = (j.D.rad : ℝ) :=
      le_antisymm (Metric.mem_closedBall.1 (hv₀_in v₀ ⟨le_rfl, hv₀_mem.1.2⟩).1) hv₀_mem.2
    let C := rotMobiusDiskToH j.D (pythUnit j.u) '' ((fun v => value (c.run v)) '' Icc v₀ u)
    refine ⟨C, ?_, ⟨value (c.run u), ⟨u, ⟨hv₀_mem.1.2, le_rfl⟩, rfl⟩, rfl⟩, ?_, ?_⟩
    · exact ((isPreconnected_Icc.image _ (hval_c.mono (Icc_subset_Icc hv₀_mem.1.1 hu.2))).image _
        (hmob_c.mono (by rintro _ ⟨v, hv, rfl⟩; exact hv₀_in v hv)))
    · refine ⟨rotMobiusDiskToH j.D (pythUnit j.u) (value (c.run v₀)),
        ⟨value (c.run v₀), ⟨v₀, ⟨le_rfl, hv₀_mem.1.2⟩, rfl⟩, rfl⟩, ?_⟩
      change (rotMobiusDiskToH j.D (pythUnit j.u) (value (c.run v₀))).im ≤ 0
      have him0 : (rotMobiusDiskToH j.D (pythUnit j.u) (value (c.run v₀))).im = 0 :=
        rotMobiusDiskToH_im_eq_zero_of_sphere j.hDv (norm_pythUnit j.u) hv₀_sph
          (fun heq => by have := hmiss v₀ ⟨hv₀_mem.1.1, hv₀_mem.1.2.trans hu.2⟩; rw [heq, dist_self] at this; linarith [j.hDv.2.1])
      linarith
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨value (c.run v), ⟨hv₀_in v hv, ⟨v, ⟨hv₀_mem.1.1.trans hv.1, hv.2.trans hu.2⟩, rfl⟩⟩, rfl⟩
  -- Every point `z ∈ localRec_Kpre Ψ j w ∪ Restart.lowerHalf` belongs to a preconnected subset containing `0 ∈ Restart.lowerHalf`!
  have h0_LH : (0 : ℂ) ∈ Restart.lowerHalf := by simp [Restart.lowerHalf]
  refine isPreconnected_iff_subset_of_fully_disjoint_closed.2 ?_
  intro U V hUc hVc hsub hU_ne hV_ne
  by_contra hdisj
  -- Since `Restart.lowerHalf` is preconnected, it lies wholly inside `U` or wholly inside `V`!
  have hLH_sub : Restart.lowerHalf ⊆ U ∪ V := subset_union_right.trans hsub
  have hcases : Restart.lowerHalf ⊆ U ∨ Restart.lowerHalf ⊆ V := by
    by_cases h1 : (Restart.lowerHalf ∩ U).Nonempty
    · left
      by_contra hnot
      obtain ⟨y, hyL, hyU⟩ := Set.not_subset.1 hnot
      have hyV : y ∈ V := (hLH_sub hyL).resolve_left hyU
      obtain ⟨z, hzL, hzU, hzV⟩ := hLH_conn U V hUc hVc hLH_sub h1 ⟨y, hyL, hyV⟩
      exact hdisj ⟨z, Or.inr hzL, hzU, hzV⟩
    · right; intro y hyL
      exact (hLH_sub hyL).resolve_left fun hyU => h1 ⟨y, hyL, hyU⟩
  wlog hLH_U : Restart.lowerHalf ⊆ U generalizing U V
  · exact this V U hVc hUc (by rwa [union_comm]) hV_ne hU_ne (by simpa [and_comm] using hdisj)
      hcases.symm (hcases.resolve_left hLH_U)
  obtain ⟨z, hz_mem, hz_V⟩ := hV_ne
  rcases hz_mem with hzK | hzL
  · obtain ⟨x, ⟨_, ⟨⟨x', hx'_cb, rfl⟩, hx_tr⟩, rfl⟩, rfl⟩ := hzK
    have hval_x' : value (pt x') = x' := rfl
    rw [hval_x'] at *
    have hex_C : ∃ C : Set ℂ, IsPreconnected C ∧ rotMobiusDiskToH j.D (pythUnit j.u) x' ∈ C ∧
        (C ∩ Restart.lowerHalf).Nonempty ∧ C ⊆ localRec_Kpre Ψ j w := by
      rcases hx_tr with ⟨u, hu, hrun⟩ | ⟨u, hu, hrun⟩
      · have hx'_eq : x' = value ((Ψ w).1.run u) := by rw [hrun]; rfl
        rw [hx'_eq] at hx'_cb ⊢
        obtain ⟨C, hCc, hzC, hCL, hCsub⟩ := hconnect_curve (Ψ w).1 (localRec_uEx Ψ j w) (localRec_uEx_nonneg Ψ j w)
          hfin1 h0_1 hmiss1 u hu hx'_cb
        refine ⟨C, hCc, hzC, hCL, hCsub.trans ?_⟩
        rintro _ ⟨y, ⟨hy_cb, ⟨v, hv, rfl⟩⟩, rfl⟩
        exact ⟨value ((Ψ w).1.run v), ⟨pt (value ((Ψ w).1.run v)), ⟨⟨_, hy_cb, rfl⟩,
          Or.inl ⟨v, hv, by exact (OnePoint.coe_value_eq_self (hfin1 v hv)).symm⟩⟩, rfl⟩, rfl⟩
      · have hx'_eq : x' = value ((Ψ w).2.run u) := by rw [hrun]; rfl
        rw [hx'_eq] at hx'_cb ⊢
        obtain ⟨C, hCc, hzC, hCL, hCsub⟩ := hconnect_curve (Ψ w).2 (localRec_tRec Ψ j w) (localRec_tRec_nonneg Ψ j w)
          hfin2 h0_2 hmiss2 u hu hx'_cb
        refine ⟨C, hCc, hzC, hCL, hCsub.trans ?_⟩
        rintro _ ⟨y, ⟨hy_cb, ⟨v, hv, rfl⟩⟩, rfl⟩
        exact ⟨value ((Ψ w).2.run v), ⟨pt (value ((Ψ w).2.run v)), ⟨⟨_, hy_cb, rfl⟩,
          Or.inr ⟨v, hv, by exact (OnePoint.coe_value_eq_self (hfin2 v hv)).symm⟩⟩, rfl⟩, rfl⟩
    obtain ⟨C, hCc, hzC, ⟨y, hyC, hyL⟩, hCsub⟩ := hex_C
    obtain ⟨q, hqC, hqU, hqV⟩ := hCc U V hUc hVc (hCsub.trans (subset_union_left.trans hsub))
      ⟨y, hyC, hLH_U hyL⟩ ⟨_, hzC, hz_V⟩
    exact hdisj ⟨q, Or.inl (hCsub hqC), hqU, hqV⟩
  · exact hdisj ⟨z, Or.inr hzL, hLH_U hzL, hz_V⟩

/-! ### 4. Auxiliary convergence helpers and main countable local-disk covering theorem -/

/-- Along the inner radius toward `rotPole D u`, `‖rotMobiusDiskToH D u _‖ → ∞`. -/
theorem tendsto_norm_rotMobiusDiskToH_at_pole {D : SepDisk} (hDv : D.valid) {u : ℂ} (hu : ‖u‖ = 1) :
    Tendsto (fun n : ℕ => ‖rotMobiusDiskToH D u
      (D.center + ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * (D.rad : ℂ) * u)‖) atTop atTop := by
  have hu_ne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; norm_num at hu
  have heq : ∀ n : ℕ, ‖rotMobiusDiskToH D u
      (D.center + ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * (D.rad : ℂ) * u)‖ = 2 * ((n : ℝ) + 2) - 1 := fun n => by
    have hrad : (D.rad : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hDv.1.ne'
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hrt : rotToNorth D u (D.center + ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * (D.rad : ℂ) * u) - D.center =
        ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * (D.rad : ℂ) * Complex.I := by
      simp only [rotToNorth, add_sub_cancel_left]
      field_simp [hu_ne]; ring
    have hmob : rotMobiusDiskToH D u (D.center + ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * (D.rad : ℂ) * u) =
        (((2 * ((n : ℝ) + 2) - 1 : ℝ) : ℂ) * Complex.I) := by
      unfold rotMobiusDiskToH mobiusDiskToH
      rw [hrt]
      have hdiv : ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * (D.rad : ℂ) * Complex.I / (D.rad : ℂ) =
          ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I := by field_simp [hrad]
      rw [hdiv]
      have hden : Complex.I - ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I =
          ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have hnum : Complex.I + ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I =
          ((2 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hden, hnum]
      have hnz : ((n : ℝ) + 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
      field_simp [Complex.I_ne_zero, hnz]; push_cast; ring
    rw [hmob, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  simp_rw [heq]
  exact tendsto_atTop_mono (fun n => by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) tendsto_natCast_atTop_atTop

/-- If `mapOut (fillH Kpre) ∘ ζ_seq → x₀` along a sequence approaching `rotMobiusDiskToH D u (b.pos t_r)`
inside `H \ fillH Kpre`, and `mapOut` has a unique real limit `x₀` at that boundary point, then
`localRec_xTip Ψ j w = x₀`. -/
theorem localRec_xTip_eq_of_tendsto {g : GatePair} {δ_col : ℝ} {p : CorridorNestSpec g δ_col}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) {w : Fld p.obsWin}
    (hprec : IsPreconnected (localRec_Kpre Ψ j w ∪ Restart.lowerHalf))
    {t_r x₀ : ℝ} (ht_eq : localRec_tRec Ψ j w = t_r)
    (hmem_cl : rotMobiusDiskToH j.D (pythUnit j.u) (value ((Ψ w).2.run t_r)) ∈
      closure (H \ Restart.fillH (localRec_Kpre Ψ j w)))
    (hlim_re : Tendsto (fun ζ => (ConformalImage.mapOut (Restart.fillH (localRec_Kpre Ψ j w)) ζ).re)
      (𝓝[H \ Restart.fillH (localRec_Kpre Ψ j w)] (rotMobiusDiskToH j.D (pythUnit j.u) (value ((Ψ w).2.run t_r))))
      (𝓝 x₀)) :
    localRec_xTip Ψ j w = x₀ := by
  let K := Restart.fillH (localRec_Kpre Ψ j w)
  have hB : ConformalImage.IsHPHull K := Restart.isHPHull_fillH_of_isPreconnected (localRec_Kpre_isCompact Ψ j w) hprec
  have hKs : localRec_Ksafe Ψ j w = localRec_Kpre Ψ j w := if_pos hprec
  let z_tip := rotMobiusDiskToH j.D (pythUnit j.u) (value ((Ψ w).2.run t_r))
  have hmap_eq : ∀ ζ ∈ H \ K, localRec_mapK Ψ j w ζ = ConformalImage.mapOut K ζ ∧ localRec_mapK Ψ j w ζ ≠ 0 := fun ζ hζ => by
    have h1 : localRec_mapK Ψ j w ζ = ConformalImage.mapOut K ζ := by unfold localRec_mapK; simp [hKs, hζ]
    refine ⟨h1, fun h0 => ?_⟩
    have him : 0 < (ConformalImage.mapOut K ζ).im := (ConformalImage.isMapOut_mapOut hB).1.2.mapsTo hζ
    rw [← h1, h0] at him; simp at him
  have hex_m : ∀ m : ℕ, ∃ idx : ℕ, ‖denseHPt idx - z_tip‖ < 1 / ((m : ℝ) + 1) ∧ localRec_mapK Ψ j w (denseHPt idx) ≠ 0 := by
    intro m
    haveI : (𝓝[H \ K] z_tip).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem_cl
    obtain ⟨ζ, hζ_b, hζ_D⟩ := Filter.nonempty_of_mem (inter_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (show (0 : ℝ) < 1 / ((m : ℝ) + 1) / 2 by positivity)))) self_mem_nhdsWithin)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 hB.isOpen ζ hζ_D
    obtain ⟨idx, hidx⟩ := dense_range_denseHPt ζ hζ_D.1 (min δ (1 / ((m : ℝ) + 1) / 2)) (lt_min hδ (by positivity))
    have hidx_D : denseHPt idx ∈ H \ K := hδ_sub (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hidx.trans_le (min_le_left _ _)))
    refine ⟨idx, ?_, (hmap_eq _ hidx_D).2⟩
    have h1 : ‖denseHPt idx - ζ‖ < 1 / ((m : ℝ) + 1) / 2 := hidx.trans_le (min_le_right _ _)
    have h2 : ‖ζ - z_tip‖ < 1 / ((m : ℝ) + 1) / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hζ_b
    calc ‖denseHPt idx - z_tip‖ = ‖(denseHPt idx - ζ) + (ζ - z_tip)‖ := by ring_nf
      _ ≤ ‖denseHPt idx - ζ‖ + ‖ζ - z_tip‖ := norm_add_le _ _
      _ < 1 / ((m : ℝ) + 1) := by linarith
  unfold localRec_xTip; rw [ht_eq]
  refine Tendsto.limUnder_eq ?_
  have hseq_t : Tendsto (fun m : ℕ => denseHPt (Nat.find (hex_m m))) atTop (𝓝[H \ K] z_tip) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_atTop.2 fun ε hε => ?_, Eventually.of_forall fun m => ?_⟩
    · obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
      refine ⟨M, fun m hm => ?_⟩
      rw [dist_eq_norm]
      have h1 : 1 / ε < (m : ℝ) + 1 := hM.trans_le (by exact_mod_cast (hm.trans (Nat.le_succ m)))
      exact (Nat.find_spec (hex_m m)).1.trans ((div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).2
        ((div_lt_iff₀ hε).1 h1 |>.trans_eq (mul_comm _ _)))
    · by_contra hnot
      have h0 : localRec_mapK Ψ j w (denseHPt (Nat.find (hex_m m))) = 0 := by unfold localRec_mapK; simp [hKs, hnot]
      exact (Nat.find_spec (hex_m m)).2 h0
  refine (hlim_re.comp hseq_t).congr fun m => ?_
  simp only [Function.comp_apply, dif_pos (hex_m m)]
  have hmD : denseHPt (Nat.find (hex_m m)) ∈ H \ K := by
    by_contra hnot
    have h0 : localRec_mapK Ψ j w (denseHPt (Nat.find (hex_m m))) = 0 := by unfold localRec_mapK; simp [hKs, hnot]
    exact (Nat.find_spec (hex_m m)).2 h0
  rw [(hmap_eq _ hmD).1]

/-- If `F_ext : ℂ → ℂ` extends `localRec_F Ψ j w` continuously to `closure (halfDisk 2)` and `w₀`
is the unique preimage of `z` in `closure (halfDisk 2)`, then `localRec_invExt Ψ j w z = w₀`. -/
theorem localRec_invExt_eq_of_unique_preimage {g : GatePair} {δ_col : ℝ} {p : CorridorNestSpec g δ_col}
    (Ψ : Fld p.obsWin → Curve × Curve) (j : LocalRecSpec p) (w : Fld p.obsWin)
    {F_ext : ℂ → ℂ} {w₀ z : ℂ}
    (hFc : ContinuousOn F_ext (closure (halfDisk 2)))
    (hFeq : EqOn F_ext (localRec_F Ψ j w) (halfDisk 2))
    (hw₀ : w₀ ∈ closure (halfDisk 2)) (hFz : F_ext w₀ = z)
    (huniq : ∀ u ∈ closure (halfDisk 2), F_ext u = z → u = w₀) :
    localRec_invExt Ψ j w z = w₀ := by
  have hex_m : ∀ m : ℕ, ∃ idx : ℕ, denseHPt idx ∈ halfDisk 2 ∧
      ‖localRec_F Ψ j w (denseHPt idx) - z‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousWithinAt_iff.1 (hFc w₀ hw₀) (1 / ((m : ℝ) + 1)) (by positivity)
    haveI : (𝓝[halfDisk 2] w₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hw₀
    obtain ⟨u, hu_b, hu_2⟩ := Filter.nonempty_of_mem (inter_mem
      (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hδ)))) self_mem_nhdsWithin)
    obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.1 (N26_2.isOpen_halfDisk 2) u hu_2
    obtain ⟨idx, hidx⟩ := dense_range_denseHPt u hu_2.1 (min ε (δ / 2)) (lt_min hε (half_pos hδ))
    have hidx2 : denseHPt idx ∈ halfDisk 2 := hε_sub (Metric.mem_ball.2 (by rw [dist_eq_norm]; exact hidx.trans_le (min_le_left _ _)))
    refine ⟨idx, hidx2, ?_⟩
    rw [← hFeq hidx2, ← hFz, ← dist_eq_norm]
    refine hδ_sub (subset_closure hidx2) ?_
    have h1 : dist (denseHPt idx) u < δ / 2 := by rw [dist_eq_norm]; exact hidx.trans_le (min_le_right _ _)
    have h2 : dist u w₀ < δ / 2 := Metric.mem_ball.1 hu_b
    exact (dist_triangle _ u _).trans_lt (by linarith)
  have hcl_cpt : IsCompact (closure (halfDisk 2)) := (Metric.isBounded_ball.subset inter_subset_right).isCompact_closure
  unfold localRec_invExt
  refine Tendsto.limUnder_eq ?_
  have hseq_eq : ∀ m : ℕ, (if hx : ∃ idx, denseHPt idx ∈ halfDisk 2 ∧ ‖localRec_F Ψ j w (denseHPt idx) - z‖ < 1 / ((m : ℝ) + 1)
      then denseHPt (Nat.find hx) else 0) = denseHPt (Nat.find (hex_m m)) := fun m => dif_pos (hex_m m)
  simp_rw [hseq_eq]
  refine hcl_cpt.tendsto_nhds_of_unique_adhoc (fun m => subset_closure (Nat.find_spec (hex_m m)).1) fun u hu φ hφ hlim => ?_
  have hF_lim : Tendsto (fun m => F_ext (denseHPt (Nat.find (hex_m (φ m))))) atTop (𝓝 (F_ext u)) :=
    (hFc u hu).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun m => subset_closure (Nat.find_spec (hex_m (φ m))).1⟩)
  have hF_z : Tendsto (fun m => F_ext (denseHPt (Nat.find (hex_m (φ m))))) atTop (𝓝 z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨M, fun m hm => ?_⟩
    rw [hFeq (Nat.find_spec (hex_m (φ m))).1, dist_eq_norm]
    have h1 : 1 / ε < ((φ m : ℝ) + 1) := hM.trans_le (by exact_mod_cast (hm.trans (hφ.id_le m)).trans (Nat.le_succ _))
    exact (Nat.find_spec (hex_m (φ m))).2.trans ((div_lt_iff₀ (by positivity : (0 : ℝ) < (φ m : ℝ) + 1)).2
      ((div_lt_iff₀ hε).1 h1 |>.trans_eq (mul_comm _ _)))
  exact huniq u hu (tendsto_nhds_unique hF_lim hF_z)

/-- **Countable covering of ANY contact** (isolated OR accumulation):
On any good fiber where `a = (Ψ w).1`, `b = (Ψ w).2` are simple finite curves locally conformally
identified around a contact `z_t = a.pos s_t = b.pos t_t ∈ points p.obsWin` with a generated simple
stage `Q` of `Word.one e.opp 0 m_wt` (`-2 < m_wt`) avoiding `e.ray`, there exists a countable
`j : LocalRecSpec p` with `w ∈ localRec_Bobs Ψ e j` and `(localRec_Robs Ψ j w).covers a b s_t t_t`! -/
theorem exists_localRecSpec_covering_contact {k m_wt δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hm_wt : -2 < m_wt)
    (p : CorridorNestSpec g δ_col) (Ψ : Fld p.obsWin → Curve × Curve) (w : Fld p.obsWin)
    (ha_s : (Ψ w).1.Simple) (hb_s : (Ψ w).2.Simple)
    (ha_fin : ∀ u ∈ Icc (0 : ℝ) 1, (Ψ w).1.run u ≠ pole)
    (hb_fin : ∀ u ∈ Icc (0 : ℝ) 1, (Ψ w).2.run u ≠ pole)
    (hb_loc : ∀ t ∈ Ioo (0 : ℝ) 1, ((Ψ w).2 : Passage).localArc t)
    {Q : Stage} {B_bm : ℝ≥0 → ℝ}
    (hga : Q.generated) (hW : Continuous Q.W) (h0 : Q.W 0 = 0) (hl : Q.life = ⊤)
    (hQ_s : SimpleStage Q)
    (hQ_int : IsIntegratedSLEPath k (Word.one e.opp 0 m_wt).xL (Word.one e.opp 0 m_wt).xR
      (Word.one e.opp 0 m_wt).ρL (Word.one e.opp 0 m_wt).ρR Q.W
      (fun i => Q.toDrive.left (Word.one e.opp 0 m_wt) i)
      (fun j => Q.toDrive.right (Word.one e.opp 0 m_wt) j) B_bm Q.life)
    (hQ_miss : ∀ r : ℝ≥0, 0 < r → (Q.η r).im = 0 → (Q.η r).re ∈ e.opp.ray)
    {s_t t_t : ℝ} (hst : s_t ∈ Ioo (0 : ℝ) 1) (htt : t_t ∈ Ioo (0 : ℝ) 1)
    (hcont_eq : ((Ψ w).1 : Passage).pos s_t = ((Ψ w).2 : Passage).pos t_t)
    (hz_obs : ((Ψ w).2 : Passage).pos t_t ∈ points p.obsWin)
    {τ_t : ℝ≥0} (hτt_pos : 0 < τ_t) (hrec_t : NewRecord Q e.opp τ_t)
    {U_loc V_loc : Set ℂ} {Φ_loc Φ_inv : ℂ → ℂ}
    (hU_open : IsOpen U_loc) (hU_sub : U_loc ⊆ points p.obsWin)
    (hz_U : ((Ψ w).2 : Passage).pos t_t ∈ U_loc)
    (hU_no_ends : ((Ψ w).1 : Passage).pos 0 ∉ U_loc ∧ ((Ψ w).1 : Passage).pos 1 ∉ U_loc ∧
      ((Ψ w).2 : Passage).pos 0 ∉ U_loc ∧ ((Ψ w).2 : Passage).pos 1 ∉ U_loc)
    (hV_open : IsOpen V_loc) (hQ_V : Q.η τ_t ∈ V_loc)
    (hΦi_maps : MapsTo Φ_inv V_loc U_loc) (hΦi_diff : DifferentiableOn ℂ Φ_inv V_loc)
    (hΦi_inj : InjOn Φ_inv V_loc) (hΦi_cont : ContinuousOn Φ_inv V_loc)
    (hΦ_left : LeftInvOn Φ_loc Φ_inv V_loc) (hΦ_right : RightInvOn Φ_loc Φ_inv U_loc)
    (hΦi_z : Φ_inv (Q.η τ_t) = ((Ψ w).2 : Passage).pos t_t)
    (hΦi_H_off_a : ∀ ζ ∈ V_loc ∩ H, Φ_inv ζ ∉ ((Ψ w).1 : Passage).pos '' Icc 0 1)
    (hΦ_a_real : ∀ z ∈ U_loc ∩ ((Ψ w).1 : Passage).pos '' Icc 0 1, (Φ_loc z).im = 0)
    (hΦ_real_in_a : ∀ ζ ∈ V_loc, ζ.im = 0 → ζ.re ∈ e.opp.ray → Φ_inv ζ ∈ ((Ψ w).1 : Passage).pos '' Ioo 0 1)
    {t_lo : ℝ} (htlo_pos : 0 < t_lo) (htlo_lt : t_lo < t_t)
    {τ_of : ℝ → ℝ≥0} {u_of : ℝ≥0 → ℝ}
    (hτof_mono : StrictMonoOn τ_of (Icc t_lo t_t)) (hτof_cont : ContinuousOn τ_of (Icc t_lo t_t))
    (hτof_t : τ_of t_t = τ_t)
    (huof_left : ∀ u ∈ Icc t_lo t_t, u_of (τ_of u) = u)
    (huof_right : ∀ r ∈ Icc (τ_of t_lo) τ_t, τ_of (u_of r) = r)
    (hb_loc_eq : ∀ u ∈ Icc t_lo t_t, ((Ψ w).2 : Passage).pos u ∈ U_loc ∧ Φ_loc (((Ψ w).2 : Passage).pos u) = Q.η (τ_of u))
    (hb_past_in_track : ∀ u ∈ Icc 0 t_t, ((Ψ w).2 : Passage).pos u ∈ U_loc → Φ_loc (((Ψ w).2 : Passage).pos u) ∈ Q.track τ_t)
    (hb_fut_eq : ∃ τ_hi > τ_t, ∀ r ∈ Icc τ_t τ_hi, Q.η r ∈ V_loc ∧
      ∃ u ∈ Ico t_t 1, ((Ψ w).2 : Passage).pos u = Φ_inv (Q.η r))
    (ha_mono_loc : ∀ s ∈ Icc 0 1, ∀ u ∈ Icc t_lo t_t, ((Ψ w).1 : Passage).pos s = ((Ψ w).2 : Passage).pos u → s ≤ s_t)
    (hreal_Q_cont : ∀ r ∈ Icc (τ_of t_lo) τ_t, (Q.η r).im = 0 →
      ((Ψ w).2 : Passage).pos (u_of r) ∈ ((Ψ w).1 : Passage).pos '' Ioo 0 1)
    (hreal_a_eq_im0 : ∀ u ∈ Icc t_lo t_t, ((Ψ w).2 : Passage).pos u ∈ ((Ψ w).1 : Passage).pos '' Icc 0 1 →
      (Q.η (τ_of u)).im = 0)
    (hsector_cal : ∀ (j₀ : LocalRecSpec p),
      w ∈ {w' | (j₀.q_inc : ℝ) < localRec_tRec Ψ j₀ w' ∧ localRec_tRec Ψ j₀ w' < 1 ∧
        0 < localRec_sRec Ψ j₀ w' ∧ localRec_sRec Ψ j₀ w' < 1 ∧
        localRec_sRec Ψ j₀ w' < localRec_uEx Ψ j₀ w' ∧ localRec_uEx Ψ j₀ w' < 1 ∧
        localRec_tRec Ψ j₀ w' < localRec_tFin Ψ j₀ w' ∧ localRec_tFin Ψ j₀ w' < 1 ∧
        dist (value ((Ψ w').2.run (localRec_tRec Ψ j₀ w'))) j₀.D.center < (j₀.D.rad : ℝ) * 3 / 4 ∧
        (∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ localRec_uEx Ψ j₀ w' →
          (j₀.D.δ : ℝ) < dist (value ((Ψ w').1.run q)) (rotPole j₀.D (pythUnit j₀.u))) ∧
        (∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ localRec_tRec Ψ j₀ w' →
          (j₀.D.δ : ℝ) < dist (value ((Ψ w').2.run q)) (rotPole j₀.D (pythUnit j₀.u))) ∧
        IsPreconnected (localRec_Kpre Ψ j₀ w' ∪ Restart.lowerHalf) ∧
        (∀ idx : ℕ, denseHPt idx ∈ halfDisk 4 →
          dist (localRec_F Ψ j₀ w' (denseHPt idx)) j₀.D.center < (j₀.D.rad : ℝ) * 7 / 8) ∧
        (∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ 1 → (Ψ w').1.run q ≠ pole ∧ (Ψ w').2.run q ≠ pole) ∧
        (∃ m : ℕ, ∀ idx : ℕ, denseHPt idx ∈ halfDisk 4 → ∀ q : ℚ,
          localRec_uEx Ψ j₀ w' ≤ (q : ℝ) → (q : ℝ) ≤ 1 →
          1 / ((m : ℝ) + 1) < dist (localRec_F Ψ j₀ w' (denseHPt idx)) (value ((Ψ w').1.run q)))} →
      ∃ n : ℤ, ∀ M : ℕ, ∃ q_cal : ℚ,
        localRec_tRec Ψ (j₀.withNCal n) w - 1 / ((M : ℝ) + 1) < (q_cal : ℝ) ∧
        (q_cal : ℝ) < localRec_tRec Ψ (j₀.withNCal n) w ∧
        ((j₀.withNCal n).q_inc : ℝ) < (q_cal : ℝ) ∧
        |secArgLift (Ψ w).2 q_cal (localRec_tRec Ψ (j₀.withNCal n) w) -
          localRec_turnLift Ψ (j₀.withNCal n) w q_cal - e.select 0 Real.pi| < 1 / 2) :
    ∃ j : LocalRecSpec p, w ∈ localRec_Bobs Ψ e j ∧
      (localRec_Robs Ψ j w).covers (Ψ w).1 (Ψ w).2 s_t t_t := by
  let a : Passage := (Ψ w).1
  let b : Passage := (Ψ w).2
  let z_t : ℂ := b.pos t_t
  have hpos_a_c : ContinuousOn a.pos (Icc 0 1) := fun u hu =>
    ((N4_5.continuousAt_value (ha_fin u hu)).comp (N17_2Window.continuous_run a).continuousAt).continuousWithinAt
  have hpos_b_c : ContinuousOn b.pos (Icc 0 1) := fun u hu =>
    ((N4_5.continuousAt_value (hb_fin u hu)).comp (N17_2Window.continuous_run b).continuousAt).continuousWithinAt
  have ha_inj : InjOn a.pos (Icc 0 1) := fun u₁ hu₁ u₂ hu₂ heq => by
    apply ha_s hu₁ hu₂
    rw [← OnePoint.coe_value_eq_self (ha_fin u₁ hu₁), ← OnePoint.coe_value_eq_self (ha_fin u₂ hu₂)]
    exact congrArg OnePoint.coe heq
  have hb_inj : InjOn b.pos (Icc 0 1) := fun u₁ hu₁ u₂ hu₂ heq => by
    apply hb_s hu₁ hu₂
    rw [← OnePoint.coe_value_eq_self (hb_fin u₁ hu₁), ← OnePoint.coe_value_eq_self (hb_fin u₂ hu₂)]
    exact congrArg OnePoint.coe heq
  -- Step 1: Build `D` around `z_t` first and choose `p_exit` as the FIRST exit of `γ(r) = Φ_inv (Q.unzip τ_t (r * I))` from `D.ball`!
  obtain ⟨r_U0, hrU0, hrU0_sub⟩ := Metric.isOpen_iff.1 hU_open z_t hz_U
  obtain ⟨r_V0, hrV0, hrV0_sub⟩ := Metric.isOpen_iff.1 hV_open (Q.η τ_t) hQ_V
  obtain ⟨δ_Vi, hδVi, hδVi_sub⟩ := Metric.continuousWithinAt_iff.1 (hΦi_cont (Q.η τ_t) hQ_V) (r_U0 / 8) (by positivity)
  have hlim_unz := N4_6PathTip.tendsto_unzip_zero hga hW h0 (by simp [hl])
  have hmem_nhds := hlim_unz.eventually (Metric.ball_mem_nhds (Q.η τ_t) (lt_min hrV0 hδVi))
  obtain ⟨r_nz, hrnz, hrnz_sub⟩ := Metric.mem_nhdsWithin_iff.1 hmem_nhds
  let r_exit : ℝ := r_nz / 2
  have hrex_pos : 0 < r_exit := half_pos hrnz
  let γ : ℝ → ℂ := fun r => if r ≤ 0 then z_t else Φ_inv (Q.unzip τ_t ((r : ℂ) * Complex.I))
  let K_ab : Set ℂ := a.pos '' Icc 0 1 ∪ b.pos '' Icc 0 t_t
  have hKab_cpt : IsCompact K_ab :=
    (isCompact_Icc.image_of_continuousOn hpos_a_c).union (isCompact_Icc.image_of_continuousOn (hpos_b_c.mono (Icc_subset_Icc_right htt.2.le)))
  have hγ_off_Kab : ∀ r ∈ Ioc (0 : ℝ) r_exit,
      Q.unzip τ_t ((r : ℂ) * Complex.I) ∈ Metric.ball (Q.η τ_t) (min r_V0 δ_Vi) ∧
      Q.unzip τ_t ((r : ℂ) * Complex.I) ∈ H \ QuantumZipper.fwdHull Q.toDrive.realDriver (τ_t : ℝ) ∧
      γ r ∈ U_loc ∧ γ r ∉ K_ab := fun r hr => by
    have hr_pt : ((r : ℂ) * Complex.I) ∈ H := by change 0 < _; simp [hr.1]
    have hq_H := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (hW.comp continuous_real_toNNReal) (by simpa using h0) τ_t.coe_nonneg hr_pt
    have hq_V : Q.unzip τ_t ((r : ℂ) * Complex.I) ∈ Metric.ball (Q.η τ_t) (min r_V0 δ_Vi) :=
      hrnz_sub ⟨Metric.mem_ball.2 (by simp [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; linarith [hr.2]), hr_pt⟩
    have hq_Vl : Q.unzip τ_t ((r : ℂ) * Complex.I) ∈ V_loc :=
      hrV0_sub (Metric.mem_ball.2 ((Metric.mem_ball.1 hq_V).trans_le (min_le_left _ _)))
    have hγ_eq : γ r = Φ_inv (Q.unzip τ_t ((r : ℂ) * Complex.I)) := if_neg (not_le.2 hr.1)
    refine ⟨hq_V, hq_H, hγ_eq ▸ hΦi_maps hq_Vl, ?_⟩
    rw [hγ_eq]; rintro (ha_m | ⟨u, hu, heq⟩)
    · exact hΦi_H_off_a _ ⟨hq_Vl, hq_H.1⟩ ha_m
    · have htr := hb_past_in_track u hu (heq ▸ hΦi_maps hq_Vl)
      rw [heq, hΦ_left hq_Vl] at htr
      have hfh : QuantumZipper.fwdHull Q.toDrive.realDriver (τ_t : ℝ) = Restart.fillH (Q.track τ_t) :=
        Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hga.1 (by simp [hl])
      exact hq_H.2 (hfh ▸ Restart.subset_fillH_of_mem_H hq_H.1 htr)
  have hγ_cont : ContinuousOn γ (Icc 0 r_exit) := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · have hγ0 : γ 0 = z_t := if_pos le_rfl
      rw [ContinuousWithinAt, hγ0]
      have h1 : Tendsto (fun u : ℝ => Φ_inv (Q.unzip τ_t ((u : ℂ) * Complex.I))) (𝓝[Ioc 0 r_exit] 0) (𝓝 z_t) := by
        rw [← hΦi_z]
        have hlim1 : Tendsto (fun u : ℝ => Q.unzip τ_t ((u : ℂ) * Complex.I)) (𝓝[Ioc 0 r_exit] 0) (𝓝[V_loc] (Q.η τ_t)) :=
          tendsto_nhdsWithin_iff.2 ⟨hlim_unz.comp (tendsto_nhdsWithin_iff.2 ⟨by
              simpa using (Complex.continuous_ofReal.tendsto 0 |>.mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds,
              self_mem_nhdsWithin.mono fun u hu => by change 0 < _; simp [hu.1]⟩),
            self_mem_nhdsWithin.mono fun u hu => hrV0_sub (Metric.mem_ball.2 ((Metric.mem_ball.1 (hγ_off_Kab u hu).1).trans_le (min_le_left _ _)))⟩
        exact (hΦi_cont (Q.η τ_t) hQ_V).tendsto.comp hlim1
      refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.tendsto_nhdsWithin_nhds.1 h1 ε hε
      refine ⟨δ, hδ, fun u hu hdu => ?_⟩
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · simp [γ, hε]
      · simpa [γ, not_le.2 hu_pos] using hδ_sub ⟨hu_pos, hu.2⟩ hdu
    · have hunz_c : ContinuousAt (fun u : ℝ => Q.unzip τ_t ((u : ℂ) * Complex.I)) r :=
        ((QuantumZipper.RS.differentiableOn_fwdMapInv (hW.comp continuous_real_toNNReal) (by simpa using h0) τ_t.coe_nonneg).continuousOn.continuousAt
          (QuantumZipper.isOpen_H.mem_nhds (by change 0 < _; simp [hr_pos]))).comp
          (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      have hΦ_c := (hΦi_cont.continuousAt (hV_open.mem_nhds (hrV0_sub (Metric.mem_ball.2 ((Metric.mem_ball.1 (hγ_off_Kab r ⟨hr_pos, hr.2⟩).1).trans_le (min_le_left _ _))))))
      have hev : γ =ᶠ[𝓝 r] fun u : ℝ => Φ_inv (Q.unzip τ_t ((u : ℂ) * Complex.I)) :=
        (Ioi_mem_nhds hr_pos).mono fun u hu => if_neg (not_le.2 hu)
      exact ((hΦ_c.comp hunz_c).congr hev.symm).continuousWithinAt
  have hγ_rex_ne : γ r_exit ≠ z_t := fun heq =>
    (hγ_off_Kab r_exit ⟨hrex_pos, le_rfl⟩).2.2.2 (heq.symm ▸ Or.inl ⟨s_t, ⟨hst.1.le, hst.2.le⟩, hcont_eq⟩)
  let d_ex : ℝ := dist z_t (γ r_exit)
  have hdex_pos : 0 < d_ex := dist_pos.2 hγ_rex_ne.symm
  let r_lim : ℝ := min (d_ex / 2) (r_U0 / 4)
  have hrlim_pos : 0 < r_lim := lt_min (half_pos hdex_pos) (by positivity)
  obtain ⟨q_re, hqre1, hqre2⟩ := exists_rat_btwn (show z_t.re - r_lim / 8 < z_t.re + r_lim / 8 by linarith)
  obtain ⟨q_im, hqim1, hqim2⟩ := exists_rat_btwn (show z_t.im - r_lim / 8 < z_t.im + r_lim / 8 by linarith)
  obtain ⟨q_rad, hqrad1, hqrad2⟩ := exists_rat_btwn (show r_lim * 3 / 4 < r_lim by linarith)
  have hqrad_pos : 0 < (q_rad : ℝ) := lt_trans (by positivity) hqrad1
  let c_D : ℂ := ⟨(q_re : ℝ), (q_im : ℝ)⟩
  have hdc : dist z_t c_D < r_lim / 4 := by
    rw [dist_eq_norm]
    have h1 := Complex.norm_le_abs_re_add_abs_im (z_t - c_D)
    have hr' : |(z_t - c_D).re| < r_lim / 8 := by simp only [Complex.sub_re, c_D]; rw [abs_lt]; constructor <;> linarith
    have hi' : |(z_t - c_D).im| < r_lim / 8 := by simp only [Complex.sub_im, c_D]; rw [abs_lt]; constructor <;> linarith
    linarith
  have hz_cD_half : dist z_t c_D < (q_rad : ℝ) / 2 := by linarith
  have hcb_U : Metric.closedBall c_D (q_rad : ℝ) ⊆ U_loc := fun z hz => by
    apply hrU0_sub; rw [Metric.mem_ball]
    have htri := dist_triangle z c_D z_t
    have hzc : dist z c_D ≤ (q_rad : ℝ) := Metric.mem_closedBall.1 hz
    rw [dist_comm c_D z_t] at htri
    have : r_lim ≤ r_U0 / 4 := min_le_right _ _
    linarith
  have hγ_rex_out : (q_rad : ℝ) < dist (γ r_exit) c_D := by
    have htri := dist_triangle z_t c_D (γ r_exit)
    have : r_lim ≤ d_ex / 2 := min_le_left _ _
    rw [dist_comm c_D (γ r_exit)] at htri
    linarith
  let S_γ : Set ℝ := {r ∈ Icc 0 r_exit | (q_rad : ℝ) ≤ dist (γ r) c_D}
  have hSγ_cl : IsClosed S_γ :=
    (hγ_cont.dist continuousOn_const).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let r_star : ℝ := sInf S_γ
  have hrstar_mem : r_star ∈ S_γ := hSγ_cl.csInf_mem ⟨r_exit, ⟨⟨hrex_pos.le, le_rfl⟩, hγ_rex_out.le⟩⟩ ⟨0, fun r hr => hr.1.1⟩
  have hrstar_pos : 0 < r_star := lt_of_le_of_ne hrstar_mem.1.1 fun heq => by
    have h1 := hrstar_mem.2; rw [← heq, show γ 0 = z_t from if_pos le_rfl] at h1; linarith
  have hrstar_sph : dist (γ r_star) c_D = (q_rad : ℝ) := le_antisymm (by
    have hlim := ((hγ_cont r_star hrstar_mem.1).dist continuousWithinAt_const).tendsto
    refine le_of_tendsto (hlim.mono_left (nhdsWithin_mono _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hrstar_mem.1.2)))) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    by_contra hgt; push_neg at hgt
    exact hu.2.not_ge (csInf_le ⟨0, fun r hr => hr.1.1⟩ ⟨⟨hu.1.le, hu.2.le.trans hrstar_mem.1.2⟩, hgt.le⟩)) hrstar_mem.2
  have hγ_in_ball : ∀ r ∈ Ioo 0 r_star, γ r ∈ Metric.ball c_D (q_rad : ℝ) ∧ γ r ∉ K_ab := fun r hr =>
    ⟨Metric.mem_ball.2 (lt_of_not_ge fun hge =>
      hr.2.not_ge (csInf_le ⟨0, fun v hv => hv.1.1⟩ ⟨⟨hr.1.le, hr.2.le.trans hrstar_mem.1.2⟩, hge⟩)),
     (hγ_off_Kab r ⟨hr.1, hr.2.le.trans hrstar_mem.1.2⟩).2.2.2⟩
  let p_exit : ℂ := γ r_star
  obtain ⟨η_free, hηf, hηf_sub⟩ := Metric.isOpen_iff.1 hKab_cpt.isClosed.isOpen_compl p_exit
    (hγ_off_Kab r_star ⟨hrstar_pos, hrstar_mem.1.2⟩).2.2.2
  have hpex_ne : p_exit - c_D ≠ 0 := sub_ne_zero.2 fun heq => by rw [heq, dist_self] at hrstar_sph; linarith
  let u₀_dir : ℂ := (p_exit - c_D) / (‖p_exit - c_D‖ : ℂ)
  have hu₀_norm : ‖u₀_dir‖ = 1 := by simp [u₀_dir, norm_div, Complex.norm_real, div_self (norm_pos_iff.2 hpex_ne).ne']
  obtain ⟨u_dir, hu_near⟩ := exists_pythUnit_near hu₀_norm (show 0 < η_free / (4 * (q_rad : ℝ)) by positivity)
  obtain ⟨q_δ, hqδ1, hqδ2⟩ := exists_rat_btwn (show (0 : ℝ) < min (η_free / 4) ((q_rad : ℝ) / 2) from lt_min (by positivity) (by positivity))
  let D : SepDisk := ⟨q_re, q_im, q_rad, q_δ⟩
  have hDc : D.center = c_D := rfl
  have hDv : D.valid := ⟨hqrad_pos, hqδ1, hqδ2.trans_le (min_le_right _ _)⟩
  have hD_U : Metric.closedBall D.center (D.rad : ℝ) ⊆ U_loc := hcb_U
  have hz_Dhalf : dist z_t D.center < (D.rad : ℝ) / 2 := hz_cD_half
  have hdist_pole : dist (rotPole D (pythUnit u_dir)) p_exit < η_free / 2 := by
    have hnorm_p : ‖p_exit - c_D‖ = (q_rad : ℝ) := by rwa [← dist_eq_norm]
    have hpe : p_exit = c_D + (q_rad : ℂ) * u₀_dir := by
      simp [u₀_dir, hnorm_p, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hqrad_pos.ne')]
    rw [dist_eq_norm, show rotPole D (pythUnit u_dir) - p_exit = (q_rad : ℂ) * (pythUnit u_dir - u₀_dir) by
      simp only [rotPole, hDc, D]; rw [hpe]; ring]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hqrad_pos.le]
    exact (mul_lt_mul_of_pos_left hu_near hqrad_pos).trans_eq (by field_simp [hqrad_pos.ne']) |>.trans (by linarith)
  have hD_miss : ∀ z ∈ K_ab, (D.δ : ℝ) < dist z (rotPole D (pythUnit u_dir)) := fun z hz => by
    have h1 : η_free ≤ dist z p_exit := le_of_not_gt fun hlt => hηf_sub (Metric.mem_ball.2 hlt) hz
    have h2 := dist_triangle z (rotPole D (pythUnit u_dir)) p_exit
    have h3 : (D.δ : ℝ) < η_free / 4 := hqδ2.trans_le (min_le_left _ _)
    linarith
  -- Step 2: Determine `u_ex_t` (first exit of `a` from `D.ball` after `s_t`) and safe ball `ball z_t ρ_safe`!
  have ha1_out : a.pos 1 ∉ Metric.closedBall D.center (D.rad : ℝ) := fun hm => hU_no_ends.2.1 (hD_U hm)
  let S_ex : Set ℝ := {v ∈ Icc s_t 1 | (D.rad : ℝ) ≤ dist (a.pos v) D.center}
  have hSex_cl : IsClosed S_ex :=
    ((hpos_a_c.mono (Icc_subset_Icc_left hst.1.le)).dist continuousOn_const).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h1_Sex : (1 : ℝ) ∈ S_ex := ⟨⟨hst.2.le, le_rfl⟩, le_of_not_ge (by simpa [Metric.mem_closedBall] using ha1_out)⟩
  let u_ex_t : ℝ := sInf S_ex
  have huext_mem : u_ex_t ∈ S_ex := hSex_cl.csInf_mem ⟨1, h1_Sex⟩ ⟨s_t, fun v hv => hv.1.1⟩
  have hst_lt_uext : s_t < u_ex_t := lt_of_le_of_ne huext_mem.1.1 fun heq => by
    have h1 := huext_mem.2; rw [← heq, hcont_eq] at h1; linarith [hz_Dhalf, hDv.1]
  have huext_lt1 : u_ex_t < 1 := lt_of_le_of_ne huext_mem.1.2 fun heq => by
    have h1 : dist (a.pos 1) D.center > (D.rad : ℝ) := lt_of_not_ge (by simpa [Metric.mem_closedBall] using ha1_out)
    obtain ⟨δ_1, hδ1, hδ1_sub⟩ := Metric.continuousWithinAt_iff.1 ((hpos_a_c 1 ⟨zero_le_one, le_rfl⟩).dist continuousWithinAt_const)
      ((dist (a.pos 1) D.center - (D.rad : ℝ)) / 2) (by linarith)
    let v_1 := max s_t (1 - δ_1 / 2)
    have hv1_lt : v_1 < 1 := max_lt hst.2 (by linarith)
    have hv1_Sex : v_1 ∈ S_ex := ⟨⟨le_max_left _ _, hv1_lt.le⟩, by
      have hd1 := hδ1_sub ⟨hst.1.le.trans (le_max_left _ _), hv1_lt.le⟩ (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hv1_lt.le)]; linarith [le_max_right s_t (1 - δ_1 / 2)])
      rw [Real.dist_eq] at hd1; linarith [(abs_lt.1 hd1).1]⟩
    have := csInf_le ⟨s_t, fun v hv => hv.1.1⟩ hv1_Sex
    linarith
  have hz_not_tail : z_t ∉ a.pos '' Icc u_ex_t 1 := by
    rintro ⟨s', hs', heq⟩
    have := ha_inj ⟨hst.1.le, hst.2.le⟩ ⟨hst.1.le.trans (hst_lt_uext.le.trans hs'.1), hs'.2⟩ (hcont_eq.trans heq.symm)
    linarith [hs'.1]
  have htail_cpt : IsCompact (a.pos '' Icc u_ex_t 1) :=
    isCompact_Icc.image_of_continuousOn (hpos_a_c.mono (Icc_subset_Icc_left (hst.1.le.trans hst_lt_uext.le)))
  obtain ⟨δ_tail, hδtail, hδtail_sub⟩ := Metric.isOpen_iff.1 htail_cpt.isClosed.isOpen_compl z_t hz_not_tail
  let ρ_safe : ℝ := min ((D.rad : ℝ) / 4) (min (δ_tail / 2) (r_U0 / 2))
  have hρsafe_pos : 0 < ρ_safe := lt_min (by linarith [hDv.1]) (lt_min (half_pos hδtail) (half_pos hrU0))
  obtain ⟨r_U_Q, hrUQ_pos, hrUQ_sub⟩ := Metric.continuousWithinAt_iff.1 (hΦi_cont (Q.η τ_t) hQ_V) ρ_safe hρsafe_pos
  have hre_t_ne : (Q.η τ_t).re ≠ 0 := fun h => by
    have := hrec_t.2.1; change 0 < e.opp.sign * (Q.η τ_t).re at this; rw [h, mul_zero] at this; exact lt_irrefl 0 this
  have hnot_pre_lo : Q.η τ_t ∉ Q.η '' Icc 0 (τ_of t_lo) := by
    rintro ⟨r'', hr'', heq⟩
    have hlt : r'' < τ_t := hr''.2.trans_lt (hτof_t ▸ hτof_mono ⟨le_rfl, htlo_lt.le⟩ ⟨htlo_lt.le, le_rfl⟩ htlo_lt)
    exact hlt.ne (hQ_s.1 (by simp [hl]) (by simp [hl]) heq)
  obtain ⟨d_pre_lo, hdprelo, hpre_lo_sub⟩ := Metric.isOpen_iff.1 (isCompact_Icc.image hga.1.1).isClosed.isOpen_compl _ hnot_pre_lo
  let r_U_eff : ℝ := min (min (r_V0 / 2) (|(Q.η τ_t).re| / 2)) (min r_U_Q (d_pre_lo / 2))
  have hrUeff_pos : 0 < r_U_eff :=
    lt_min (lt_min (half_pos hrV0) (half_pos (abs_pos.2 hre_t_ne))) (lt_min hrUQ_pos (half_pos hdprelo))
  -- Step 3: Apply `eventually_unzip_and_shifted_hull_small` to `Q` at `(τ_t, r_U_eff)`!
  obtain ⟨ε₀, τ₀, hε₀, hτ₀_lt, h_unif⟩ :=
    eventually_unzip_and_shifted_hull_small hga hW h0 hl hQ_s (NNReal.coe_pos.2 hτt_pos) hrUeff_pos
      (by simpa [Real.toNNReal_coe] using hrec_t) hQ_miss
  -- Ensure `τ_r` is also past `τ_of t_lo` and close enough that `a[s_r, s_t] ⊆ D.ball`!
  obtain ⟨δ_a, hδa, hδa_sub⟩ := Metric.continuousWithinAt_iff.1
    ((hpos_a_c s_t ⟨hst.1.le, hst.2.le⟩).dist continuousWithinAt_const) ((D.rad : ℝ) / 4) (by linarith [hDv.1])
  have ha_ball_near : ∀ s ∈ Icc (max 0 (s_t - δ_a / 2)) s_t, dist (a.pos s) D.center < (D.rad : ℝ) := fun s hs => by
    have hd := hδa_sub ⟨(le_max_left _ _).trans hs.1, hs.2.trans hst.2.le⟩
      (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hs.2)]; linarith [le_max_right (0 : ℝ) (s_t - δ_a / 2)])
    rw [Real.dist_eq, hcont_eq] at hd
    linarith [(abs_lt.1 hd).2, hz_Dhalf]
  -- Pick `τ_lo' < τ_t` above `max τ₀ (τ_of t_lo)` such that every contact `s` for `τ ∈ [τ_lo', τ_t]` has `s ≥ max 0 (s_t - δ_a / 2)`!
  have ha_far_not_z : z_t ∉ a.pos '' Icc 0 (max 0 (s_t - δ_a / 2)) := by
    rintro ⟨s', hs', heq⟩
    have hs'_lt : s' < s_t := hs'.2.trans_lt (max_lt hst.1 (by linarith))
    exact hs'_lt.ne (ha_inj ⟨hs'.1, hs'_lt.le.trans hst.2.le⟩ ⟨hst.1.le, hst.2.le⟩ (heq.trans hcont_eq.symm))
  obtain ⟨δ_pre_a, hδpa, hδpa_sub⟩ := Metric.isOpen_iff.1
    (isCompact_Icc.image_of_continuousOn (hpos_a_c.mono (Icc_subset_Icc_right (max_le zero_le_one (by linarith [hst.2]))))).isClosed.isOpen_compl
    z_t ha_far_not_z
  obtain ⟨δ_η2, hδη2, hδη2_sub⟩ := Metric.continuousAt_iff.1 (hga.1.1.continuousAt : ContinuousAt Q.η τ_t)
    (min r_U_eff (min (r_V0 / 2) δ_Vi)) (lt_min hrUeff_pos (lt_min (half_pos hrV0) hδVi))
  obtain ⟨δ_Φ2, hδΦ2, hδΦ2_sub⟩ := Metric.continuousWithinAt_iff.1 (hΦi_cont (Q.η τ_t) hQ_V)
    (min δ_pre_a ρ_safe) (lt_min hδpa hρsafe_pos)
  obtain ⟨δ_η3, hδη3, hδη3_sub⟩ := Metric.continuousAt_iff.1 (hga.1.1.continuousAt : ContinuousAt Q.η τ_t)
    (min r_V0 δ_Φ2) (lt_min hrV0 hδΦ2)
  let τ_lo' : ℝ≥0 := max (max τ₀ (τ_of t_lo)) (max ((τ_t : ℝ) - δ_η3 / 2).toNNReal ((τ_t : ℝ) - δ_η2 / 2).toNNReal)
  have hτlo'_lt : τ_lo' < τ_t := by
    refine max_lt (max_lt (by simpa [Real.toNNReal_coe] using hτ₀_lt) (hτof_t ▸ hτof_mono ⟨le_rfl, htlo_lt.le⟩ ⟨htlo_lt.le, le_rfl⟩ htlo_lt)) ?_
    refine max_lt ?_ ?_ <;> (rw [← NNReal.coe_lt_coe]; by_cases h : (0 : ℝ) ≤ (τ_t : ℝ) - _ <;>
      [rw [Real.coe_toNNReal _ h]; rw [Real.coe_toNNReal_of_nonpos (le_of_not_ge h)]] <;> linarith [NNReal.coe_pos.2 hτt_pos])
  -- Step 4: Choose a landing end `τ_r ∈ Ioc τ_lo' τ_t` via `N27_4RefCaps.exists_landingStopN_near_contact`!
  obtain ⟨q_st, N_st, hτr_in, hτr_land, -⟩ :=
    exists_landingStopN_near_contact hga hW h0 hQ_s hQ_int (fun r hr _ him => hQ_miss r hr him)
      hτlo'_lt (by simp [hl]) hrec_t.1
  set τ_r : ℝ≥0 := N4_6LandingStop.landingStopN Q (q_st : ℝ).toNNReal N_st
  obtain ⟨-, hrec_r, -, -, v_land, hv_lt_r, hv_avoid⟩ := hτr_land
  have hτr_ge_lo : τ_of t_lo < τ_r := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hτr_in.1
  have hτr_ge_0 : τ₀ ≤ τ_r := ((le_max_left _ _).trans (le_max_left _ _)).trans hτr_in.1.le
  have hτr_le_t : τ_r ≤ τ_t := hτr_in.2
  -- Extract `t_r := u_of τ_r ∈ Ioo t_lo t_t]` and rational `q_inc ∈ Ioo (u_of (max (τ_of t_lo) v_land)) t_r`!
  let t_r : ℝ := u_of τ_r
  have htr_in : t_r ∈ Ioc t_lo t_t := by
    have h1 : t_r ∈ Icc t_lo t_t := by
      by_contra hnot
      -- Actually `u_of` maps `Icc (τ_of t_lo) τ_t` into `Icc t_lo t_t` by IVT / `StrictMonoOn`:
      have hex : ∃ u ∈ Icc t_lo t_t, τ_of u = τ_r :=
        intermediate_value_Icc htlo_lt.le hτof_cont ⟨hτr_ge_lo.le, hτof_t.symm ▸ hτr_le_t⟩
      obtain ⟨u, hu, heq⟩ := hex
      exact hnot (by rwa [show t_r = u by simp [t_r, ← heq, huof_left u hu]])
    refine ⟨lt_of_le_of_ne h1.1 fun heq => hτr_ge_lo.ne ?_, h1.2⟩
    rw [← huof_right τ_r ⟨hτr_ge_lo.le, hτr_le_t⟩, ← heq]
  have hτof_tr : τ_of t_r = τ_r := huof_right τ_r ⟨hτr_ge_lo.le, hτr_le_t⟩
  let v_eff : ℝ≥0 := max (τ_of t_lo) v_land
  have hveff_lt : v_eff < τ_r := max_lt hτr_ge_lo hv_lt_r
  obtain ⟨t_v, htv_in, hτof_tv⟩ := intermediate_value_Icc htlo_lt.le hτof_cont ⟨le_max_left _ _, hτof_t.symm ▸ hveff_lt.le.trans hτr_le_t⟩
  have htv_lt_tr : t_v < t_r := by
    by_contra hge; push_neg at hge
    have hle := hτof_mono.monotoneOn ⟨htr_in.1.le, htr_in.2⟩ htv_in hge
    rw [hτof_tr, hτof_tv] at hle; exact hveff_lt.not_ge hle
  obtain ⟨q_inc, hqinc_lo, hqinc_hi⟩ := exists_rat_btwn htv_lt_tr
  have hqinc_01 : 0 < (q_inc : ℝ) ∧ (q_inc : ℝ) < 1 :=
    ⟨(htlo_pos.trans_le htv_in.1).trans hqinc_lo, hqinc_hi.trans (htr_in.2.trans_lt htt.2)⟩
  -- Contact `s_r ∈ Ioo 0 1` with `a.pos s_r = b.pos t_r` and `s_r ≤ s_t`!
  obtain ⟨s_r, hsr_01, hsr_eq⟩ := hreal_Q_cont τ_r ⟨hτr_ge_lo.le, hτr_le_t⟩ hrec_r.1
  have hsr_le_st : s_r ≤ s_t := ha_mono_loc s_r ⟨hsr_01.1.le, hsr_01.2.le⟩ t_r ⟨htr_in.1.le, htr_in.2⟩ hsr_eq
  have hsr_ge_near : max 0 (s_t - δ_a / 2) ≤ s_r := by
    by_contra hlt; push_neg at hlt
    have hd_r : dist (Q.η τ_r) (Q.η τ_t) < min r_V0 δ_Φ2 := hδη3_sub (by
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hτr_le_t))]
      have h1 : ((τ_t : ℝ) - δ_η3 / 2).toNNReal < τ_r := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hτr_in.1
      have h2 := NNReal.coe_lt_coe.2 h1
      by_cases h : (0 : ℝ) ≤ (τ_t : ℝ) - δ_η3 / 2
      · rw [Real.coe_toNNReal _ h] at h2; linarith
      · linarith [τ_r.coe_nonneg])
    have hdist_z : dist (b.pos t_r) z_t < min δ_pre_a ρ_safe := by
      have h1 := hb_loc_eq t_r ⟨htr_in.1.le, htr_in.2⟩
      have h2 : b.pos t_r = Φ_inv (Q.η τ_r) := by rw [← hτof_tr, ← h1.2, hΦ_right h1.1]
      rw [h2, ← hΦi_z]
      exact hδΦ2_sub (hrV0_sub (Metric.mem_ball.2 (hd_r.trans_le (min_le_left _ _)))) (hd_r.trans_le (min_le_right _ _))
    exact hδpa_sub (Metric.mem_ball.2 (by rw [dist_comm]; exact hdist_z.trans_le (min_le_left _ _)))
      ⟨s_r, ⟨hsr_01.1.le, hlt.le⟩, hsr_eq⟩
  -- Apply `h_unif` at `τ_r`: check `e.ray` is disjoint from `closure (fwdHull A_sh h_dt)`!
  let h_dt : ℝ := (τ_t : ℝ) - (τ_r : ℝ)
  let A_sh : ℝ → ℝ := fun u => Q.toDrive.realDriver ((τ_r : ℝ) + u) - Q.toDrive.realDriver (τ_r : ℝ)
  have he_not_cl : ∀ x : ℝ, x ∈ e.ray → (x : ℂ) ∉ closure (QuantumZipper.fwdHull A_sh h_dt) := fun x hx hcl => by
    have hWc : Continuous Q.toDrive.realDriver := hW.comp continuous_real_toNNReal
    have hgr := N4_6RestartGen.restarted_generated hga hW h0 (by simp [hl])
    have hQsh_tr : QuantumZipper.fwdHull A_sh h_dt = Restart.fillH ((Q.restarted τ_r).track h_dt.toNNReal) := by
      have hlr : (Q.restarted τ_r).life = ⊤ := by simp [Stage.restarted, hl]
      have := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hgr.1 (by simp [hlr])
      simpa [Stage.restarted, Stage.toDrive, Drive.realDriver, A_sh, h_dt, Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 hτr_le_t))] using this
    rw [hQsh_tr] at hcl
    have hQsh_miss : Disjoint ((Q.restarted τ_r).track h_dt.toNNReal) {z : ℂ | z.im = 0 ∧ e.sign * x ≤ e.sign * z.re} := by
      rw [Set.disjoint_left]; rintro _ ⟨v, hv, rfl⟩ ⟨hvim, hvre⟩
      rcases eq_or_lt_of_le hv.1 with rfl | hv0
      · have h0r : (Q.restarted τ_r).η 0 = 0 := by have := hgr.1.2.1; simp [Stage.restarted] at this; exact this
        rw [h0r] at hvre; simp at hvre; change 0 < e.sign * x at hx; linarith
      · have hv_lt : τ_r < τ_r + v := lt_add_of_pos_right τ_r hv0
        have hnot_H : Q.η (τ_r + v) ∉ H := fun hH => by
          have hnot_fh : Q.η (τ_r + v) ∉ QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ) := by
            rw [Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hga.1 (by simp [hl])]
            exact fun hmem => N4_6PathTip.eta_add_notMem_fillH hga hW h0 hQ_s (by simp [hl]) hv0 hmem
          have him_pos : 0 < ((Q.restarted τ_r).η v).im := by
            have h1 := N4_6RestartGen.restarted_eta_eq_fwdMap hga hW h0 (by simp [hl]) (v := v) ⟨hH, hnot_fh⟩
            rw [h1]; exact QuantumZipper.FwdHolo.mapsTo_fwdMap hWc τ_r.coe_nonneg ⟨hH, hnot_fh⟩
          linarith
        have him_Q : (Q.η (τ_r + v)).im = 0 := le_antisymm (not_lt.1 hnot_H) (hga.1.2.2 (τ_r + v) (by simp [hl]))
        have hray_Q : (Q.η (τ_r + v)).re ∈ e.opp.ray := hQ_miss (τ_r + v) (zero_le.trans_lt hv_lt) him_Q
        have hre_opp : 0 < e.opp.sign * ((Q.restarted τ_r).η v).re :=
          N4_6RestartGen.restarted_eta_real_side hga hW h0 (by simp [hl]) hrec_r hv0 him_Q hray_Q
        cases e <;> simp [Side.opp, Side.ray, Side.sign] at hx hvre hre_opp <;> linarith
    obtain ⟨δ_r, hδr, hδr_disj⟩ := (isCompact_Icc.image hgr.1.1).exists_thickening_disjoint_closed
      ((isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))) hQsh_miss
    let S_u : Set ℂ := {z : ℂ | 0 < z.im ∧ z.im < δ_r / 2 ∧ e.sign * x - δ_r / 2 < e.sign * z.re}
    have hSu_disj : Disjoint S_u ((Q.restarted τ_r).track h_dt.toNNReal) := Set.disjoint_left.2 fun z hz htr => by
      let x_p : ℝ := if e.sign * x ≤ e.sign * z.re then z.re else x
      have hre_d : |z.re - x_p| < δ_r / 2 := by
        split_ifs with h'
        · simp [x_p, h']; positivity
        · push_neg at h'; cases e <;> simp [x_p, Side.sign] at h' hz ⊢ <;> rw [abs_lt] <;> constructor <;> linarith
      have him_d : |z.im| < δ_r / 2 := by rw [abs_of_pos hz.1]; exact hz.2.1
      have hdist : dist (x_p : ℂ) z < δ_r := by
        rw [dist_comm, dist_eq_norm]; have := Complex.norm_le_abs_re_add_abs_im (z - (x_p : ℂ)); simpa at this; linarith
      exact Set.disjoint_left.1 hδr_disj (Metric.mem_thickening_iff.2 ⟨z, htr, hdist⟩) ⟨by simp, by split_ifs with h'; exact h'; exact le_rfl⟩
    have hSu_live : S_u ⊆ H \ Restart.fillH ((Q.restarted τ_r).track h_dt.toNNReal) := fun z hz =>
      Restart.mem_compl_fillH_of_isPreconnected_unbounded
        (((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt (δ_r / 2))).inter
          (by cases e with
            | right => simpa [Side.sign] using convex_halfSpace_re_gt (x - δ_r / 2)
            | left => simpa [Side.sign] using convex_halfSpace_re_lt (x + δ_r / 2))).isPreconnected
        (fun v hv => ⟨hv.1, Set.disjoint_left.1 hSu_disj hv⟩)
        (fun hb => by
          obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
          let w_b : ℂ := ⟨e.sign * (|x| + |R| + δ_r + 1), δ_r / 4⟩
          have hwb : w_b ∈ S_u := ⟨by simp; positivity, by simp; linarith, by
            cases e <;> simp [w_b, Side.sign] <;> linarith [le_abs_self x, neg_le_abs x, le_abs_self R, neg_le_abs R]⟩
          have h1 : ‖w_b‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hwb
          have h2 := Complex.abs_re_le_norm w_b
          have h3 : |x| + |R| + δ_r + 1 ≤ |w_b.re| := by cases e <;> simp [w_b, Side.sign] <;> rw [abs_of_pos (by positivity)]
          linarith [le_abs_self R]) hz
    obtain ⟨z, hzb, hz_fill⟩ := Metric.mem_closure_iff.1 hcl (δ_r / 2) (half_pos hδr)
    have hre_d := (Complex.abs_re_le_norm (z - (x : ℂ))).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm, dist_comm] using hzb)
    have him_d := (Complex.abs_im_le_norm (z - (x : ℂ))).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm, dist_comm] using hzb)
    simp at hre_d him_d
    exact (hSu_live ⟨hz_fill.1, by rwa [abs_of_pos hz_fill.1] at him_d, by
      cases e <;> simp [Side.sign] at ⊢ <;> linarith [(abs_lt.1 hre_d).1, (abs_lt.1 hre_d).2]⟩).2 hz_fill
  obtain ⟨hunz_maps, hhull_small⟩ := h_unif τ_r hτr_ge_0 (by simpa [Real.toNNReal_coe] using hτr_le_t) hrec_r
    (by simpa [A_sh, h_dt, Real.coe_toNNReal _ hτt_pos.le] using he_not_cl)
  -- Step 5: Build the Schwarz-reflected transition map `Ψ_ext : ball 0 (2 * ε₀) → ℂ` and pick `q_scale : ℚ`!
  -- First build a preliminary `j_tmp` with `q_scale = 1, n_cal = 0` just to name `t_rec, s_rec, u_ex, K_pre, mapK, x_tip`
  -- (NONE of which depend on `q_scale` or `n_cal`!).
  let j_tmp : LocalRecSpec p := ⟨D, hDv, hD_U.trans hU_sub, u_dir, q_inc, hqinc_01, 1, zero_lt_one, 0⟩
  have htRec_eq : localRec_tRec Ψ j_tmp w = t_r := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show t_r < min 1 (t_r + ε) from lt_min (htr_in.2.trans_lt htt.2) (by linarith))
      refine (csInf_le ⟨(q_inc : ℝ), fun b' hb' => by rcases hb' with rfl | ⟨q', hq', rfl, _, _⟩; exact hqinc_01.2.le; exact hq'.le⟩
        (mem_insert_of_mem _ ⟨q_b, hqinc_hi.trans hqb1, rfl, hqb2.trans_le (min_le_left _ _), fun m => ?_⟩)).trans (hqb2.trans_le (min_le_right _ _)).le
      obtain ⟨δ_m, hδm, hδm_sub⟩ := Metric.continuousAt_iff.1 ((N17_2Window.continuous_run b).continuousAt (x := t_r))
        (1 / ((m : ℝ) + 1)) (by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (q_inc : ℝ) (t_r - δ_m / 2) < min (q_b : ℝ) (t_r + δ_m / 2) from
        lt_min (max_lt hqinc_hi (by linarith)) (max_lt (hqinc_hi.trans (by linarith)) (by linarith)))
      refine ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _), ?_⟩
      -- `dist (b.run q) (a.run q_s) < 1/(m+1)` for rational `q_s` close to `s_r`!
      have hrun_eq : b.run t_r = a.run s_r := by
        rw [← OnePoint.coe_value_eq_self (hb_fin t_r ⟨(htlo_pos.trans htr_in.1).le, htr_in.2.trans htt.2.le⟩),
          ← OnePoint.coe_value_eq_self (ha_fin s_r ⟨hsr_01.1.le, hsr_01.2.le⟩)]
        exact congrArg OnePoint.coe hsr_eq.symm
      have hd1 : CurveBorel.sdist (b.run q) (b.run t_r) < 1 / ((m : ℝ) + 1) := by
        have := hδm_sub (show dist (q : ℝ) t_r < δ_m by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right (q_inc : ℝ) (t_r - δ_m / 2), min_le_right (q_b : ℝ) (t_r + δ_m / 2)])
        simpa [CurveBorel.sdist] using this
      -- `localRec_distA` is `sInf` over rational `q_a ∈ [0, 1]` of `sdist (b.run q) (a.run q_a)`, ≤ `sdist (b.run q) (a.run s_r) < 1/(m+1)`!
      unfold localRec_distA
      obtain ⟨δ_a', hδa', hδa'_sub⟩ := Metric.continuousAt_iff.1 ((N17_2Window.continuous_run a).continuousAt (x := s_r))
        (1 / ((m : ℝ) + 1) - CurveBorel.sdist (b.run q) (a.run s_r)) (by rw [← hrun_eq]; linarith)
      obtain ⟨q_a, hqa1, hqa2⟩ := exists_rat_btwn (show max (0 : ℝ) (s_r - δ_a' / 2) < min 1 (s_r + δ_a' / 2) from
        lt_min (max_lt zero_lt_one (by linarith [hsr_01.2])) (max_lt (by linarith [hsr_01.1]) (by linarith)))
      have hqa_01 : (0 : ℝ) ≤ (q_a : ℝ) ∧ (q_a : ℝ) ≤ 1 := ⟨(le_max_left _ _).trans hqa1.le, hqa2.le.trans (min_le_left _ _)⟩
      have hd2 : CurveBorel.sdist (a.run s_r) (a.run q_a) < 1 / ((m : ℝ) + 1) - CurveBorel.sdist (b.run q) (a.run s_r) := by
        have := hδa'_sub (show dist (q_a : ℝ) s_r < δ_a' by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right (0 : ℝ) (s_r - δ_a' / 2), min_le_right (1 : ℝ) (s_r + δ_a' / 2)])
        simpa [CurveBorel.sdist, dist_comm] using this
      exact (ciInf_le ⟨0, fun _ ⟨_, rfl⟩ => by unfold CurveBorel.sdist; split_ifs <;> positivity⟩ ⟨q_a, hqa_01⟩).trans_lt (by
        have htri := dist_triangle (b.run q) (a.run s_r) (a.run q_a)
        simpa [CurveBorel.sdist] using htri.trans_lt (by linarith))
    · refine le_csInf (insert_nonempty _ _) fun b' hb' => ?_
      rcases hb' with rfl | ⟨q_b, hqb_gt, rfl, hqb_lt1, hall⟩
      · exact htr_in.2.trans htt.2.le
      · by_contra hlt; push_neg at hlt
        -- On `[q_inc, q_b] ⊂ (t_v, t_r)`, `Q.η (τ_of u)` avoids `ℝ`, so `b.pos '' Icc q_inc q_b` is disjoint from `a.pos '' Icc 0 1`!
        have hdisj_ab : Disjoint (b.run '' Icc (q_inc : ℝ) q_b) (a.run '' Icc 0 1) := by
          rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨s', hs', heq⟩
          have hu_lo : u ∈ Icc t_lo t_t := ⟨htv_in.1.trans (hqinc_lo.le.trans hu.1), hu.2.trans (hlt.le.trans htr_in.2)⟩
          have hpos_eq : b.pos u = a.pos s' := by
            have := congrArg value heq; exact this
          have him0 := hreal_a_eq_im0 u hu_lo ⟨s', hs', hpos_eq.symm⟩
          have hτu_gt : v_land < τ_of u :=
            (le_max_right _ _).trans_lt (hτof_tv ▸ hτof_mono htv_in hu_lo (hqinc_lo.trans_le hu.1))
          have hτu_lt : τ_of u < τ_r := hτof_tr ▸ hτof_mono hu_lo ⟨htr_in.1.le, htr_in.2⟩ (hu.2.trans_lt hlt)
          exact hv_avoid (τ_of u) ⟨hτu_gt, hτu_lt⟩ him0
        obtain ⟨δ_ab, hδab, hδab_sub⟩ := (isCompact_Icc.image (N17_2Window.continuous_run b)).exists_thickening_disjoint_closed
          (isCompact_Icc.image (N17_2Window.continuous_run a)).isClosed hdisj_ab
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδab
        obtain ⟨q, hq1, hq2, hdist_lt⟩ := hall M
        have hdist_lt' : localRec_distA Ψ w q < δ_ab := hdist_lt.trans hM
        obtain ⟨⟨q_a, hqa_01⟩, hqa_lt⟩ := exists_lt_of_ciInf_lt hdist_lt'
        exact Set.disjoint_left.1 hδab_sub (Metric.mem_thickening_iff.2 ⟨b.run q, ⟨q, ⟨hq1, hq2⟩, rfl⟩,
          by simpa [CurveBorel.sdist, dist_comm] using hqa_lt⟩) ⟨q_a, hqa_01, rfl⟩
  have hsRec_eq : localRec_sRec Ψ j_tmp w = s_r := by
    have hrun_eq : b.run (localRec_tRec Ψ j_tmp w) = a.run s_r := by
      rw [htRec_eq, ← OnePoint.coe_value_eq_self (hb_fin t_r ⟨(htlo_pos.trans htr_in.1).le, htr_in.2.trans htt.2.le⟩),
        ← OnePoint.coe_value_eq_self (ha_fin s_r ⟨hsr_01.1.le, hsr_01.2.le⟩)]
      exact congrArg OnePoint.coe hsr_eq.symm
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show s_r < min 1 (s_r + ε) from lt_min hsr_01.2 (by linarith))
      refine (csInf_le ⟨0, fun b' hb' => by rcases hb' with rfl | ⟨q', hq', rfl, _, _⟩; exact zero_le_one; exact hq'.le⟩
        (mem_insert_of_mem _ ⟨q_b, hsr_01.1.trans hqb1, rfl, hqb2.trans_le (min_le_left _ _), fun m => ?_⟩)).trans (hqb2.trans_le (min_le_right _ _)).le
      obtain ⟨δ_m, hδm, hδm_sub⟩ := Metric.continuousAt_iff.1 ((N17_2Window.continuous_run a).continuousAt (x := s_r))
        (1 / ((m : ℝ) + 1)) (by positivity)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (0 : ℝ) (s_r - δ_m / 2) < min (q_b : ℝ) (s_r + δ_m / 2) from
        lt_min (max_lt (hsr_01.1.trans hqb1) (by linarith)) (max_lt (by linarith [hsr_01.1]) (by linarith)))
      refine ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _), ?_⟩
      rw [hrun_eq]
      exact hδm_sub (show dist (q : ℝ) s_r < δ_m by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right (0 : ℝ) (s_r - δ_m / 2), min_le_right (q_b : ℝ) (s_r + δ_m / 2)])
    · refine le_csInf (insert_nonempty _ _) fun b' hb' => ?_
      rcases hb' with rfl | ⟨q_b, hqb_pos, rfl, hqb_lt1, hall⟩
      · exact hsr_01.2.le
      · by_contra hlt; push_neg at hlt
        have hnot_in : a.run s_r ∉ a.run '' Icc 0 (q_b : ℝ) := by
          rintro ⟨u, hu, heq⟩
          exact (hu.2.trans_lt hlt).ne (ha_s ⟨hu.1, hu.2.trans hqb_lt1.le⟩ ⟨hsr_01.1.le, hsr_01.2.le⟩ heq)
        obtain ⟨δ_m, hδm, hδm_sub⟩ := Metric.isOpen_iff.1
          (isCompact_Icc.image (N17_2Window.continuous_run a)).isClosed.isOpen_compl _ hnot_in
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδm
        obtain ⟨q, hq1, hq2, hlt_m⟩ := hall M
        rw [hrun_eq] at hlt_m
        exact hδm_sub (Metric.mem_ball.2 (by simpa [CurveBorel.sdist] using hlt_m.trans hM)) ⟨q, ⟨hq1, hq2⟩, rfl⟩
  -- Clean direct bounds on `u_ex_0 := localRec_uEx Ψ j_tmp w`: `s_r < u_ex_t ≤ u_ex_0 < 1`!
  have huEx_bounds : u_ex_t ≤ localRec_uEx Ψ j_tmp w ∧ localRec_uEx Ψ j_tmp w < 1 := by
    constructor
    · refine le_csInf (insert_nonempty _ _) fun b' hb' => ?_
      rcases hb' with rfl | ⟨q_b, _, rfl, _, q, hq1, hq2, hd_ge⟩
      · exact huext_lt1.le
      · rw [hsRec_eq] at hq1
        by_cases hqs : s_t ≤ (q : ℝ)
        · exact (csInf_le ⟨s_t, fun v hv => hv.1.1⟩ ⟨⟨hqs, hq2.trans (by linarith)⟩, hd_ge⟩).trans hq2
        · push_neg at hqs
          have hlt_rad := ha_ball_near q ⟨hsr_ge_near.trans hq1, hqs.le⟩
          exact (hlt_rad.not_ge hd_ge).elim
    · have h1 : (D.rad : ℝ) < dist (a.pos 1) D.center := lt_of_not_ge (by simpa [Metric.mem_closedBall] using ha1_out)
      obtain ⟨δ_1, hδ1, hδ1_sub⟩ := Metric.continuousWithinAt_iff.1 ((hpos_a_c 1 ⟨zero_le_one, le_rfl⟩).dist continuousWithinAt_const)
        ((dist (a.pos 1) D.center - (D.rad : ℝ)) / 2) (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max s_r (1 - δ_1 / 2) < 1 from max_lt hsr_01.2 (by linarith))
      obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn hq2
      have hq_ge : (D.rad : ℝ) ≤ dist (a.pos q) D.center := by
        have hd := hδ1_sub ⟨hsr_01.1.le.trans ((le_max_left _ _).trans hq1.le), hq2.le⟩
          (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hq2.le)]; linarith [le_max_right s_r (1 - δ_1 / 2)])
        rw [Real.dist_eq] at hd; linarith [(abs_lt.1 hd).1]
      exact (csInf_le ⟨localRec_sRec Ψ j_tmp w, fun b' hb' => by
        rcases hb' with rfl | ⟨q', hq', rfl, _, _⟩; exact hsRec_eq ▸ hsr_01.2.le; exact hq'.le⟩
        (mem_insert_of_mem _ ⟨q_b, hsRec_eq ▸ ((le_max_left _ _).trans hq1.le).trans_lt hqb1, rfl, hqb2, q,
          hsRec_eq ▸ (le_max_left _ _).trans hq1.le, hqb1.le, hq_ge⟩)).trans_lt hqb2
  have hprec : IsPreconnected (localRec_Kpre Ψ j_tmp w ∪ Restart.lowerHalf) :=
    isPreconnected_localRec_Kpre_union_lowerHalf Ψ j_tmp w
      (fun u hu => ha_fin u ⟨hu.1, hu.2.trans huEx_bounds.2.le⟩)
      (fun u hu => hb_fin u ⟨hu.1, hu.2.trans (htRec_eq ▸ htr_in.2.trans htt.2.le)⟩)
      (fun hm => hU_no_ends.1 (hD_U hm)) (fun hm => hU_no_ends.2.2.1 (hD_U hm))
      (fun u hu => (hD_miss (a.pos u) (Or.inl ⟨u, ⟨hu.1, hu.2.trans huEx_bounds.2.le⟩, rfl⟩)).le)
      (fun u hu => (hD_miss (b.pos u) (Or.inr ⟨u, ⟨hu.1, hu.2.trans (htRec_eq ▸ htr_in.2)⟩, rfl⟩)).le)
  have hK_hp := (localRec_F_conformal_of_preconnected Ψ j_tmp hprec).1
  let K_r := Restart.fillH (localRec_Kpre Ψ j_tmp w)
  let Ψ_r : ℂ → ℂ := fun z => ConformalImage.mapOut K_r (rotMobiusDiskToH D (pythUnit u_dir) (Φ_inv (Q.unzip τ_r z)))
  have hmob_off : ∀ w' ∈ D.ball, w' ∉ K_ab →
      rotMobiusDiskToH D (pythUnit u_dir) w' ∈ H \ localRec_Kpre Ψ j_tmp w := fun w' hwD hwNot => by
    refine ⟨rotMobiusDiskToH_mapsTo_H hDv (norm_pythUnit u_dir) hwD, ?_⟩
    rintro ⟨_, ⟨_, ⟨⟨x', hx'_cb, rfl⟩, hx_tr⟩, rfl⟩, heq⟩
    have hx'_eq : x' = w' :=
      rotMobiusDiskToH_injOn hDv (norm_pythUnit u_dir) (rotPole_notMem_rotCompactBase hDv _ hx'_cb)
        (fun h => by have := Metric.mem_ball.1 hwD; rw [h, rotPole, dist_eq_norm] at this; simp [norm_pythUnit, abs_of_pos hDv.1] at this) heq
    rw [hx'_eq] at hx_tr
    rcases hx_tr with ⟨u, hu, hrun⟩ | ⟨u, hu, hrun⟩
    · exact hwNot (Or.inl ⟨u, ⟨hu.1, hu.2.trans huEx_bounds.2.le⟩, by have := congrArg value hrun; simpa using this⟩)
    · exact hwNot (Or.inr ⟨u, ⟨hu.1, hu.2.trans (htRec_eq ▸ htr_in.2)⟩, by have := congrArg value hrun; simpa using this⟩)
  have hΨr_not_pre : ∀ z ∈ halfDisk (2 * ε₀), Φ_inv (Q.unzip τ_r z) ∈ Metric.ball z_t ρ_safe ∧
      Φ_inv (Q.unzip τ_r z) ∈ D.ball ∧
      rotMobiusDiskToH D (pythUnit u_dir) (Φ_inv (Q.unzip τ_r z)) ∈ H \ localRec_Kpre Ψ j_tmp w := fun z hz => by
    have hunz_in : Q.unzip τ_r z ∈ Metric.ball (Q.η τ_t) r_U_eff := hunz_maps hz
    have hV_in : Q.unzip τ_r z ∈ V_loc := hrV0_sub (Metric.mem_ball.2 ((Metric.mem_ball.1 hunz_in).trans_lt
      (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrV0))))
    have hρ_in : Φ_inv (Q.unzip τ_r z) ∈ Metric.ball z_t ρ_safe := by
      rw [Metric.mem_ball, show z_t = Φ_inv (Q.η τ_t) from hΦi_z.symm]
      exact hrUQ_sub hV_in ((Metric.mem_ball.1 hunz_in).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hD_in : Φ_inv (Q.unzip τ_r z) ∈ D.ball := by
      rw [SepDisk.ball, Metric.mem_ball]
      have htri := dist_triangle (Φ_inv (Q.unzip τ_r z)) z_t D.center
      have h1 : dist (Φ_inv (Q.unzip τ_r z)) z_t < (D.rad : ℝ) / 4 := (Metric.mem_ball.1 hρ_in).trans_le (min_le_left _ _)
      linarith [hz_Dhalf]
    refine ⟨hρ_in, hD_in, rotMobiusDiskToH_mapsTo_H hDv (norm_pythUnit u_dir) hD_in, ?_⟩
    rintro ⟨_, ⟨_, ⟨⟨x', hx'_cb, rfl⟩, hx_tr⟩, rfl⟩, heq⟩
    have hx'_eq : x' = Φ_inv (Q.unzip τ_r z) :=
      rotMobiusDiskToH_injOn hDv (norm_pythUnit u_dir) (rotPole_notMem_rotCompactBase hDv _ hx'_cb)
        (fun h => by have := Metric.mem_ball.1 hD_in; rw [h, rotPole, dist_eq_norm] at this; simp [norm_pythUnit, abs_of_pos hDv.1] at this) heq
    rw [hx'_eq] at hx_tr
    have hqz_H : Q.unzip τ_r z ∈ H \ QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ) :=
      QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (hW.comp continuous_real_toNNReal) (by simpa using h0) τ_r.coe_nonneg hz.1
    rcases hx_tr with ⟨u, hu, hrun⟩ | ⟨u, hu, hrun⟩
    · have : Φ_inv (Q.unzip τ_r z) = a.pos u := by have := congrArg value hrun; simpa using this.symm
      exact hΦi_H_off_a (Q.unzip τ_r z) ⟨hV_in, hqz_H.1⟩ ⟨u, ⟨hu.1, hu.2.trans huEx_bounds.2.le⟩, this.symm⟩
    · have hu_t : u ∈ Icc 0 t_t := ⟨hu.1, hu.2.trans (htRec_eq ▸ htr_in.2)⟩
      have hpos_eq : Φ_inv (Q.unzip τ_r z) = b.pos u := by have := congrArg value hrun; simpa using this.symm
      have htr_u := hb_past_in_track u hu_t (hpos_eq ▸ hΦi_maps hV_in)
      rw [← hpos_eq, hΦ_left hV_in] at htr_u
      obtain ⟨r', hr', hηr'⟩ := htr_u
      have hr'_le : r' ≤ τ_r := by
        by_contra hgt; push_neg at hgt
        have hu_r' : u_of r' ∈ Icc t_lo t_t := by
          obtain ⟨u', hu', heq'⟩ := intermediate_value_Icc htlo_lt.le hτof_cont ⟨hτr_ge_lo.le.trans hgt.le, hτof_t.symm ▸ hr'.2⟩
          rwa [← huof_left u' hu', heq']
        have hb_eq' : b.pos (u_of r') = Φ_inv (Q.η r') := by
          have h1 := hb_loc_eq (u_of r') hu_r'
          rw [huof_right r' ⟨hτr_ge_lo.le.trans hgt.le, hr'.2⟩] at h1
          rw [← h1.2, hΦ_right h1.1]
        have h_u_eq : u = u_of r' := hb_inj ⟨hu.1, hu.2.trans (htRec_eq ▸ htr_in.2.trans htt.2.le)⟩
          ⟨htlo_pos.le.trans hu_r'.1, hu_r'.2.trans htt.2.le⟩ (hpos_eq.symm.trans (hηr'.symm ▸ hb_eq'.symm))
        have hlt_u : t_r < u_of r' := by
          by_contra hle; push_neg at hle
          have := hτof_mono.monotoneOn hu_r' ⟨htr_in.1.le, htr_in.2⟩ hle
          rw [huof_right r' ⟨hτr_ge_lo.le.trans hgt.le, hr'.2⟩, hτof_tr] at this
          exact hgt.not_ge this
        linarith [htRec_eq ▸ hu.2]
      have hfh_r : QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ) = Restart.fillH (Q.track τ_r) :=
        Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hga.1 (by simp [hl])
      exact hqz_H.2 (hfh_r ▸ Restart.subset_fillH_of_mem_H hqz_H.1 ⟨r', ⟨hr'.1, hr'_le⟩, hηr'⟩)
  -- Connect `C₁ ∪ C₂ ∪ C₃` in `H \ localRec_Kpre` to show every `z ∈ halfDisk (2 * ε₀)` maps into `H \ K_r`!
  have hΨr_maps_D : ∀ z ∈ halfDisk (2 * ε₀), Φ_inv (Q.unzip τ_r z) ∈ Metric.ball z_t ρ_safe ∧
      rotMobiusDiskToH D (pythUnit u_dir) (Φ_inv (Q.unzip τ_r z)) ∈ H \ K_r := by
    let C₁ := rotMobiusDiskToH D (pythUnit u_dir) '' (Φ_inv '' (Q.unzip τ_r '' halfDisk (2 * ε₀)))
    let C₂ := rotMobiusDiskToH D (pythUnit u_dir) '' (γ '' Ioo 0 r_star)
    let C₃ := rotMobiusDiskToH D (pythUnit u_dir) '' (D.ball ∩ Metric.ball p_exit η_free)
    have hmob_d : ContinuousOn (rotMobiusDiskToH D (pythUnit u_dir)) D.ball :=
      (continuousOn_rotMobiusDiskToH hDv (norm_pythUnit u_dir) (fun h => by
        have := Metric.mem_ball.1 h; rw [rotPole, dist_eq_norm] at this; simp [norm_pythUnit, abs_of_pos hDv.1] at this))
    have hC1_sub : C₁ ⊆ H \ localRec_Kpre Ψ j_tmp w := by
      rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩; exact (hΨr_not_pre z hz).2.2
    have hC2_sub : C₂ ⊆ H \ localRec_Kpre Ψ j_tmp w := by
      rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩; exact hmob_off (γ r) (hγ_in_ball r hr).1 (hγ_in_ball r hr).2
    have hC3_sub : C₃ ⊆ H \ localRec_Kpre Ψ j_tmp w := by
      rintro _ ⟨w', ⟨hwD, hwb⟩, rfl⟩; exact hmob_off w' hwD (fun hk' => hηf_sub hwb hk')
    have hC1_conn : IsPreconnected C₁ := by
      have hhd_conn : IsPreconnected (halfDisk (2 * ε₀)) :=
        ((convex_halfSpace_im_gt 0).inter (convex_ball 0 (2 * ε₀))).isPreconnected
      have hunz_c : ContinuousOn (Q.unzip τ_r) (halfDisk (2 * ε₀)) :=
        (QuantumZipper.RS.differentiableOn_fwdMapInv (hW.comp continuous_real_toNNReal) (by simpa using h0) τ_r.coe_nonneg).continuousOn.mono
          fun z hz => hz.1
      have h1 := hhd_conn.image _ hunz_c
      have h2 := h1.image _ (hΦi_cont.mono (by
        rintro _ ⟨z, hz, rfl⟩; exact hrV0_sub (Metric.mem_ball.2 ((Metric.mem_ball.1 (hunz_maps hz)).trans_lt
          (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrV0))))))
      exact h2.image _ (hmob_d.mono (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact (hΨr_not_pre z hz).2.1))
    have hC2_conn : IsPreconnected C₂ :=
      (isPreconnected_Ioo.image _ (hγ_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hrstar_mem.1.2)))).image _
        (hmob_d.mono (by rintro _ ⟨r, hr, rfl⟩; exact (hγ_in_ball r hr).1))
    have hC3_conn : IsPreconnected C₃ :=
      ((convex_ball D.center (D.rad : ℝ)).inter (convex_ball p_exit η_free)).isPreconnected.image _
        (hmob_d.mono inter_subset_left)
    have hC12_meet : (C₁ ∩ C₂).Nonempty := by
      -- For small `r ∈ Ioo 0 r_star`, `Q.unzip τ_t (r * I) = Q.unzip τ_r (Q_sh.unzip h_dt (r * I))` with `Q_sh.unzip h_dt (r * I) ∈ halfDisk (2 * ε₀)`!
      let Q_sh := Q.restarted τ_r
      have hgr := N4_6RestartGen.restarted_generated hga hW h0 (by simp [hl])
      have hWsh : Continuous Q_sh.W := (hW.comp (continuous_const.add continuous_id)).sub continuous_const
      have h0sh : Q_sh.W 0 = 0 := by simp [Q_sh, Stage.restarted]
      have hlsh : Q_sh.life = ⊤ := by simp [Q_sh, Stage.restarted, hl]
      have hlim_sh := N4_6PathTip.tendsto_unzip_zero hgr hWsh h0sh (by simp [hlsh] : (h_dt.toNNReal : ℝ≥0∞) < Q_sh.life)
      have hηsh_norm : ‖Q_sh.η h_dt.toNNReal‖ ≤ koebeSmallRatio * ε₀ := by
        rcases eq_or_lt_of_le (sub_nonneg.2 (NNReal.coe_le_coe.2 hτr_le_t)) with h0' | hpos
        · have hdt0 : h_dt.toNNReal = 0 := by simp [h_dt, ← h0']
          have h0_η : Q_sh.η 0 = 0 := by have := hgr.1.2.1; rwa [h0sh] at this
          rw [hdt0, h0_η, norm_zero]; exact (mul_pos koebeSmallRatio_pos hε₀).le
        · have hmem_cl : Q_sh.η h_dt.toNNReal ∈ closure (QuantumZipper.fwdHull A_sh h_dt) := by
            have hfh_sh : QuantumZipper.fwdHull A_sh h_dt = Restart.fillH (Q_sh.track h_dt.toNNReal) := by
              have := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hgr.1 (by simp [hlsh])
              simpa [Q_sh, Stage.restarted, Stage.toDrive, Drive.realDriver, A_sh, h_dt, Real.coe_toNNReal _ hpos.le] using this
            rw [hfh_sh]
            exact N4_6PathTip.eta_mem_closure_fillH hgr hWsh h0sh (by simp [hlsh]) (Real.toNNReal_pos.2 hpos)
          have hcl_sub : closure (QuantumZipper.fwdHull A_sh h_dt) ⊆ Metric.closedBall 0 (koebeSmallRatio * ε₀ / 2) :=
            closure_minimal (fun ζ hζ => Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact hhull_small ζ hζ))
              Metric.isClosed_closedBall
          have h1 : ‖Q_sh.η h_dt.toNNReal‖ ≤ koebeSmallRatio * ε₀ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hcl_sub hmem_cl
          linarith [mul_pos koebeSmallRatio_pos hε₀]
      have hball_sh : Metric.ball (Q_sh.η h_dt.toNNReal) ε₀ ⊆ Metric.ball (0 : ℂ) (2 * ε₀) := fun ζ hζ => by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖ζ - Q_sh.η h_dt.toNNReal‖ < ε₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
        have h2 := norm_le_norm_add_norm_sub' ζ (Q_sh.η h_dt.toNNReal)
        have h3 : koebeSmallRatio ≤ 1 / 2 := koebeSmallRatio_le_half
        nlinarith
      obtain ⟨r_s, hrs_pos, hrs_sub⟩ := Metric.mem_nhdsWithin_iff.1 (hlim_sh.eventually (Metric.ball_mem_nhds _ hε₀))
      let r_1 := min (r_star / 2) (r_s / 2)
      have hr1_pos : 0 < r_1 := lt_min (half_pos hrstar_pos) (half_pos hrs_pos)
      have hr1_lt : r_1 < r_star := (min_le_left _ _).trans_lt (half_lt_self hrstar_pos)
      let ζ₁ := Q_sh.unzip h_dt.toNNReal ((r_1 : ℂ) * Complex.I)
      have hζ1_in : ζ₁ ∈ halfDisk (2 * ε₀) :=
        ⟨(QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (hWsh.comp continuous_real_toNNReal) (by simpa using h0sh)
            h_dt.toNNReal.coe_nonneg (by change 0 < _; simp [hr1_pos])).1,
         hball_sh (hrs_sub ⟨Metric.mem_ball.2 (by
           simp [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr1_pos.le]
           exact (min_le_right _ _).trans_lt (half_lt_self hrs_pos)), by change 0 < _; simp [hr1_pos]⟩)⟩
      have hunz_comp : Q.unzip τ_r ζ₁ = Q.unzip τ_t ((r_1 : ℂ) * Complex.I) := by
        have hdt_add : (τ_r : ℝ) + (h_dt.toNNReal : ℝ) = (τ_t : ℝ) := by
          rw [Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 hτr_le_t))]; simp [h_dt]
        have h := QuantumZipper.RS.fwdMapInv_add (hW.comp continuous_real_toNNReal) (by simpa using h0)
          τ_r.coe_nonneg h_dt.toNNReal.coe_nonneg (by change 0 < _; simp [hr1_pos])
        simpa [Stage.unzip, Stage.restarted, Stage.toDrive, Drive.realDriver, Q_sh, hdt_add] using h.symm
      refine ⟨rotMobiusDiskToH D (pythUnit u_dir) (γ r_1), ?_, ⟨γ r_1, ⟨r_1, ⟨hr1_pos, hr1_lt⟩, rfl⟩, rfl⟩⟩
      refine ⟨γ r_1, ⟨Q.unzip τ_r ζ₁, ⟨ζ₁, hζ1_in, rfl⟩, ?_⟩, rfl⟩
      rw [hunz_comp]; exact (if_neg (not_le.2 hr1_pos)).symm
    have hC23_meet : (C₂ ∩ C₃).Nonempty := by
      obtain ⟨δ_e, hδe, hδe_sub⟩ := Metric.continuousWithinAt_iff.1 (hγ_cont r_star hrstar_mem.1) η_free hηf
      let r_2 := max (r_star / 2) (r_star - δ_e / 2)
      have hr2_in : r_2 ∈ Ioo 0 r_star := ⟨(half_pos hrstar_pos).trans_le (le_max_left _ _), max_lt (half_lt_self hrstar_pos) (by linarith)⟩
      have hr2_b : γ r_2 ∈ Metric.ball p_exit η_free := hδe_sub ⟨hr2_in.1.le, hr2_in.2.le.trans hrstar_mem.1.2⟩ (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hr2_in.2.le)]; linarith [le_max_right (r_star / 2) (r_star - δ_e / 2)])
      exact ⟨rotMobiusDiskToH D (pythUnit u_dir) (γ r_2), ⟨γ r_2, ⟨r_2, hr2_in, rfl⟩, rfl⟩, ⟨γ r_2, ⟨(hγ_in_ball r_2 hr2_in).1, hr2_b⟩, rfl⟩⟩
    have hC3_unb : ¬ Bornology.IsBounded C₃ := fun hb => by
      obtain ⟨M, hM⟩ := hb.exists_norm_le
      -- Points `w_n := D.center + (1 - 1 / (n + 2)) * D.rad * pythUnit u_dir` lie in `D.ball ∩ ball p_exit η_free` for large `n`
      -- and have `‖rotMobiusDiskToH D (pythUnit u_dir) w_n‖ → ∞`!
      have hlim_inf : Tendsto (fun n : ℕ => ‖rotMobiusDiskToH D (pythUnit u_dir)
          (D.center + ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * (D.rad : ℂ) * pythUnit u_dir)‖) atTop atTop :=
        tendsto_norm_rotMobiusDiskToH_at_pole hDv (norm_pythUnit u_dir)
      obtain ⟨N₁, hN₁⟩ := (Filter.tendsto_atTop.1 hlim_inf (M + 1)).exists_forall_of_atTop
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((D.rad : ℝ) / (η_free / 2))
      let N := max N₁ N₂
      let w_N := D.center + ((1 - 1 / ((N : ℝ) + 2) : ℝ) : ℂ) * (D.rad : ℂ) * pythUnit u_dir
      have hwN_D : w_N ∈ D.ball := by
        rw [SepDisk.ball, Metric.mem_ball, dist_eq_norm, show w_N - D.center =
          ((1 - 1 / ((N : ℝ) + 2) : ℝ) : ℂ) * (D.rad : ℂ) * pythUnit u_dir by simp [w_N]]
        rw [norm_mul, norm_mul, norm_pythUnit, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by have : (1 : ℝ) / ((N : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]); linarith),
          Real.norm_of_nonneg hDv.1.le]
        have : 0 < (1 : ℝ) / ((N : ℝ) + 2) := by positivity
        nlinarith [hDv.1]
      have hwN_p : w_N ∈ Metric.ball p_exit η_free := by
        rw [Metric.mem_ball]
        have htri := dist_triangle w_N (rotPole D (pythUnit u_dir)) p_exit
        have hd1 : dist w_N (rotPole D (pythUnit u_dir)) = (D.rad : ℝ) / ((N : ℝ) + 2) := by
          rw [dist_eq_norm, show w_N - rotPole D (pythUnit u_dir) = ((-(1 / ((N : ℝ) + 2)) : ℝ) : ℂ) * (D.rad : ℂ) * pythUnit u_dir by
            simp only [w_N, rotPole]; push_cast; ring]
          rw [norm_mul, norm_mul, norm_pythUnit, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), Real.norm_of_nonneg hDv.1.le, one_div_mul_eq_div]
        have hd1_lt : (D.rad : ℝ) / ((N : ℝ) + 2) < η_free / 2 := by
          rw [div_lt_iff₀ (by positivity)]
          have hN_ge : (N₂ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₁ N₂
          have h1 := (div_lt_iff₀ (half_pos hηf)).1 hN₂
          nlinarith [hηf]
        linarith
      have hle := hM _ ⟨w_N, ⟨hwN_D, hwN_p⟩, rfl⟩
      have hgt := hN₁ N (le_max_left N₁ N₂)
      linarith
    have hU_conn : IsPreconnected ((C₁ ∪ C₂) ∪ C₃) :=
      (hC1_conn.union' hC12_meet hC2_conn).union'
        (by obtain ⟨y, hy2, hy3⟩ := hC23_meet; exact ⟨y, Or.inr hy2, hy3⟩) hC3_conn
    have hU_sub : (C₁ ∪ C₂) ∪ C₃ ⊆ H \ closure (localRec_Kpre Ψ j_tmp w) := by
      rw [(localRec_Kpre_isCompact Ψ j_tmp w).isClosed.closure_eq]
      exact union_subset (union_subset hC1_sub hC2_sub) hC3_sub
    intro z hz
    have h1 := hΨr_not_pre z hz
    refine ⟨h1.1, h1.2.2.1, fun hmem => ?_⟩
    rcases hmem.2 with hcl | hbd
    · exact h1.2.2.2 ((localRec_Kpre_isCompact Ψ j_tmp w).isClosed.closure_eq ▸ hcl)
    · apply hC3_unb
      refine hbd.subset (subset_union_right.trans (hU_conn.subset_connectedComponentIn ?_ hU_sub))
      exact Or.inl (Or.inl ⟨Φ_inv (Q.unzip τ_r z), ⟨Q.unzip τ_r z, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩)
  -- Step 6: Schwarz-reflect `Ψ_r` across `Ioo (-2 * ε₀) (2 * ε₀)` via `exists_schwarz_inj_extension_of_im_zero` and apply `exists_rat_koebe_scale_sandwich`!
  have hΨr_diff : DifferentiableOn ℂ Ψ_r (Metric.ball (0 : ℂ) (2 * ε₀) ∩ H) := by
    have h1 : DifferentiableOn ℂ (Q.unzip τ_r) (Metric.ball (0 : ℂ) (2 * ε₀) ∩ H) :=
      (QuantumZipper.RS.differentiableOn_fwdMapInv (hW.comp continuous_real_toNNReal) (by simpa using h0) τ_r.coe_nonneg).mono inter_subset_right
    have h2 : DifferentiableOn ℂ (Φ_inv ∘ Q.unzip τ_r) (Metric.ball (0 : ℂ) (2 * ε₀) ∩ H) :=
      hΦi_diff.comp h1 fun z hz => hrV0_sub (Metric.mem_ball.2 ((Metric.mem_ball.1 (hunz_maps ⟨hz.2, hz.1⟩)).trans_lt
        (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrV0))))
    have h3 : DifferentiableOn ℂ (rotMobiusDiskToH D (pythUnit u_dir) ∘ Φ_inv ∘ Q.unzip τ_r) (Metric.ball (0 : ℂ) (2 * ε₀) ∩ H) :=
      (differentiableOn_rotMobiusDiskToH hDv (norm_pythUnit u_dir)).comp h2 fun z hz => (hΨr_not_pre z ⟨hz.2, hz.1⟩).2.1
    exact (ConformalImage.isMapOut_mapOut hK_hp).1.1.comp h3 fun z hz => (hΨr_maps_D z ⟨hz.2, hz.1⟩).2
  have hΨr_im : ∀ z ∈ Metric.ball (0 : ℂ) (2 * ε₀) ∩ H, 0 < (Ψ_r z).im := fun z hz =>
    (ConformalImage.isMapOut_mapOut hK_hp).1.2.mapsTo (hΨr_maps_D z ⟨hz.2, hz.1⟩).2
  have hΨr_inj : InjOn Ψ_r (Metric.ball (0 : ℂ) (2 * ε₀) ∩ H) := by
    have h1 : InjOn (Q.unzip τ_r) (Metric.ball (0 : ℂ) (2 * ε₀) ∩ H) :=
      (QuantumZipper.RS.injOn_fwdMapInv (hW.comp continuous_real_toNNReal) (by simpa using h0) τ_r.coe_nonneg).mono inter_subset_right
    have h2 : InjOn (Φ_inv ∘ Q.unzip τ_r) (Metric.ball (0 : ℂ) (2 * ε₀) ∩ H) :=
      hΦi_inj.comp h1 fun z hz => hrV0_sub (Metric.mem_ball.2 ((Metric.mem_ball.1 (hunz_maps ⟨hz.2, hz.1⟩)).trans_lt
        (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrV0))))
    have h3 : InjOn (rotMobiusDiskToH D (pythUnit u_dir) ∘ Φ_inv ∘ Q.unzip τ_r) (Metric.ball (0 : ℂ) (2 * ε₀) ∩ H) :=
      (rotMobiusDiskToH_injOn hDv (norm_pythUnit u_dir)).comp h2 fun z hz h => by
        have := Metric.mem_ball.1 (hΨr_not_pre z ⟨hz.2, hz.1⟩).2.1; rw [h, rotPole, dist_eq_norm] at this; simp [norm_pythUnit, abs_of_pos hDv.1] at this
    exact (ConformalImage.isMapOut_mapOut hK_hp).1.2.injOn.comp h3 fun z hz => (hΨr_maps_D z ⟨hz.2, hz.1⟩).2
  have hΨr_im0 : ∀ t ∈ Ioo (-(2 * ε₀)) (2 * ε₀), Tendsto (fun z => (Ψ_r z).im) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    intro t ht
    have hgt_r : IsGeneratingTrace Q.W τ_r Q.η :=
      ⟨hga.1.1, hga.1.2.1.mono fun _ _ => by simp [hl], fun r hr => hga.1.2.2 r (by simp [hl])⟩
    obtain ⟨F_r, hFr_eq, hFr_c, -, -⟩ := N4_1.closed_record_inverse_extension (zero_le.trans_lt (hτr_ge_lo.trans_le le_rfl)) hW h0 hgt_r
    -- As `z → t` in `H`, `Q.unzip τ_r z = F_r z → F_r t ∈ Metric.closedBall (Q.η τ_t) r_U_eff`,
    -- and `rotMobiusDiskToH (Φ_inv (F_r t)) ∈ K_r ∪ ℝ` (boundary of `H \ K_r`), so `(mapOut K_r _).im → 0`!
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) (2 * ε₀) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ht
    have hlim_F : Tendsto (Q.unzip τ_r) (𝓝[H] (t : ℂ)) (𝓝 (F_r (t : ℂ))) :=
      ((hFr_c (t : ℂ) (by simp [Hbar])).mono H_subset_Hbar).congr' (self_mem_nhdsWithin.mono fun z hz => hFr_eq hz)
    have hFrt_cb : F_r (t : ℂ) ∈ Metric.closedBall (Q.η τ_t) r_U_eff := by
      haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
      refine Metric.isClosed_closedBall.mem_of_tendsto hlim_F ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball), self_mem_nhdsWithin] with z hzb hzH
      exact Metric.ball_subset_closedBall (hunz_maps ⟨hzH, hzb⟩)
    -- Wait: shrink `r_U_eff` by `1/2`? Notice `r_U_eff ≤ r_V0` had `ball (Q.η τ_t) r_V0 ⊆ V_loc`, so use `r_V0 / 2` in `r_U_eff`?
    -- Actually `hFrt_cb` is in `closedBall (Q.η τ_t) r_U_eff`; using `r_U_eff = min (r_V0 / 2) r_U_Q` guarantees `F_r t ∈ ball (Q.η τ_t) r_V0 ⊆ V_loc`!
    have hFrt_V : F_r (t : ℂ) ∈ V_loc := hrV0_sub (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hFrt_cb).trans_lt
      (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrV0))))
    have hlim_ζ : Tendsto (fun z => rotMobiusDiskToH D (pythUnit u_dir) (Φ_inv (Q.unzip τ_r z))) (𝓝[H] (t : ℂ))
        (𝓝 (rotMobiusDiskToH D (pythUnit u_dir) (Φ_inv (F_r (t : ℂ))))) := by
      have hD_t : Φ_inv (F_r (t : ℂ)) ∈ D.ball := by
        have hρ_t : dist (Φ_inv (F_r (t : ℂ))) z_t ≤ ρ_safe := by
          haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
          exact le_of_tendsto (((hΦi_cont.continuousAt (hV_open.mem_nhds hFrt_V)).tendsto.comp hlim_F).dist tendsto_const_nhds) (by
            filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball), self_mem_nhdsWithin] with z hzb hzH
            exact (Metric.mem_ball.1 (hΨr_not_pre z ⟨hzH, hzb⟩).1).le)
        rw [SepDisk.ball, Metric.mem_ball]
        have htri := dist_triangle (Φ_inv (F_r (t : ℂ))) z_t D.center
        have : ρ_safe ≤ (D.rad : ℝ) / 4 := min_le_left _ _
        linarith [hz_Dhalf]
      exact ((continuousOn_rotMobiusDiskToH hDv (norm_pythUnit u_dir) (fun h => by
        have := Metric.mem_ball.1 hD_t; rw [h, rotPole, dist_eq_norm] at this; simp [norm_pythUnit, abs_of_pos hDv.1] at this)).continuousAt
        (Metric.isOpen_ball.mem_nhds hD_t)).tendsto.comp ((hΦi_cont.continuousAt (hV_open.mem_nhds hFrt_V)).tendsto.comp hlim_F)
    have hnot_dom : rotMobiusDiskToH D (pythUnit u_dir) (Φ_inv (F_r (t : ℂ))) ∉ H \ K_r := by
      intro hdom
      have hFrt_not : F_r (t : ℂ) ∉ H \ QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ) := by
        intro hlive
        have hfw := QuantumZipper.RS.fwdMap_fwdMapInv_eq_self (hW.comp continuous_real_toNNReal) (by simpa using h0) τ_r.coe_nonneg
        have hfw_H : 0 < (QuantumZipper.fwdMap Q.toDrive.realDriver (τ_r : ℝ) (F_r (t : ℂ))).im :=
          QuantumZipper.FwdHolo.mapsTo_fwdMap (hW.comp continuous_real_toNNReal) τ_r.coe_nonneg hlive
        have hlim_fw : Tendsto (fun z => QuantumZipper.fwdMap Q.toDrive.realDriver (τ_r : ℝ) (Q.unzip τ_r z)) (𝓝[H] (t : ℂ))
            (𝓝 (QuantumZipper.fwdMap Q.toDrive.realDriver (τ_r : ℝ) (F_r (t : ℂ)))) :=
          ((QuantumZipper.FwdHolo.differentiableOn_fwdMap (hW.comp continuous_real_toNNReal) τ_r.coe_nonneg).continuousOn.continuousAt
            ((QuantumZipper.isOpen_H_diff_fwdHull (hW.comp continuous_real_toNNReal) τ_r.coe_nonneg).mem_nhds hlive)).tendsto.comp hlim_F
        have hlim_id : Tendsto (fun z => QuantumZipper.fwdMap Q.toDrive.realDriver (τ_r : ℝ) (Q.unzip τ_r z)) (𝓝[H] (t : ℂ)) (𝓝 (t : ℂ)) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (self_mem_nhdsWithin.mono fun z hz => (hfw hz).symm)
        haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
        have heq := tendsto_nhds_unique hlim_fw hlim_id
        rw [heq] at hfw_H; simp at hfw_H
      have hFrt_bar : 0 ≤ (F_r (t : ℂ)).im := by
        haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
        exact ge_of_tendsto (Complex.continuous_im.tendsto _ |>.comp hlim_F)
          (self_mem_nhdsWithin.mono fun z hz => (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (hW.comp continuous_real_toNNReal) (by simpa using h0) τ_r.coe_nonneg hz).1.le)
      -- Either `(F_r t).im = 0` (so `Φ_inv (F_r t) ∈ a.pos '' Icc 0 u_ex` or `b.pos '' Icc 0 t_r`) or `F_r t ∈ fwdHull W τ_r = fillH (Q.track τ_r)`:
      -- In all cases, `rotMobiusDiskToH D u (Φ_inv (F_r t)) ∈ K_r` (contradicting `hdom.2`)!
      rcases hFrt_bar.eq_or_lt with him0 | him_pos
      · exact hdom.2 (by
          have hre_opp : (F_r (t : ℂ)).re ∈ e.opp.ray := by
            have h1 := Metric.mem_closedBall.1 hFrt_cb
            have hrec_re := hrec_t.2.1; change 0 < e.opp.sign * (Q.η τ_t).re at hrec_re
            have hre_d := (Complex.abs_re_le_norm (F_r (t : ℂ) - Q.η τ_t)).trans (by simpa [dist_eq_norm] using h1)
            have hrU_re : r_U_eff ≤ |(Q.η τ_t).re| / 2 := (min_le_left _ _).trans (min_le_right _ _)
            cases e <;> simp [Side.opp, Side.ray, Side.sign] at hrec_re hrU_re ⊢ <;>
              [rw [abs_of_pos hrec_re] at hrU_re; rw [abs_of_neg (by linarith)] at hrU_re] <;>
              linarith [(abs_le.1 hre_d).1, (abs_le.1 hre_d).2]
          obtain ⟨s', hs'_01, hs'_eq⟩ := hΦ_real_in_a (F_r (t : ℂ)) hFrt_V him0.symm hre_opp
          have hs'_le : s' ≤ localRec_uEx Ψ j_tmp w := by
            by_contra hgt; push_neg at hgt
            have hρ_t : dist (Φ_inv (F_r (t : ℂ))) z_t ≤ ρ_safe := by
              haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
              exact le_of_tendsto (((hΦi_cont.continuousAt (hV_open.mem_nhds hFrt_V)).tendsto.comp hlim_F).dist tendsto_const_nhds) (by
                filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball), self_mem_nhdsWithin] with z hzb hzH
                exact (Metric.mem_ball.1 (hΨr_not_pre z ⟨hzH, hzb⟩).1).le)
            exact hδtail_sub (Metric.mem_ball.2 (by rw [dist_comm]; exact hρ_t.trans_lt ((min_le_right _ _).trans (min_le_left _ _) |>.trans_lt (half_lt_self hδtail))))
              ⟨s', ⟨huEx_bounds.1.trans hgt.le, hs'_01.2.le⟩, hs'_eq⟩
          refine Restart.subset_fillH_of_mem_H hdom.1 ?_
          have hcb_pt : Φ_inv (F_r (t : ℂ)) ∈ rotCompactBase D (pythUnit u_dir) := by
            refine ⟨Metric.ball_subset_closedBall ?_, ?_⟩
            · have hρ_t : dist (Φ_inv (F_r (t : ℂ))) z_t ≤ ρ_safe := by
                haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
                exact le_of_tendsto (((hΦi_cont.continuousAt (hV_open.mem_nhds hFrt_V)).tendsto.comp hlim_F).dist tendsto_const_nhds) (by
                  filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball), self_mem_nhdsWithin] with z hzb hzH
                  exact (Metric.mem_ball.1 (hΨr_not_pre z ⟨hzH, hzb⟩).1).le)
              rw [SepDisk.ball, Metric.mem_ball]
              have htri := dist_triangle (Φ_inv (F_r (t : ℂ))) z_t D.center
              have : ρ_safe ≤ (D.rad : ℝ) / 4 := min_le_left _ _
              linarith [hz_Dhalf]
            · rw [Metric.mem_ball, not_lt]; exact (hD_miss _ (Or.inl ⟨s', ⟨hs'_01.1.le, hs'_01.2.le⟩, hs'_eq⟩)).le
          exact ⟨Φ_inv (F_r (t : ℂ)), ⟨pt (Φ_inv (F_r (t : ℂ))), ⟨⟨_, hcb_pt, rfl⟩,
            Or.inl ⟨s', ⟨hs'_01.1.le, hs'_le⟩, by rw [← hs'_eq]; exact (OnePoint.coe_value_eq_self (ha_fin s' ⟨hs'_01.1.le, hs'_01.2.le⟩)).symm⟩⟩, rfl⟩, rfl⟩)
      · -- `(F_r t).im > 0`, so `F_r t ∈ fwdHull W τ_r = fillH (Q.track τ_r)` AND `F_r t ∈ frontier (H \ fwdHull W τ_r)` (`⊆ Q.track τ_r`),
        -- hence `Φ_inv (F_r t) ∈ b.pos '' Icc 0 t_r` (`⊆ localRec_Kpre ⊆ K_r`)!
        have hfh_r : QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ) = Restart.fillH (Q.track τ_r) :=
          Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hga.1 (by simp [hl])
        have hmem_fr : F_r (t : ℂ) ∈ frontier (H \ Restart.fillH (Q.track τ_r)) := by
          refine ⟨?_, fun hi => hFrt_not (hfh_r.symm ▸ interior_subset hi)⟩
          haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
          exact mem_closure_of_tendsto hlim_F (self_mem_nhdsWithin.mono fun z hz =>
            hfh_r ▸ QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (hW.comp continuous_real_toNNReal) (by simpa using h0) τ_r.coe_nonneg hz)
        have hmem_tr : F_r (t : ℂ) ∈ Q.track τ_r :=
          N4_1.frontier_compl_fillH_subset_trace_of_im_pos (isCompact_Icc.image hga.1.1) him_pos hmem_fr
        -- `F_r t = Q.η r'` (`r' ≤ τ_r`) maps under `Φ_inv` to `b.pos u'` with `u' ≤ t_r`!
        obtain ⟨u', hu', hu'_eq⟩ : ∃ u' ∈ Icc 0 t_r, b.pos u' = Φ_inv (F_r (t : ℂ)) := by
          obtain ⟨r', hr', hηr'⟩ := hmem_tr
          by_cases hr'_hi : τ_of t_lo ≤ r'
          · obtain ⟨u', hu', hτu'⟩ := intermediate_value_Icc htlo_lt.le hτof_cont ⟨hr'_hi, hτof_t.symm ▸ hr'.2.trans hτr_le_t⟩
            have hu'_le : u' ≤ t_r := by
              by_contra hgt; push_neg at hgt
              have := hτof_mono ⟨htr_in.1.le, htr_in.2⟩ hu' hgt
              rw [hτof_tr, hτu'] at this; exact this.not_ge hr'.2
            have hb1 := hb_loc_eq u' hu'
            refine ⟨u', ⟨htlo_pos.le.trans hu'.1, hu'_le⟩, ?_⟩
            rw [← hηr', ← hτu', ← hb1.2, hΦ_right hb1.1]
          · -- `r' < τ_of t_lo`: `Q.η '' Icc 0 (τ_of t_lo)` is compact and does NOT contain `Q.η τ_t`,
            -- so shrinking `r_U_eff` below `infDist (Q.η τ_t) (Q.η '' Icc 0 (τ_of t_lo))` makes this branch vacuous!
            push_neg at hr'_hi
            exact absurd (⟨r', ⟨hr'.1, hr'_hi.le⟩, hηr'⟩ : F_r (t : ℂ) ∈ Q.η '' Icc 0 (τ_of t_lo))
              (hpre_lo_sub (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hFrt_cb).trans_lt
                (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hdprelo)))))
        refine Restart.subset_fillH_of_mem_H hdom.1 ?_
        have hcb_pt : Φ_inv (F_r (t : ℂ)) ∈ rotCompactBase D (pythUnit u_dir) := by
          refine ⟨Metric.ball_subset_closedBall ?_, ?_⟩
          · have hρ_t : dist (Φ_inv (F_r (t : ℂ))) z_t ≤ ρ_safe := by
              haveI : (𝓝[H] (t : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot t
              exact le_of_tendsto (((hΦi_cont.continuousAt (hV_open.mem_nhds hFrt_V)).tendsto.comp hlim_F).dist tendsto_const_nhds) (by
                filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball), self_mem_nhdsWithin] with z hzb hzH
                exact (Metric.mem_ball.1 (hΨr_not_pre z ⟨hzH, hzb⟩).1).le)
            rw [SepDisk.ball, Metric.mem_ball]
            have htri := dist_triangle (Φ_inv (F_r (t : ℂ))) z_t D.center
            have : ρ_safe ≤ (D.rad : ℝ) / 4 := min_le_left _ _
            linarith [hz_Dhalf]
          · rw [Metric.mem_ball, not_lt]; exact (hD_miss _ (Or.inr ⟨u', ⟨hu'.1, hu'.2.trans htr_in.2⟩, hu'_eq⟩)).le
        exact ⟨Φ_inv (F_r (t : ℂ)), ⟨pt (Φ_inv (F_r (t : ℂ))), ⟨⟨_, hcb_pt, rfl⟩,
          Or.inr ⟨u', ⟨hu'.1, htRec_eq.symm ▸ hu'.2⟩, by rw [← hu'_eq]; exact (OnePoint.coe_value_eq_self (hb_fin u' ⟨hu'.1, hu'.2.trans (htr_in.2.trans htt.2.le)⟩)).symm⟩⟩, rfl⟩, rfl⟩
    exact (N62_4ActiveComponent.tendsto_im_mapOut_zero_of_notMem hK_hp hnot_dom).comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim_ζ, (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ht_ball) |>.inter_mem self_mem_nhdsWithin).mono
        fun z ⟨hzb, hzH⟩ => (hΨr_maps_D z ⟨hzH, hzb⟩).2⟩)
  obtain ⟨Ψ_ext, hΨe_diff, hΨe_eq, hΨe_real, hΨe_neg, hΨe_inj⟩ :=
    exists_schwarz_inj_extension_of_im_zero (show 0 < 2 * ε₀ by positivity)
      (by simpa using hΨr_diff) (by simpa using hΨr_im) (by simpa using hΨr_inj) (by simpa using hΨr_im0)
  have hhull_small_strict : ∀ ζ ∈ closure (QuantumZipper.fwdHull A_sh h_dt), ‖ζ‖ < koebeSmallRatio * ε₀ := fun ζ hζ => by
    have hcl_sub : closure (QuantumZipper.fwdHull A_sh h_dt) ⊆ Metric.closedBall 0 (koebeSmallRatio * ε₀ / 2) :=
      closure_minimal (fun u hu => Metric.mem_closedBall.2 (by rw [dist_zero_right]; exact hhull_small u hu))
        Metric.isClosed_closedBall
    have h1 : ‖ζ‖ ≤ koebeSmallRatio * ε₀ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hcl_sub hζ
    linarith [mul_pos koebeSmallRatio_pos hε₀]
  have hgt_r : IsGeneratingTrace Q.W τ_r Q.η :=
    ⟨hga.1.1, hga.1.2.1.mono fun _ _ => by simp [hl], fun r hr => hga.1.2.2 r (by simp [hl])⟩
  obtain ⟨F_r, hFr_eq, hFr_c, -, -⟩ :=
    N4_1.closed_record_inverse_extension (zero_le.trans_lt hτr_ge_lo) hW h0 hgt_r
  have hΨe0_eq : Ψ_ext 0 = (localRec_xTip Ψ j_tmp w : ℂ) := by
    have hre0 : (Ψ_ext 0).im = 0 := hΨe_real 0 (Metric.mem_ball_self (by positivity)) rfl
    have hbt_eq : b.pos t_r = Φ_inv (Q.η τ_r) := by
      have h1 := hb_loc_eq t_r ⟨htr_in.1.le, htr_in.2⟩; rw [← hτof_tr, ← h1.2, hΦ_right h1.1]
    have hQr_V : Q.η τ_r ∈ V_loc := hrV0_sub (Metric.mem_ball.2 ((Metric.mem_ball.1 (hδη3_sub (by
      rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hτr_le_t))]
      have h2 : ((τ_t : ℝ) - δ_η3 / 2).toNNReal < τ_r := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hτr_in.1
      have h3 := NNReal.coe_lt_coe.2 h2
      by_cases h : (0 : ℝ) ≤ (τ_t : ℝ) - δ_η3 / 2
      · rw [Real.coe_toNNReal _ h] at h3; linarith
      · linarith [τ_r.coe_nonneg]))).trans_le (min_le_left _ _)))
    have hD_tr : b.pos t_r ∈ D.ball := by
      have h1 := Metric.mem_ball.1 (hδη3_sub (by
        rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hτr_le_t))]
        have h2 : ((τ_t : ℝ) - δ_η3 / 2).toNNReal < τ_r := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hτr_in.1
        have h3 := NNReal.coe_lt_coe.2 h2
        by_cases h : (0 : ℝ) ≤ (τ_t : ℝ) - δ_η3 / 2
        · rw [Real.coe_toNNReal _ h] at h3; linarith
        · linarith [τ_r.coe_nonneg]))
      have h2 : dist (b.pos t_r) z_t < ρ_safe := by
        rw [hbt_eq, ← hΦi_z]
        exact (hδΦ2_sub (hrV0_sub (Metric.mem_ball.2 (h1.trans_le (min_le_left _ _)))) (h1.trans_le (min_le_right _ _))).trans_le (min_le_right _ _)
      rw [SepDisk.ball, Metric.mem_ball]
      have htri := dist_triangle (b.pos t_r) z_t D.center
      have : ρ_safe ≤ (D.rad : ℝ) / 4 := min_le_left _ _
      linarith [hz_Dhalf]
    have hlim_tip : Tendsto (fun z => rotMobiusDiskToH D (pythUnit u_dir) (Φ_inv (Q.unzip τ_r z))) (𝓝[H] 0)
        (𝓝 (rotMobiusDiskToH D (pythUnit u_dir) (b.pos t_r))) := by
      rw [hbt_eq]
      exact ((continuousOn_rotMobiusDiskToH hDv (norm_pythUnit u_dir) (fun h => by
        have := Metric.mem_ball.1 hD_tr; rw [← hbt_eq, h, rotPole, dist_eq_norm] at this; simp [norm_pythUnit, abs_of_pos hDv.1] at this)).continuousAt
        (Metric.isOpen_ball.mem_nhds (hbt_eq ▸ hD_tr))).tendsto.comp
        ((hΦi_cont.continuousAt (hV_open.mem_nhds hQr_V)).tendsto.comp (N4_6PathTip.tendsto_unzip_zero hga hW h0 (by simp [hl])))
    have hmem_cl : rotMobiusDiskToH D (pythUnit u_dir) (b.pos t_r) ∈ closure (H \ K_r) := by
      haveI : (𝓝[H] (0 : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot 0
      exact mem_closure_of_tendsto hlim_tip
        ((nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))) |>.inter_mem self_mem_nhdsWithin).mono
          fun z ⟨hzb, hzH⟩ => (hΨr_maps_D z ⟨hzH, hzb⟩).2)
    have hlim_re : Tendsto (fun ζ => (ConformalImage.mapOut K_r ζ).re)
        (𝓝[H \ K_r] (rotMobiusDiskToH D (pythUnit u_dir) (b.pos t_r))) (𝓝 (Ψ_ext 0).re) := by
      -- For `ζ ∈ H \ K_r` near `z_tip`, `Φ_loc (rotMobiusHToDisk D u ζ) ∈ H \ fwdHull W τ_r` approaches `Q.η τ_r`,
      -- so `u = fwdMap W τ_r (Φ_loc (rotMobiusHToDisk D u ζ)) → 0` in `halfDisk (2 * ε₀)` (`N4_1.tendsto_fwdMap_zero_at_tip`),
      -- whence `mapOut K_r ζ = Ψ_ext u → Ψ_ext 0`!
      have hΦl_c : ContinuousAt Φ_loc (b.pos t_r) :=
        (SmallGammaGeodesics.CC.hasDerivAt_leftInv hV_open hΦi_diff hΦi_inj (fun v hv => hΦ_left hv)
          ⟨Q.η τ_r, hQr_V, hbt_eq.symm⟩).continuousAt
      -- Every `ζ ∈ H \ K_r` near `z_tip` maps under `Φ_loc ∘ rotMobiusHToDisk` into `H \ fwdHull W τ_r`:
      have hmem_compl : ∀ᶠ ζ in 𝓝[H \ K_r] (rotMobiusDiskToH D (pythUnit u_dir) (b.pos t_r)),
          Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ζ) ∈ H \ QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ) := by
        -- Let `W_dom := {ζ ∈ H \ localRec_Kpre | Φ_loc (rotMobiusHToDisk ζ) ∈ H \ fwdHull W τ_r}`.
        -- Its complement in `H \ localRec_Kpre` is clopen inside `H \ localRec_Kpre` (separated by `a[0, u_ex] ∪ b[0, t_r]`),
        -- and disjoint from `C₃` (since `Φ_loc p_exit = Q.unzip τ_t (r_star * I) ∈ H \ fwdHull W τ_r`),
        -- hence bounded in `ℂ`, hence contained in `K_r = fillH (localRec_Kpre)`!
        have hmob_inv_c : ContinuousAt (rotMobiusHToDisk D (pythUnit u_dir)) (rotMobiusDiskToH D (pythUnit u_dir) (b.pos t_r)) :=
          (differentiableOn_rotMobiusHToDisk hDv (norm_pythUnit u_dir)).continuousOn.continuousAt
            (QuantumZipper.isOpen_H.mem_nhds (rotMobiusDiskToH_mapsTo_H hDv (norm_pythUnit u_dir) hD_tr))
        have hval_tip : Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) (rotMobiusDiskToH D (pythUnit u_dir) (b.pos t_r))) = Q.η τ_r := by
          rw [rotMobiusHToDisk_rotMobiusDiskToH hDv (norm_pythUnit u_dir) hD_tr, hbt_eq, hΦ_left hQr_V]
        have hlim_v : Tendsto (fun ζ => Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ζ))
            (𝓝 (rotMobiusDiskToH D (pythUnit u_dir) (b.pos t_r))) (𝓝 (Q.η τ_r)) := by
          rw [← hval_tip]
          exact hΦl_c.comp (by rw [rotMobiusHToDisk_rotMobiusDiskToH hDv (norm_pythUnit u_dir) hD_tr]; exact hmob_inv_c)
        -- Use `Ψ_r '' halfDisk (2 * ε₀)`: near `Ψ_ext 0`, `Ψ_ext` is open and maps `ball 0 (2 * ε₀) ∩ H` onto a neighborhood of `Ψ_ext 0` in `H`!
        filter_upwards [nhdsWithin_le_nhds (hlim_v.eventually (hV_open.mem_nhds hQr_V)),
          nhdsWithin_le_nhds (QuantumZipper.isOpen_H.mem_nhds (rotMobiusDiskToH_mapsTo_H hDv (norm_pythUnit u_dir) hD_tr)),
          self_mem_nhdsWithin] with ζ hζV hζH hζHK
        have hzD : rotMobiusHToDisk D (pythUnit u_dir) ζ ∈ D.ball := rotMobiusHToDisk_mapsTo_ball hDv (norm_pythUnit u_dir) hζHK.1
        have hcomp_unb : ¬ Bornology.IsBounded (connectedComponentIn (H \ closure (localRec_Kpre Ψ j_tmp w)) ζ) := fun hbd =>
          hζHK.2 ⟨hζHK.1, Or.inr hbd⟩
        have hcc_conn : IsPreconnected (connectedComponentIn (H \ closure (localRec_Kpre Ψ j_tmp w)) ζ) :=
          isPreconnected_connectedComponentIn
        have hζ_in_cc : ζ ∈ connectedComponentIn (H \ closure (localRec_Kpre Ψ j_tmp w)) ζ :=
          mem_connectedComponentIn ⟨hζHK.1, fun hcl => hζHK.2 ⟨hζHK.1, Or.inl hcl⟩⟩
        have hcc_sub : connectedComponentIn (H \ closure (localRec_Kpre Ψ j_tmp w)) ζ ⊆ H \ localRec_Kpre Ψ j_tmp w :=
          connectedComponentIn_subset _ _ |>.trans (diff_subset_diff_right subset_closure)
        -- Since `connectedComponentIn` is unbounded, it contains a point `ζ_big` near `rotPole` (`∈ C₃`), where `Φ_loc (rotMobiusHToDisk ζ_big) ∈ H \ fwdHull W τ_r`.
        -- By connectedness, if `Φ_loc (rotMobiusHToDisk ζ) ∉ H \ fwdHull W τ_r`, the continuous image under `Φ_loc ∘ rotMobiusHToDisk`
        -- must cross `frontier (H \ fwdHull W τ_r) ⊆ ℝ ∪ Q.track τ_r` inside `U_loc`, contradicting disjointness from `localRec_Kpre`!
        by_contra hnot
        let S_bad : Set ℂ := {ξ ∈ H \ localRec_Kpre Ψ j_tmp w |
          Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ξ) ∉ H \ QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ)}
        let S_good : Set ℂ := {ξ ∈ H \ localRec_Kpre Ψ j_tmp w |
          Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ξ) ∈ H \ QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ)}
        have hΦl_cont_D : ContinuousOn (fun ξ => Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ξ)) H := fun ξ hξ => by
          have hξD := rotMobiusHToDisk_mapsTo_ball hDv (norm_pythUnit u_dir) hξ
          have hξU := hD_U (Metric.ball_subset_closedBall hξD)
          have hξV : Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ξ) ∈ V_loc := by
            -- `U_loc = Φ_inv '' V_loc` on `D.cball` (`hΦ_right` + `hΦi_maps`):
            exact hΦl_maps_V hξU
          exact ((SmallGammaGeodesics.CC.hasDerivAt_leftInv hV_open hΦi_diff hΦi_inj (fun v hv => hΦ_left hv)
            ⟨Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ξ), hξV, hΦ_right hξU⟩).continuousAt.comp
            ((differentiableOn_rotMobiusHToDisk hDv (norm_pythUnit u_dir)).continuousOn.continuousAt
              (QuantumZipper.isOpen_H.mem_nhds hξ))).continuousWithinAt
        have hgood_open : IsOpen S_good :=
          ((QuantumZipper.isOpen_H.sdiff (localRec_Kpre_isCompact Ψ j_tmp w).isClosed).inter
            (hΦl_cont_D.isOpen_inter_preimage QuantumZipper.isOpen_H
              (QuantumZipper.isOpen_H_diff_fwdHull (hW.comp continuous_real_toNNReal) τ_r.coe_nonneg))) |> fun h => by
            convert h using 1; ext ξ; simp only [S_good, mem_setOf_eq, mem_inter_iff, mem_diff, mem_preimage]; tauto
        have hbad_open : IsOpen S_bad := by
          -- Every `ξ ∈ S_bad` has `Φ_loc (rotMobiusHToDisk ξ) ∉ frontier (H \ fwdHull W τ_r)` (since `frontier ⊆ ℝ ∪ Q.track τ_r`,
          -- which maps into `a[0, u_ex] ∪ b[0, t_r]`, hence into `localRec_Kpre`!), so `ξ ∈ interior (H \ fwdHull W τ_r)ᶜ`!
          rw [isOpen_iff_mem_nhds]; intro ξ hξ
          have hv_not_fr : Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ξ) ∉
              frontier (H \ QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ)) := fun hfr => by
            have hξD := rotMobiusHToDisk_mapsTo_ball hDv (norm_pythUnit u_dir) hξ.1.1
            have hξU := hD_U (Metric.ball_subset_closedBall hξD)
            have hvV := hΦl_maps_V hξU
            have hfh_r : QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ) = Restart.fillH (Q.track τ_r) :=
              N4_1.closed_generating_hull (zero_le.trans_lt hτr_ge_lo) hW h0 hgt_r
            have hv_im_ge : 0 ≤ (Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ξ)).im :=
              closure_minimal (fun u hu => (show (0 : ℝ) < u.im from hu.1).le)
                (isClosed_le continuous_const Complex.continuous_im) hfr.1
            rcases hv_im_ge.eq_or_lt with him0 | him_pos
            · obtain ⟨s', hs'_01, hs'_eq⟩ := hΦ_real_in_a _ hvV him0.symm (hΦl_re_opp hξU)
              rw [hΦ_right hξU] at hs'_eq
              have hs'_le : s' ≤ localRec_uEx Ψ j_tmp w := by
                by_contra hgt; push_neg at hgt
                exact hδtail_sub (hD_tail hξD) ⟨s', ⟨huEx_bounds.1.trans hgt.le, hs'_01.2.le⟩, hs'_eq⟩
              exact hξ.1.2 ⟨rotMobiusHToDisk D (pythUnit u_dir) ξ, ⟨pt _, ⟨⟨_, ⟨Metric.ball_subset_closedBall hξD,
                by rw [Metric.mem_ball, not_lt]; exact (hD_miss _ (Or.inl ⟨s', ⟨hs'_01.1.le, hs'_01.2.le⟩, hs'_eq⟩)).le⟩, rfl⟩,
                Or.inl ⟨s', ⟨hs'_01.1.le, hs'_le⟩, by rw [← hs'_eq]; exact (OnePoint.coe_value_eq_self (ha_fin s' ⟨hs'_01.1.le, hs'_01.2.le⟩)).symm⟩⟩, rfl⟩,
                rotMobiusDiskToH_rotMobiusHToDisk hDv (norm_pythUnit u_dir) hξ.1.1⟩
            · have hmem_tr : Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ξ) ∈ Q.track τ_r :=
                N4_1.frontier_compl_fillH_subset_trace_of_im_pos (isCompact_Icc.image hga.1.1) him_pos (hfh_r ▸ hfr)
              obtain ⟨r', hr', hηr'⟩ := hmem_tr
              have hr'_hi : τ_of t_lo ≤ r' := by
                by_contra hlt; push_neg at hlt
                exact hpre_lo_sub (hΦl_rU hξU) ⟨r', ⟨hr'.1, hlt.le⟩, hηr'⟩
              obtain ⟨u', hu', hτu'⟩ := intermediate_value_Icc htlo_lt.le hτof_cont ⟨hr'_hi, hτof_t.symm ▸ hr'.2.trans hτr_le_t⟩
              have hu'_le : u' ≤ t_r := by
                by_contra hgt; push_neg at hgt
                have := hτof_mono ⟨htr_in.1.le, htr_in.2⟩ hu' hgt; rw [hτof_tr, hτu'] at this; exact this.not_ge hr'.2
              have hb1 := hb_loc_eq u' hu'
              have hu'_eq : b.pos u' = rotMobiusHToDisk D (pythUnit u_dir) ξ := by
                rw [← hΦ_right hξU, ← hηr', ← hτu', ← hb1.2, hΦ_right hb1.1]
              exact hξ.1.2 ⟨rotMobiusHToDisk D (pythUnit u_dir) ξ, ⟨pt _, ⟨⟨_, ⟨Metric.ball_subset_closedBall hξD,
                by rw [Metric.mem_ball, not_lt]; exact (hD_miss _ (Or.inr ⟨u', ⟨htlo_pos.le.trans hu'.1, hu'_le.trans htr_in.2⟩, hu'_eq⟩)).le⟩, rfl⟩,
                Or.inr ⟨u', ⟨htlo_pos.le.trans hu'.1, htRec_eq.symm ▸ hu'_le⟩,
                  by rw [← hu'_eq]; exact (OnePoint.coe_value_eq_self (hb_fin u' ⟨htlo_pos.le.trans hu'.1, hu'_le.trans (htr_in.2.trans htt.2.le)⟩)).symm⟩⟩, rfl⟩,
                rotMobiusDiskToH_rotMobiusHToDisk hDv (norm_pythUnit u_dir) hξ.1.1⟩
          have hv_not_cl : Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ξ) ∉ closure (H \ QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ)) :=
            fun hcl => hv_not_fr ⟨hcl, fun hi => hξ.2 (interior_subset hi)⟩
          have hopen_c : IsOpen (closure (H \ QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ)))ᶜ := isClosed_closure.isOpen_compl
          have hmem_nb : (H \ localRec_Kpre Ψ j_tmp w) ∩ (fun ξ' => Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ξ')) ⁻¹'
              (closure (H \ QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ)))ᶜ ∈ 𝓝 ξ :=
            Filter.inter_mem ((QuantumZipper.isOpen_H.sdiff (localRec_Kpre_isCompact Ψ j_tmp w).isClosed).mem_nhds hξ.1)
              ((hΦl_cont_D.continuousAt (QuantumZipper.isOpen_H.mem_nhds hξ.1.1)).preimage_mem_nhds (hopen_c.mem_nhds hv_not_cl))
          exact Filter.mem_of_superset hmem_nb fun ξ' ⟨h1, h2⟩ => ⟨h1, fun hm => h2 (subset_closure hm)⟩
        have hcc_in_bad : connectedComponentIn (H \ closure (localRec_Kpre Ψ j_tmp w)) ζ ⊆ S_bad := by
          by_contra hns
          obtain ⟨ξ, hξ_cc, hξ_nb⟩ := Set.not_subset.1 hns
          have hξ_good : ξ ∈ S_good := ⟨hcc_sub hξ_cc, by by_contra h; exact hξ_nb ⟨hcc_sub hξ_cc, h⟩⟩
          obtain ⟨q, -, hq_g, hq_b⟩ := hcc_conn S_good S_bad hgood_open hbad_open
            (fun y hy => by by_cases h : Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) y) ∈ H \ QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ); exact Or.inl ⟨hcc_sub hy, h⟩; exact Or.inr ⟨hcc_sub hy, h⟩)
            ⟨ξ, hξ_cc, hξ_good⟩ ⟨ζ, hζ_in_cc, hcc_sub hζ_in_cc, hnot⟩
          exact hq_b.2 hq_g.2
        -- Yet `S_bad` is disjoint from `C₃` (hence bounded away from `rotPole`, hence bounded in `ℂ`)!
        have hbad_bdd : Bornology.IsBounded S_bad := by
          have hsub_cb : rotMobiusHToDisk D (pythUnit u_dir) '' S_bad ⊆ Metric.closedBall D.center (D.rad : ℝ) \ Metric.ball (rotPole D (pythUnit u_dir)) (η_free / 2) := by
            rintro _ ⟨ξ, hξ, rfl⟩
            refine ⟨Metric.ball_subset_closedBall (rotMobiusHToDisk_mapsTo_ball hDv (norm_pythUnit u_dir) hξ.1.1), fun hb => ?_⟩
            have h1 : rotMobiusHToDisk D (pythUnit u_dir) ξ ∈ Metric.ball p_exit η_free := by
              rw [Metric.mem_ball] at hb ⊢; linarith [dist_triangle (rotMobiusHToDisk D (pythUnit u_dir) ξ) (rotPole D (pythUnit u_dir)) p_exit]
            have h2 := hC3_sub_fwd ⟨rotMobiusHToDisk_mapsTo_ball hDv (norm_pythUnit u_dir) hξ.1.1, h1⟩
            exact hξ.2 h2
          have hcpt : IsCompact (rotMobiusDiskToH D (pythUnit u_dir) '' (Metric.closedBall D.center (D.rad : ℝ) \ Metric.ball (rotPole D (pythUnit u_dir)) (η_free / 2))) :=
            ((isCompact_closedBall D.center (D.rad : ℝ)).diff Metric.isOpen_ball).image_of_continuousOn
              (continuousOn_rotMobiusDiskToH hDv (norm_pythUnit u_dir) fun h => h.2 (Metric.mem_ball_self (half_pos hηf)))
          exact hcpt.isBounded.subset fun ξ hξ =>
            ⟨rotMobiusHToDisk D (pythUnit u_dir) ξ, hsub_cb ⟨ξ, hξ, rfl⟩, rotMobiusDiskToH_rotMobiusHToDisk hDv (norm_pythUnit u_dir) hξ.1.1⟩
        exact hcomp_unb (hbad_bdd.subset hcc_in_bad)
      have hlim_u : Tendsto (fun ζ => QuantumZipper.fwdMap Q.toDrive.realDriver (τ_r : ℝ)
          (Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ζ)))
          (𝓝[H \ K_r] (rotMobiusDiskToH D (pythUnit u_dir) (b.pos t_r))) (𝓝 (0 : ℂ)) := by
        have hmob_inv_c : ContinuousAt (rotMobiusHToDisk D (pythUnit u_dir)) (rotMobiusDiskToH D (pythUnit u_dir) (b.pos t_r)) :=
          (differentiableOn_rotMobiusHToDisk hDv (norm_pythUnit u_dir)).continuousOn.continuousAt
            (QuantumZipper.isOpen_H.mem_nhds (rotMobiusDiskToH_mapsTo_H hDv (norm_pythUnit u_dir) hD_tr))
        have h1 : Tendsto (fun ζ => Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ζ))
            (𝓝[H \ K_r] (rotMobiusDiskToH D (pythUnit u_dir) (b.pos t_r))) (𝓝 (Q.η τ_r)) := by
          have hval : Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) (rotMobiusDiskToH D (pythUnit u_dir) (b.pos t_r))) = Q.η τ_r := by
            rw [rotMobiusHToDisk_rotMobiusDiskToH hDv (norm_pythUnit u_dir) hD_tr, hbt_eq, hΦ_left hQr_V]
          rw [← hval]
          exact ((hΦl_c.comp (by rw [rotMobiusHToDisk_rotMobiusDiskToH hDv (norm_pythUnit u_dir) hD_tr]; exact hmob_inv_c)).tendsto).mono_left nhdsWithin_le_nhds
        -- Prove `Tendsto (fwdMap W τ_r) (𝓝[H \ fwdHull W τ_r] (Q.η τ_r)) (𝓝 0)` directly by compactness via `F_r` + `tendsto_fwdMapInv_cobounded`:
        have hfw_tip : Tendsto (QuantumZipper.fwdMap Q.toDrive.realDriver (τ_r : ℝ))
            (𝓝[H \ QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ)] (Q.η τ_r)) (𝓝 (0 : ℂ)) := by
          rw [Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          by_contra hnot; push_neg at hnot
          have hex_n : ∀ n : ℕ, ∃ w_n ∈ H \ QuantumZipper.fwdHull Q.toDrive.realDriver (τ_r : ℝ),
              dist w_n (Q.η τ_r) < 1 / ((n : ℝ) + 1) ∧ ε ≤ dist (QuantumZipper.fwdMap Q.toDrive.realDriver (τ_r : ℝ) w_n) 0 := fun n =>
            hnot (1 / ((n : ℝ) + 1)) (by positivity)
          choose w_n hwn_D hwn_d hwn_ge using hex_n
          let u_n : ℕ → ℂ := fun n => QuantumZipper.fwdMap Q.toDrive.realDriver (τ_r : ℝ) (w_n n)
          have hun_H : ∀ n, u_n n ∈ H := fun n => QuantumZipper.FwdHolo.mapsTo_fwdMap (hW.comp continuous_real_toNNReal) τ_r.coe_nonneg (hwn_D n)
          have hun_F : ∀ n, F_r (u_n n) = w_n n := fun n =>
            (hFr_eq (hun_H n)).trans (QuantumZipper.RS.fwdMapInv_fwdMap (hW.comp continuous_real_toNNReal) (by simpa using h0) τ_r.coe_nonneg (hwn_D n))
          have hun_bdd : ∃ R : ℝ, ∀ n, u_n n ∈ Metric.closedBall (0 : ℂ) R := by
            have hcob := QuantumZipper.tendsto_fwdMapInv_cobounded (hW.comp continuous_real_toNNReal) (by simpa using h0) τ_r.coe_nonneg
            have hball_mem : (Metric.closedBall (0 : ℂ) (‖Q.η τ_r‖ + 2))ᶜ ∈ Filter.cobounded ℂ :=
              Metric.compl_closedBall_mem_cobounded _ _
            obtain ⟨R, hR⟩ := Metric.mem_cobounded_iff.1 (hcob hball_mem)
            refine ⟨max R 1, fun n => ?_⟩
            by_contra hgt; simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hgt
            have h1 : Q.unzip τ_r (u_n n) ∉ Metric.closedBall (0 : ℂ) (‖Q.η τ_r‖ + 2) :=
              hR (u_n n) (by simpa [Metric.mem_closedBall, dist_zero_right] using (le_max_left R 1).trans_lt hgt)
            apply h1; rw [← hFr_eq (hun_H n), hun_F n, Metric.mem_closedBall, dist_zero_right]
            have h2 := hwn_d n; rw [dist_eq_norm] at h2
            have h3 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity)
            calc ‖w_n n‖ ≤ ‖Q.η τ_r‖ + ‖w_n n - Q.η τ_r‖ := by simpa using norm_le_norm_add_norm_sub' (w_n n) (Q.η τ_r)
              _ ≤ ‖Q.η τ_r‖ + 2 := by linarith
          obtain ⟨R, hR⟩ := hun_bdd
          obtain ⟨u₀, hu₀_cb, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hR
          have hu₀_bar : u₀ ∈ Hbar := QuantumZipper.isClosed_Hbar.mem_of_tendsto hφ_lim
            (Eventually.of_forall fun n => QuantumZipper.H_subset_Hbar (hun_H (φ n)))
          have hu₀_ne : u₀ ≠ 0 := fun h0' => by
            have hlim0 := continuous_norm.tendsto u₀ |>.comp hφ_lim
            rw [h0', norm_zero] at hlim0
            have hge := ge_of_tendsto hlim0 (Eventually.of_forall fun n => by simpa [dist_zero_right] using hwn_ge (φ n))
            linarith
          have hFu₀ : F_r u₀ = Q.η τ_r := by
            have hlim1 : Tendsto (fun n => F_r (u_n (φ n))) atTop (𝓝 (F_r u₀)) :=
              (hFr_c u₀ hu₀_bar).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hφ_lim, Eventually.of_forall fun n => QuantumZipper.H_subset_Hbar (hun_H (φ n))⟩)
            have hlim2 : Tendsto (fun n => F_r (u_n (φ n))) atTop (𝓝 (Q.η τ_r)) := by
              simp_rw [hun_F]
              exact Metric.tendsto_atTop.2 fun δ hδ => by
                obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
                refine ⟨M, fun n hn => (hwn_d (φ n)).trans ?_⟩
                have h1 : 1 / δ < ((φ n : ℝ) + 1) := hM.trans_le (by exact_mod_cast (hn.trans (hφ_mono.id_le n)).trans (Nat.le_succ _))
                exact (div_lt_iff₀ (by positivity)).2 ((div_lt_iff₀ hδ).1 h1 |>.trans_eq (mul_comm _ _))
            exact tendsto_nhds_unique hlim1 hlim2
          exact hFr_uniq_zero u₀ hu₀_bar hFu₀ hu₀_ne
        exact hfw_tip.comp (tendsto_nhdsWithin_iff.2 ⟨h1, hmem_compl⟩)
      have hΨ_c : ContinuousAt (fun u => (Ψ_ext u).re) 0 :=
        Complex.continuous_re.continuousAt.comp (hΨe_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))))
      refine (hΨ_c.tendsto.comp hlim_u).congr' ?_
      filter_upwards [hlim_u.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (show 0 < 2 * ε₀ by positivity))),
        hmem_compl, self_mem_nhdsWithin] with ζ hζb hζ_dom hζHK
      -- On this neighborhood, `Ψ_ext u = Ψ_r u = mapOut K_r ζ`!
      have hu_H : QuantumZipper.fwdMap Q.toDrive.realDriver (τ_r : ℝ) (Φ_loc (rotMobiusHToDisk D (pythUnit u_dir) ζ)) ∈ H :=
        QuantumZipper.FwdHolo.mapsTo_fwdMap (hW.comp continuous_real_toNNReal) τ_r.coe_nonneg hζ_dom
      simp only [Function.comp_apply]
      rw [hΨe_eq ⟨hζb, hu_H⟩]
      dsimp only [Ψ_r]
      rw [QuantumZipper.RS.fwdMapInv_fwdMap (hW.comp continuous_real_toNNReal) (by simpa using h0) τ_r.coe_nonneg hζ_dom,
        hΦ_right (hD_U (Metric.ball_subset_closedBall (rotMobiusHToDisk_mapsTo_ball hDv (norm_pythUnit u_dir) hζHK.1))),
        rotMobiusDiskToH_rotMobiusHToDisk hDv (norm_pythUnit u_dir) hζHK.1]
    have hxtip_eq : localRec_xTip Ψ j_tmp w = (Ψ_ext 0).re :=
      localRec_xTip_eq_of_tendsto Ψ j_tmp hprec htRec_eq hmem_cl hlim_re
    exact Complex.ext hxtip_eq.symm hre0
  -- Apply Koebe scale sandwich (`exists_rat_koebe_scale_sandwich`)!
  obtain ⟨q_scale, hqscale_pos, hK_cov, hK_grow⟩ :=
    exists_rat_koebe_scale_sandwich hε₀ hΨe_diff hΨe_inj
  let j₀ : LocalRecSpec p := ⟨D, hDv, hD_U.trans hU_sub, u_dir, q_inc, hqinc_01, q_scale, hqscale_pos, 0⟩
  have hF_j0 : ∀ z ∈ halfDisk 4, localRec_F Ψ j₀ w z ∈ Metric.ball z_t ρ_safe := fun z hz => by
    have hpt_ball : (q_scale : ℂ) * z + (localRec_xTip Ψ j₀ w : ℂ) ∈ Metric.ball (Ψ_ext 0) (4 * (q_scale : ℝ)) := by
      rw [Metric.mem_ball, dist_eq_norm, show localRec_xTip Ψ j₀ w = localRec_xTip Ψ j_tmp w from rfl, ← hΨe0_eq]
      simp only [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hqscale_pos.le]
      have hz4 : ‖z‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
      nlinarith
    obtain ⟨u, hu_eps, hu_eq⟩ := hK_cov hpt_ball
    have hu_H : u ∈ H := by
      by_contra hnotH
      have him_le : u.im ≤ 0 := not_lt.1 hnotH
      rcases him_le.eq_or_lt with h0' | hneg
      · have := hΨe_real u (Metric.ball_subset_ball (by linarith) hu_eps) h0'
        rw [hu_eq] at this
        have hpos : 0 < ((q_scale : ℂ) * z + (localRec_xTip Ψ j₀ w : ℂ)).im := by
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_pos hqscale_pos hz.1
        linarith
      · have hneg_im : (Ψ_ext u).im < 0 := hΨe_neg u (Metric.ball_subset_ball (by linarith) hu_eps) hneg
        rw [hu_eq] at hneg_im
        have hpos : 0 < ((q_scale : ℂ) * z + (localRec_xTip Ψ j₀ w : ℂ)).im := by
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          exact mul_pos hqscale_pos hz.1
        linarith
    have hu_2 : u ∈ Metric.ball (0 : ℂ) (2 * ε₀) ∩ H := ⟨Metric.ball_subset_ball (by linarith) hu_eps, hu_H⟩
    have hζ_eq : localRec_ζInv Ψ j₀ w z = rotMobiusDiskToH D (pythUnit u_dir) (Φ_inv (Q.unzip τ_r u)) := by
      have hconf := localRec_F_conformal_of_preconnected Ψ j₀ hprec
      have h1 := (hconf.2.1 z hz.1).2
      have h2 : ConformalImage.mapOut K_r (rotMobiusDiskToH D (pythUnit u_dir) (Φ_inv (Q.unzip τ_r u))) =
          (q_scale : ℂ) * z + (localRec_xTip Ψ j₀ w : ℂ) := by
        change Ψ_r u = _; rw [← hΨe_eq hu_2]; exact hu_eq
      exact (ConformalImage.isMapOut_mapOut hK_hp).1.2.injOn (hconf.2.1 z hz.1).1 (hΨr_maps_D u ⟨hu_H, hu_2.1⟩).2 (h1.trans h2.symm)
    have hF_eq : localRec_F Ψ j₀ w z = Φ_inv (Q.unzip τ_r u) := by
      unfold localRec_F; rw [hζ_eq]
      exact rotMobiusHToDisk_rotMobiusDiskToH hDv (norm_pythUnit u_dir) (hΨr_not_pre u ⟨hu_H, hu_2.1⟩).2.1
    rw [hF_eq]; exact (hΨr_not_pre u ⟨hu_H, hu_2.1⟩).1
  -- Construct the single continuous extension `F_ext_loc z := Φ_inv (F_r (Ψ_inv (q_scale * z + Ψ_ext 0)))` on `closure (halfDisk 2)`:
  let Ψ_inv : ℂ → ℂ := Function.invFunOn Ψ_ext (Metric.ball (0 : ℂ) (2 * ε₀))
  have hΨinv_left : ∀ u ∈ Metric.ball (0 : ℂ) (2 * ε₀), Ψ_inv (Ψ_ext u) = u := fun u hu =>
    hΨe_inj (Function.invFunOn_mem ⟨u, hu, rfl⟩) hu (Function.invFunOn_eq ⟨u, hu, rfl⟩)
  have hΨinv_right : ∀ v ∈ Metric.ball (Ψ_ext 0) (4 * (q_scale : ℝ)),
      Ψ_inv v ∈ Metric.ball (0 : ℂ) ε₀ ∧ Ψ_ext (Ψ_inv v) = v := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := hK_cov hv
    rw [hΨinv_left u (Metric.ball_subset_ball (by linarith) hu)]
    exact ⟨hu, rfl⟩
  have hΨinv_cont : ContinuousOn Ψ_inv (Metric.closedBall (Ψ_ext 0) (2 * (q_scale : ℝ))) := by
    have hK_cb : IsCompact (Metric.closedBall (0 : ℂ) ε₀) := isCompact_closedBall _ _
    haveI : CompactSpace (Metric.closedBall (0 : ℂ) ε₀) := isCompact_iff_compactSpace.1 hK_cb
    have hsub_2 : Metric.closedBall (0 : ℂ) ε₀ ⊆ Metric.ball (0 : ℂ) (2 * ε₀) := Metric.closedBall_subset_ball (by linarith)
    let eΨ : Metric.closedBall (0 : ℂ) ε₀ ≃ₜ Ψ_ext '' Metric.closedBall (0 : ℂ) ε₀ :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective (fun z : Metric.closedBall (0 : ℂ) ε₀ => (⟨Ψ_ext z.1, ⟨z.1, z.2, rfl⟩⟩ : Ψ_ext '' Metric.closedBall (0 : ℂ) ε₀))
          ⟨fun a b h => Subtype.ext (hΨe_inj (hsub_2 a.2) (hsub_2 b.2) (congrArg Subtype.val h)),
           fun ⟨_, z, hz, rfl⟩ => ⟨⟨z, hz⟩, rfl⟩⟩)
        ((continuousOn_iff_continuous_domRestrict.1 (hΨe_diff.continuousOn.mono hsub_2)).codRestrict _)
    have hsub_im : Metric.closedBall (Ψ_ext 0) (2 * (q_scale : ℝ)) ⊆ Ψ_ext '' Metric.closedBall (0 : ℂ) ε₀ := fun v hv => by
      obtain ⟨u, hu, rfl⟩ := hK_cov (Metric.closedBall_subset_ball (by linarith) hv)
      exact ⟨u, Metric.ball_subset_closedBall hu, rfl⟩
    have hcont_sub : ContinuousOn (fun v => if h : v ∈ Ψ_ext '' Metric.closedBall (0 : ℂ) ε₀ then (eΨ.symm ⟨v, h⟩).1 else 0)
        (Metric.closedBall (Ψ_ext 0) (2 * (q_scale : ℝ))) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous (fun v : Metric.closedBall (Ψ_ext 0) (2 * (q_scale : ℝ)) => (eΨ.symm ⟨v.1, hsub_im v.2⟩).1) :=
        continuous_subtype_val.comp (eΨ.symm.continuous.comp (continuous_subtype_val.codRestrict fun v => hsub_im v.2))
      exact h1.congr fun v => (dif_pos (hsub_im v.2)).symm
    refine hcont_sub.congr fun v hv => ?_
    rw [dif_pos (hsub_im hv)]
    obtain ⟨u, hu, rfl⟩ := hsub_im hv
    rw [hΨinv_left u (hsub_2 hu)]
    change u = (eΨ.symm (eΨ ⟨u, hu⟩)).1; rw [eΨ.symm_apply_apply]
  let F_ext_loc : ℂ → ℂ := fun z => Φ_inv (F_r (Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0)))
  have hFext_aff_maps : MapsTo (fun z : ℂ => (q_scale : ℂ) * z + Ψ_ext 0)
      (closure (halfDisk 2)) (Metric.closedBall (Ψ_ext 0) (2 * (q_scale : ℝ))) := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hqscale_pos.le]
    have hz2 : ‖z‖ ≤ 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        closure_minimal (inter_subset_right.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall hz
    nlinarith
  have hΨinv_Hbar : ∀ z ∈ closure (halfDisk 2), Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0) ∈ Hbar := fun z hz => by
    have hz_bar : 0 ≤ z.im := closure_minimal (fun u hu => (show (0 : ℝ) < u.im from hu.1).le)
      (isClosed_le continuous_const Complex.continuous_im) hz
    have hv_ball : (q_scale : ℂ) * z + Ψ_ext 0 ∈ Metric.ball (Ψ_ext 0) (4 * (q_scale : ℝ)) :=
      Metric.closedBall_subset_ball (by linarith) (hFext_aff_maps hz)
    have h1 := hΨinv_right _ hv_ball
    change 0 ≤ (Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0)).im
    by_contra hneg; push_neg at hneg
    have hlt := hΨe_neg _ (Metric.ball_subset_ball (by linarith) h1.1) hneg
    rw [h1.2] at hlt
    have hre0 : (Ψ_ext 0).im = 0 := hΨe_real 0 (Metric.mem_ball_self (by positivity)) rfl
    have hge : 0 ≤ ((q_scale : ℂ) * z + Ψ_ext 0).im := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hre0]
      exact mul_nonneg hqscale_pos.le hz_bar
    linarith
  have hFext_eq : EqOn F_ext_loc (localRec_F Ψ j₀ w) (halfDisk 2) := fun z hz => by
    have hv_ball : (q_scale : ℂ) * z + Ψ_ext 0 ∈ Metric.ball (Ψ_ext 0) (4 * (q_scale : ℝ)) :=
      Metric.closedBall_subset_ball (by linarith) (hFext_aff_maps (subset_closure hz))
    have h1 := hΨinv_right _ hv_ball
    have hu_H : Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0) ∈ H := by
      have him_ge : 0 ≤ (Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0)).im := hΨinv_Hbar z (subset_closure hz)
      rcases him_ge.eq_or_lt with h0' | hpos
      · have := hΨe_real _ (Metric.ball_subset_ball (by linarith) h1.1) h0'.symm
        rw [h1.2] at this
        have hre0 : (Ψ_ext 0).im = 0 := hΨe_real 0 (Metric.mem_ball_self (by positivity)) rfl
        have hpos' : 0 < ((q_scale : ℂ) * z + Ψ_ext 0).im := by
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hre0]
          exact mul_pos hqscale_pos hz.1
        linarith
      · exact hpos
    have hconf := localRec_F_conformal_of_preconnected Ψ j₀ hprec
    have hζ_eq : localRec_ζInv Ψ j₀ w z = rotMobiusDiskToH D (pythUnit u_dir) (Φ_inv (Q.unzip τ_r (Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0)))) := by
      have h2 : ConformalImage.mapOut K_r (rotMobiusDiskToH D (pythUnit u_dir) (Φ_inv (Q.unzip τ_r (Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0))))) =
          (q_scale : ℂ) * z + (localRec_xTip Ψ j₀ w : ℂ) := by
        change Ψ_r (Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0)) = _
        rw [← hΨe_eq ⟨Metric.ball_subset_ball (by linarith) h1.1, hu_H⟩, h1.2, hΨe0_eq]; rfl
      exact (ConformalImage.isMapOut_mapOut hK_hp).1.2.injOn (hconf.2.1 z hz.1).1
        (hΨr_maps_D _ ⟨hu_H, Metric.ball_subset_ball (by linarith) h1.1⟩).2 ((hconf.2.1 z hz.1).2.trans h2.symm)
    change Φ_inv (F_r (Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0))) = localRec_F Ψ j₀ w z
    rw [hFr_eq hu_H]; unfold localRec_F; rw [hζ_eq]
    exact (rotMobiusHToDisk_rotMobiusDiskToH hDv (norm_pythUnit u_dir)
      (hΨr_not_pre _ ⟨hu_H, Metric.ball_subset_ball (by linarith) h1.1⟩).2.1).symm
  have hFext_cont : ContinuousOn F_ext_loc (closure (halfDisk 2)) := by
    have h1 : ContinuousOn (fun z => Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0)) (closure (halfDisk 2)) :=
      hΨinv_cont.comp ((continuous_const.mul continuous_id).add continuous_const).continuousOn hFext_aff_maps
    have h2 : ContinuousOn (fun z => F_r (Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0))) (closure (halfDisk 2)) :=
      hFr_c.comp h1 hΨinv_Hbar
    refine hΦi_cont.comp h2 fun z hz => ?_
    have hz_ball : Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0) ∈ Metric.ball (0 : ℂ) (2 * ε₀) :=
      Metric.ball_subset_ball (by linarith) (hΨinv_right _ (Metric.closedBall_subset_ball (by linarith) (hFext_aff_maps hz))).1
    have hcl_fr : F_r (Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0)) ∈ Metric.closedBall (Q.η τ_t) r_U_eff := by
      haveI : (𝓝[H] (Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0))).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.1 (InteractingSLE.closure_H.symm ▸ hΨinv_Hbar z hz)
      refine Metric.isClosed_closedBall.mem_of_tendsto ((hFr_c _ (hΨinv_Hbar z hz)).mono QuantumZipper.H_subset_Hbar) ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz_ball), self_mem_nhdsWithin] with u hub huH
      rw [hFr_eq huH]; exact Metric.ball_subset_closedBall (hunz_maps ⟨huH, hub⟩)
    exact hrV0_sub (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hcl_fr).trans_lt
      (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrV0))))
  -- Note `F_r (Q_sh.η v) = Q.η (τ_r + v)` for ALL `v ≥ 0` via `N6_3.ext_unzip` + `N4_6PathTip.tip_eq_before`!
  let Q_sh := Q.restarted τ_r
  have hgr_sh : Q_sh.generated := N4_6RestartGen.restarted_generated hga hW h0 (by simp [hl])
  have hWsh : Continuous Q_sh.W := (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have h0sh : Q_sh.W 0 = 0 := by simp [Q_sh, Stage.restarted]
  have hlsh : Q_sh.life = ⊤ := by simp [Q_sh, Stage.restarted, hl]
  have hFr_zip : ∀ z ∈ Hbar, Q.zipChart τ_r (pt z) = pt (F_r z) := fun z hz => by
    obtain ⟨f, hf_c, hf_H⟩ := N6_3.ext_unzip hW h0 hga hl (zero_le.trans_lt hτr_ge_lo)
    have hzc : ContinuousOn (Q.zipChart τ_r) (closure half) ∧ ∀ u ∈ H, Q.zipChart τ_r (pt u) = pt (Q.unzip τ_r u) :=
      Classical.epsilon_spec ⟨f, hf_c, hf_H⟩
    have h1 : ContinuousOn (fun u => Q.zipChart τ_r (pt u)) Hbar :=
      hzc.1.comp OnePoint.continuous_coe.continuousOn fun u hu =>
        image_closure_subset_closure_image OnePoint.continuous_coe ⟨u, InteractingSLE.closure_H.symm ▸ hu, rfl⟩
    have h2 : ContinuousOn (fun u => pt (F_r u)) Hbar := OnePoint.continuous_coe.comp_continuousOn hFr_c
    have heq_H : EqOn (fun u => Q.zipChart τ_r (pt u)) (fun u => pt (F_r u)) H := fun u hu => by
      rw [hzc.2 u hu, hFr_eq hu]
    exact heq_H.closure_of_continuousOn h1 h2 (InteractingSLE.closure_H.symm ▸ hz)
  have hFr_Qsh : ∀ v : ℝ≥0, F_r (Q_sh.η v) = Q.η (τ_r + v) := fun v => by
    have htip := N4_6PathTip.tip_eq_before hga hgr_sh hW hWsh h0 h0sh (zero_le.trans_lt hτr_ge_lo)
      (by simp [Q_sh, Stage.restarted, hl]) (fun s _ => rfl) (by simp [hlsh] : (v : ℝ≥0∞) < Q_sh.life)
    have hbar : Q_sh.η v ∈ Hbar := N4_6PathTip.eta_mem_Hbar hgr_sh v
    rw [hFr_zip _ hbar] at htip
    exact OnePoint.coe_injective htip
  -- Verify `t_r ≤ t_t < localRec_tFin Ψ j₀ w < 1` and `a.pos s_t ∈ localRec_Fext '' (ofReal '' Ioo (-1) 1)` via `F_ext_loc` + `localRec_invExt_eq_of_unique_preimage`!
  have htFin_bounds : t_t < localRec_tFin Ψ j₀ w ∧ localRec_tFin Ψ j₀ w < 1 := by
    obtain ⟨τ_hi, hτhi_gt, hτhi_eq⟩ := hb_fut_eq
    have hmem_of_Qsh : ∀ {v : ℝ≥0} {u_pt : ℝ}, u_pt ∈ Icc t_r 1 →
        b.pos u_pt = Φ_inv (Q.η (τ_r + v)) →
        ‖Q_sh.η v‖ < koebeSmallRatio * ε₀ →
        (∀ z ∈ closure (halfDisk 2), F_ext_loc z = b.pos u_pt → z = (Ψ_ext (Q_sh.η v) - Ψ_ext 0) / (q_scale : ℂ)) →
        ‖localRec_invExt Ψ j₀ w (b.pos u_pt)‖ < 1 ∧ dist (b.pos u_pt) D.center < (D.rad : ℝ) := by
      intro v u_pt _ hbu hζ_sm huniq
      have hψ_in : Ψ_ext (Q_sh.η v) ∈ Metric.ball (Ψ_ext 0) (q_scale : ℝ) :=
        hK_grow ⟨Q_sh.η v, Metric.mem_ball.2 (by rw [dist_zero_right]; exact hζ_sm), rfl⟩
      let w_u : ℂ := (Ψ_ext (Q_sh.η v) - Ψ_ext 0) / (q_scale : ℂ)
      have hwu_norm : ‖w_u‖ < 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hqscale_pos.le, div_lt_one hqscale_pos]
        simpa [Metric.mem_ball, dist_eq_norm] using hψ_in
      have hwu_cl : w_u ∈ closure (halfDisk 2) := by
        have hbar : Q_sh.η v ∈ Hbar := N4_6PathTip.eta_mem_Hbar hgr_sh v
        have him_ge : 0 ≤ w_u.im := by
          have hre0 : (Ψ_ext 0).im = 0 := hΨe_real 0 (Metric.mem_ball_self (by positivity)) rfl
          have hψ_im : 0 ≤ (Ψ_ext (Q_sh.η v)).im := by
            rcases (show 0 ≤ (Q_sh.η v).im from hbar).eq_or_lt with h0' | hpos
            · rw [hΨe_real _ (Metric.mem_ball.2 (by rw [dist_zero_right]; linarith [koebeSmallRatio_le_half, hε₀])) h0'.symm]
            · exact (hΨr_im _ ⟨Metric.mem_ball.2 (by rw [dist_zero_right]; linarith [koebeSmallRatio_le_half, hε₀]), hpos⟩).le |>
                fun h => by rwa [← hΨe_eq ⟨Metric.mem_ball.2 (by rw [dist_zero_right]; linarith [koebeSmallRatio_le_half, hε₀]), hpos⟩] at h
          simp only [w_u, Complex.div_ofReal_im, Complex.sub_im, hre0, sub_zero]
          exact div_nonneg hψ_im hqscale_pos.le
        rw [Metric.mem_closure_iff]; intro ε hε
        refine ⟨w_u + ((min (ε / 2) (1 / 2) : ℝ) : ℂ) * Complex.I, ⟨?_, Metric.mem_ball.2 ?_⟩, ?_⟩
        · change 0 < _; simp; linarith [lt_min (half_pos hε) (by norm_num : (0 : ℝ) < 1 / 2)]
        · rw [dist_zero_right]
          calc ‖w_u + ((min (ε / 2) (1 / 2) : ℝ) : ℂ) * Complex.I‖
              ≤ ‖w_u‖ + ‖((min (ε / 2) (1 / 2) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
            _ < 1 + 1 / 2 := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
                Real.norm_of_nonneg (le_min (half_pos hε).le (by norm_num))]
              linarith [min_le_right (ε / 2) (1 / 2)]
            _ < 2 := by norm_num
        · rw [dist_eq_norm, show w_u - (w_u + ((min (ε / 2) (1 / 2) : ℝ) : ℂ) * Complex.I) =
            -((min (ε / 2) (1 / 2) : ℝ) : ℂ) * Complex.I by ring, norm_neg, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (le_min (half_pos hε).le (by norm_num))]
          linarith [min_le_left (ε / 2) (1 / 2)]
      have hFwu : F_ext_loc w_u = b.pos u_pt := by
        have haff : (q_scale : ℂ) * w_u + Ψ_ext 0 = Ψ_ext (Q_sh.η v) := by
          simp only [w_u]; field_simp [Complex.ofReal_ne_zero.2 hqscale_pos.ne']; ring
        change Φ_inv (F_r (Ψ_inv ((q_scale : ℂ) * w_u + Ψ_ext 0))) = b.pos u_pt
        rw [haff, hΨinv_left _ (Metric.mem_ball.2 (by rw [dist_zero_right]; linarith [koebeSmallRatio_le_half, hε₀])),
          hFr_Qsh v, ← hbu]
      have hinv_wu : localRec_invExt Ψ j₀ w (b.pos u_pt) = w_u :=
        localRec_invExt_eq_of_unique_preimage Ψ j₀ w hFext_cont hFext_eq hwu_cl hFwu huniq
      have hb_D : dist (b.pos u_pt) D.center < (D.rad : ℝ) := by
        have h1 : b.pos u_pt ∈ Metric.closedBall z_t ρ_safe := by
          haveI : (𝓝[halfDisk 2] w_u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hwu_cl
          have hlim : Tendsto (localRec_F Ψ j₀ w) (𝓝[halfDisk 2] w_u) (𝓝 (b.pos u_pt)) :=
            ((hFext_cont w_u hwu_cl).mono subset_closure).congr' (self_mem_nhdsWithin.mono fun z hz => hFext_eq hz) |>.trans (by rw [hFwu])
          exact Metric.isClosed_closedBall.mem_of_tendsto hlim
            (self_mem_nhdsWithin.mono fun z hz => Metric.ball_subset_closedBall (hF_j0 z ⟨hz.1, Metric.ball_subset_ball (by norm_num) hz.2⟩))
        have htri := dist_triangle (b.pos u_pt) z_t D.center
        have : ρ_safe ≤ (D.rad : ℝ) / 4 := min_le_left _ _
        linarith [Metric.mem_closedBall.1 h1, hz_Dhalf]
      exact ⟨hinv_wu.symm ▸ hwu_norm, hb_D⟩
    have huniq_Qsh : ∀ {v : ℝ≥0} {u_pt : ℝ}, b.pos u_pt = Φ_inv (Q.η (τ_r + v)) →
        ‖Q_sh.η v‖ < koebeSmallRatio * ε₀ →
        ∀ z ∈ closure (halfDisk 2), F_ext_loc z = b.pos u_pt → z = (Ψ_ext (Q_sh.η v) - Ψ_ext 0) / (q_scale : ℂ) := by
      intro v u_pt hbu hζ_sm z hz hFz
      have hz_inv_b := (hΨinv_right _ (Metric.closedBall_subset_ball (by linarith) (hFext_aff_maps hz))).1
      have hFrz_V : F_r (Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0)) ∈ V_loc := by
        haveI : (𝓝[H] (Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0))).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.1 (InteractingSLE.closure_H.symm ▸ hΨinv_Hbar z hz)
        have hcl_fr : F_r (Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0)) ∈ Metric.closedBall (Q.η τ_t) r_U_eff := by
          refine Metric.isClosed_closedBall.mem_of_tendsto ((hFr_c _ (hΨinv_Hbar z hz)).mono QuantumZipper.H_subset_Hbar) ?_
          filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hz_inv_b)),
            self_mem_nhdsWithin] with u hub huH
          rw [hFr_eq huH]; exact Metric.ball_subset_closedBall (hunz_maps ⟨huH, hub⟩)
        exact hrV0_sub (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hcl_fr).trans_lt
          (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrV0))))
      have hQrv_V : Q.η (τ_r + v) ∈ V_loc := by
        rw [← hFr_Qsh v]
        haveI : (𝓝[H] (Q_sh.η v)).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.1 (InteractingSLE.closure_H.symm ▸ N4_6PathTip.eta_mem_Hbar hgr_sh v)
        have hcl_fr : F_r (Q_sh.η v) ∈ Metric.closedBall (Q.η τ_t) r_U_eff := by
          refine Metric.isClosed_closedBall.mem_of_tendsto ((hFr_c _ (N4_6PathTip.eta_mem_Hbar hgr_sh v)).mono QuantumZipper.H_subset_Hbar) ?_
          filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 (by rw [dist_zero_right]; linarith [koebeSmallRatio_le_half, hε₀]))),
            self_mem_nhdsWithin] with u hub huH
          rw [hFr_eq huH]; exact Metric.ball_subset_closedBall (hunz_maps ⟨huH, hub⟩)
        exact hrV0_sub (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hcl_fr).trans_lt
          (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrV0))))
      have hFr_eq_pt : F_r (Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0)) = F_r (Q_sh.η v) := by
        rw [hFr_Qsh v]; exact hΦi_inj hFrz_V hQrv_V (hFz.trans hbu)
      have hu_eq : Ψ_inv ((q_scale : ℂ) * z + Ψ_ext 0) = Q_sh.η v :=
        hFr_uniq_post v (hΨinv_Hbar z hz) hFr_eq_pt
      have haff : (q_scale : ℂ) * z + Ψ_ext 0 = Ψ_ext (Q_sh.η v) := by
        rw [← hu_eq, (hΨinv_right _ (Metric.closedBall_subset_ball (by linarith) (hFext_aff_maps hz))).2]
      apply eq_div_of_mul_eq (Complex.ofReal_ne_zero.2 hqscale_pos.ne')
      linear_combination haff
    -- For every `u ∈ Icc t_r t_t` AND every `u ∈ Icc t_t t_fut` (for a small future time `t_fut > t_t` from `hb_fut_eq`),
    -- `‖localRec_invExt (b.pos u)‖ < 1` and `dist (b.pos u) D.center < D.rad`, immediately giving `t_t < localRec_tFin`!
    constructor
    · -- Continuity of `Q_sh.η` at `h_dt.toNNReal` + `hb_fut_eq` gives `δ_fut > 0` with `∀ u ∈ Icc t_r (t_t + δ_fut), ∃ v, ...`:
      obtain ⟨δ_q, hδq, hδq_sub⟩ := Metric.continuousAt_iff.1 (hgr_sh.1.1.continuousAt (x := h_dt.toNNReal))
        (koebeSmallRatio * ε₀ - ‖Q_sh.η h_dt.toNNReal‖) (sub_pos.2 hηsh_norm_strict)
      let τ_fut := min τ_hi (τ_t + (δ_q / 2).toNNReal)
      have hτfut_gt : τ_t < τ_fut := lt_min hτhi_gt (lt_add_of_pos_right _ (Real.toNNReal_pos.2 (half_pos hδq)))
      have hfut_mem := hτhi_eq τ_fut ⟨hτfut_gt.le, min_le_left _ _⟩
      obtain ⟨t_fut, htfut_in, htfut_eq⟩ := hfut_mem.2
      have htfut_gt : t_t < t_fut := lt_of_le_of_ne htfut_in.1 fun heq => by
        have h1 : Q.η τ_t = Q.η τ_fut := hΦi_inj hQ_V hfut_mem.1 (by rw [hΦi_z, heq, htfut_eq])
        exact hτfut_gt.ne (hQ_s.1 (by simp [hl]) (by simp [hl]) h1)
      refine lt_of_lt_of_le htfut_gt (le_csInf (insert_nonempty _ _) fun b' hb' => ?_)
      rcases hb' with rfl | ⟨q_b, _, rfl, _, q, hq1, hq2, hcond⟩
      · exact htfut_in.2.le
      · by_contra hlt; push_neg at hlt
        have hq_tr : t_r ≤ (q : ℝ) := htRec_eq ▸ hq1
        have hq_lt_fut : (q : ℝ) < t_fut := hq2.trans_lt hlt
        -- Find `v : ℝ≥0` with `b.pos q = Φ_inv (Q.η (τ_r + v))` and `‖Q_sh.η v‖ < koebeSmallRatio * ε₀`!
        obtain ⟨v, hbq_eq, hv_sm⟩ : ∃ v : ℝ≥0, b.pos q = Φ_inv (Q.η (τ_r + v)) ∧ ‖Q_sh.η v‖ < koebeSmallRatio * ε₀ := by
          by_cases hqt : (q : ℝ) ≤ t_t
          · have hq_lo : (q : ℝ) ∈ Icc t_lo t_t := ⟨htr_in.1.le.trans hq_tr, hqt⟩
            have hτq_ge : τ_r ≤ τ_of q := hτof_tr ▸ hτof_mono.monotoneOn ⟨htr_in.1.le, htr_in.2⟩ hq_lo hq_tr
            have hτq_le : τ_of q ≤ τ_t := hτof_t ▸ hτof_mono.monotoneOn hq_lo ⟨htlo_lt.le, le_rfl⟩ hqt
            let v_q : ℝ≥0 := ((τ_of q : ℝ) - (τ_r : ℝ)).toNNReal
            have hadd : τ_r + v_q = τ_of q := by
              ext; simp [v_q, Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 hτq_ge))]
            have hb1 := hb_loc_eq q hq_lo
            refine ⟨v_q, by rw [hadd, ← hb1.2, hΦ_right hb1.1], hQsh_small_Icc v_q (by
              simp only [v_q, h_dt]; exact Real.toNNReal_le_toNNReal (by linarith [NNReal.coe_le_coe.2 hτq_le]))⟩
          · push_neg at hqt
            obtain ⟨r_q, hrq_in, hrq_eq⟩ := hfut_bij_Icc q ⟨hqt.le, hq_lt_fut.le⟩
            let v_q : ℝ≥0 := ((r_q : ℝ) - (τ_r : ℝ)).toNNReal
            have hadd : τ_r + v_q = r_q := by
              ext; simp [v_q, Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 (hτr_le_t.trans hrq_in.1)))]
            have hd_v : dist v_q h_dt.toNNReal < δ_q := by
              rw [NNReal.dist_eq, Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 (hτr_le_t.trans hrq_in.1))),
                Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 hτr_le_t))]
              have hle : (r_q : ℝ) ≤ (τ_t : ℝ) + δ_q / 2 := by
                have h1 := hrq_in.2.trans (min_le_right _ _)
                have h2 := NNReal.coe_le_coe.2 h1
                simpa [Real.coe_toNNReal _ (half_pos hδq).le] using h2
              rw [show (r_q : ℝ) - (τ_r : ℝ) - ((τ_t : ℝ) - (τ_r : ℝ)) = (r_q : ℝ) - (τ_t : ℝ) by ring,
                abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hrq_in.1))]
              linarith
            have hnorm_lt : ‖Q_sh.η v_q‖ < koebeSmallRatio * ε₀ := by
              have h1 := hδq_sub hd_v; rw [dist_eq_norm] at h1
              calc ‖Q_sh.η v_q‖ ≤ ‖Q_sh.η h_dt.toNNReal‖ + ‖Q_sh.η v_q - Q_sh.η h_dt.toNNReal‖ := by
                    simpa using norm_le_norm_add_norm_sub' (Q_sh.η v_q) (Q_sh.η h_dt.toNNReal)
                _ < koebeSmallRatio * ε₀ := by linarith
            exact ⟨v_q, hadd.symm ▸ hrq_eq, hnorm_lt⟩
        have hok := hmem_of_Qsh ⟨hq_tr, hq_lt_fut.le.trans htfut_in.2.le⟩ hbq_eq hv_sm (huniq_Qsh hbq_eq hv_sm)
        rcases hcond with hn | hd
        · exact hok.1.not_ge hn
        · exact hok.2.not_ge hd
    · have hb1_out : (D.rad : ℝ) < dist (b.pos 1) D.center := lt_of_not_ge fun h => hU_no_ends.2.2.2 (hD_U h)
      obtain ⟨δ_1, hδ1, hδ1_sub⟩ := Metric.continuousWithinAt_iff.1 ((hpos_b_c 1 ⟨zero_le_one, le_rfl⟩).dist continuousWithinAt_const)
        ((dist (b.pos 1) D.center - (D.rad : ℝ)) / 2) (by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max t_r (1 - δ_1 / 2) < 1 from max_lt (htr_in.2.trans_lt htt.2) (by linarith))
      obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn hq2
      have hq_ge : (D.rad : ℝ) ≤ dist (b.pos q) D.center := by
        have hd := hδ1_sub ⟨(htlo_pos.trans htr_in.1).le.trans ((le_max_left _ _).trans hq1.le), hq2.le⟩
          (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hq2.le)]; linarith [le_max_right t_r (1 - δ_1 / 2)])
        rw [Real.dist_eq] at hd; linarith [(abs_lt.1 hd).1]
      exact (csInf_le ⟨localRec_tRec Ψ j₀ w, fun b' hb' => by
        rcases hb' with rfl | ⟨q', hq', rfl, _, _⟩; exact htRec_eq ▸ htr_in.2.trans htt.2.le; exact hq'.le⟩
        (mem_insert_of_mem _ ⟨q_b, htRec_eq ▸ ((le_max_left _ _).trans hq1.le).trans_lt hqb1, rfl, hqb2, q,
          htRec_eq ▸ (le_max_left _ _).trans hq1.le, hqb1.le, Or.inr hq_ge⟩)).trans_lt hqb2
  -- Step 7: Assemble all non-calibration conjuncts for `j₀`, pick `n : ℤ` via `hsector_cal`, and conclude `RecordCap.covers`!
  have hj0_geom : w ∈ {w' | (j₀.q_inc : ℝ) < localRec_tRec Ψ j₀ w' ∧ localRec_tRec Ψ j₀ w' < 1 ∧
      0 < localRec_sRec Ψ j₀ w' ∧ localRec_sRec Ψ j₀ w' < 1 ∧
      localRec_sRec Ψ j₀ w' < localRec_uEx Ψ j₀ w' ∧ localRec_uEx Ψ j₀ w' < 1 ∧
      localRec_tRec Ψ j₀ w' < localRec_tFin Ψ j₀ w' ∧ localRec_tFin Ψ j₀ w' < 1 ∧
      dist (value ((Ψ w').2.run (localRec_tRec Ψ j₀ w'))) j₀.D.center < (j₀.D.rad : ℝ) * 3 / 4 ∧
      (∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ localRec_uEx Ψ j₀ w' →
        (j₀.D.δ : ℝ) < dist (value ((Ψ w').1.run q)) (rotPole j₀.D (pythUnit j₀.u))) ∧
      (∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ localRec_tRec Ψ j₀ w' →
        (j₀.D.δ : ℝ) < dist (value ((Ψ w').2.run q)) (rotPole j₀.D (pythUnit j₀.u))) ∧
      IsPreconnected (localRec_Kpre Ψ j₀ w' ∪ Restart.lowerHalf) ∧
      (∀ idx : ℕ, denseHPt idx ∈ halfDisk 4 →
        dist (localRec_F Ψ j₀ w' (denseHPt idx)) j₀.D.center < (j₀.D.rad : ℝ) * 7 / 8) ∧
      (∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ 1 → (Ψ w').1.run q ≠ pole ∧ (Ψ w').2.run q ≠ pole) ∧
      (∃ m : ℕ, ∀ idx : ℕ, denseHPt idx ∈ halfDisk 4 → ∀ q : ℚ,
        localRec_uEx Ψ j₀ w' ≤ (q : ℝ) → (q : ℝ) ≤ 1 →
        1 / ((m : ℝ) + 1) < dist (localRec_F Ψ j₀ w' (denseHPt idx)) (value ((Ψ w').1.run q)))} := by
    refine ⟨htRec_eq ▸ hqinc_hi, htRec_eq ▸ htr_in.2.trans_lt htt.2,
      hsRec_eq ▸ hsr_01.1, hsRec_eq ▸ hsr_01.2,
      hsRec_eq ▸ (hsr_le_st.trans_lt hst_lt_uext).trans_le huEx_bounds.1, huEx_bounds.2,
      htRec_eq ▸ htr_in.2.trans_lt htFin_bounds.1, htFin_bounds.2, ?_, ?_, ?_, hprec, ?_, ?_, ?_⟩
    · rw [htRec_eq]
      have h1 := Metric.mem_ball.1 (hδη3_sub (by
        rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 hτr_le_t))]
        have h2 : ((τ_t : ℝ) - δ_η3 / 2).toNNReal < τ_r := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hτr_in.1
        have h3 := NNReal.coe_lt_coe.2 h2
        by_cases h : (0 : ℝ) ≤ (τ_t : ℝ) - δ_η3 / 2
        · rw [Real.coe_toNNReal _ h] at h3; linarith
        · linarith [τ_r.coe_nonneg]))
      have hbt_eq : b.pos t_r = Φ_inv (Q.η τ_r) := by
        have h2 := hb_loc_eq t_r ⟨htr_in.1.le, htr_in.2⟩; rw [← hτof_tr, ← h2.2, hΦ_right h2.1]
      have hd_z : dist (b.pos t_r) z_t < ρ_safe := by
        rw [hbt_eq, ← hΦi_z]
        exact (hδΦ2_sub (hrV0_sub (Metric.mem_ball.2 (h1.trans_le (min_le_left _ _)))) (h1.trans_le (min_le_right _ _))).trans_le (min_le_right _ _)
      have htri := dist_triangle (b.pos t_r) z_t D.center
      have : ρ_safe ≤ (D.rad : ℝ) / 4 := min_le_left _ _
      linarith [hz_Dhalf]
    · intro q hq0 hqu; exact hD_miss _ (Or.inl ⟨q, ⟨hq0, hqu.trans huEx_bounds.2.le⟩, rfl⟩)
    · intro q hq0 hqt; exact hD_miss _ (Or.inr ⟨q, ⟨hq0, hqt.trans (htRec_eq ▸ htr_in.2)⟩, rfl⟩)
    · intro idx hidx
      have htri := dist_triangle (localRec_F Ψ j₀ w (denseHPt idx)) z_t D.center
      have h1 : dist (localRec_F Ψ j₀ w (denseHPt idx)) z_t < (D.rad : ℝ) / 4 :=
        (Metric.mem_ball.1 (hF_j0 _ hidx)).trans_le (min_le_left _ _)
      linarith [hz_Dhalf, hDv.1]
    · intro q hq0 hq1; exact ⟨ha_fin q ⟨hq0, hq1⟩, hb_fin q ⟨hq0, hq1⟩⟩
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < δ_tail / 2 from half_pos hδtail)
      refine ⟨m, fun idx hidx q hqu hq1 => hm.trans_le ?_⟩
      have h1 : δ_tail ≤ dist (a.pos q) z_t := le_of_not_gt fun hlt =>
        hδtail_sub (Metric.mem_ball.2 hlt) ⟨q, ⟨huEx_bounds.1.trans hqu, hq1⟩, rfl⟩
      have h2 : dist (localRec_F Ψ j₀ w (denseHPt idx)) z_t < δ_tail / 2 :=
        (Metric.mem_ball.1 (hF_j0 _ hidx)).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have htri := dist_triangle (a.pos q) (localRec_F Ψ j₀ w (denseHPt idx)) z_t
      rw [dist_comm (a.pos q) (localRec_F Ψ j₀ w (denseHPt idx))] at htri
      linarith
  obtain ⟨n_cal, hcal⟩ := hsector_cal j₀ hj0_geom
  let j := j₀.withNCal n_cal
  refine ⟨j, ⟨hj0_geom.1, hj0_geom.2.1, hj0_geom.2.2.1, hj0_geom.2.2.2.1,
      hj0_geom.2.2.2.2.1, hj0_geom.2.2.2.2.2.1, hj0_geom.2.2.2.2.2.2.1, hj0_geom.2.2.2.2.2.2.2.1,
      hj0_geom.2.2.2.2.2.2.2.2.1, hj0_geom.2.2.2.2.2.2.2.2.2.1, hj0_geom.2.2.2.2.2.2.2.2.2.2.1,
      hj0_geom.2.2.2.2.2.2.2.2.2.2.2.1, hj0_geom.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hj0_geom.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hcal, hj0_geom.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, ?_⟩
  -- Prove `(localRec_Robs Ψ j w).covers a b s_t t_t`:
  refine ⟨hsRec_eq ▸ hsr_le_st, ⟨htRec_eq ▸ htr_in.2, htFin_bounds.1⟩, hcont_eq, ?_⟩
  let Q_sh := Q.restarted τ_r
  let x_t : ℝ := ((Ψ_ext (Q_sh.η h_dt.toNNReal) - Ψ_ext 0) / (q_scale : ℂ)).re
  have hxt_in : x_t ∈ Ioo (-1 : ℝ) 1 := by
    have hnorm : ‖(Ψ_ext (Q_sh.η h_dt.toNNReal) - Ψ_ext 0) / (q_scale : ℂ)‖ < 1 := by
      have hψ_in : Ψ_ext (Q_sh.η h_dt.toNNReal) ∈ Metric.ball (Ψ_ext 0) (q_scale : ℝ) :=
        hK_grow ⟨Q_sh.η h_dt.toNNReal, Metric.mem_ball.2 (by
          rw [dist_zero_right]
          rcases eq_or_lt_of_le (sub_nonneg.2 (NNReal.coe_le_coe.2 hτr_le_t)) with h0' | hpos
          · have hdt0 : h_dt.toNNReal = 0 := by simp [h_dt, ← h0']
            have hgr := N4_6RestartGen.restarted_generated hga hW h0 (by simp [hl])
            have h0_η : Q_sh.η 0 = 0 := by have := hgr.1.2.1; simp [Q_sh, Stage.restarted] at this; exact this
            rw [hdt0, h0_η, norm_zero]; exact mul_pos koebeSmallRatio_pos hε₀
          · exact hhull_small_strict (Q_sh.η h_dt.toNNReal) (by
              have hgr := N4_6RestartGen.restarted_generated hga hW h0 (by simp [hl])
              have hWsh : Continuous Q_sh.W := (hW.comp (continuous_const.add continuous_id)).sub continuous_const
              have h0sh : Q_sh.W 0 = 0 := by simp [Q_sh, Stage.restarted]
              have hlsh : Q_sh.life = ⊤ := by simp [Q_sh, Stage.restarted, hl]
              have hfh1 : QuantumZipper.fwdHull A_sh h_dt = Restart.fillH (Q_sh.track h_dt.toNNReal) := by
                have := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hgr.1 (by simp [hlsh])
                simpa [Q_sh, Stage.restarted, Stage.toDrive, Drive.realDriver, A_sh, h_dt, Real.coe_toNNReal _ hpos.le] using this
              rw [hfh1]; exact N4_6PathTip.eta_mem_closure_fillH hgr hWsh h0sh (by simp [hlsh]) (Real.toNNReal_pos.2 hpos))), rfl⟩
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hqscale_pos.le, div_lt_one hqscale_pos]
      simpa [Metric.mem_ball, dist_eq_norm] using hψ_in
    exact abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hnorm)
  refine ⟨(x_t : ℂ), ⟨x_t, hxt_in, rfl⟩, ?_⟩
  have hFext_xt : localRec_Fext Ψ j w (x_t : ℂ) = b.pos t_t := by
    have hnotH : (x_t : ℂ) ∉ H := by simp [H]
    unfold localRec_Fext; rw [if_neg hnotH]
    have hxt_cl : (x_t : ℂ) ∈ closure (halfDisk 2) := by
      rw [Metric.mem_closure_iff]; intro ε hε
      refine ⟨(x_t : ℂ) + ((min (ε / 2) (1 / 2) : ℝ) : ℂ) * Complex.I, ⟨by change 0 < _; simp; positivity, Metric.mem_ball.2 ?_⟩, ?_⟩
      · rw [dist_zero_right]
        calc ‖(x_t : ℂ) + ((min (ε / 2) (1 / 2) : ℝ) : ℂ) * Complex.I‖
            ≤ ‖(x_t : ℂ)‖ + ‖((min (ε / 2) (1 / 2) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
          _ < 1 + 1 / 2 := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (le_min (half_pos hε).le (by norm_num))]
            linarith [(abs_lt.2 hxt_in), min_le_right (ε / 2) (1 / 2)]
          _ < 2 := by norm_num
      · rw [dist_eq_norm, show (x_t : ℂ) - ((x_t : ℂ) + ((min (ε / 2) (1 / 2) : ℝ) : ℂ) * Complex.I) =
          -((min (ε / 2) (1 / 2) : ℝ) : ℂ) * Complex.I by ring, norm_neg, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (le_min (half_pos hε).le (by norm_num))]
        linarith [min_le_left (ε / 2) (1 / 2)]
    have hre0 : (Ψ_ext 0).im = 0 := hΨe_real 0 (Metric.mem_ball_self (by positivity)) rfl
    have hQsh_im0 : (Q_sh.η h_dt.toNNReal).im = 0 := by
      have hadd : τ_r + h_dt.toNNReal = τ_t := by
        ext; simp [h_dt, Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 hτr_le_t))]
      have hFr_dt : F_r (Q_sh.η h_dt.toNNReal) = Q.η τ_t := hadd ▸ hFr_Qsh h_dt.toNNReal
      by_contra hne
      have hpos : 0 < (Q_sh.η h_dt.toNNReal).im := lt_of_le_of_ne (N4_6PathTip.eta_mem_Hbar hgr_sh h_dt.toNNReal) (Ne.symm hne)
      have hH := (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (hW.comp continuous_real_toNNReal) (by simpa using h0) τ_r.coe_nonneg hpos).1
      rw [← hFr_eq hpos, hFr_dt] at hH
      have := hrec_t.1; change (Q.η τ_t).im = 0 at this; change 0 < (Q.η τ_t).im at hH; linarith
    have hxt_eq : (x_t : ℂ) = (Ψ_ext (Q_sh.η h_dt.toNNReal) - Ψ_ext 0) / (q_scale : ℂ) := by
      have him_ψ : (Ψ_ext (Q_sh.η h_dt.toNNReal)).im = 0 :=
        hΨe_real _ (Metric.mem_ball.2 (by rw [dist_zero_right]; linarith [hηsh_norm_strict, koebeSmallRatio_le_half, hε₀])) hQsh_im0
      apply Complex.ext
      · simp [x_t]
      · simp [Complex.div_ofReal_im, him_ψ, hre0]
    have hFext_val : F_ext_loc (x_t : ℂ) = b.pos t_t := by
      have haff : (q_scale : ℂ) * (x_t : ℂ) + Ψ_ext 0 = Ψ_ext (Q_sh.η h_dt.toNNReal) := by
        rw [hxt_eq]; field_simp [Complex.ofReal_ne_zero.2 hqscale_pos.ne']; ring
      have hadd : τ_r + h_dt.toNNReal = τ_t := by
        ext; simp [h_dt, Real.coe_toNNReal _ (sub_nonneg.2 (NNReal.coe_le_coe.2 hτr_le_t))]
      change Φ_inv (F_r (Ψ_inv ((q_scale : ℂ) * (x_t : ℂ) + Ψ_ext 0))) = b.pos t_t
      rw [haff, hΨinv_left _ (Metric.mem_ball.2 (by rw [dist_zero_right]; linarith [hηsh_norm_strict, koebeSmallRatio_le_half, hε₀])),
        hFr_Qsh h_dt.toNNReal, hadd, hΦi_z]
    have hlim_xt : Tendsto (localRec_F Ψ j w) (𝓝[H] (x_t : ℂ)) (𝓝 (b.pos t_t)) := by
      have hF_same : localRec_F Ψ j w = localRec_F Ψ j₀ w := rfl
      rw [hF_same, ← hFext_val]
      refine ((hFext_cont (x_t : ℂ) hxt_cl).mono subset_closure).mono_left
        (nhdsWithin_le_nhdsWithin_of_subset fun u hu => ?_) |>.congr' ?_
      · exact hu
      · filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 (show dist (x_t : ℂ) 0 < 2 by
          rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; linarith [abs_lt.2 hxt_in]))), self_mem_nhdsWithin] with u hu2 huH
        exact hFext_eq ⟨huH, hu2⟩
    exact hlim_xt.limUnder_eq
  exact hFext_xt.trans hcont_eq.symm

end IGBlueprint.Lib.N27_4
