import IGBlueprint.Lib.N72_8FinRidHul
import IGBlueprint.Lib.N72_8FinRidRes
import IGBlueprint.Lib.N27_4FinZip
import QuantumZipper.Proofs.Thm18.A1RSTime
import QuantumZipper.Proofs.Loewner.CaraRZ

/-!
# Node 72.8, `Goi.TwinStep`: the charts of the past, just before an inner time

`zip_near`: the charts of the past at all times just before `s₁` send one half disc at the root into a small disc about the point of the strand at the time `s₁`.
`rest_small`: seen in the chart at the time `s`, the strand between `s` and `s₁` is small, for `s` close to `s₁`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Rid

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (Rst tr)
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg zip_plate zip_eq pt_zip drv_cont drv_zero)
open QuantumZipper (fwdHull fwdMap fwdMapInv Hbar)

variable {v : Word} {X Z : Stage} {r s : ℝ≥0} {s₁ : ℝ}

/-- The chart of the past sends the root to the tip. -/
theorem zip_tip (h : Reg v X) (h0 : 0 < s) (hs : (s : ℝ≥0∞) ≤ X.life) : zipMap X s 0 = X.η s := by
  have hg := h.geo h0 hs
  have h1 := pt_zip hg (z := 0) (by show (0 : ℝ) ≤ (0 : ℂ).im; simp)
  rw [hg.tip] at h1
  obtain ⟨b, hb, -, hbη, -, hbs, -⟩ := h.exists_fine h0 hs
  rw [← hbs, N6_4Fin.finish_segment hb.good h0, hbη s le_rfl] at h1
  exact OnePoint.coe_injective h1

/-- The chart of the past sends the rest to the strand. -/
theorem zip_rest (h : Reg v X) (R : Rst X Z s) {u : ℝ≥0} (hu : (u : ℝ≥0∞) ≤ Z.life) : zipMap X s (Z.η u) = X.η (s + u) := by
  have hg := h.geo R.pos R.lt.le
  have h1 := pt_zip hg (z := Z.η u) (R.gb.2.1 u hu)
  rw [N4_6PathTip.tip_eq_all R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift u] at h1
  exact OnePoint.coe_injective h1

/-- The driver moves little just before `s₁`. -/
theorem drv_small (h : Reg v X) {ε : ℝ} (hε : 0 < ε) : ∃ d > 0, ∀ s ∈ Ioo (s₁ - d) s₁, ∃ M, (∀ q ∈ Icc (0 : ℝ) (s₁ - s), |X.toDrive.realDriver (s + q) - X.toDrive.realDriver s| ≤ M) ∧
    24 * M + 8 * √(s₁ - s) < ε := by
  have hW := drv_cont h
  obtain ⟨d₁, hd₁, h1⟩ := Metric.continuousAt_iff.1 (hW.continuousAt (x := s₁)) (ε / 200) (by positivity)
  have h2 : Tendsto (fun s : ℝ => 8 * √(s₁ - s)) (𝓝 s₁) (𝓝 0) := by
    have : Continuous fun s : ℝ => 8 * √(s₁ - s) := by fun_prop
    simpa using this.tendsto s₁
  obtain ⟨d₂, hd₂, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h2.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun s hs => ⟨ε / 100, fun q hq => ?_, ?_⟩⟩
  · have a1 : dist (s + q) s₁ < d₁ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, hq.1, hq.2, min_le_left d₁ d₂]
    have a2 : dist s s₁ < d₁ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2, min_le_left d₁ d₂]
    have b1 := h1 a1
    have b2 := h1 a2
    rw [← Real.dist_eq]
    refine (dist_triangle_right _ _ (X.toDrive.realDriver s₁)).trans ?_
    linarith
  · have := h3 s (by rw [Real.ball_eq_Ioo]; constructor <;> linarith [hs.1, hs.2, min_le_right d₁ d₂])
    linarith

/-- **The charts just before `s₁`** send one half disc at the root into a small disc about the tip at the time `s₁`. -/
theorem zip_near (h : Reg v X) (R : Rst X Z r) (hr : (r : ℝ) < s₁) (hl : ENNReal.ofReal s₁ < X.life) (hH : ∀ s ∈ Icc (r : ℝ) s₁, tr X s ∈ H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∃ d > 0, ∀ s ∈ Ioo (s₁ - d) s₁, ∀ z ∈ Hbar, ‖z‖ < ρ → zipMap X s.toNNReal z ∈ ball (tr X s₁) δ := by
  have hW := drv_cont h
  have hW0 := drv_zero h
  have h01 : 0 < s₁ := r.coe_nonneg.trans_lt hr
  have hl' : ∀ s ≤ s₁, ((s.toNNReal : ℝ≥0) : ℝ≥0∞) < X.life := fun s hs => (ENNReal.ofReal_le_ofReal hs).trans_lt hl
  have hp := zip_plate h (Real.toNNReal_pos.2 h01) (hl' s₁ le_rfl).le
  have htip := zip_tip h (Real.toNNReal_pos.2 h01) (hl' s₁ le_rfl).le
  -- the chart at `s₁`
  have c1 := hp.cont 0 (by show (0 : ℝ) ≤ (0 : ℂ).im; simp)
  obtain ⟨ρ₀, hρ₀, e1⟩ := Metric.mem_nhdsWithin_iff.1 (c1.eventually (isOpen_ball.mem_nhds (show zipMap X s₁.toNNReal 0 ∈ ball (tr X s₁) (δ / 2) by rw [htip]; exact mem_ball_self (by positivity))))
  obtain ⟨d₁, hd₁, e2⟩ := drv_small (s₁ := s₁) h (show 0 < ρ₀ / 2 by positivity)
  obtain ⟨d₂, hd₂, e3⟩ := Metric.eventually_nhds_iff_ball.1 (((h.cont.comp continuous_real_toNNReal).continuousAt (x := s₁)).eventually (isOpen_ball.mem_nhds (show tr X s₁ ∈ ball (tr X s₁) (δ / 2) from mem_ball_self (by positivity))))
  set d := min (min d₁ d₂) (s₁ - r) with hd
  have hd0 : 0 < d := lt_min (lt_min hd₁ hd₂) (by linarith)
  have dd1 : d ≤ d₁ := (min_le_left _ _).trans (min_le_left _ _)
  have dd2 : d ≤ d₂ := (min_le_left _ _).trans (min_le_right _ _)
  have dd3 : d ≤ s₁ - r := min_le_right _ _
  refine ⟨ρ₀ / 2, by positivity, d, hd0, fun s hs => ?_⟩
  have hrs : (r : ℝ) < s := by linarith [hs.1]
  have h0s : 0 < s := r.coe_nonneg.trans_lt hrs
  have hcs : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s h0s.le
  have hc1 : ((s₁.toNNReal : ℝ≥0) : ℝ) = s₁ := Real.coe_toNNReal s₁ h01.le
  have hps := zip_plate h (Real.toNNReal_pos.2 h0s) (hl' s hs.2.le).le
  -- the open half disc
  have key : ∀ z ∈ H, ‖z‖ < ρ₀ / 2 → zipMap X s.toNNReal z ∈ ball (tr X s₁) (δ / 2) := by
    intro z hz hzρ
    rw [zip_eq h (hl' s hs.2.le).le hz]
    have q1 : X.unzip s.toNNReal z ∈ H \ fwdHull X.toDrive.realDriver s := by
      have := QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 h0s.le hz
      unfold Stage.unzip; rwa [hcs]
    set p := X.unzip s.toNNReal z with hpd
    by_cases hc : p ∈ fwdHull X.toDrive.realDriver s₁
    · obtain ⟨q, hq, e⟩ := hull_back (s := s₁.toNNReal) R (rst_inj h R) ((Real.le_toNNReal_iff_coe_le h01.le).2 hr.le) (hl' s₁ le_rfl) (fun q hq => by
        have := hH q ⟨NNReal.coe_le_coe.2 hq.1.le, (Real.le_toNNReal_iff_coe_le h01.le).1 hq.2⟩
        unfold tr at this; rwa [Real.toNNReal_coe] at this) (by unfold hul; rwa [hc1]) (fun h1 => q1.2 ((QuantumZipper.fwdHull_mono (W := X.toDrive.realDriver)).1 hrs.le h1))
      have hq1 : (q : ℝ) ≤ s₁ := (Real.le_toNNReal_iff_coe_le h01.le).1 hq.2
      have hqs : s < q := by
        by_contra hn
        have h1 := trace_hul (r := q) (s := s.toNNReal) h.gen (hl' s hs.2.le) ((Real.le_toNNReal_iff_coe_le h0s.le).2 (not_lt.1 hn)) (e ▸ q1.1)
        unfold hul at h1; rw [hcs, ← e] at h1
        exact q1.2 h1
      have h2 := e3 q (by rw [Real.ball_eq_Ioo]; constructor <;> linarith [hs.1])
      rw [e]
      simpa using h2
    · -- the point is off the later hull
      obtain ⟨M, hM, hMs⟩ := e2 s ⟨by linarith [hs.1], hs.2⟩
      have h1 := QuantumZipper.R18.A1RS.norm_fwdMap_add_sub_le hW h0s.le (show 0 < s₁ - s by linarith [hs.2]) hM (z := p) ⟨q1.1, by rwa [add_sub_cancel]⟩
      rw [add_sub_cancel] at h1
      have h2 : fwdMap X.toDrive.realDriver s p = z := by
        have := QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 h0s.le hz
        rw [hpd]; unfold Stage.unzip; rwa [hcs]
      rw [h2] at h1
      set y := fwdMap X.toDrive.realDriver s₁ p with hy
      have hyH : y ∈ H := QuantumZipper.FwdHolo.mapsTo_fwdMap hW h01.le ⟨q1.1, hc⟩
      have h3 : zipMap X s₁.toNNReal y = p := by
        rw [zip_eq h (hl' s₁ le_rfl).le hyH]
        unfold Stage.unzip; rw [hc1]
        exact QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 h01.le ⟨q1.1, hc⟩
      have h4 : ‖y‖ < ρ₀ := by
        have := norm_sub_norm_le y z
        linarith
      have h5 := e1 ⟨mem_ball_zero_iff.2 h4, le_of_lt (show (0 : ℝ) < y.im from hyH)⟩
      show p ∈ _
      rw [← h3]; exact h5
  -- the boundary
  intro z hz hzρ
  have h1 : z ∈ closure (H ∩ ball 0 (ρ₀ / 2)) := by
    have h2 : z ∈ closure H := N59_1Fin.mem_closure_uh hz
    rw [Metric.mem_closure_iff] at h2 ⊢
    intro ε hε
    have h3 : 0 < ρ₀ / 2 - ‖z‖ := by linarith
    obtain ⟨w, hw, hw'⟩ := h2 (min ε (ρ₀ / 2 - ‖z‖)) (lt_min hε h3)
    refine ⟨w, ⟨hw, mem_ball_zero_iff.2 ?_⟩, hw'.trans_le (min_le_left _ _)⟩
    have h4 := hw'.trans_le (min_le_right _ _)
    rw [dist_comm, dist_eq_norm] at h4
    have := norm_sub_norm_le w z
    linarith
  have h2 : zipMap X s.toNNReal z ∈ closure (ball (tr X s₁) (δ / 2)) := by
    have h3 : ContinuousWithinAt (zipMap X s.toNNReal) (H ∩ ball 0 (ρ₀ / 2)) z := (hps.cont z hz).mono fun w hw => le_of_lt (show (0 : ℝ) < w.im from hw.1)
    exact h3.mem_closure h1 fun w hw => key w hw.1 (mem_ball_zero_iff.1 hw.2)
  exact closedBall_subset_ball (by linarith) (closure_ball_subset_closedBall h2)

/-- **The strand between `s` and `s₁` is small** in the chart at the time `s`. -/
theorem rest_small (h : Reg v X) (hl : ENNReal.ofReal s₁ < X.life) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ s ∈ Ioo (s₁ - d) s₁, 0 < s → ∀ Z : Stage, Rst X Z s.toNNReal → (∀ q ∈ Ioc s s₁, tr X q ∈ H) → ∀ u : ℝ≥0, s + u ≤ s₁ → ‖Z.η u‖ < ε := by
  obtain ⟨d, hd, h1⟩ := drv_small (s₁ := s₁) h hε
  refine ⟨d, hd, fun s hs h0s Z R hH u hu => ?_⟩
  obtain ⟨M, hM, hMs⟩ := h1 s hs
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, by linarith [hs.2]⟩)
  rcases (bot_le : (0 : ℝ≥0) ≤ u).eq_or_lt with h2 | h2
  · rw [← h2, show Z.η ⊥ = 0 from R.gb.1.1, norm_zero]; exact hε
  have hu0 : (0 : ℝ) < u := h2
  have hcs : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s h0s.le
  have hsu : s.toNNReal + u = (s + u).toNNReal := by rw [Real.toNNReal_add h0s.le u.coe_nonneg, Real.toNNReal_coe]
  have hlu : ((s.toNNReal + u : ℝ≥0) : ℝ≥0∞) < X.life := by rw [hsu]; exact (ENNReal.ofReal_le_ofReal hu).trans_lt hl
  have huZ : (u : ℝ≥0∞) < Z.life := by rw [R.life]; rw [ENNReal.coe_add, add_comm] at hlu; exact lt_tsub_iff_right.2 hlu
  have h3 := R.future h2 hlu (by rw [hsu]; exact hH (s + u) ⟨by linarith, hu⟩)
  have h4 : Z.η u ∈ hul Z u := trace_hul R.gb huZ le_rfl h3.1
  have h5 := QuantumZipper.CaraR.fwdHull_subset_closedBall (A := Z.toDrive.realDriver) (R.Wb.comp continuous_real_toNNReal) hu0 (M := M) (fun q hq => by
    have h6 : ((q.toNNReal : ℝ≥0) : ℝ≥0∞) < Z.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hq.2)) huZ
    have h7 := hM q ⟨hq.1, by linarith [hq.2]⟩
    show |Z.W q.toNNReal| ≤ M
    rw [R.shift _ h6]
    have h8 : X.toDrive.realDriver (s + q) = X.W (s.toNNReal + q.toNNReal) := by show X.W (s + q).toNNReal = _; rw [Real.toNNReal_add h0s.le hq.1]
    rwa [h8] at h7) h4
  rw [mem_closedBall_zero_iff] at h5
  have h6 : √(u : ℝ) ≤ √(s₁ - s) := Real.sqrt_le_sqrt (by linarith)
  have := Real.sqrt_nonneg (s₁ - s)
  linarith

end IGBlueprint.Lib.N72_8Fin.Rid
