import MoT.S03A10AI

/-!
# A10a, part K: uniform second moments, and the covariance off the diagonal

`bound`: `Fe - Q log (2ε)` is bounded in `L²`, uniformly in `w ∈ K` and small `ε`.
`cov_zero`: for `w ≠ w'` the covariance of `Fe` at `w` and at `w'` tends to `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A10A

open MoT.Anc MoT.S03A1A MoT.S03S2 MoT.Sk03

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z : ℂ} {r : ℝ} {Z : Ω → Fld (ballW z r)}

theorem bound (hγ : γ ∈ Ioo 0 2) (hZ : GFF P Z fun _ => 0) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ Metric.ball z r) :
    ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ w ∈ K, (∀ᵐ ω ∂P, qArea γ (Z ω) (Metric.ball w ε) ≠ 0) ∧
      eLpNorm (fun ω => Fe γ ε (Z ω) w - Q γ * Real.log (2 * ε)) 2 P ≤ ENNReal.ofReal C := by
  have hP := hZ.1
  obtain ⟨M, hM0, hM⟩ := exists_M
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open Metric.isOpen_ball hKU
  obtain ⟨B, hB0, hB⟩ := os_bdd z r hK.cthickening hδU
  obtain ⟨C₁, hC₁, h1⟩ := scale_bound hγ
  refine ⟨9 * π * M * √(B + 3) + (C₁ + √(logEnergy rb + Real.log 2)), δ / 2, by positivity, by positivity, fun ε hε w hw => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hball : ∀ x, dist x w ≤ 2 * ε → x ∈ Metric.cthickening δ K := fun x hx =>
    Metric.mem_cthickening_of_dist_le x w δ K hw (by linarith [hε.2])
  have hV : ballW w (2 * ε) ≤ ballW z r := fun x hx => hδU (hball x (le_of_lt hx))
  obtain ⟨Z', Y, g, H⟩ := exists_spl (U := ballW z r) Metric.isBounded_ball hZ hV
  have hp := pos_zb hγ (by positivity : 0 < 2 * ε) H.zb
  rw [mul_div_cancel_left₀ ε two_ne_zero] at hp
  obtain ⟨a1, a2⟩ := H.cmp hγ hZ hV hM0 hM hε0 le_rfl (B := B + 3) (fun x hx => by
      have h2 := Metric.mem_closedBall.1 hx
      have h3 := (abs_le.1 (hB x (hball x (by linarith)) w (hball w (by rw [dist_self]; positivity)))).2
      have h4 : ‖x - w‖ / (2 * ε) ≤ 1 := by
        rw [div_le_one (by positivity), ← dist_eq_norm]; linarith
      have h5 : (‖x - w‖ / (2 * ε)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h4
      linarith) (hp.mono fun ω h => Or.inr h)
  refine ⟨a1, ?_⟩
  have b1 := h1 Ω _ P w (2 * ε) (by positivity) Z' H.zb
  rw [mul_div_cancel_left₀ ε two_ne_zero] at b1
  have b2 := avg_bound hε0 H.zb
  have hZ' := H.zb.2.1
  have m1 : AEStronglyMeasurable (fun ω => Fe γ ε (Z ω) w - Fe γ ε (Z' ω) w) P :=
    (((meas_Fe γ ε w).comp hZ.2.1).sub ((meas_Fe γ ε w).comp hZ')).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (fun ω => lg γ ε (Z' ω) w - Q γ * Real.log (2 * ε)) P :=
    (((meas_lg γ ε w).comp hZ').sub_const _).aestronglyMeasurable
  have m3 : AEStronglyMeasurable (fun ω => ev (ballW w (2 * ε)) rb ((-Real.log ε, w), Z' ω)) P := by
    have h2 : Measurable fun ω => (((-Real.log ε, w), Z' ω) : (ℝ × ℂ) × Fld (ballW w (2 * ε))) := measurable_const.prodMk hZ'
    exact (Measurable.comp (g := ev (ballW w (2 * ε)) rb) (measurable_ev isMoll_rb _) h2).aestronglyMeasurable
  have e : (fun ω => Fe γ ε (Z ω) w - Q γ * Real.log (2 * ε)) = (fun ω => Fe γ ε (Z ω) w - Fe γ ε (Z' ω) w) +
      ((fun ω => lg γ ε (Z' ω) w - Q γ * Real.log (2 * ε)) - fun ω => ev (ballW w (2 * ε)) rb ((-Real.log ε, w), Z' ω)) := by
    funext ω; simp only [Pi.add_apply, Pi.sub_apply, Fe]; ring
  rw [e, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hC₁ (by positivity)]
  exact (eLpNorm_add_le m1 (m2.sub m3) one_le_two).trans (add_le_add a2 ((eLpNorm_sub_le m2 m3 one_le_two).trans (add_le_add b1 b2)))

/-- Restriction does not change `Fe`. -/
theorem Fe_restr (hγ : γ ∈ Ioo 0 2) {U : Window} {w : ℂ} {ε R : ℝ} (hε : 0 < ε) (hR : ε < R) (hV : ballW w R ≤ U) {h : Fld U} (G : AreaGood γ h) :
    Fe γ ε (restrictField (ballW w R) h) w = Fe γ ε h w := by
  have hx : Metric.closedBall w (Real.exp (-(-Real.log ε))) ⊆ Metric.ball w R := by rw [exp_sl hε]; exact Metric.closedBall_subset_ball hR
  unfold Fe lg
  rw [area_restr hγ hV G (Metric.ball_subset_ball hR.le) Metric.isOpen_ball.measurableSet, ev_eq (U := ballW w R) hx, ev_eq (hx.trans hV),
    S03F1.restrict_eval hV, as_mt hV hx]

theorem restr_off {U : Window} {V : Window} (hV : V ≤ U) {S : Set ℂ} (hS : Disjoint (points V) S) {h k : Fld U}
    (H : ∀ φ : Test U, Disjoint (tsupport φ) S → h φ = k φ) : restrictField V h = restrictField V k := by
  ext ψ
  rw [S03F1.restrict_eval hV, S03F1.restrict_eval hV]
  refine H _ (hS.mono_left ?_)
  have : (asTest U ψ : ℂ → ℝ) = ψ := funext (S03F1.asTest_apply hV ψ)
  rw [this]; exact ψ.tsupport_subset

/-- One pair of points at one scale. -/
theorem cov_le (hγ : γ ∈ Ioo 0 2) (hZ : GFF P Z fun _ => 0) {w w' : ℂ} {δ ε M η C : ℝ} (hM0 : 0 < M) (hM : ∀ z, |rb z| ≤ M) (hε : 0 < ε)
    (hεδ : 2 * ε ≤ δ) (hC : 0 ≤ C) (hw : ballW w δ ≤ ballW z r) (hw' : ballW w' (2 * ε) ≤ ballW z r) (hd : 2 * δ ≤ dist w w')
    (hη : ∀ x ∈ Metric.closedBall w (3 * ε / 2), os z r x w + 3 * (‖x - w‖ / δ) ^ 2 ≤ η)
    (h0 : ∀ᵐ ω ∂P, qArea γ (Z ω) (Metric.ball w ε) ≠ 0) (m : MemLp (fun ω => Fe γ ε (Z ω) w) 2 P) (m' : MemLp (fun ω => Fe γ ε (Z ω) w') 2 P)
    (hCb : eLpNorm (fun ω => Fe γ ε (Z ω) w' - ∫ ω, Fe γ ε (Z ω) w' ∂P) 2 P ≤ ENNReal.ofReal C) :
    |∫ ω, (Fe γ ε (Z ω) w - ∫ ω, Fe γ ε (Z ω) w ∂P) * (Fe γ ε (Z ω) w' - ∫ ω, Fe γ ε (Z ω) w' ∂P) ∂P| ≤ 9 * π * M * √η * C := by
  have hP := hZ.1
  obtain ⟨Z', Y, g, H⟩ := exists_spl (U := ballW z r) Metric.isBounded_ball hZ hw
  obtain ⟨-, a2⟩ := H.cmp hγ hZ hw hM0 hM hε hεδ hη (h0.mono fun ω h => Or.inl h)
  set a : Ω → ℝ := fun ω => Fe γ ε (Z ω) w with ha
  set b : Ω → ℝ := fun ω => Fe γ ε (Z ω) w' with hb
  set a' : Ω → ℝ := fun ω => Fe γ ε (Z' ω) w with ha'
  set G : Fld (ballW z r) → ℝ := fun h => Fe γ ε (restrictField (ballW w' (2 * ε)) h) w' with hG
  have mG : Measurable G := (meas_Fe γ ε w').comp (Lib.N2_3R.measurable_restrictField hw')
  have hdis : Disjoint (points (ballW w' (2 * ε))) (Metric.closedBall w δ) := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 : dist x w' < 2 * ε := hx
    have h2 : dist x w ≤ δ := hx'
    have h3 := dist_triangle_left w w' x
    linarith
  have hbG : b =ᵐ[P] fun ω => G (Y ω) := by
    filter_upwards [H.off, good_zb hγ hZ] with ω h1 h2
    show Fe γ ε (Z ω) w' = Fe γ ε (restrictField (ballW w' (2 * ε)) (Y ω)) w'
    rw [← restr_off hw' hdis h1, Fe_restr hγ hε (by linarith) hw' h2]
  have md : MemLp (fun ω => a ω - a' ω) 2 P :=
    ⟨(((meas_Fe γ ε w).comp hZ.2.1).sub ((meas_Fe γ ε w).comp H.zb.2.1)).aestronglyMeasurable, a2.trans_lt ENNReal.ofReal_lt_top⟩
  have ma' : MemLp a' 2 P := by
    have := m.sub md
    refine this.ae_eq (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply]; ring
  have mb : MemLp (fun ω => b ω - ∫ ω, b ω ∂P) 2 P := m'.sub (memLp_const _)
  have ib : Integrable b P := m'.integrable one_le_two
  have hb0 : ∫ ω, (b ω - ∫ ω, b ω ∂P) ∂P = 0 := by
    rw [integral_sub ib (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hind : ∫ ω, a' ω * (b ω - ∫ ω, b ω ∂P) ∂P = 0 := by
    have hi : IndepFun a' (fun ω => G (Y ω) - ∫ ω, b ω ∂P) P := H.indep.comp (meas_Fe γ ε w) (mG.sub_const _)
    have e1 : ∫ ω, a' ω * (b ω - ∫ ω, b ω ∂P) ∂P = ∫ ω, a' ω * (G (Y ω) - ∫ ω, b ω ∂P) ∂P :=
      integral_congr_ae (hbG.mono fun ω h => by simp only [h])
    have e2 : ∫ ω, (G (Y ω) - ∫ ω, b ω ∂P) ∂P = 0 := by
      rw [← hb0]; exact integral_congr_ae (hbG.mono fun ω h => by simp only [h])
    rw [e1, hi.integral_fun_mul_eq_mul_integral ma'.1 ((mG.comp H.mY).sub_const _).aestronglyMeasurable, e2, mul_zero]
  have i1 : Integrable (fun ω => (a ω - a' ω) * (b ω - ∫ ω, b ω ∂P)) P := md.integrable_mul mb
  have i2 : Integrable (fun ω => a' ω * (b ω - ∫ ω, b ω ∂P)) P := ma'.integrable_mul mb
  have i3 : Integrable (fun ω => (∫ ω, a ω ∂P) * (b ω - ∫ ω, b ω ∂P)) P := (mb.integrable one_le_two).const_mul _
  have e : ∫ ω, (a ω - ∫ ω, a ω ∂P) * (b ω - ∫ ω, b ω ∂P) ∂P = ∫ ω, (a ω - a' ω) * (b ω - ∫ ω, b ω ∂P) ∂P := by
    have : (fun ω => (a ω - ∫ ω, a ω ∂P) * (b ω - ∫ ω, b ω ∂P)) = fun ω => ((a ω - a' ω) * (b ω - ∫ ω, b ω ∂P) + a' ω * (b ω - ∫ ω, b ω ∂P))
        - (∫ ω, a ω ∂P) * (b ω - ∫ ω, b ω ∂P) := by funext ω; ring
    have i12 : Integrable (fun ω => (a ω - a' ω) * (b ω - ∫ ω, b ω ∂P) + a' ω * (b ω - ∫ ω, b ω ∂P)) P := i1.add i2
    rw [this, integral_sub i12 i3, integral_add i1 i2, hind, integral_const_mul, hb0, mul_zero, add_zero, sub_zero]
  rw [e]
  exact (norm_integral_le_integral_norm _).trans (abs_mul_le (by positivity) hC md mb a2 hCb)

theorem cov_zero (hγ : γ ∈ Ioo 0 2) (hZ : GFF P Z fun _ => 0) {w w' : ℂ} (hw : w ∈ Metric.ball z r) (hw' : w' ∈ Metric.ball z r) (hne : w ≠ w')
    {C ε₀ : ℝ} (hC : 0 ≤ C) (h₀ : 0 < ε₀) (h0 : ∀ ε ∈ Ioo 0 ε₀, ∀ᵐ ω ∂P, qArea γ (Z ω) (Metric.ball w ε) ≠ 0)
    (m : ∀ ε ∈ Ioo 0 ε₀, MemLp (fun ω => Fe γ ε (Z ω) w) 2 P) (m' : ∀ ε ∈ Ioo 0 ε₀, MemLp (fun ω => Fe γ ε (Z ω) w') 2 P)
    (hCb : ∀ ε ∈ Ioo 0 ε₀, eLpNorm (fun ω => Fe γ ε (Z ω) w' - ∫ ω, Fe γ ε (Z ω) w' ∂P) 2 P ≤ ENNReal.ofReal C) :
    Tendsto (fun ε => ∫ ω, (Fe γ ε (Z ω) w - ∫ ω, Fe γ ε (Z ω) w ∂P) * (Fe γ ε (Z ω) w' - ∫ ω, Fe γ ε (Z ω) w' ∂P) ∂P) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := exists_M
  have h1 : dist w z < r := hw
  have h1' : dist w' z < r := hw'
  have h2 := dist_pos.2 hne
  obtain ⟨δ, hδ, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ r - dist w z ∧ δ ≤ dist w w' / 2 :=
    ⟨min (r - dist w z) (dist w w' / 2), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  rw [Metric.tendsto_nhds]
  intro e he
  set A := 9 * π * M * C with hA
  have hA0 : 0 ≤ A := by positivity
  set q := e / (A + 1) with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨δ₁, hδ₁, ho⟩ := os_small hw (half_pos (pow_pos hq0 2))
  have t1 : Tendsto (fun ε : ℝ => 3 * (3 * ε / 2 / δ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun ε : ℝ => 3 * (3 * ε / 2 / δ) ^ 2 := by fun_prop
    have h := this.tendsto 0
    simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    exact h.mono_left nhdsWithin_le_nhds
  have lt : ∀ c : ℝ, 0 < c → ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < c := fun c hc => nhdsWithin_le_nhds (Iio_mem_nhds hc)
  filter_upwards [self_mem_nhdsWithin, lt ε₀ h₀, lt (δ / 2) (by positivity), lt ((r - dist w' z) / 2) (by linarith), lt (2 * δ₁ / 3) (by positivity),
    t1.eventually (Iic_mem_nhds (half_pos (pow_pos hq0 2)))] with ε c0 c1 c2 c3 c4 c5
  have c0 : 0 < ε := c0
  have hc : ε ∈ Ioo 0 ε₀ := ⟨c0, c1⟩
  have := cov_le hγ hZ (w := w) (w' := w') (δ := δ) (ε := ε) (M := M) (η := q ^ 2) hM0 hM c0 (by linarith) hC (Metric.ball_subset_ball' (by linarith))
    (Metric.ball_subset_ball' (by linarith)) (by linarith) (fun x hx => by
      have g1 := mem_closedBall_iff_norm.1 hx
      have g2 := (abs_le.1 (ho x (by linarith))).2
      have g3 : (‖x - w‖ / δ) ^ 2 ≤ (3 * ε / 2 / δ) ^ 2 := by gcongr
      have g4 : 3 * (3 * ε / 2 / δ) ^ 2 ≤ q ^ 2 / 2 := c5
      linarith) (h0 ε hc) (m ε hc) (m' ε hc) (hCb ε hc)
  rw [dist_zero_right, Real.norm_eq_abs]
  refine this.trans_lt ?_
  rw [Real.sqrt_sq hq0.le, show 9 * π * M * q * C = A * q by rw [hA]; ring, hq, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

end MoT.S03A10A
