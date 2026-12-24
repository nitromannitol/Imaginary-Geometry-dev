import IGBlueprint.Lib.N11_1FinMax
import IGBlueprint.Lib.N4_1CorrA
import IGBlueprint.Fields

/-!
# G19: a harmonic function on the half plane which is bounded at all but finitely many boundary points

`bdd_of_boundary`: a harmonic function on the upper half plane with `|u w| ≤ C (im w / (1 + |w|^2))^(-p)`, `p < 1`,
and with upper limit at most `K` at every real point outside a finite set, is bounded. The growth bound is the same
in the chart `w ↦ -1/w`, so the point at infinity is one more real point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.G19
open IGBlueprint InnerProductSpace

/-- The half plane. -/
local notation "𝕌" => IGBlueprint.H

theorem isOpen_U : IsOpen 𝕌 := isOpen_lt continuous_const Complex.continuous_im

/-- **A function locally constant outside a finite set of the line takes finitely many values.** -/
theorem finite_image_of_locally_constant {α : Type} {c : ℝ → α} {E : Set ℝ} (hE : E.Finite)
    (hc : ∀ x ∉ E, ∀ᶠ y in 𝓝 x, c y = c x) : (c '' Eᶜ).Finite := by
  classical
  set F := hE.toFinset with hF
  let k : ℝ → Finset ℝ := fun x => F.filter (· < x)
  have key : ∀ x ∉ E, ∀ y ∉ E, x ≤ y → k x = k y → c x = c y := by
    intro x hx y hy hxy hk
    have hI : Icc x y ⊆ Eᶜ := by
      intro z hz hzE
      have hzx : x < z := lt_of_le_of_ne hz.1 fun h => hx (h ▸ hzE)
      have hzy : z < y := lt_of_le_of_ne hz.2 fun h => hy (h ▸ hzE)
      have h1 : z ∈ k y := by simp [k, hF, hzE, hzy]
      rw [← hk] at h1
      simp only [k, Finset.mem_filter] at h1
      exact absurd h1.2 (not_lt.2 hzx.le)
    have hp : IsPreconnected (Icc x y) := isPreconnected_Icc
    have h2 : ∀ z ∈ Icc x y, ∀ᶠ w in 𝓝 z, c w = c z := fun z hz => hc z (hI hz)
    have : PreconnectedSpace (Icc x y) := Subtype.preconnectedSpace hp
    have h3 : IsLocallyConstant fun z : Icc x y => c z := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro z
      exact continuous_subtype_val.continuousAt.eventually (h2 z z.2)
    exact h3.apply_eq_of_preconnectedSpace ⟨x, left_mem_Icc.2 hxy⟩ ⟨y, right_mem_Icc.2 hxy⟩
  have hfin : (k '' Eᶜ).Finite := by
    refine (F.powerset.finite_toSet).subset ?_
    rintro _ ⟨x, -, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))
  have : c '' Eᶜ ⊆ ⋃ s ∈ k '' Eᶜ, c '' (Eᶜ ∩ {x | k x = s}) := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_biUnion (mem_image_of_mem k hx) ⟨x, ⟨hx, rfl⟩, rfl⟩
  refine (hfin.biUnion fun s _ => Set.Subsingleton.finite ?_).subset this
  rintro _ ⟨x, ⟨hx, hxs⟩, rfl⟩ _ ⟨y, ⟨hy, hys⟩, rfl⟩
  have hk : k x = k y := hxs.trans hys.symm
  rcases le_total x y with h | h
  · exact key x hx y hy h hk
  · exact (key y hy x hx h hk.symm).symm

/-- **The local bound** at a real point. -/
theorem bdd_near {v : ℂ → ℝ} (hv : HarmonicOnNhd v 𝕌) {a r C p K : ℝ} (hr : 0 < r) (hp : p < 1) (hC : 0 ≤ C)
    (hp0 : 0 ≤ p) (hg : ∀ w ∈ 𝕌, ‖w - a‖ < r → |v w| ≤ C * w.im ^ (-p))
    (hb : ∀ x : ℝ, 0 < |x - a| → |x - a| < r → ∀ η > 0, ∀ᶠ w in 𝓝[𝕌] (x : ℂ), |v w| ≤ K + η) :
    ∃ B : ℝ, ∀ w ∈ 𝕌, ‖w - a‖ < r / 2 → |v w| ≤ B := by
  set ρ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by linarith
  -- the outer half circle
  obtain ⟨B₀, hB₀⟩ : ∃ B : ℝ, ∀ w ∈ sphere (a : ℂ) ρ ∩ {w : ℂ | 0 ≤ w.im}, ∀ᶠ z in 𝓝[𝕌] w, |v z| ≤ B := by
    have hS : IsCompact (sphere (a : ℂ) ρ ∩ {w : ℂ | 0 ≤ w.im}) :=
      (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
    refine hS.induction_on (p := fun S => ∃ B : ℝ, ∀ w ∈ S, ∀ᶠ z in 𝓝[𝕌] w, |v z| ≤ B) ⟨0, by simp⟩
      (fun s t hst ⟨B, hB⟩ => ⟨B, fun w hw => hB w (hst hw)⟩) ?_ ?_
    · rintro s t ⟨B, hB⟩ ⟨B', hB'⟩
      refine ⟨max B B', fun w hw => ?_⟩
      rcases hw with hw | hw
      · exact (hB w hw).mono fun z hz => hz.trans (le_max_left _ _)
      · exact (hB' w hw).mono fun z hz => hz.trans (le_max_right _ _)
    · rintro w ⟨hw, hwim⟩
      have key : ∃ B : ℝ, ∀ᶠ z in 𝓝[𝕌] w, |v z| ≤ B := by
        rcases (show 0 ≤ w.im from hwim).lt_or_eq with h | h
        · have h1 := ((hv w h).1.continuousAt.abs).eventually (gt_mem_nhds (lt_add_one |v w|))
          exact ⟨_, (h1.mono fun z hz => le_of_lt hz).filter_mono nhdsWithin_le_nhds⟩
        · have e : w = (w.re : ℂ) := Complex.ext rfl (by simp [← h])
          have hd : |w.re - a| = ρ := by
            have h1 := mem_sphere_iff_norm.1 hw
            rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
            simpa using h1
          have h1 := hb w.re (by rw [hd]; exact hρ0) (by rw [hd]; exact hρr) 1 one_pos
          rw [← e] at h1
          exact ⟨K + 1, h1⟩
      obtain ⟨B, hB⟩ := key
      obtain ⟨O, hO, hwO, hOB⟩ := mem_nhdsWithin.1 hB
      refine ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hwO), B, fun y hy => ?_⟩
      exact mem_nhdsWithin.2 ⟨O, hO, hy, hOB⟩
  set M := max B₀ K with hM
  refine ⟨max M 0 + 2 * C * 0, fun w hw hwa => ?_⟩
  rw [mul_zero, add_zero]
  -- the comparison function
  let ζ : ℝ → ℂ → ℂ := fun δ z => (z - a) - (δ : ℂ) ^ 2 / (z - a)
  let h : ℝ → ℂ → ℝ := fun δ z => (-(ζ δ z)⁻¹).im
  have hζim : ∀ δ : ℝ, ∀ z : ℂ, z ≠ a → (ζ δ z).im = z.im * (1 + δ ^ 2 / ‖z - a‖ ^ 2) := by
    intro δ z hz
    have hn : Complex.normSq (z - a) = ‖z - a‖ ^ 2 := Complex.normSq_eq_norm_sq _
    have h0 : ‖z - a‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
    simp only [ζ, Complex.sub_im, Complex.div_im, hn, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re]
    field_simp
    ring
  have hhdef : ∀ δ z, h δ z = (ζ δ z).im / Complex.normSq (ζ δ z) := fun δ z => by
    simp only [h, Complex.neg_im, Complex.inv_im]; ring
  have key : ∀ δ : ℝ, 0 < δ → δ < ‖w - a‖ → |v w| ≤ max M 0 + 2 * C * δ ^ (1 - p) * h δ w := by
    intro δ hδ hδw
    set O : Set ℂ := 𝕌 ∩ ball (a : ℂ) ρ ∩ (closedBall (a : ℂ) δ)ᶜ with hOdef
    have hO : IsOpen O := (isOpen_U.inter isOpen_ball).inter isClosed_closedBall.isOpen_compl
    have hOb : Bornology.IsBounded O := isBounded_ball.subset fun z hz => hz.1.2
    have hOmem : ∀ z ∈ O, z ∈ 𝕌 ∧ ‖z - a‖ < ρ ∧ δ < ‖z - a‖ := fun z hz =>
      ⟨hz.1.1, mem_ball_iff_norm.1 hz.1.2, by
        have h1 : ¬ ‖z - a‖ ≤ δ := fun h2 => hz.2 (mem_closedBall_iff_norm.2 h2)
        exact lt_of_not_ge h1⟩
    have hne : ∀ z : ℂ, z ∈ 𝕌 → z ≠ a := fun z hz h1 => by
      have h2 : 0 < z.im := hz
      rw [h1] at h2; simp at h2
    have hζ0 : ∀ z : ℂ, 0 < z.im → 0 < (ζ δ z).im := fun z hz => by
      rw [hζim δ z (hne z hz)]; exact mul_pos hz (by positivity)
    have hhpos : ∀ z : ℂ, 0 < z.im → 0 ≤ h δ z := fun z hz => by
      rw [hhdef]; exact div_nonneg (hζ0 z hz).le (Complex.normSq_nonneg _)
    have hharm : HarmonicOnNhd (h δ) O := by
      intro z hz
      obtain ⟨hzU, -, -⟩ := hOmem z hz
      have hz0 : z - a ≠ 0 := sub_ne_zero.2 (hne z hzU)
      have hζne : ζ δ z ≠ 0 := fun h1 => by
        have := hζ0 z hzU; rw [h1] at this; simp at this
      have h1 : AnalyticAt ℂ (fun z => ζ δ z) z :=
        (analyticAt_id.sub analyticAt_const).sub (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hz0)
      exact ((h1.inv hζne).neg).harmonicAt_im
    have hcw : 0 ≤ 2 * C * δ ^ (1 - p) := mul_nonneg (by positivity) (Real.rpow_nonneg hδ.le _)
    have main : ∀ s : ℝ, |s| ≤ 1 → ∀ z ∈ O, s * v z - max M 0 - 2 * C * δ ^ (1 - p) * h δ z ≤ 0 := by
      intro s hs
      have hsv : ∀ z, s * v z ≤ |v z| := fun z =>
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hs)
      refine N11_1FinMax.harm_max hO hOb (w := fun z => s * v z - max M 0 - 2 * C * δ ^ (1 - p) * h δ z)
        (fun z hz => ?_) (fun q hq η hη => ?_)
      · exact (((hv z (hOmem z hz).1).const_smul (c := s)).sub (harmonicAt_const _)).sub
          ((hharm z hz).const_smul (c := 2 * C * δ ^ (1 - p)))
      · rw [frontier, hO.interior_eq] at hq
        have hqc : q ∈ closure O := hq.1
        have hq0 : 0 ≤ q.im := by
          have h1 : closure O ⊆ {z : ℂ | 0 ≤ z.im} :=
            closure_minimal (fun z hz => le_of_lt (show 0 < z.im from (hOmem z hz).1))
              (isClosed_le continuous_const Complex.continuous_im)
          exact h1 hqc
        have hqρ : ‖q - a‖ ≤ ρ := by
          have h1 : closure O ⊆ closedBall (a : ℂ) ρ :=
            closure_minimal (fun z hz => ball_subset_closedBall hz.1.2) isClosed_closedBall
          exact mem_closedBall_iff_norm.1 (h1 hqc)
        have hqδ : δ ≤ ‖q - a‖ := by
          have h1 : closure O ⊆ {z : ℂ | δ ≤ ‖z - a‖} :=
            closure_minimal (fun z hz => (hOmem z hz).2.2.le)
              (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
          exact h1 hqc
        -- where the bound on `v` holds the comparison function is not needed
        have small : ∀ B : ℝ, B ≤ max M 0 → (∀ᶠ z in 𝓝[𝕌] q, |v z| ≤ B + η) →
            ∀ᶠ z in 𝓝[O] q, s * v z - max M 0 - 2 * C * δ ^ (1 - p) * h δ z ≤ η := by
          intro B hB h1
          have h2 := nhdsWithin_mono q (fun z hz => (hOmem z hz).1 : O ⊆ 𝕌) h1
          filter_upwards [h2, self_mem_nhdsWithin] with z hz hzO
          have h3 := mul_nonneg hcw (hhpos z (hOmem z hzO).1)
          linarith [hsv z]
        rcases hq0.eq_or_lt with h0 | h0
        · have e : q = (q.re : ℂ) := Complex.ext rfl (by simp [← h0])
          have hd : ‖q - a‖ = |q.re - a| := by
            conv_lhs => rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have h1 := hb q.re (by rw [← hd]; linarith) (by rw [← hd]; linarith) η hη
          rw [← e] at h1
          exact small K ((le_max_right _ _).trans (le_max_left _ _)) h1
        · rcases hqρ.lt_or_eq with hlt | heq
          · have heqδ : ‖q - a‖ = δ := by
              refine le_antisymm (le_of_not_gt fun hgt => hq.2 ?_) hqδ
              refine ⟨⟨h0, mem_ball_iff_norm.2 hlt⟩, fun h1 => ?_⟩
              exact absurd (mem_closedBall_iff_norm.1 h1) (not_le.2 hgt)
            have hqa : q ≠ a := fun h1 => by rw [h1] at h0; simp at h0
            have hζq : ζ δ q = ((2 * q.im : ℝ) : ℂ) * Complex.I := by
              have h1 : (δ : ℂ) ^ 2 = (q - a) * (starRingEnd ℂ) (q - a) := by
                rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, heqδ]; push_cast; ring
              have h2 : (q - (a : ℂ)) ≠ 0 := sub_ne_zero.2 hqa
              simp only [ζ]
              rw [h1, mul_div_cancel_left₀ _ h2, Complex.sub_conj]
              simp
            have hhq : h δ q = 1 / (2 * q.im) := by
              have h1 : 2 * q.im ≠ 0 := by positivity
              rw [hhdef, hζq]
              simp [Complex.normSq_apply]
            have hhc : ContinuousAt (h δ) q := by
              have h1 : ζ δ q ≠ 0 := by
                intro h2
                have := hζ0 q h0
                rw [h2] at this; simp at this
              have h3 : (q - (a : ℂ)) ≠ 0 := sub_ne_zero.2 hqa
              have h2 : AnalyticAt ℂ (fun z => ζ δ z) q :=
                (analyticAt_id.sub analyticAt_const).sub (analyticAt_const.div (analyticAt_id.sub analyticAt_const) h3)
              exact ((h2.inv h1).neg).harmonicAt_im.1.continuousAt
            have hvc : ContinuousAt v q := (hv q h0).1.continuousAt
            have hDc : ContinuousAt (fun z => s * v z - max M 0 - 2 * C * δ ^ (1 - p) * h δ z) q :=
              ((continuousAt_const.mul hvc).sub continuousAt_const).sub (continuousAt_const.mul hhc)
            have hle : s * v q - max M 0 - 2 * C * δ ^ (1 - p) * h δ q ≤ 0 := by
              have h1 : |v q| ≤ C * q.im ^ (-p) := hg q h0 (by rw [heqδ]; exact hδw.trans (hwa.trans hρr))
              have h2 : q.im ≤ δ := by
                rw [← heqδ]
                have := Complex.im_le_norm (q - a)
                simpa using this
              have h3 : q.im ^ (1 - p) ≤ δ ^ (1 - p) := Real.rpow_le_rpow h0.le h2 (by linarith)
              have h4 : q.im ^ (-p) = q.im ^ (1 - p) / q.im := by
                rw [show -p = (1 - p) - 1 by ring, Real.rpow_sub h0, Real.rpow_one]
              have h5 : C * q.im ^ (-p) ≤ 2 * C * δ ^ (1 - p) * h δ q := by
                rw [h4, hhq]
                have h6 : 2 * C * δ ^ (1 - p) * (1 / (2 * q.im)) = C * (δ ^ (1 - p) / q.im) := by
                  field_simp
                rw [h6]
                exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 h0.le) hC
              linarith [hsv q, le_max_right M 0]
            exact (hDc.eventually (ge_mem_nhds (lt_of_le_of_lt hle hη))).filter_mono nhdsWithin_le_nhds
          · have h1 := hB₀ q ⟨mem_sphere_iff_norm.2 heq, h0.le⟩
            exact small B₀ ((le_max_left _ _).trans (le_max_left _ _))
              (h1.mono fun z hz => hz.trans (by linarith))
    have hwO : w ∈ O := by
      refine ⟨⟨hw, mem_ball_iff_norm.2 hwa⟩, fun h1 => ?_⟩
      exact absurd (mem_closedBall_iff_norm.1 h1) (not_le.2 hδw)
    have h1 := main 1 (by simp) w hwO
    have h2 := main (-1) (by simp) w hwO
    rw [abs_le]
    constructor <;> linarith
  -- let the inner radius tend to zero
  have hw0 : 0 < ‖w - a‖ := by
    have hwim : 0 < w.im := hw
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h1 => ?_)
    rw [h1] at hwim; simp at hwim
  have hlim : Tendsto (fun δ : ℝ => max M 0 + 2 * C * δ ^ (1 - p) * h δ w) (𝓝[>] 0) (𝓝 (max M 0)) := by
    have h1 : Tendsto (fun δ : ℝ => δ ^ (1 - p)) (𝓝[>] 0) (𝓝 0) := by
      have h2 := (Real.continuousAt_rpow_const 0 (1 - p) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith : (1 - p) ≠ 0)] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hζc : ContinuousAt (fun δ : ℝ => ζ δ w) 0 := by
      show ContinuousAt (fun δ : ℝ => (w - a) - (δ : ℂ) ^ 2 / (w - a)) 0
      exact continuousAt_const.sub ((Complex.continuous_ofReal.continuousAt.pow 2).div_const _)
    have hζ0 : ζ 0 w ≠ 0 := by
      simp only [ζ, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero]
      exact norm_pos_iff.1 hw0
    have hhc : ContinuousAt (fun δ : ℝ => h δ w) 0 :=
      Complex.continuous_im.continuousAt.comp (hζc.inv₀ hζ0).neg
    have h3 := (h1.const_mul (2 * C)).mul (hhc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
    have h4 := h3.const_add (max M 0)
    simpa using h4
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hw0] with δ hδ
  exact key δ hδ.1 hδ.2

/-- **A harmonic function bounded at all but finitely many boundary points is bounded.** -/
theorem bdd_of_boundary {u : ℂ → ℝ} (hu : HarmonicOnNhd u 𝕌) {C p K : ℝ} (hC : 0 ≤ C) (hp0 : 0 ≤ p) (hp : p < 1)
    (hg : ∀ w ∈ 𝕌, |u w| ≤ C * (w.im / (1 + ‖w‖ ^ 2)) ^ (-p)) {E : Set ℝ} (hE : E.Finite)
    (hb : ∀ x : ℝ, x ∉ E → ∀ η > 0, ∀ᶠ w in 𝓝[𝕌] (x : ℂ), |u w| ≤ K + η) :
    ∃ B : ℝ, ∀ w ∈ 𝕌, |u w| ≤ B := by
  have hgr : ∀ (v : ℂ → ℝ), (∀ w ∈ 𝕌, |v w| ≤ C * (w.im / (1 + ‖w‖ ^ 2)) ^ (-p)) → ∀ (a r : ℝ), 0 < r →
      ∀ w ∈ 𝕌, ‖w - a‖ < r → |v w| ≤ C * (1 + (|a| + r) ^ 2) ^ p * w.im ^ (-p) := by
    intro v hv a r hr w hw hwa
    have hwim : 0 < w.im := hw
    have hn : ‖w‖ ≤ |a| + r := by
      have h1 := norm_le_norm_add_norm_sub' w (a : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      linarith
    refine (hv w hw).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [Real.div_rpow hwim.le (by positivity), Real.rpow_neg (by positivity : (0:ℝ) ≤ 1 + ‖w‖ ^ 2), div_inv_eq_mul,
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hwim.le _)
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg w, abs_nonneg a]) hp0
  -- near a real point
  have hloc : ∀ (v : ℂ → ℝ) (F : Set ℝ), HarmonicOnNhd v 𝕌 →
      (∀ w ∈ 𝕌, |v w| ≤ C * (w.im / (1 + ‖w‖ ^ 2)) ^ (-p)) → F.Finite →
      (∀ x : ℝ, x ∉ F → ∀ η > 0, ∀ᶠ w in 𝓝[𝕌] (x : ℂ), |v w| ≤ K + η) →
      ∀ a : ℝ, ∃ r > 0, ∃ B : ℝ, ∀ w ∈ 𝕌, ‖w - a‖ < r → |v w| ≤ B := by
    intro v F hv hvg hF hvb a
    obtain ⟨r, hr, hrF⟩ : ∃ r > 0, ∀ x : ℝ, 0 < |x - a| → |x - a| < r → x ∉ F := by
      have h1 : (F \ {a})ᶜ ∈ 𝓝 a := (hF.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
      obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 h1
      refine ⟨r, hr, fun x hx hxr hxF => ?_⟩
      have h3 : x ∈ ball a r := by rwa [mem_ball, Real.dist_eq]
      refine h2 h3 ⟨hxF, fun h4 => ?_⟩
      rw [mem_singleton_iff.1 h4, sub_self, abs_zero] at hx
      exact lt_irrefl _ hx
    obtain ⟨B, hB⟩ := bdd_near (K := K) hv (a := a) hr hp (C := C * (1 + (|a| + r) ^ 2) ^ p)
      (by positivity) hp0 (hgr v hvg a r hr) fun x hx hxr => hvb x (hrF x hx hxr)
    exact ⟨r / 2, by positivity, B, hB⟩
  -- the chart at infinity
  set v : ℂ → ℝ := fun w => u (-w⁻¹) with hv
  have hinv : ∀ w ∈ 𝕌, -w⁻¹ ∈ 𝕌 := fun w hw => by
    have hwim : 0 < w.im := hw
    have h0 : w ≠ 0 := fun h => by rw [h] at hwim; simp at hwim
    show 0 < (-w⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hwim (Complex.normSq_pos.2 h0)
  have hvh : HarmonicOnNhd v 𝕌 := fun w hw => by
    have hwim : 0 < w.im := hw
    have h0 : w ≠ 0 := fun h => by rw [h] at hwim; simp at hwim
    have h1 : AnalyticAt ℂ (fun w : ℂ => -w⁻¹) w := (analyticAt_id.inv h0).neg
    exact N4_1.harmonicAt_comp (m := u) (f := fun w : ℂ => -w⁻¹) (hu _ (hinv w hw)) h1
  have hvg : ∀ w ∈ 𝕌, |v w| ≤ C * (w.im / (1 + ‖w‖ ^ 2)) ^ (-p) := fun w hw => by
    have hwim : 0 < w.im := hw
    have h0 : w ≠ 0 := fun h => by rw [h] at hwim; simp at hwim
    have h1 : (-w⁻¹).im / (1 + ‖-w⁻¹‖ ^ 2) = w.im / (1 + ‖w‖ ^ 2) := by
      have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h0)
      rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg, norm_neg, norm_inv, Complex.normSq_eq_norm_sq, inv_pow]
      have hn1 : ‖w‖ ^ 2 + 1 ≠ 0 := by positivity
      have hn2 : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    have h2 := hg _ (hinv w hw)
    rwa [h1] at h2
  set F : Set ℝ := {0} ∪ (fun x : ℝ => -x⁻¹) '' E with hFdef
  have hF : F.Finite := (finite_singleton _).union (hE.image _)
  have hvb : ∀ x : ℝ, x ∉ F → ∀ η > 0, ∀ᶠ w in 𝓝[𝕌] (x : ℂ), |v w| ≤ K + η := by
    intro x hx η hη
    have hx0 : x ≠ 0 := fun h => hx (Or.inl h)
    have hxE : -x⁻¹ ∉ E := fun h => hx (Or.inr ⟨_, h, by simp⟩)
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0
    have h1 : Tendsto (fun w : ℂ => -w⁻¹) (𝓝[𝕌] (x : ℂ)) (𝓝[𝕌] ((-x⁻¹ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : ContinuousAt (fun w : ℂ => -w⁻¹) (x : ℂ) := (continuousAt_inv₀ hxC).neg
        have h3 : -(x : ℂ)⁻¹ = ((-x⁻¹ : ℝ) : ℂ) := by push_cast; ring
        rw [← h3]
        exact h2.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with w hw using hinv w hw
    exact h1.eventually (hb _ hxE η hη)
  -- near infinity
  obtain ⟨r, hr, B₁, hB₁⟩ := hloc v F hvh hvg hF hvb 0
  have hfar : ∀ w ∈ 𝕌, r⁻¹ < ‖w‖ → |u w| ≤ B₁ := by
    intro w hw hwr
    have h1 := hB₁ _ (hinv w hw) (by
      rw [Complex.ofReal_zero, sub_zero, norm_neg, norm_inv]
      exact inv_lt_of_inv_lt₀ hr hwr)
    have h2 : -(-w⁻¹)⁻¹ = w := by rw [inv_neg, inv_inv, neg_neg]
    simpa only [hv, h2] using h1
  -- the rest is compact
  have hS : IsCompact ({w : ℂ | 0 ≤ w.im} ∩ closedBall 0 r⁻¹) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const Complex.continuous_im)
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℝ, ∀ w ∈ ({w : ℂ | 0 ≤ w.im} ∩ closedBall 0 r⁻¹) ∩ 𝕌, |u w| ≤ B := by
    refine hS.induction_on (p := fun S => ∃ B : ℝ, ∀ w ∈ S ∩ 𝕌, |u w| ≤ B) ⟨0, by simp⟩
      (fun s t hst ⟨B, hB⟩ => ⟨B, fun w hw => hB w ⟨hst hw.1, hw.2⟩⟩) ?_ ?_
    · rintro s t ⟨B, hB⟩ ⟨B', hB'⟩
      refine ⟨max B B', fun w hw => ?_⟩
      rcases hw.1 with h | h
      · exact (hB w ⟨h, hw.2⟩).trans (le_max_left _ _)
      · exact (hB' w ⟨h, hw.2⟩).trans (le_max_right _ _)
    · rintro w ⟨hw1, -⟩
      have key : ∃ B : ℝ, ∀ᶠ z in 𝓝[𝕌] w, |u z| ≤ B := by
        rcases (show 0 ≤ w.im from hw1).lt_or_eq with h | h
        · have h1 := ((hu w h).1.continuousAt.abs).eventually (gt_mem_nhds (lt_add_one |u w|))
          exact ⟨_, (h1.mono fun z hz => le_of_lt hz).filter_mono nhdsWithin_le_nhds⟩
        · have e : w = (w.re : ℂ) := Complex.ext rfl (by simp [← h])
          obtain ⟨s, hs, B, hB⟩ := hloc u E hu hg hE hb w.re
          refine ⟨B, ?_⟩
          have h1 : ball w s ∈ 𝓝[𝕌] w := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hs)
          filter_upwards [h1, self_mem_nhdsWithin] with z hz hzU
          refine hB z hzU ?_
          rw [← e]
          exact mem_ball_iff_norm.1 hz
      obtain ⟨B, hB⟩ := key
      obtain ⟨O, hO, hwO, hOB⟩ := mem_nhdsWithin.1 hB
      exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hwO), B, fun y hy => hOB hy⟩
  refine ⟨max B₁ B₂, fun w hw => ?_⟩
  rcases le_or_gt ‖w‖ r⁻¹ with h | h
  · exact (hB₂ w ⟨⟨le_of_lt (show 0 < w.im from hw), mem_closedBall_zero_iff.2 h⟩, hw⟩).trans (le_max_right _ _)
  · exact (hfar w hw h).trans (le_max_left _ _)

end IGBlueprint.Lib.G19
