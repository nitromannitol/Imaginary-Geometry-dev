import IGBlueprint.Lib.N20_2ColC

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

/-! # Lemma force: the tip and the domain near the force point

Deterministic consequences of the collar (IG.tex 8727-8733), for a disk-generated radial
evolution whose force point `cis v` is followed on a window:

* `radialTip_not_mem`: on a window `[0, t]` the tip at time `t` avoids the ball of radius
  `(1 - E)/4 · c` around the starting force point. The points of the ball are carried to within
  `s_t / 4` of the force point, while the tip is the limit of preimages of points near the
  driver, at distance `2 s_t` from the force point.
* `disjoint_closure`: if the gap closes at `τ` (`s_τ = 0`), no point of the ball of radius
  `(1 - E)/8 · c` lies in the closure of the domain at `τ`, since its trajectory would reach the
  circle at time `τ`.
* `radialTip_mem_closure`, `radialDomain_anti`: the tip lies in the closure of the domain, and
  domains decrease. -/

namespace IGBlueprint.Lib.N20_2

open IGBlueprint IGBlueprint.Lib

/-- Radial approach to a point of the circle. -/
def rseq (ζ₀ : ℂ) (n : ℕ) : ℂ := ((1 - 1 / ((n : ℝ) + 1) / 2 : ℝ) : ℂ) * ζ₀

theorem tendsto_rseq (ζ₀ : ℂ) : Tendsto (rseq ζ₀) atTop (𝓝 ζ₀) := by
  have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1) / 2 : ℝ)) atTop (𝓝 (1 - 0 / 2)) :=
    tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2)
  have h2 := (Complex.continuous_ofReal.tendsto _).comp h1 |>.mul_const ζ₀
  have e : (((1 - 0 / 2 : ℝ) : ℂ)) * ζ₀ = ζ₀ := by simp
  rw [e] at h2
  exact h2

theorem rseq_mem {ζ₀ : ℂ} (h : ‖ζ₀‖ = 1) (n : ℕ) : rseq ζ₀ n ∈ D := by
  have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  show _ ∈ ball (0 : ℂ) 1
  rw [mem_ball_zero_iff, rseq, norm_mul, h, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
  linarith

theorem mem_closure_D {ζ₀ : ℂ} (h : ‖ζ₀‖ = 1) : ζ₀ ∈ closure D := by
  show _ ∈ closure (ball (0 : ℂ) 1)
  rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, h]

theorem tendsto_radialInv {W : Angle} {t : ℝ≥0} (hg : diskGenerated W t) {ζ₀ : ℂ}
    (h : ‖ζ₀‖ = 1) :
    Tendsto (fun n => radialInv W t (rseq ζ₀ n)) atTop (𝓝 (radialInv W t ζ₀)) :=
  ((hg.1 ζ₀ (mem_closure_D h)).tendsto).comp (tendsto_nhdsWithin_iff.2
    ⟨tendsto_rseq ζ₀, Eventually.of_forall fun n => subset_closure (rseq_mem h n)⟩)

theorem radialInv_mem {W : Angle} {t : ℝ≥0} (hg : diskGenerated W t) {ζ : ℂ} (hζ : ζ ∈ D) :
    radialInv W t ζ ∈ radialDomain W t := hg.2.2.1.mapsTo hζ

theorem radialMap_radialInv {W : Angle} {t : ℝ≥0} (hg : diskGenerated W t) {ζ : ℂ}
    (hζ : ζ ∈ D) : radialMap W t (radialInv W t ζ) = ζ := hg.2.2.2.1.1 hζ

theorem mem_D_of_mem {W : Angle} {t : ℝ≥0} {z : ℂ} (hz : z ∈ radialDomain W t) : z ∈ D := by
  obtain ⟨y, hy⟩ := hz
  have := hy.2.1 ⟨le_rfl, t.coe_nonneg⟩
  rwa [hy.1] at this

/-- The tip lies in the closure of the domain. -/
theorem radialTip_mem_closure {W : Angle} {t : ℝ≥0} (hg : diskGenerated W t) :
    radialTip W t ∈ closure (radialDomain W t) :=
  mem_closure_of_tendsto (tendsto_radialInv hg (norm_cis _))
    (Eventually.of_forall fun n => radialInv_mem hg (rseq_mem (norm_cis _) n))

/-- A disk solution restricts to shorter windows. -/
theorem diskSol_restrict {W : Angle} {s t : ℝ≥0} (hst : s ≤ t) {z : ℂ} {y : ℝ → ℂ}
    (hy : DiskSol W t z y) : DiskSol W s z y := by
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 t := Icc_subset_Icc le_rfl (NNReal.coe_le_coe.2 hst)
  exact ⟨hy.1, hy.2.1.mono_left hsub, fun u hu => (hy.2.2 u (hsub hu)).mono hsub⟩

/-- Domains decrease. -/
theorem radialDomain_anti {W : Angle} {s t : ℝ≥0} (hst : s ≤ t) :
    radialDomain W t ⊆ radialDomain W s := fun _ ⟨y, hy⟩ => ⟨y, diskSol_restrict hst hy⟩

/-- **The tip avoids the collar ball.** -/
theorem radialTip_not_mem {W : Angle} {v : ℝ → ℝ} {t : ℝ≥0} (hC : ColHyp W v t)
    (hg : diskGenerated W t) {E c : ℝ} (hE0 : 0 < E) (hE1 : E < 1) {A : ℝ → ℝ} (hA0 : A 0 = 0)
    (hA : ∀ r ∈ Icc 0 (t : ℝ), HasDerivWithinAt A (1 / (2 * sg W v r ^ 2)) (Icc 0 (t : ℝ)) r)
    (hc : ∀ r ∈ Icc 0 (t : ℝ), c ≤ sg W v r * Real.exp (E * A r)) :
    radialTip W t ∉ ball (cis (v 0)) ((1 - E) / 4 * c) := by
  intro hmem
  set ζ₀ := cis (W t) with hζ₀
  have hζ₀n : ‖ζ₀‖ = 1 := norm_cis _
  have htT : (t : ℝ) ∈ Icc 0 (t : ℝ) := ⟨t.coe_nonneg, le_rfl⟩
  have hs := hC.hs t htT
  rw [Real.toNNReal_coe] at hs
  have hsg : sg W v t = Real.sin ((v t - W t) / 2) := by
    unfold sg; rw [Real.toNNReal_coe]
  have hev : ∀ᶠ n in atTop, ‖rseq ζ₀ n - cis (v t)‖ ≤ sg W v t / 4 := by
    filter_upwards [(tendsto_radialInv hg hζ₀n).eventually (isOpen_ball.mem_nhds hmem)]
      with n hn
    have hD := rseq_mem hζ₀n n
    have hz := radialInv_mem hg hD
    have hzD := mem_D_of_mem hz
    obtain ⟨y, hy, hb⟩ := hC.exists_diskSol rfl hE0 hE1 hA0 hA hc (mem_ball_zero_iff.1 hzD)
      (mem_ball_iff_norm.1 hn)
    have h1 := radialMap_eq hy
    rw [radialMap_radialInv hg hD] at h1
    have h2 := hb t htT
    rw [← h1] at h2
    have h3 : (1 - E) / 4 * sg W v t ≤ sg W v t / 4 := by
      have : 0 ≤ sg W v t := by rw [hsg]; exact hs.le
      nlinarith
    linarith
  have hlim := le_of_tendsto ((tendsto_rseq ζ₀).sub_const (cis (v t))).norm hev
  rw [hζ₀, norm_cis_sub_cis hs.le, ← hsg] at hlim
  rw [hsg] at hlim
  linarith

/-- **After the gap closes, the collar ball is outside the closure of the domain.** -/
theorem disjoint_closure {W : Angle} {v : ℝ → ℝ} {τ : ℝ≥0} (hτ : 0 < (τ : ℝ))
    (hC : ∀ s ∈ Ico 0 (τ : ℝ), ColHyp W v s) {E c : ℝ} (hE0 : 0 < E) (hE1 : E < 1)
    {A : ℝ → ℝ} (hA0 : A 0 = 0)
    (hA : ∀ s ∈ Ico 0 (τ : ℝ), ∀ r ∈ Icc 0 s,
      HasDerivWithinAt A (1 / (2 * sg W v r ^ 2)) (Icc 0 s) r)
    (hc : ∀ r ∈ Ico 0 (τ : ℝ), c ≤ sg W v r * Real.exp (E * A r))
    (hvc : ContinuousAt v τ) (hsc : ContinuousAt (sg W v) τ) (hs0 : sg W v τ = 0) :
    Disjoint (ball (cis (v 0)) ((1 - E) / 8 * c)) (closure (radialDomain W τ)) := by
  rw [Set.disjoint_left]
  intro z hz hcl
  have hc0 : 0 < c := by
    have h1 := hc 0 ⟨le_rfl, hτ⟩
    have hzb := mem_ball_iff_norm.1 hz
    have : 0 < (1 - E) / 8 * c := lt_of_le_of_lt (norm_nonneg _) hzb
    exact pos_of_mul_pos_right this (by linarith)
  obtain ⟨z', hz', hd⟩ := Metric.mem_closure_iff.1 hcl ((1 - E) / 8 * c) (by
    have : 0 < 1 - E := by linarith
    positivity)
  have hz'b : ‖z' - cis (v 0)‖ < (1 - E) / 4 * c := by
    have h1 := mem_ball_iff_norm.1 hz
    rw [dist_eq_norm] at hd
    calc ‖z' - cis (v 0)‖ ≤ ‖z - z'‖ + ‖z - cis (v 0)‖ := by
          rw [show z' - cis (v 0) = (z - cis (v 0)) - (z - z') by ring]
          exact (norm_sub_le _ _).trans (le_of_eq (add_comm _ _))
      _ < (1 - E) / 8 * c + (1 - E) / 8 * c := add_lt_add hd h1
      _ = (1 - E) / 4 * c := by ring
  obtain ⟨y, hy⟩ := hz'
  have hz'D : ‖z'‖ < 1 := by
    have := hy.2.1 ⟨le_rfl, τ.coe_nonneg⟩
    rw [hy.1] at this
    exact mem_ball_zero_iff.1 this
  -- the bound before `τ`
  have hb : ∀ s ∈ Ico 0 (τ : ℝ), ‖y s - cis (v s)‖ < (1 - E) / 4 * sg W v s := by
    intro s hs
    have hsT : ((s.toNNReal : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s hs.1
    obtain ⟨y', hy', hb'⟩ := (hC s hs).exists_diskSol hsT.symm hE0 hE1 hA0 (hA s hs)
      (fun r hr => hc r ⟨hr.1, lt_of_le_of_lt hr.2 hs.2⟩) hz'D hz'b
    have hle : s.toNNReal ≤ τ := by
      rw [← NNReal.coe_le_coe, hsT]; exact hs.2.le
    have heq := diskSol_unique (diskSol_restrict hle hy) hy' ⟨hs.1, hsT.symm ▸ le_rfl⟩
    rw [heq]
    exact hb' s ⟨hs.1, le_rfl⟩
  -- pass to the limit at `τ`
  have hyc : ContinuousWithinAt y (Icc 0 (τ : ℝ)) τ :=
    diskSol_continuousOn hy τ ⟨τ.coe_nonneg, le_rfl⟩
  have hmemI : Icc 0 (τ : ℝ) ∈ 𝓝[<] (τ : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsLT hτ) Ioo_subset_Icc_self
  have hyt : Tendsto y (𝓝[<] (τ : ℝ)) (𝓝 (y τ)) := (hyc.mono_of_mem_nhdsWithin hmemI).tendsto
  have hvt : Tendsto (fun s => cis (v s)) (𝓝[<] (τ : ℝ)) (𝓝 (cis (v τ))) := by
    have : Continuous cis := by
      unfold cis
      exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    exact ((this.tendsto _).comp hvc.tendsto).mono_left nhdsWithin_le_nhds
  have hst : Tendsto (sg W v) (𝓝[<] (τ : ℝ)) (𝓝 0) := by
    rw [← hs0]; exact hsc.tendsto.mono_left nhdsWithin_le_nhds
  have hF : Tendsto (fun s => ‖y s - cis (v s)‖ - (1 - E) / 4 * sg W v s) (𝓝[<] (τ : ℝ))
      (𝓝 (‖y τ - cis (v τ)‖ - (1 - E) / 4 * 0)) :=
    (hyt.sub hvt).norm.sub (hst.const_mul _)
  have hev : ∀ᶠ s in 𝓝[<] (τ : ℝ), ‖y s - cis (v s)‖ - (1 - E) / 4 * sg W v s ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT hτ] with s hs
    have := hb s ⟨hs.1.le, hs.2⟩
    linarith
  have hlim := le_of_tendsto hF hev
  rw [mul_zero, sub_zero] at hlim
  have hyτ : y τ = cis (v τ) := by
    have := norm_nonneg (y τ - cis (v τ))
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hlim this))
  have := hy.2.1 ⟨τ.coe_nonneg, le_rfl⟩
  rw [hyτ] at this
  change cis (v τ) ∈ ball (0 : ℂ) 1 at this
  rw [mem_ball_zero_iff, norm_cis] at this
  exact lt_irrefl _ this

end IGBlueprint.Lib.N20_2
