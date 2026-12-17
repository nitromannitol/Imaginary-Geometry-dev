import IGBlueprint.Lib.N29_1B

/-!
# Node 29.1, step 5a: boundary values of the log of the reciprocal disk map

For the reciprocal disk map `f` the normalized log of `diskB t f` has boundary values at every
point `p` of the closed disk with `f p` finite and nonzero; near such a point they are
`C + log (Bext q / Bext p)` with the continuous extension `Bext q = e^{-t} q f(q)`, so the
boundary value is continuous within the closed disk and is a logarithm of `Bext`.
A continuous logarithm on an interval of a function staying near its initial value changes by
the principal logarithm of the ratio.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- The continuous extension of `diskB` off the center. -/
def extB (t : ℝ) (f : SphereMap) (q : ℂ) : ℂ := (Real.exp (-t) : ℂ) * q * value (f (pt q))

/-- The boundary values of the normalized log of `diskB`. -/
def bdLog (t : ℝ) (f : SphereMap) (q : ℂ) : ℂ := limUnder (𝓝[D] q) (logAt D (diskB t f) 0 0)

theorem closure_D_eq : closure D = Metric.closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero

theorem tendsto_pt_within {q : ℂ} : Tendsto pt (𝓝[closure D] q) (𝓝[closure disc] (pt q)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨(OnePoint.continuous_coe.tendsto q).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, hz, rfl⟩

theorem extB_continuousWithinAt {t : ℝ} {f : SphereMap} (hc : ContinuousOn f (closure disc))
    {q : ℂ} (hq : q ∈ closure D) {w : ℂ} (hfq : f (pt q) = pt w) :
    ContinuousWithinAt (extB t f) (closure D) q := by
  have hptq : pt q ∈ closure disc :=
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨q, hq, rfl⟩
  have h1 : Tendsto (fun z => f (pt z)) (𝓝[closure D] q) (𝓝 (pt w)) := by
    have := (hc _ hptq).tendsto.comp tendsto_pt_within
    rwa [hfq] at this
  have h2 : Tendsto (fun z => value (f (pt z))) (𝓝[closure D] q) (𝓝 w) :=
    (tendsto_value_pt w).comp h1
  have h3 := (tendsto_const_nhds (x := (Real.exp (-t) : ℂ))).mul
    ((tendsto_id (x := 𝓝[closure D] q)).mono_left le_rfl |>.mono_right (nhdsWithin_le_nhds)) |>.mul h2
  show Tendsto (extB t f) (𝓝[closure D] q) (𝓝 (extB t f q))
  have : extB t f q = (Real.exp (-t) : ℂ) * q * w := by
    simp only [extB, hfq]
    rfl
  rw [this]
  exact h3

theorem diskB_eq_extB {t : ℝ} {f : SphereMap} {z : ℂ} (hz : z ≠ 0) : diskB t f z = extB t f z := by
  rw [diskB_of_ne hz]
  rfl

section Local

variable {K : Set ℂ} {t : ℝ} {f : SphereMap}

/-- **Local structure of the boundary log.** -/
theorem bdLog_local (hf : reciprocalDisk K t f) (hK : (0 : ℂ) ∈ K) {p : ℂ} (hp : p ∈ closure D)
    {w : ℂ} (hw : w ≠ 0) (hfp : f (pt p) = pt w) :
    ∃ δ > 0, ∃ C : ℂ, ∀ q ∈ closure D ∩ Metric.ball p δ,
      extB t f q / extB t f p ∈ Complex.slitPlane ∧
      Tendsto (logAt D (diskB t f) 0 0) (𝓝[D] q)
        (𝓝 (C + Complex.log (extB t f q / extB t f p))) := by
  obtain ⟨hld, -, hle⟩ := logAt_diskB hf hK
  set g := logAt D (diskB t f) 0 0
  have hc : ContinuousOn f (closure disc) := hf.1.2
  set a := extB t f p
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [hf.2.1] at hfp
    exact OnePoint.coe_ne_infty w hfp.symm
  have ha0 : a ≠ 0 := by
    show (Real.exp (-t) : ℂ) * p * value (f (pt p)) ≠ 0
    rw [hfp]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hp0) hw
  have hcont := extB_continuousWithinAt (t := t) hc hp hfp
  have hq1 : Tendsto (fun q => extB t f q / a) (𝓝[closure D] p) (𝓝 1) := by
    have := hcont.tendsto.div_const a
    rwa [div_self ha0] at this
  obtain ⟨δ, hδ, hδq⟩ := Metric.tendsto_nhdsWithin_nhds.1 hq1 (1 / 2) one_half_pos
  have hnear : ∀ q ∈ closure D ∩ Metric.ball p δ, ‖extB t f q / a - 1‖ < 1 / 2 := by
    intro q hq
    have := hδq hq.1 (by rw [← Metric.mem_ball]; exact hq.2)
    rwa [dist_eq_norm] at this
  have hslit : ∀ q ∈ closure D ∩ Metric.ball p δ, extB t f q / a ∈ Complex.slitPlane := by
    intro q hq
    have hsplit : extB t f q / a = 1 + (extB t f q / a - 1) := by ring
    rw [hsplit]
    exact Complex.mem_slitPlane_of_norm_lt_one ((hnear q hq).trans one_half_lt_one)
  have hne : ∀ q ∈ closure D ∩ Metric.ball p δ, extB t f q ≠ 0 := by
    intro q hq h
    have := hnear q hq
    rw [h, zero_div, zero_sub, norm_neg, norm_one] at this
    linarith
  have hqne : ∀ q ∈ closure D ∩ Metric.ball p δ, q ≠ 0 := by
    intro q hq h
    apply hne q hq
    rw [h]
    simp [extB]
  set S := D ∩ Metric.ball p δ
  have hSsub : S ⊆ closure D ∩ Metric.ball p δ := fun q hq => ⟨subset_closure hq.1, hq.2⟩
  obtain ⟨z₀, hz₀⟩ : S.Nonempty := by
    obtain ⟨z, hzD, hz⟩ := Metric.mem_closure_iff.1 hp δ hδ
    exact ⟨z, hzD, by rw [Metric.mem_ball, dist_comm]; exact hz⟩
  set h := fun z => g z - Complex.log (extB t f z / a)
  have hBc : ContinuousOn (diskB t f) D := (diskB_diffOn hf hK).continuousOn
  have hEc : ContinuousOn (extB t f) S := by
    intro z hz
    have : diskB t f =ᶠ[𝓝 z] extB t f := by
      filter_upwards [isOpen_ne.mem_nhds (hqne z (hSsub hz))] with x hx
      exact diskB_eq_extB hx
    exact ((hBc.continuousAt (isOpen_D'.mem_nhds hz.1)).congr this).continuousWithinAt
  have hhc : ContinuousOn h S := by
    apply (hld.continuousOn.mono inter_subset_left).sub
    intro z hz
    exact ContinuousWithinAt.clog ((hEc z hz).div_const a) (hslit z (hSsub hz))
  have hhe : ∀ z ∈ S, Complex.exp (h z) = a := by
    intro z hz
    show Complex.exp (g z - Complex.log (extB t f z / a)) = a
    rw [Complex.exp_sub, Complex.exp_log (div_ne_zero (hne z (hSsub hz)) ha0), hle z hz.1,
      diskB_eq_extB (hqne z (hSsub hz))]
    field_simp [hne z (hSsub hz)]
  have hS : IsPreconnected S :=
    ((convex_ball (0 : ℂ) 1).inter (convex_ball p δ)).isPreconnected
  have hconst := eqOn_of_exp_const hS hhc hhe hz₀
  refine ⟨δ, hδ, h z₀, fun q hq => ⟨hslit q hq, ?_⟩⟩
  have hqD : (𝓝[D] q) ≤ 𝓝[closure D] q := nhdsWithin_mono _ subset_closure
  have hEq : Tendsto (extB t f) (𝓝[D] q) (𝓝 (extB t f q)) := by
    obtain ⟨w', hw'⟩ : ∃ w', f (pt q) = pt w' := by
      have h0 := hne q hq
      by_contra hcon
      push_neg at hcon
      apply h0
      have : f (pt q) = pole := by
        by_contra hpole
        obtain ⟨w', hw'⟩ := OnePoint.ne_infty_iff_exists.1 hpole
        exact hcon w' hw'.symm
      simp only [extB, this]
      show _ * value OnePoint.infty = 0
      simp [value]
    exact (extB_continuousWithinAt (t := t) hc hq.1 hw').tendsto.mono_left hqD
  have hlog : Tendsto (fun z => h z₀ + Complex.log (extB t f z / a)) (𝓝[D] q)
      (𝓝 (h z₀ + Complex.log (extB t f q / a))) :=
    tendsto_const_nhds.add (((continuousAt_clog (hslit q hq)).tendsto).comp (hEq.div_const a))
  apply hlog.congr'
  have hmem : S ∈ 𝓝[D] q :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hq.2))
  filter_upwards [hmem] with z hz
  have := hconst z hz
  show h z₀ + Complex.log (extB t f z / a) = g z
  rw [← this]
  show g z - Complex.log (extB t f z / a) + Complex.log (extB t f z / a) = g z
  ring

/-- The boundary log is continuous within the closed disk and is a logarithm of `extB`. -/
theorem bdLog_props (hf : reciprocalDisk K t f) (hK : (0 : ℂ) ∈ K) {p : ℂ} (hp : p ∈ closure D)
    {w : ℂ} (hw : w ≠ 0) (hfp : f (pt p) = pt w) :
    ContinuousWithinAt (bdLog t f) (closure D) p ∧
      Complex.exp (bdLog t f p) = extB t f p ∧
      Tendsto (logAt D (diskB t f) 0 0) (𝓝[D] p) (𝓝 (bdLog t f p)) := by
  obtain ⟨δ, hδ, C, hloc⟩ := bdLog_local hf hK hp hw hfp
  have hval : ∀ q ∈ closure D ∩ Metric.ball p δ,
      bdLog t f q = C + Complex.log (extB t f q / extB t f p) := by
    intro q hq
    haveI : (𝓝[D] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq.1
    exact (hloc q hq).2.limUnder_eq
  have hpmem : p ∈ closure D ∩ Metric.ball p δ := ⟨hp, Metric.mem_ball_self hδ⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [hf.2.1] at hfp
    exact OnePoint.coe_ne_infty w hfp.symm
  have ha0 : extB t f p ≠ 0 := by
    show (Real.exp (-t) : ℂ) * p * value (f (pt p)) ≠ 0
    rw [hfp]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') hp0) hw
  refine ⟨?_, ?_, ?_⟩
  · have hcont := extB_continuousWithinAt (t := t) hf.1.2 hp hfp
    have h1 : ContinuousWithinAt (fun q => C + Complex.log (extB t f q / extB t f p))
        (closure D) p :=
      continuousWithinAt_const.add (ContinuousWithinAt.clog (hcont.div_const _)
        (hloc p hpmem).1)
    apply h1.congr_of_eventuallyEq
    · filter_upwards [inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hδ))] with q hq
      exact hval q hq
    · exact hval p hpmem
  · rw [hval p hpmem, div_self ha0, Complex.log_one, add_zero]
    have hC : Complex.exp C = extB t f p := by
      have hlim := (hloc p hpmem).2
      rw [div_self ha0, Complex.log_one, add_zero] at hlim
      -- `exp ∘ logAt = diskB` on the disk, and `diskB → extB p`
      obtain ⟨-, -, hle⟩ := logAt_diskB hf hK
      haveI : (𝓝[D] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
      have h1 : Tendsto (fun z => Complex.exp (logAt D (diskB t f) 0 0 z)) (𝓝[D] p)
          (𝓝 (Complex.exp C)) := (Complex.continuous_exp.tendsto C).comp hlim
      have h2 : Tendsto (extB t f) (𝓝[D] p) (𝓝 (extB t f p)) :=
        (extB_continuousWithinAt (t := t) hf.1.2 hp hfp).tendsto.mono_left
          (nhdsWithin_mono _ subset_closure)
      apply tendsto_nhds_unique h1 (h2.congr' _)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (isOpen_ne.mem_nhds hp0)] with z hz hz0
      rw [hle z hz, diskB_eq_extB hz0]
    exact hC
  · have := (hloc p hpmem).2
    rwa [← hval p hpmem] at this

end Local

/-- A continuous logarithm on an interval of a function staying within half its initial
modulus of its initial value changes by the principal log of the ratio. -/
theorem log_increment {L V : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hL : ContinuousOn L (Icc a b))
    (hV : ContinuousOn V (Icc a b)) (he : ∀ u ∈ Icc a b, Complex.exp (L u) = V u)
    (hnear : ∀ u ∈ Icc a b, ‖V u / V a - 1‖ ≤ 1 / 2) :
    ‖L b - L a‖ ≤ 3 / 2 * ‖V b / V a - 1‖ := by
  have hVa : V a ≠ 0 := by
    rw [← he a ⟨le_rfl, hab⟩]
    exact Complex.exp_ne_zero _
  have hslit : ∀ u ∈ Icc a b, V u / V a ∈ Complex.slitPlane := by
    intro u hu
    have hsplit : V u / V a = 1 + (V u / V a - 1) := by ring
    rw [hsplit]
    exact Complex.mem_slitPlane_of_norm_lt_one ((hnear u hu).trans_lt one_half_lt_one)
  set M := fun u => L u - L a - Complex.log (V u / V a)
  have hMc : ContinuousOn M (Icc a b) := by
    apply (hL.sub continuousOn_const).sub
    intro u hu
    exact ContinuousWithinAt.clog ((hV u hu).div_const _) (hslit u hu)
  have hMe : ∀ u ∈ Icc a b, Complex.exp (M u) = 1 := by
    intro u hu
    have hVu : V u ≠ 0 := by
      rw [← he u hu]
      exact Complex.exp_ne_zero _
    show Complex.exp (L u - L a - Complex.log (V u / V a)) = 1
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log (div_ne_zero hVu hVa), he u hu,
      he a ⟨le_rfl, hab⟩]
    field_simp
  haveI : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have key := Complex.isCoveringMap_exp.eq_of_comp_eq
    (continuousOn_iff_continuous_restrict.1 hMc) (continuous_const (y := M a))
    (funext fun u => Subtype.ext (by
      exact (hMe u u.2).trans (hMe a ha).symm)) ⟨a, ha⟩ rfl
  have hb := congrFun key ⟨b, ⟨hab, le_rfl⟩⟩
  have hMa : M a = 0 := by simp [M, div_self hVa]
  simp only [restrict_apply] at hb
  rw [hMa] at hb
  have : L b - L a = Complex.log (V b / V a) := by
    have : L b - L a - Complex.log (V b / V a) = 0 := hb
    linear_combination this
  rw [this]
  have := Complex.norm_log_one_add_half_le_self (hnear b ⟨hab, le_rfl⟩)
  rwa [add_sub_cancel] at this

end IGBlueprint.Lib.N29_1
