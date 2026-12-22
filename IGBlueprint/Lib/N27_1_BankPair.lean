import IGBlueprint.Lib.N27_1_BankTransition
import IGBlueprint.Lib.N27_1_RealPair
import IGBlueprint.Lib.N27_1_LocalFlatten
import IGBlueprint.Lib.N27_1_BankForward
import IGBlueprint.Lib.N27_4LandingAngle

/-! Node 27.1, piece 11c: two charts that read the same boundary value on the same side of an arc
have the same secant lift just after the reading time. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- A chart can be rescaled into any neighbourhood of a boundary point. -/
theorem Bank.shrink {a : Passage} {T : ℝ} {e : Side} {r : ℝ} {g : ℂ → ℂ} {p : ℝ → ℝ}
    {L : ℂ → ℂ → ℝ} {F : ℂ → ℝ} (h : Bank a T e r g p L F) {x₀ : ℝ} (hx : x₀ ∈ Ioo (-r) r)
    {Q : ℂ → Prop} (hQ : ∀ᶠ u in 𝓝 (g x₀), Q u) :
    ∃ δ, 0 < δ ∧ |x₀| + δ * 2 ≤ r ∧ ∀ z ∈ lidDisk 2, Q (g (x₀ + δ * z)) := by
  have h0 : (x₀:ℂ) ∈ lidDisk r := ofReal_mem_lidDisk.2 hx
  have h1 : ∀ᶠ z in 𝓝[lidDisk r] (x₀:ℂ), Q (g z) := (h.cont _ h0).eventually hQ
  obtain ⟨ε, hε, hεQ⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hx' : 0 < r - |x₀| := sub_pos.2 (abs_lt.2 hx)
  have hm : 0 < min ε (r - |x₀|) := lt_min hε hx'
  refine ⟨min ε (r - |x₀|) / 2, half_pos hm, ?_, fun z hz => hεQ ⟨?_, ?_⟩⟩
  · have := min_le_right ε (r - |x₀|)
    linarith
  · have h2 : ‖z‖ < 2 := mem_ball_zero_iff.1 hz.2
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hm)]
    have h3 := mul_lt_mul_of_pos_left h2 (half_pos hm)
    have h4 := min_le_left ε (r - |x₀|)
    linarith
  · refine ⟨?_, ?_⟩
    · show 0 ≤ ((x₀:ℂ) + ((min ε (r - |x₀|) / 2 : ℝ):ℂ) * z).im
      have h2 : ((x₀:ℂ) + ((min ε (r - |x₀|) / 2 : ℝ):ℂ) * z).im = min ε (r - |x₀|) / 2 * z.im := by
        rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
      rw [h2]
      exact mul_nonneg (half_pos hm).le hz.1
    · have h2 : ‖z‖ < 2 := mem_ball_zero_iff.1 hz.2
      rw [mem_ball_zero_iff]
      have h3 := norm_add_le (x₀:ℂ) (((min ε (r - |x₀|) / 2 : ℝ):ℂ) * z)
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (half_pos hm)] at h3
      have h4 := mul_lt_mul_of_pos_left h2 (half_pos hm)
      have h5 := min_le_right ε (r - |x₀|)
      linarith

/-- The comparison at the origin for two charts already placed in the strip. -/
theorem bank_pair_origin {a : Passage} {s T : ℝ} {e : Side} {f : Flattening} {l r : ℝ}
    (hf : f.straight a s) (hA : arcStrip a f T l r) {R₁ R₂ : ℝ} (hR₁ : 1 < R₁) (hR₂ : 1 < R₂)
    {g₁ g₂ : ℂ → ℂ} {p₁ p₂ : ℝ → ℝ} {L₁ L₂ : ℂ → ℂ → ℝ} {F₁ F₂ : ℂ → ℝ}
    (h₁ : Bank a T e R₁ g₁ p₁ L₁ F₁) (h₂ : Bank a T e R₂ g₂ p₂ L₂ F₂)
    (hs₁ : p₁ 0 = s) (hs₂ : p₂ 0 = s)
    (hV₁ : ∀ z ∈ lidDisk R₁, (g₁ z ∈ a.earlier T ↔ (f.F (g₁ z)).im = 0) ∧ (g₁ z ∈ a.earlier T →
      g₁ z ∈ a.pos '' Ioo l r ∧ g₁ z ∉ closure (a.pos '' ((a.I ∩ Iic T) \ Ioo l r))))
    (hV₂ : ∀ z ∈ lidDisk R₂, (g₂ z ∈ a.earlier T ↔ (f.F (g₂ z)).im = 0) ∧ (g₂ z ∈ a.earlier T →
      g₂ z ∈ a.pos '' Ioo l r ∧ g₂ z ∉ closure (a.pos '' ((a.I ∩ Iic T) \ Ioo l r))))
    {χ c₀ : ℝ} (hχ : χ ≠ 0) {m : ℂ → ℝ}
    (hm₁ : Tendsto (fun z => m (g₁ z) - χ * F₁ z) (𝓝[halfDisk R₁] 0) (𝓝 c₀))
    (hm₂ : Tendsto (fun z => m (g₂ z) - χ * F₂ z) (𝓝[halfDisk R₂] 0) (𝓝 c₀)) :
    ∀ᶠ w in 𝓝[>] s, ∃ y₁ ∈ Ioo (-R₁) R₁, ∃ y₂ ∈ Ioo (-R₂) R₂, p₁ y₁ = w ∧ p₂ y₂ = w ∧
      L₁ 0 y₁ = L₂ 0 y₂ := by
  obtain ⟨hside₁, hreal₁⟩ := h₁.flank hR₁ hf.1 hA hV₁
  obtain ⟨hside₂, hreal₂⟩ := h₂.flank hR₂ hf.1 hA hV₂
  have h01 : (0:ℝ) ∈ Ioo (-R₁) R₁ := ⟨neg_lt_zero.2 h₁.pos, h₁.pos⟩
  have h02 : (0:ℝ) ∈ Ioo (-R₂) R₂ := ⟨neg_lt_zero.2 h₂.pos, h₂.pos⟩
  have hz₁ : f.F (g₁ 0) = 0 := by
    have := (h₁.time 0 h01).2.2
    rw [Complex.ofReal_zero] at this
    rw [this, hs₁, hf.2.1]
  have hz₂ : f.F (g₂ 0) = 0 := by
    have := (h₂.time 0 h02).2.2
    rw [Complex.ofReal_zero] at this
    rw [this, hs₂, hf.2.1]
  have hofre : ∀ z : ℂ, z.im = 0 → ((z.re : ℝ) : ℂ) = z := fun z h0 =>
    Complex.ext (by simp) (by simp [h0])
  have hr₁ : ∀ z ∈ lidDisk R₁, z.im = 0 → (f.F (g₁ z)).im = 0 := by
    intro z hz h0
    rw [← hofre z h0] at hz ⊢
    exact (hreal₁ _ (ofReal_mem_lidDisk.1 hz)).2
  have hr₂ : ∀ z ∈ lidDisk R₂, z.im = 0 → (f.F (g₂ z)).im = 0 := by
    intro z hz h0
    rw [← hofre z h0] at hz ⊢
    exact (hreal₂ _ (ofReal_mem_lidDisk.1 hz)).2
  obtain ⟨ρ, hρ, hρR, h, hh, hhc, hhi, hhd, hhm, hhr, hh0⟩ := transition (f := f.F) (e := e)
    h₁.pos h₂.pos h₁.cont h₁.inj h₁.diff h₂.cont h₂.inj h₂.diff hz₁ hz₂ hside₁ hside₂ hr₁ hr₂
  have hsub : lidDisk ρ ⊆ lidDisk R₂ := fun z hz => ⟨hz.1, ball_subset_ball hρR hz.2⟩
  have hsubh : halfDisk ρ ⊆ halfDisk R₂ := fun z hz => ⟨hz.1, ball_subset_ball hρR hz.2⟩
  have hO : IsOpen (halfDisk ρ) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter isOpen_ball
  have h0ρ : (0:ℂ) ∈ lidDisk ρ := zero_mem_lidDisk hρ
  -- the difference of the two lifts
  have hΔ : PairLift (lidDisk ρ) h fun z w => L₂ z w - L₁ (h z) (h w) := by
    refine ⟨?_, fun z hz w hw hzw => ?_⟩
    · refine ContinuousOn.sub (h₂.pair.1.mono fun q hq => ⟨hsub hq.1, hsub hq.2.1, hq.2.2⟩) ?_
      exact h₁.pair.1.comp (f := fun q : ℂ × ℂ => (h q.1, h q.2))
        ((hhc.comp continuousOn_fst fun q hq => hq.1).prodMk
          (hhc.comp continuousOn_snd fun q hq => hq.2.1))
        fun q hq => ⟨(hh _ hq.1).1, (hh _ hq.2.1).1, hhi.ne hq.1 hq.2.1 hq.2.2⟩
    · obtain ⟨h3, h4⟩ := h₂.pair.2 z (hsub hz) w (hsub hw) hzw
      have hne : h z ≠ h w := hhi.ne hz hw hzw
      obtain ⟨h5, h6⟩ := h₁.pair.2 _ (hh z hz).1 _ (hh w hw).1 hne
      refine ⟨?_, by show L₂ z w - L₁ (h z) (h w) = L₂ w z - L₁ (h w) (h z); rw [h4, h6]⟩
      have h7 := IGBlueprint.N27_4LandingAngle.argOf_div h3 h5
      rw [(hh z hz).2, (hh w hw).2] at h7
      have h8 : g₂ w - g₂ z ≠ 0 := sub_ne_zero.2 fun h9 =>
        hzw (h₂.inj (hsub hw) (hsub hz) h9).symm
      have h9 : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
      have h10 : h w - h z ≠ 0 := sub_ne_zero.2 hne.symm
      have h11 : (g₂ w - g₂ z) / (w - z) / ((g₂ w - g₂ z) / (h w - h z)) =
          (h w - h z) / (w - z) := by
        field_simp
      rwa [h11] at h7
  have hD : ∀ z ∈ halfDisk ρ, Tendsto (fun w => L₂ z w - L₁ (h z) (h w)) (𝓝[≠] z)
      (𝓝 (F₂ z - F₁ (h z))) := by
    intro z hz
    refine (h₂.diag z (hsubh hz)).sub ((h₁.diag _ (hhm hz)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · exact ((hhd.continuousOn z hz).continuousAt (hO.mem_nhds hz)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hz)] with w hw hwρ
      exact hhi.ne (halfDisk_subset_lidDisk ρ hwρ) (halfDisk_subset_lidDisk ρ hz) hw
  have hD0 : Tendsto (fun z => F₂ z - F₁ (h z)) (𝓝[halfDisk ρ] 0) (𝓝 0) := by
    have h3 : Tendsto h (𝓝[halfDisk ρ] 0) (𝓝[halfDisk R₁] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h4 := (hhc 0 h0ρ).tendsto.mono_left (nhdsWithin_mono 0 (halfDisk_subset_lidDisk ρ))
        rwa [hh0] at h4
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact hhm hz
    have h4 := (hm₁.comp h3).sub (hm₂.mono_left (nhdsWithin_mono 0 hsubh))
    rw [sub_self] at h4
    have h5 := h4.const_mul χ⁻¹
    rw [mul_zero] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h6 := (hh z (halfDisk_subset_lidDisk ρ hz)).2
    simp only [Function.comp_apply]
    rw [h6]
    field_simp
    ring
  have hzero := real_pair_zero hρ hhd hhi (fun z hz => (hhm hz).1) hhc hhr hΔ hD hD0
  obtain ⟨ε, hε, hεz⟩ := Metric.mem_nhdsWithin_iff.1 hzero
  have hκ : 0 < min ε ρ := lt_min hε hρ
  -- real points after `s`
  have hJ : Ioo (-(min ε ρ)) (min ε ρ) ⊆ Ioo (-R₂) R₂ := by
    have h3 := (min_le_right ε ρ).trans hρR
    exact Ioo_subset_Ioo (neg_le_neg h3) h3
  have hfor := BankForward (e := e) (J := Ioo (-(min ε ρ)) (min ε ρ)) (p := p₂) (x := 0)
    (fun x hx y hy => h₂.order x (hJ hx) y (hJ hy)) (h₂.tcont.mono hJ) (convex_Ioo _ _)
    (Ioo_mem_nhds (neg_lt_zero.2 hκ) hκ)
  rw [hs₂] at hfor
  filter_upwards [hfor] with w hw
  obtain ⟨y, hy, hyw, hys⟩ := hw
  have hy0 : y ≠ 0 := fun h3 => by
    rw [h3, sub_self, mul_zero] at hys
    exact lt_irrefl _ hys
  have hyρ : (y:ℂ) ∈ lidDisk ρ := ofReal_mem_lidDisk.2
    ⟨(neg_le_neg (min_le_right ε ρ)).trans_lt hy.1, hy.2.trans_le (min_le_right ε ρ)⟩
  have h3 : L₂ 0 y - L₁ (h 0) (h y) = 0 := hεz ⟨by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    exact ⟨(neg_le_neg (min_le_left ε ρ)).trans_lt hy.1, hy.2.trans_le (min_le_left ε ρ)⟩, hy0⟩
  rw [hh0] at h3
  have h4 : (((h y).re : ℝ) : ℂ) = h y := hofre _ (hhr _ hyρ (Complex.ofReal_im y))
  have h5 : (h y).re ∈ Ioo (-R₁) R₁ := by
    rw [← ofReal_mem_lidDisk, h4]
    exact (hh _ hyρ).1
  refine ⟨(h y).re, h5, y, hJ hy, ?_, hyw, ?_⟩
  · rw [← hyw]
    have h6 := (h₁.time _ h5).2.2
    have h7 := (h₂.time _ (hJ hy)).2.2
    rw [h4, (hh _ hyρ).2, h7] at h6
    exact (hA.2.2.1 (Ioo_subset_Icc_self (hreal₂ _ (hJ hy)).1)
      (Ioo_subset_Icc_self (hreal₁ _ h5).1) h6).symm
  · rw [h4]
    linarith

/-- Two charts reading the same boundary value on the same side of an isolated arc give the same
secant lift from the reading time to every slightly later time. -/
theorem bank_pair {a : Passage} {s T : ℝ} {e : Side} (ha : a.isolatedIn (a.I ∩ Iic T) s)
    (ht : s < T) {r₁ r₂ : ℝ}
    {g₁ g₂ : ℂ → ℂ} {p₁ p₂ : ℝ → ℝ} {L₁ L₂ : ℂ → ℂ → ℝ} {F₁ F₂ : ℂ → ℝ}
    (h₁ : Bank a T e r₁ g₁ p₁ L₁ F₁) (h₂ : Bank a T e r₂ g₂ p₂ L₂ F₂)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Ioo (-r₁) r₁) (hx₂ : x₂ ∈ Ioo (-r₂) r₂)
    (hs₁ : p₁ x₁ = s) (hs₂ : p₂ x₂ = s)
    {χ c₀ : ℝ} (hχ : χ ≠ 0) {m : ℂ → ℝ}
    (hm₁ : Tendsto (fun z => m (g₁ z) - χ * F₁ z) (𝓝[halfDisk r₁] x₁) (𝓝 c₀))
    (hm₂ : Tendsto (fun z => m (g₂ z) - χ * F₂ z) (𝓝[halfDisk r₂] x₂) (𝓝 c₀)) :
    ∀ᶠ w in 𝓝[>] s, ∃ y₁ ∈ Ioo (-r₁) r₁, ∃ y₂ ∈ Ioo (-r₂) r₂, p₁ y₁ = w ∧ p₂ y₂ = w ∧
      L₁ x₁ y₁ = L₂ x₂ y₂ := by
  obtain ⟨f, hf⟩ := exists_flattening ha.1
  obtain ⟨l, r, hs, hA⟩ := ReceiverStrip ha ht hf
  have hV := local_trace ha hf hs hA
  have hg₁ : g₁ x₁ = a.pos s := by rw [(h₁.time _ hx₁).2.2, hs₁]
  have hg₂ : g₂ x₂ = a.pos s := by rw [(h₂.time _ hx₂).2.2, hs₂]
  obtain ⟨δ₁, hδ₁, hb₁, hV₁⟩ := h₁.shrink hx₁ (by rw [hg₁]; exact hV)
  obtain ⟨δ₂, hδ₂, hb₂, hV₂⟩ := h₂.shrink hx₂ (by rw [hg₂]; exact hV)
  have hscale : ∀ {x δ r : ℝ}, 0 < δ → |x| + δ * 2 ≤ r →
      Tendsto (fun z : ℂ => (x:ℂ) + δ * z) (𝓝[halfDisk 2] 0) (𝓝[halfDisk r] x) ∧
      ∀ y ∈ Ioo (-2:ℝ) 2, x + δ * y ∈ Ioo (-r) r := by
    intro x δ r hδ hb
    have hmap : ∀ z ∈ ball (0:ℂ) 2, (x:ℂ) + δ * z ∈ ball (0:ℂ) r := by
      intro z hz
      rw [mem_ball_zero_iff] at hz ⊢
      have h3 := norm_add_le (x:ℂ) ((δ:ℂ) * z)
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hδ] at h3
      have h4 := mul_lt_mul_of_pos_left hz hδ
      linarith
    refine ⟨tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, fun y hy => ?_⟩
    · have h3 : Continuous fun z : ℂ => (x:ℂ) + δ * z := by fun_prop
      simpa using (h3.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine ⟨?_, hmap z hz.2⟩
      show 0 < ((x:ℂ) + δ * z).im
      rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
      exact mul_pos hδ hz.1
    · have h3 := hmap y (ofReal_mem_lidDisk.2 hy).2
      rw [show (x:ℂ) + δ * y = ((x + δ * y : ℝ):ℂ) by push_cast; ring, mem_ball_zero_iff,
        Complex.norm_real, Real.norm_eq_abs, abs_lt] at h3
      exact h3
  have key := bank_pair_origin hf hA one_lt_two one_lt_two
    (h₁.rescale hδ₁ two_pos hb₁) (h₂.rescale hδ₂ two_pos hb₂)
    (by simpa using hs₁) (by simpa using hs₂) hV₁ hV₂ hχ
    (hm₁.comp (hscale hδ₁ hb₁).1) (hm₂.comp (hscale hδ₂ hb₂).1)
  filter_upwards [key] with w hw
  obtain ⟨y₁, hy₁, y₂, hy₂, hw₁, hw₂, hL⟩ := hw
  refine ⟨_, (hscale hδ₁ hb₁).2 y₁ hy₁, _, (hscale hδ₂ hb₂).2 y₂ hy₂, hw₁, hw₂, ?_⟩
  have h3 : ∀ x δ : ℝ, (x:ℂ) + δ * 0 = x := fun x δ => by rw [mul_zero, add_zero]
  simp only [h3] at hL
  push_cast
  exact hL

end IGBlueprint.Lib.N27_1
