import IGBlueprint.Lib.N27_1_StripWindow
import IGBlueprint.Lib.N27_1_StrictSide
import IGBlueprint.Lib.N27_1_BankOrder

/-! Node 27.1, piece 11c: a reading of one side of an arc, its rescaling, and the flank it lies on. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- The closed upper half-disk without its circular side. -/
def lidDisk (r : ℝ) : Set ℂ := {z | 0 ≤ z.im} ∩ ball 0 r

theorem halfDisk_subset_lidDisk (r : ℝ) : halfDisk r ⊆ lidDisk r := fun _ hz =>
  ⟨(show (0:ℝ) < _ from hz.1).le, hz.2⟩

theorem convex_lidDisk (r : ℝ) : Convex ℝ (lidDisk r) :=
  (convex_halfSpace_im_ge 0).inter (convex_ball _ _)

/-- A point of the closed half-disk is moved into the open one by an upward push. -/
theorem lidDisk_push {r : ℝ} {z : ℂ} (hz : z ∈ lidDisk r) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, z + t * Complex.I ∈ halfDisk r := by
  have hc : Continuous fun t : ℝ => z + t * Complex.I := by fun_prop
  have h0 : z + ((0:ℝ):ℂ) * Complex.I ∈ ball (0:ℂ) r := by simpa using hz.2
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t * Complex.I ∈ ball (0:ℂ) r :=
    (hc.continuousAt.eventually (isOpen_ball.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
  refine ⟨?_, ht⟩
  show 0 < (z + t * Complex.I).im
  have h2 : (z + t * Complex.I).im = z.im + t := by simp
  rw [h2]
  exact add_pos_of_nonneg_of_pos hz.1 ht0

theorem lidDisk_subset_closure (r : ℝ) : lidDisk r ⊆ closure (halfDisk r) := by
  intro z hz
  have hc : Continuous fun t : ℝ => z + t * Complex.I := by fun_prop
  have ht : Tendsto (fun t : ℝ => z + t * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht (lidDisk_push hz)

theorem ofReal_mem_lidDisk {r x : ℝ} : (x:ℂ) ∈ lidDisk r ↔ x ∈ Ioo (-r) r := by
  constructor
  · intro h
    have h1 := h.2
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1
    exact h1
  · intro h
    refine ⟨by simp, ?_⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact h

/-- A chart of a half-disk that reads side `e` of the history of `a` before `T`. -/
structure Bank (a : Passage) (T : ℝ) (e : Side) (r : ℝ) (g : ℂ → ℂ) (p : ℝ → ℝ)
    (L : ℂ → ℂ → ℝ) (F : ℂ → ℝ) : Prop where
  pos : 0 < r
  cont : ContinuousOn g (lidDisk r)
  inj : InjOn g (lidDisk r)
  diff : DifferentiableOn ℂ g (halfDisk r)
  pair : PairLift (lidDisk r) g L
  diag : ∀ z ∈ halfDisk r, Tendsto (L z) (𝓝[≠] z) (𝓝 (F z))
  tcont : ContinuousOn p (Ioo (-r) r)
  time : ∀ x ∈ Ioo (-r) r, p x ∈ a.I ∧ p x < T ∧ g x = a.pos (p x)
  order : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, p x < p y ↔ 0 < e.sign * (x - y)
  off : ∀ z ∈ halfDisk r, g z ∉ a.earlier T

theorem argOf_smul {t : ℝ} (ht : 0 < t) {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf x ((t:ℂ) * z) := by
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') h.1, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.ofReal_mul, mul_assoc,
    ← h.2]

/-- The rescaling about a real point. -/
theorem Bank.rescale {a : Passage} {T : ℝ} {e : Side} {r : ℝ} {g : ℂ → ℂ} {p : ℝ → ℝ}
    {L : ℂ → ℂ → ℝ} {F : ℂ → ℝ} (h : Bank a T e r g p L F) {x₀ δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hx : |x₀| + δ * R ≤ r) :
    Bank a T e R (fun z => g (x₀ + δ * z)) (fun x => p (x₀ + δ * x))
      (fun z w => L (x₀ + δ * z) (x₀ + δ * w)) (fun z => F (x₀ + δ * z)) := by
  have hdc : (δ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have him : ∀ z : ℂ, ((x₀:ℂ) + δ * z).im = δ * z.im := fun z => by simp
  have hball : ∀ z ∈ ball (0:ℂ) R, (x₀:ℂ) + δ * z ∈ ball (0:ℂ) r := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    calc ‖(x₀:ℂ) + δ * z‖ ≤ ‖(x₀:ℂ)‖ + ‖(δ:ℂ) * z‖ := norm_add_le _ _
      _ = |x₀| + δ * ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hδ]
      _ < |x₀| + δ * R := by
        have := mul_lt_mul_of_pos_left hz hδ
        linarith
      _ ≤ r := hx
  have hlid : MapsTo (fun z : ℂ => (x₀:ℂ) + δ * z) (lidDisk R) (lidDisk r) := fun z hz =>
    ⟨by show 0 ≤ ((x₀:ℂ) + δ * z).im; rw [him]; exact mul_nonneg hδ.le hz.1, hball z hz.2⟩
  have hhalf : MapsTo (fun z : ℂ => (x₀:ℂ) + δ * z) (halfDisk R) (halfDisk r) := fun z hz =>
    ⟨by show 0 < ((x₀:ℂ) + δ * z).im; rw [him]; exact mul_pos hδ hz.1, hball z hz.2⟩
  have hinj : Function.Injective fun z : ℂ => (x₀:ℂ) + δ * z := fun z w hzw =>
    mul_left_cancel₀ hdc (add_left_cancel hzw)
  have hcts : Continuous fun z : ℂ => (x₀:ℂ) + δ * z := by fun_prop
  have hcast : ∀ x : ℝ, ((x₀ + δ * x : ℝ):ℂ) = (x₀:ℂ) + δ * x := fun x => by push_cast; ring
  have hreal : ∀ x ∈ Ioo (-R) R, x₀ + δ * x ∈ Ioo (-r) r := by
    intro x hx'
    rw [← ofReal_mem_lidDisk, hcast]
    exact hlid (ofReal_mem_lidDisk.2 hx')
  refine ⟨hR, h.cont.comp hcts.continuousOn hlid, h.inj.comp hinj.injOn hlid, ?_, ⟨?_, ?_⟩, ?_, ?_,
    ?_, ?_, fun z hz => h.off _ (hhalf hz)⟩
  · exact h.diff.comp (by fun_prop) hhalf
  · exact h.pair.1.comp (f := fun q : ℂ × ℂ => ((x₀:ℂ) + δ * q.1, (x₀:ℂ) + δ * q.2))
      (Continuous.continuousOn (by fun_prop))
      fun q hq => ⟨hlid hq.1, hlid hq.2.1, hinj.ne hq.2.2⟩
  · intro z hz w hw hzw
    obtain ⟨h1, h2⟩ := h.pair.2 _ (hlid hz) _ (hlid hw) (hinj.ne hzw)
    refine ⟨?_, h2⟩
    have h3 := argOf_smul hδ h1
    have hwz : w - z ≠ 0 := sub_ne_zero.2 hzw.symm
    have h4 : (δ:ℂ) * ((g (x₀ + δ * w) - g (x₀ + δ * z)) / ((x₀ + δ * w) - (x₀ + δ * z))) =
        (g (x₀ + δ * w) - g (x₀ + δ * z)) / (w - z) := by
      rw [show ((x₀:ℂ) + δ * w) - (x₀ + δ * z) = δ * (w - z) by ring]
      field_simp
    rw [← h4]
    exact h3
  · intro z hz
    refine (h.diag _ (hhalf hz)).comp (tendsto_nhdsWithin_iff.2
      ⟨(hcts.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hinj.ne hw
  · exact h.tcont.comp (Continuous.continuousOn (by fun_prop)) hreal
  · intro x hx'
    obtain ⟨h1, h2, h3⟩ := h.time _ (hreal x hx')
    refine ⟨h1, h2, ?_⟩
    rw [← h3, hcast]
  · intro x hx' y hy'
    rw [h.order _ (hreal x hx') _ (hreal y hy'),
      show e.sign * (x₀ + δ * x - (x₀ + δ * y)) = δ * (e.sign * (x - y)) by ring]
    exact mul_pos_iff_of_pos_left hδ

/-- Near an isolated arc the history is the zero set of the height of a straight flattening. -/
theorem local_trace {a : Passage} {s T : ℝ} {f : Flattening}
    (ha : a.isolatedIn (a.I ∩ Iic T) s) (hf : f.straight a s)
    {l r : ℝ} (hs : s ∈ Ioo l r) (h : arcStrip a f T l r) :
    ∀ᶠ z in 𝓝 (a.pos s), (z ∈ a.earlier T ↔ (f.F z).im = 0) ∧ (z ∈ a.earlier T →
      z ∈ a.pos '' Ioo l r ∧ z ∉ closure (a.pos '' ((a.I ∩ Iic T) \ Ioo l r))) := by
  have hsT : s < T := (h.1 (Ioo_subset_Icc_self hs)).2
  have h1 := StripWindow ha hsT hf hs h
  obtain ⟨hsub, hcont, -, -, hmono, him⟩ := h
  have hlr : l ≤ r := (hs.1.trans hs.2).le
  have h0 : (f.F (a.pos s)).re = 0 := by rw [hf.2.1, Complex.zero_re]
  have hl : (f.F (a.pos l)).re < 0 := by
    rw [← h0]
    exact hmono (left_mem_Icc.2 hlr) (Ioo_subset_Icc_self hs) hs.1
  have hr : 0 < (f.F (a.pos r)).re := by
    rw [← h0]
    exact hmono (Ioo_subset_Icc_self hs) (right_mem_Icc.2 hlr) hs.2
  have hre : ContinuousAt (fun z => (f.F z).re) (a.pos s) :=
    (Complex.continuous_re.comp f.F.continuous).continuousAt
  have h2 : ∀ᶠ z in 𝓝 (a.pos s), (f.F z).re ∈ Ioo (f.F (a.pos l)).re (f.F (a.pos r)).re :=
    hre.eventually (isOpen_Ioo.mem_nhds (by show (f.F (a.pos s)).re ∈ _; rw [h0]; exact ⟨hl, hr⟩))
  filter_upwards [h1, h2] with z hz1 hz2
  refine ⟨⟨fun hz => ?_, fun hz => ?_⟩, hz1⟩
  · obtain ⟨⟨t, ht, rfl⟩, -⟩ := hz1 hz
    exact him t (Ioo_subset_Icc_self ht)
  · have hc : ContinuousOn (fun t => (f.F (a.pos t)).re) (Icc l r) :=
      (Complex.continuous_re.comp f.F.continuous).comp_continuousOn hcont
    obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc hlr hc ⟨hz2.1.le, hz2.2.le⟩
    have h3 : a.pos t = z := f.F.injective (Complex.ext hzt ((him t ht).trans hz.symm))
    rw [← h3]
    exact subset_closure ⟨t, ⟨(hsub ht).1, Iio_subset_Iic_self (hsub ht).2⟩, rfl⟩

/-- Both the side of the flattening and the times are read from the chart: a small chart of side `e`
lies on flank `e`, and its real points have times in the strip. -/
theorem Bank.flank {a : Passage} {T : ℝ} {e : Side} {R : ℝ} {g : ℂ → ℂ} {p : ℝ → ℝ}
    {L : ℂ → ℂ → ℝ} {F : ℂ → ℝ} (h : Bank a T e R g p L F) (hR : 1 < R) {f : Flattening}
    (hf : PairLift univ f.F f.L) {l r : ℝ} (hA : arcStrip a f T l r)
    (hV : ∀ z ∈ lidDisk R, (g z ∈ a.earlier T ↔ (f.F (g z)).im = 0) ∧ (g z ∈ a.earlier T →
      g z ∈ a.pos '' Ioo l r ∧ g z ∉ closure (a.pos '' ((a.I ∩ Iic T) \ Ioo l r)))) :
    (∀ z ∈ halfDisk R, 0 < e.sign * (-f.F (g z)).im) ∧
    (∀ x ∈ Ioo (-R) R, p x ∈ Ioo l r ∧ (f.F (g x)).im = 0) := by
  have hhalf : ∀ z ∈ lidDisk R, 0 < z.im → z ∈ halfDisk R := fun z hz h0 => ⟨h0, hz.2⟩
  have hIR : Complex.I ∈ halfDisk R :=
    ⟨by show 0 < Complex.I.im; simp, by simpa using hR⟩
  have hI : Complex.I ∈ lidDisk R := halfDisk_subset_lidDisk R hIR
  have hearl : ∀ x ∈ Ioo (-R) R, g x ∈ a.earlier T := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := h.time x hx
    rw [h3]
    exact subset_closure ⟨p x, ⟨h1, h2.le⟩, rfl⟩
  have hx0 : ∀ x ∈ Ioo (-R) R, p x ∈ Ioo l r ∧ (f.F (g x)).im = 0 := by
    intro x hx
    have hV' := hV x (ofReal_mem_lidDisk.2 hx)
    refine ⟨?_, hV'.1.1 (hearl x hx)⟩
    by_contra hn
    obtain ⟨h1, h2, h3⟩ := h.time x hx
    apply (hV'.2 (hearl x hx)).2
    rw [h3]
    exact subset_closure ⟨p x, ⟨⟨h1, h2.le⟩, hn⟩, rfl⟩
  have hreal : ∀ z ∈ lidDisk R, z.im = 0 → (f.F (g z)).im = 0 := by
    intro z hz h0
    have h1 : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h0])
    rw [← h1] at hz ⊢
    exact (hx0 _ (ofReal_mem_lidDisk.1 hz)).2
  -- the flank is determined by one point
  have hside : ∀ e' : Side, e'.sign * (f.F (g Complex.I)).im < 0 →
      ∀ z ∈ lidDisk R, 0 < z.im → 0 < e'.sign * (-f.F (g z)).im := fun e' he' =>
    StrictSide (convex_lidDisk R) hI h.cont he' (fun z hz => (hV z hz).1)
      (fun z hz h0 => h.off z (hhalf z hz h0))
  have hne : (f.F (g Complex.I)).im ≠ 0 := fun h0 => h.off _ hIR ((hV _ hI).1.2 h0)
  obtain ⟨e', he'⟩ : ∃ e' : Side, e'.sign * (f.F (g Complex.I)).im < 0 := by
    rcases lt_or_gt_of_ne hne with h1 | h1
    · rcases lt_or_ge ((Side.left).sign * (f.F (g Complex.I)).im) 0 with h2 | h2
      · exact ⟨.left, h2⟩
      · refine ⟨.right, ?_⟩
        simp only [Side.sign] at h2 ⊢
        linarith
    · rcases lt_or_ge ((Side.left).sign * (f.F (g Complex.I)).im) 0 with h2 | h2
      · exact ⟨.left, h2⟩
      · refine ⟨.right, ?_⟩
        simp only [Side.sign] at h2 ⊢
        linarith
  have h0m : (0:ℝ) ∈ Ioo (-R) R := ⟨by linarith, by linarith⟩
  have h1m : (1:ℝ) ∈ Ioo (-R) R := ⟨by linarith, hR⟩
  have hord : ∀ x ∈ Ioo (-R) R, ∀ y ∈ Ioo (-R) R, 0 < e.sign * (x - y) → 0 < e'.sign * (x - y) := by
    intro x hx y hy hxy
    have h1 : p x < p y := (h.order x hx y hy).2 hxy
    have h2 : (f.F (g x)).re < (f.F (g y)).re := by
      rw [(h.time x hx).2.2, (h.time y hy).2.2]
      exact hA.2.2.2.2.1 (Ioo_subset_Icc_self (hx0 x hx).1) (Ioo_subset_Icc_self (hx0 y hy).1) h1
    exact BankOrder h.cont h.inj h.pair hf (convex_lidDisk R) hI hreal (hside e' he')
      (ofReal_mem_lidDisk.2 hx) (ofReal_mem_lidDisk.2 hy) h2
  have hee : e = e' := by
    have h1 := hord 0 h0m 1 h1m
    have h2 := hord 1 h1m 0 h0m
    cases e <;> cases e' <;> simp only [Side.sign] at h1 h2 <;>
      first
        | rfl
        | (exfalso; have h3 := h1 (by norm_num); linarith)
        | (exfalso; have h3 := h2 (by norm_num); linarith)
  subst hee
  exact ⟨fun z hz => hside e he' z (halfDisk_subset_lidDisk R hz) hz.1, hx0⟩

end IGBlueprint.Lib.N27_1
