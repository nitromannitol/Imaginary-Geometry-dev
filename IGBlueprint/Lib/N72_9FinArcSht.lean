import IGBlueprint.Lib.N72_9FinBan
import IGBlueprint.Lib.N51_3FinCro
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N67_2FinSep

/-!
# Node 72.9, `ArcStep`: the two sheets differ by exactly one turn

The two banks have the same projection up to the circle, so their logarithms differ by a constant multiple of `2πi`. The right bank begins with a
line `ℓ` and the left bank with `ℓ` on the next sheet, so the constant is `2πi` (`sheet`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9FinArc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked map_ofFun)

/-- A line which contains a vertical translate of its beginning is not moved. -/
theorem no_shift {ℓ : ℝ → ℂ} (h : ProperLine ℓ) {T : ℝ} {w : ℂ} (hw : w.re = 0) (hs : ∀ u ≤ T, ∃ u', ℓ u + w = ℓ u') : w = 0 := by
  obtain ⟨M, hM⟩ := re_low h T
  set E : Set ℝ := {u | (ℓ u).re = M - 1} with hE
  have hrc : Continuous fun u => (ℓ u).re := Complex.continuous_re.comp h.cont
  have hET : ∀ u ∈ E, u < T := fun u hu => by
    by_contra h1
    have h2 := hM u (not_lt.1 h1)
    rw [show (ℓ u).re = M - 1 from hu] at h2; linarith
  obtain ⟨A, hA⟩ := eventually_atBot.1 (h.lo.eventually (eventually_lt_atBot (M - 1)))
  have hEc : IsCompact E := isCompact_Icc.of_isClosed_subset (isClosed_eq hrc continuous_const) fun u hu =>
    (⟨by by_contra h1; exact absurd (show (ℓ u).re = M - 1 from hu) (hA u (not_le.1 h1).le).ne, (hET u hu).le⟩ : u ∈ Icc A T)
  have hEn : E.Nonempty := by
    obtain ⟨B, hB⟩ := eventually_atTop.1 (h.hi.eventually (eventually_ge_atTop (M - 1)))
    exact mem_range_of_exists_le_of_exists_ge hrc ⟨A, (hA A le_rfl).le⟩ ⟨B, hB B le_rfl⟩
  have hic : ContinuousOn (fun u => (ℓ u).im) E := (Complex.continuous_im.comp h.cont).continuousOn
  have hstep : ∀ u ∈ E, ∃ u' ∈ E, (ℓ u').im = (ℓ u).im + w.im := fun u hu => by
    obtain ⟨u', e⟩ := hs u (hET u hu).le
    refine ⟨u', ?_, by rw [← e, Complex.add_im]⟩
    show (ℓ u').re = _
    rw [← e, Complex.add_re, hw, add_zero]; exact hu
  refine Complex.ext hw (le_antisymm ?_ ?_)
  · obtain ⟨u, hu, hmax⟩ := hEc.exists_isMaxOn hEn hic
    obtain ⟨u', hu', e⟩ := hstep u hu
    have h1 : (ℓ u').im ≤ (ℓ u).im := hmax hu'
    show w.im ≤ 0; linarith
  · obtain ⟨u, hu, hmin⟩ := hEc.exists_isMinOn hEn hic
    obtain ⟨u', hu', e⟩ := hstep u hu
    have h1 : (ℓ u).im ≤ (ℓ u').im := hmin hu'
    show 0 ≤ w.im; linarith

/-- Two logarithms of one function on an interval differ by a constant. -/
theorem log_const {S : Set ℝ} (hS : IsPreconnected S) {G : ℝ → ℂ} (hG : ContinuousOn G S) (h1 : ∀ r ∈ S, Complex.exp (G r) = 1) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) : G a = G b := by
  have h2 := N51_3Fin.log_const (hS.image _ Complex.continuous_ofReal.continuousOn) (F := fun z => G z.re)
    (hG.comp Complex.continuous_re.continuousOn (by rintro _ ⟨r, hr, rfl⟩; exact hr)) (by rintro _ ⟨r, hr, rfl⟩; exact h1 r hr)
    (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  simpa using h2

variable {c : Curve} {t : ℝ}

theorem run_ne (hc : c.Simple) (h0 : c.start = pt 0) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) : c.run a ≠ pt 0 := fun e =>
  ha.1.ne' (hc ⟨ha.1.le, ha.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans h0.symm))

theorem kv_run_cont (hc : c.Simple) (h0 : c.start = pt 0) : ContinuousOn (fun a => kv (c.run a)) (Ioc 0 1) := fun _ ha =>
  ((kv_cont (run_ne hc h0 ha)).comp (f := fun a => c.run a) (N17_2Window.continuous_run c).continuousAt).continuousWithinAt

theorem kv_run_inj (hc : c.Simple) (h0 : c.start = pt 0) {a b : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (hb : b ∈ Ioc (0 : ℝ) 1) (e : kv (c.run a) = kv (c.run b)) :
    a = b :=
  hc ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ (by rw [← kp_kv (run_ne hc h0 ha), e, kp_kv (run_ne hc h0 hb)])

theorem proj_run (hc : c.Simple) (h0 : c.start = pt 0) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    coneProjection (c.run a) = pt (Complex.exp (kv (c.run a))) := by rw [← proj_kp, kp_kv (run_ne hc h0 ha)]

/-- **The clock of the projected beginning is a clock of the beginning.** -/
theorem lift_clock (hc : c.Simple) (h0 : c.start = pt 0) (hF : ContinuousOn coneProjection c.trace) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ ψ, Clk ψ ∧ StrictMonoOn ψ (Icc 0 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ((c.part 0 t).map coneProjection).run r = coneProjection (c.run (t * ψ r)) := by
  have hrc := N17_2Window.continuous_run c
  have hin : ∀ r ∈ Icc (0 : ℝ) 1, t * r ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨mul_nonneg ht.1.le hr.1, by nlinarith [hr.1, hr.2, ht.1, ht.2]⟩
  have hQc : ContinuousOn (fun r => coneProjection (c.run (t * r))) (Icc 0 1) :=
    hF.comp (hrc.comp (continuous_const.mul continuous_id)).continuousOn fun r hr => ⟨_, hin r hr, rfl⟩
  have e1 : (c.part 0 t).map coneProjection = Curve.ofFun fun r => coneProjection (c.run (t * r)) := by
    have : c.part 0 t = Curve.ofFun fun r => c.run (t * r) := by unfold Curve.part; congr 1; funext r; congr 1; ring
    rw [this]; exact map_ofFun (hrc.comp (continuous_const.mul continuous_id)).continuousOn hQc
  obtain ⟨φ, hφ⟩ := exists_clocked hQc
  have hs : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb => by
    by_contra! hno
    have hI : ∀ r ∈ Ioc a b, t * r ∈ Ioc (0 : ℝ) 1 := fun r hr =>
      ⟨mul_pos ht.1 (ha.trans_lt hr.1), (hin r ⟨ha.trans hr.1.le, hr.2.trans hb⟩).2⟩
    have hbI : b ∈ Ioc a b := ⟨hab, le_rfl⟩
    have hmI : (a + b) / 2 ∈ Ioc a b := ⟨by linarith, by linarith⟩
    have h3 := log_const (isPreconnected_Ioc (a := a) (b := b)) (G := fun r => kv (c.run (t * r)) - kv (c.run (t * b)))
      (((kv_run_cont hc h0).comp (continuous_const.mul continuous_id).continuousOn hI).sub continuousOn_const) (fun r hr => by
        have h4 := (hno r ⟨hr.1.le, hr.2⟩).trans (hno b ⟨hab.le, le_rfl⟩).symm
        rw [proj_run hc h0 (hI r hr), proj_run hc h0 (hI b hbI)] at h4
        rw [Complex.exp_sub, OnePoint.coe_injective h4, div_self (Complex.exp_ne_zero _)]) hmI hbI
    have h5 := kv_run_inj hc h0 (hI _ hmI) (hI _ hbI) (sub_left_injective h3)
    have := mul_left_cancel₀ ht.1.ne' h5
    linarith
  have hex : ∀ r ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, φ u = r := fun r hr => hφ.surj hr
  choose! ψ h1 h2 using hex
  have hm : StrictMonoOn ψ (Icc 0 1) := fun x hx y hy hxy => (hs.lt_iff_lt (h1 x hx) (h1 y hy)).1 (by rwa [h2 x hx, h2 y hy])
  refine ⟨ψ, ⟨hm.monotoneOn, h1, fun u hu => ⟨φ u, hφ.maps hu, hs.injOn (h1 _ (hφ.maps hu)) hu (h2 _ (hφ.maps hu))⟩⟩, hm, fun r hr => ?_⟩
  have := hφ.run (ψ r) (h1 r hr)
  rw [h2 r hr] at this
  rw [e1, this]

/-- **The sheets of the banks up to the circle.** -/
theorem sheet {L R : Curve} (hL : L.Simple) (hR : R.Simple) (hL0 : L.start = pt 0) (hR0 : R.start = pt 0) (hL1 : L.finish = pole)
    (hLF : ContinuousOn coneProjection L.trace) (hRF : ContinuousOn coneProjection R.trace) {t v : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (he : (L.part 0 t).map coneProjection = (R.part 0 v).map coneProjection)
    {ℓ : ℝ → ℂ} (h : ProperLine ℓ) {S : ℝ} (h1 : ∀ u ≤ S, kp (ℓ u) ∈ R.trace) (h2 : ∀ u ≤ S, kp (deck 1 (ℓ u)) ∈ L.trace) :
    kv (L.run t) = kv (R.run v) + 2 * π * Complex.I ∧
      ∀ b ∈ Ioo (0 : ℝ) v, ∃ a ∈ Ioo (0 : ℝ) t, coneProjection (R.run b) = coneProjection (L.run a) := by
  obtain ⟨ψ, k1, m1, e1⟩ := lift_clock hL hL0 hLF ht
  obtain ⟨χ, k2, m2, e2⟩ := lift_clock hR hR0 hRF hv
  have hinc : ∀ {f : ℝ → ℝ}, Clk f → StrictMonoOn f (Icc 0 1) → ∀ {τ : ℝ}, τ ∈ Ioo (0 : ℝ) 1 → ∀ r ∈ Ioc (0 : ℝ) 1, τ * f r ∈ Ioc (0 : ℝ) τ := by
    intro f k m τ hτ r hr
    have h3 : 0 < f r := by rw [← k.zero]; exact m ⟨le_rfl, zero_le_one⟩ ⟨hr.1.le, hr.2⟩ hr.1
    exact ⟨mul_pos hτ.1 h3, mul_le_of_le_one_right hτ.1.le (k.maps ⟨hr.1.le, hr.2⟩).2⟩
  have i1 : ∀ r ∈ Ioc (0 : ℝ) 1, t * ψ r ∈ Ioc (0 : ℝ) 1 := fun r hr => ⟨(hinc k1 m1 ht r hr).1, (hinc k1 m1 ht r hr).2.trans ht.2.le⟩
  have i2 : ∀ r ∈ Ioc (0 : ℝ) 1, v * χ r ∈ Ioc (0 : ℝ) 1 := fun r hr => ⟨(hinc k2 m2 hv r hr).1, (hinc k2 m2 hv r hr).2.trans hv.2.le⟩
  have hpq : ∀ r ∈ Icc (0 : ℝ) 1, coneProjection (L.run (t * ψ r)) = coneProjection (R.run (v * χ r)) := fun r hr => by
    rw [← e1 r hr, ← e2 r hr, he]
  set G : ℝ → ℂ := fun r => kv (L.run (t * ψ r)) - kv (R.run (v * χ r)) with hG
  have hGc : ContinuousOn G (Ioc 0 1) :=
    ((kv_run_cont hL hL0).comp (continuousOn_const.mul (k1.cont.mono Ioc_subset_Icc_self)) i1).sub
      ((kv_run_cont hR hR0).comp (continuousOn_const.mul (k2.cont.mono Ioc_subset_Icc_self)) i2)
  have hGe : ∀ r ∈ Ioc (0 : ℝ) 1, Complex.exp (G r) = 1 := fun r hr => by
    have h3 := hpq r ⟨hr.1.le, hr.2⟩
    rw [proj_run hL hL0 (i1 r hr), proj_run hR hR0 (i2 r hr)] at h3
    show Complex.exp (_ - _) = 1
    rw [Complex.exp_sub, OnePoint.coe_injective h3, div_self (Complex.exp_ne_zero _)]
  have h1m : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hd : ∀ r ∈ Ioc (0 : ℝ) 1, G r = G 1 := fun r hr => log_const isPreconnected_Ioc hGc hGe hr h1m
  -- the beginnings
  obtain ⟨T0, hT0⟩ := eventually_atBot.1 (h.lo.eventually (eventually_lt_atBot 0))
  have hD := N29_2.properLine_deck h 1
  have hdr : ∀ z, (deck 1 z).re = z.re := fun z => by unfold deck; simp
  obtain ⟨v1, hv1, -, hc1⟩ := cut hL hL0 hL1 hD (T := min T0 S)
    (fun u hu => by show (deck 1 (ℓ u)).re < 0; rw [hdr]; exact hT0 u (hu.trans (min_le_left _ _))) fun u hu => h2 u (hu.trans (min_le_right _ _))
  obtain ⟨r1, hr1, hr1'⟩ : ∃ r1 ∈ Ioc (0 : ℝ) 1, t * ψ r1 ≤ v1 := by
    rcases le_total t v1 with h3 | h3
    · exact ⟨1, h1m, by rw [k1.one, mul_one]; exact h3⟩
    · obtain ⟨r, hr, e⟩ := k1.surj (show v1 / t ∈ Icc (0 : ℝ) 1 from ⟨div_nonneg hv1.1.le ht.1.le, (div_le_one ht.1).2 h3⟩)
      refine ⟨r, ⟨hr.1.lt_of_ne fun e0 => ?_, hr.2⟩, by rw [e, mul_div_cancel₀ _ ht.1.ne']⟩
      rw [← e0, k1.zero] at e
      exact (div_pos hv1.1 ht.1).ne e
  have hσ := hinc k2 m2 hv r1 hr1
  have h0R : R.firstTime {pt 0} = 0 := by
    have := N15_1.firstTime_run hR (u := 0) ⟨le_rfl, zero_le_one⟩
    rwa [show R.run 0 = pt 0 from hR0] at this
  have hlim : Tendsto (fun u => R.firstTime {kp (ℓ u)}) atBot (𝓝 0) := by
    rw [← h0R]
    refine ((N67_2Fin.time_cont hR) (pt 0) (hR0 ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨kp_low h.lo, ?_⟩)
    filter_upwards [eventually_le_atBot S] with u hu; exact h1 u hu
  obtain ⟨T2, hT2⟩ := eventually_atBot.1 ((hlim.eventually (gt_mem_nhds hσ.1)).and (eventually_le_atBot S))
  have hshift : ∀ u ≤ T2, ∃ u', ℓ u + (G 1 - 2 * π * Complex.I) = ℓ u' := fun u hu => by
    obtain ⟨h3, h4⟩ := hT2 u hu
    obtain ⟨h5, h6⟩ := N17_2Step.firstTime_spec (h1 u h4)
    set b := R.firstTime {kp (ℓ u)} with hb
    have hb0 : 0 < b := h5.1.lt_of_ne fun e => kp_ne (ℓ u) (by rw [← h6, ← e]; exact hR0)
    obtain ⟨r, hr, er⟩ := k2.surj (show b / v ∈ Icc (0 : ℝ) 1 from
      ⟨div_nonneg hb0.le hv.1.le, (div_le_one hv.1).2 (h3.le.trans hσ.2)⟩)
    have er' : v * χ r = b := by rw [er, mul_div_cancel₀ _ hv.1.ne']
    have hr0 : r ∈ Ioc (0 : ℝ) 1 := ⟨hr.1.lt_of_ne fun e => by rw [← e, k2.zero, mul_zero] at er'; exact hb0.ne er', hr.2⟩
    have hrr : r < r1 := (m2.lt_iff_lt hr ⟨hr1.1.le, hr1.2⟩).1 (lt_of_mul_lt_mul_left (er' ▸ h3) hv.1.le)
    have h7 : t * ψ r ∈ Ioc (0 : ℝ) v1 := ⟨(i1 r hr0).1, (mul_le_mul_of_nonneg_left (m1.monotoneOn hr ⟨hr1.1.le, hr1.2⟩ hrr.le) ht.1.le).trans hr1'⟩
    obtain ⟨u', -, e⟩ := hc1.subset ⟨_, h7, rfl⟩
    refine ⟨u', ?_⟩
    have h8 : G r = G 1 := hd r hr0
    simp only [hG] at h8 ⊢
    rw [er', h6, kv_kp, ← e] at h8
    have h9 : kv (kp ((deck 1 ∘ ℓ) u')) = ℓ u' + 2 * π * Complex.I := by rw [kv_kp]; show deck 1 (ℓ u') = _; unfold deck fullTurn; push_cast; ring
    simp only at h8
    rw [h9] at h8
    linear_combination -h8
  have hre : (G 1 - 2 * π * Complex.I).re = 0 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (hGe 1 h1m)
    rw [hn]; simp
  have hG1 : G 1 = 2 * π * Complex.I := sub_eq_zero.1 (no_shift h hre hshift)
  refine ⟨?_, fun b hb => ?_⟩
  · have h3 : kv (L.run (t * ψ 1)) - kv (R.run (v * χ 1)) = 2 * π * Complex.I := hG1
    rw [k1.one, k2.one, mul_one, mul_one] at h3
    linear_combination h3
  · obtain ⟨r, hr, er⟩ := k2.surj (show b / v ∈ Icc (0 : ℝ) 1 from ⟨div_nonneg hb.1.le hv.1.le, (div_le_one hv.1).2 hb.2.le⟩)
    have er' : v * χ r = b := by rw [er, mul_div_cancel₀ _ hv.1.ne']
    have hr0 : r ∈ Ioc (0 : ℝ) 1 := ⟨hr.1.lt_of_ne fun e => by rw [← e, k2.zero, mul_zero] at er'; exact hb.1.ne er', hr.2⟩
    have hrl : r < 1 := hr.2.lt_of_ne fun e => by rw [e, k2.one, mul_one] at er'; exact hb.2.ne' er'
    refine ⟨t * ψ r, ⟨(i1 r hr0).1, ?_⟩, by rw [hpq r hr, er']⟩
    have h3 : ψ r < 1 := by rw [← k1.one]; exact m1 hr ⟨zero_le_one, le_rfl⟩ hrl
    exact mul_lt_of_lt_one_right ht.1 h3

end IGBlueprint.Lib.N72_9FinArc
