import IGBlueprint.Lib.N27_5BankPlane
import IGBlueprint.Lib.N27_5BankProper
import IGBlueprint.Lib.N27_5SeedFields
import IGBlueprint.Lib.N25_6MaxGeneratedSource
import IGBlueprint.Lib.N25_6GroundedRepresentative
import IGBlueprint.Lib.N25_6SeparatedCuts
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1_RegularPairs
import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1_ReadLogStage
import IGBlueprint.Lib.N27_1_ClockLog
import IGBlueprint.Lib.N27_1_RecordSupport
import IGBlueprint.Lib.N22_1GroundClip
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1StartExterior
import IGBlueprint.Lib.N22_1SeamCutoffs
import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N22_1ExitWitnessComplete
import IGBlueprint.Lib.N22_1AeMapContinuousSigma
import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.N29_1C
import IGBlueprint.Lib.N21_2Canonical
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N25_1Root

/-! The bank values of a ray stopped in a proper domain. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
open scoped N25Bank

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3

/-! ### The plane ray under a stage -/

theorem ae_rayGood {p : Seed} (hp : p.good) (hq : p.q < 4) :
    ∀ᵐ e ∂p.rayLaw, GoodRay e := by
  filter_upwards [N29_1.ae_logProps hp hq, N21_2.rayLaw_canonical p hp,
    N25_6.rayLaw_rational_separated p hp] with e a b c
  exact ⟨a, ⟨b.1, fun T => ⟨(b.2 T).1, (b.2 T).2.1⟩⟩, c⟩

theorem proper_good_source {p : Seed} (hp : p.good) (hq : p.q < 4) {U W : Window} {m : ℂ → ℝ}
    (hU : properData U m) (hW : exitWindow W U) :
    ∀ᵐ y ∂exitJoint p m W U, ∃ e : PlaneRay, GoodRay e ∧ ∃ j : ℤ,
      y.1 = (e.addIndex j).exitRay W := by
  obtain ⟨Ω, mΩ, hΩ, hne, ν, hν, hν0, Φ, g, hΦ, hg, hProb, hLaw, hAC, hRead⟩ :=
    N22_1.exitFullWitness p hp U W m hU hW
  letI := mΩ
  letI := hΩ
  letI := hne
  letI := hProb
  letI : IsProbabilityMeasure (ν.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hg' : ∀ᵐ ω ∂ν, GoodRay (g ω) :=
    ae_of_ae_map hg.aemeasurable (hAC.ae_le (ae_rayGood hp hq))
  have hSource : ∀ᵐ ω ∂ν, ∃ e : PlaneRay, GoodRay e ∧ ∃ j : ℤ,
      (Φ ω).1 = (e.addIndex j).exitRay W := by
    filter_upwards [hRead, hg'] with ω h hgω
    obtain ⟨i, hi⟩ := h.2
    exact ⟨g ω, hgω, i, hi⟩
  rw [← hLaw]
  exact N22_1.ae_map_continuous_pair_sigmaFinite
    (A := fun y => ∃ e : PlaneRay, GoodRay e ∧ ∃ j : ℤ, y.1 = (e.addIndex j).exitRay W)
    hΦ.aemeasurable (hRead.mono fun _ h => h.1) hSource

theorem maximal_good_sources {p : Seed} (hp : p.good) (hq : p.q < 4) {V : Window} {mV : ℂ → ℝ}
    (hprop : properData V mV) (hEx : Exhausts V (exhauster V)) {J : Measure (MaxPair V)}
    (hMax : Maximal p V mV (exhauster V) J) :
    ∀ᵐ y ∂J, ∀ n, ∃ e : PlaneRay, GoodRay e ∧ ∃ j : ℤ,
      y.1 n = (e.addIndex j).exitRay (exhauster V n) := by
  refine ae_all_iff.2 fun n => ?_
  have h := proper_good_source hp hq hprop (hEx.1 n).1
  have hLevel := hMax.2.2 n
  rw [← hLevel.2] at h
  exact ae_of_ae_map hLevel.1 h

/-! ### The means of a stopped ray are the means of the ray -/

theorem banks_of_absolute {e : PlaneRay} {T s : ℝ} (hs : s ≤ T) (p : Seed)
    (h0 : Tendsto e.η atBot (𝓝 0)) (hc : ContinuousOn e.η (Iic s))
    (hb : (e.absolute T).hasBanks p s) :
    EqOn ((e.absolute T).mean p s) (e.mean p s) (e.outside s) ∧ e.hasBanks p s := by
  have htrace : (e.absolute T).trace s = e.trace s := by
    rw [N22_1.trace_absolute, min_eq_right hs]
  have hout : (e.absolute T).outside s = e.outside s := by
    unfold PlaneRay.outside
    rw [htrace]
  have hext : (e.absolute T).exterior s = e.exterior s := by
    rw [N22_1.exterior_absolute, min_eq_right hs]
  have hlim : ∀ z ∈ e.outside s, z ∉ e.exterior s →
      Tendsto (fun t => e.extMean p t z) (𝓝[<] (e.loss z)) (𝓝 ((e.absolute T).mean p s z)) := by
    intro z hz hn
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hz (zero_mem_trace e s)
    have hne := N22_1.starts_exterior_of_tendsto h0 hz0
    have hle : e.loss z ≤ s := csSup_le hne fun t ht => le_of_not_gt fun h =>
      hn (unboundedComp_anti (N21_3.trace_mono e h.le) ht)
    have hloss : (e.absolute T).loss z = e.loss z := by
      unfold PlaneRay.loss
      rw [N22_1.exterior_times_absolute hs hn]
    have h := hb.2 z ⟨hout ▸ hz, hext ▸ hn⟩
    rw [hloss] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact congrFun (N22_1.extMean_absolute ((mem_Iio.1 ht).le.trans (hle.trans hs)) p) z
  have hM : EqOn ((e.absolute T).mean p s) (e.mean p s) (e.outside s) := by
    intro z hz
    by_cases hn : z ∈ e.exterior s
    · unfold PlaneRay.mean
      rw [hext, if_pos hn, if_pos hn, N22_1.extMean_absolute hs p]
    · have h := (hlim z hz hn).limUnder_eq
      rw [← h]
      unfold PlaneRay.mean
      rw [if_neg hn]
  refine ⟨hM, fun z hz => ?_, fun z hz => ?_⟩
  · have he : (e.absolute T).mean p s =ᶠ[𝓝 z] e.mean p s :=
      Filter.eventuallyEq_of_mem ((N21_3.isClosed_trace e s h0 hc).isOpen_compl.mem_nhds hz) hM
    exact (InnerProductSpace.harmonicAt_congr_nhds he).1 (hb.1 z (hout.symm ▸ hz))
  · rw [← hM hz.1]
    exact hlim z hz.1 hz.2

/-! ### The unexplained field of a stage -/

theorem ae_level_residual {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Window} {γ : Ω → Ray} {n : ℕ}
    (hγ : AEMeasurable (fun x => γ x n) P)
    (hcont : ∀ᵐ x ∂P, γ x n ∈ N20_0.planeCont ∧ Tendsto (γ x n).η atBot (𝓝 0))
    (q : ℚ) {Y : Ω → Fld V}
    (hY : GreenGiven P (readSigma P (fun x =>
        (min (q:ℝ) ((γ x n).exitTime (exhauster V n)),
          (γ x n).absolute (min (q:ℝ) ((γ x n).exitTime (exhauster V n))))))
      Y (fun _ => 0)
      (fun x => points V \ (γ x n).trace (min (q:ℝ) ((γ x n).exitTime (exhauster V n)))))
    (z : ℂ) (i : BankIndex) (hsc : (0 : ℝ) < i.sc) (hz : z ∉ i.disk)
    (hdisk : ∀ w ∈ i.disk, w - z ∈ points V) :
    ∀ᵐ x ∂P, (q:ℝ) ≤ (γ x n).exitTime (exhauster V n) →
      qpt i.a ∈ i.disk \ pastSet (γ x n).η z q →
      bankChart (pastSet (γ x n).η z q)ᶜ 1 (bankMap (pastSet (γ x n).η z q) i) →
      Tendsto (fun m =>
        pullAdd (hCap 1) (fun w => bankMap (pastSet (γ x n).η z q) i w - z) (fun _ => 0) (Y x)
          (bankTest (hCap 1) (bumpIn (Ioo (1/2) 1)) m)) atTop (𝓝 0) := by
  set F : Ω → ℝ × PlaneRay := fun x =>
    (min (q:ℝ) ((γ x n).exitTime (exhauster V n)),
      (γ x n).absolute (min (q:ℝ) ((γ x n).exitTime (exhauster V n)))) with hF
  set r0 : Ω → PlaneRay := fun x => N20_0.planeContinuous (hγ.mk _ x) with hr0
  set sx : Ω → ℝ := fun x => min (q:ℝ) ((r0 x).exitTime (exhauster V n)) with hsx
  set r : Ω → PlaneRay := fun x => (r0 x).absolute (sx x) with hr
  have hr0m : Measurable r0 := N20_0.measurable_planeContinuous.comp hγ.measurable_mk
  have hr0c : ∀ x, r0 x ∈ N20_0.planeCont := fun x => N20_0.planeContinuous_cont _
  have hsm : Measurable sx :=
    measurable_const.min ((N22_1.measurable_exitTime_version _).comp hγ.measurable_mk)
  have hm : Measurable r := N22_1.measurable_absolute_cont hr0m hr0c hsm
  have hrc : ∀ x, r x ∈ N20_0.planeCont := fun x =>
    N27_1.absolute_mem_planeCont (hr0c x) (sx x)
  have hee : ∀ᵐ x ∂P, r0 x = γ x n := by
    filter_upwards [hγ.ae_eq_mk, hcont] with x h1 h2
    show N20_0.planeContinuous (hγ.mk _ x) = γ x n
    rw [← h1]
    unfold N20_0.planeContinuous
    rw [if_pos h2.1]
  have hsx' : ∀ᵐ x ∂P, sx x = min (q:ℝ) ((γ x n).exitTime (exhauster V n)) := by
    filter_upwards [hee] with x hx
    show min (q:ℝ) ((r0 x).exitTime (exhauster V n)) = _
    rw [hx]
  have hrx : ∀ᵐ x ∂P, r x = (F x).2 := by
    filter_upwards [hee, hsx'] with x hx hs
    show (r0 x).absolute (sx x) = _
    rw [hx, hs]
  have hGm : readSigma P F ≤ mΩ := MeasurableSpace.generateFrom_le fun A hA => hA.1
  have hpast : ∀ S, MeasurableSet S →
      MeasurableSet[readSigma P F] ((fun x => (r x).past q) ⁻¹' S) := by
    intro S hS
    refine measurableSet_readSigma (T := (fun rr : ℝ × PlaneRay => rr.2.past q) ⁻¹' S)
      (((measurable_past q).comp measurable_snd) hS) (((measurable_past q).comp hm) hS) ?_
    filter_upwards [hrx] with x hx
    show (r x).past q ∈ S ↔ (F x).2.past q ∈ S
    rw [hx]
  have hT : MeasurableSet[readSigma P F] {x | sx x = q} := by
    refine measurableSet_readSigma (T := Prod.fst ⁻¹' {(q:ℝ)})
      (measurable_fst (measurableSet_singleton _)) (hsm (measurableSet_singleton _)) ?_
    filter_upwards [hsx'] with x hx
    show sx x = q ↔ (F x).1 = q
    rw [hx]
  have htr : ∀ᵐ x ∂P, (r x).trace q =
      (γ x n).trace (min (q:ℝ) ((γ x n).exitTime (exhauster V n))) := by
    filter_upwards [hrx] with x hx
    rw [hx]
    show ((γ x n).absolute _).trace q = _
    rw [N22_1.trace_absolute, min_eq_left (min_le_left _ _)]
  have hY' : GreenGiven P (readSigma P F) Y (fun _ => 0)
      (fun x => points V \ (r x).trace q) := by
    refine ⟨hY.1, hY.2.1, fun ψ => (hY.2.2 ψ).trans ?_⟩
    filter_upwards [htr] with x hx
    rw [hx]
  have hres := ae_chart_residual_of (P := P) hm hrc q hGm hpast (V0 := V) hY'
    (by
      filter_upwards [hrx, hcont] with x hx h
      have h0 : Tendsto (r x).η atBot (𝓝 0) := by
        rw [hx]
        exact h.2.comp (tendsto_atBot_mono (fun t => min_le_right _ _) tendsto_id)
      exact ⟨h0, N21_3.isClosed_trace (r x) q h0 (hrc x).1.2.continuousOn⟩)
    z i hsc hz hdisk hT
  filter_upwards [hres, hrx, hsx'] with x h hx hs hqle
  have hsq : sx x = q := by rw [hs, min_eq_left hqle]
  have hps : pastSet (r x).η z q = pastSet (γ x n).η z q := by
    have h1 : (fun t => (r x).η t + z) '' Iic (q:ℝ) = (fun t => (γ x n).η t + z) '' Iic (q:ℝ) := by
      refine image_congr fun t ht => ?_
      have h2 : (r x).η t = (γ x n).η (min (min (q:ℝ) ((γ x n).exitTime (exhauster V n))) t) := by
        rw [hx]
        rfl
      rw [h2, min_eq_left hqle, min_eq_right (mem_Iic.1 ht)]
    unfold pastSet
    rw [h1]
  have h2 := h hsq
  rw [hps] at h2
  exact h2

/-! ### A bank chart of the past, against the odd reflection of the field -/

/-- The boundary condition of `ray_config` for a harmonic representative `g` whose
difference to the mean of the ray reflects oddly across every small crosscut. -/
theorem bank_boundary {e : PlaneRay} {z : ℂ} {V A B : Window} {H : Set ℂ} {q s : ℝ}
    (hsq : s ≤ q) (hA : points A = points V \ e.trace q) (hB : ∀ v, v ∈ points V → v + z ∈ points B)
    (htr : IsClosed (e.trace q)) (hH : H ⊆ (fun w => w + z) '' e.trace q)
    {g M : ℂ → ℝ} {a : ℝ} (ha : 0 < a)
    (hodd : ∀ {r : ℝ} {F : ℂ → ℂ}, (BankChartHyp[points A, r, F]) →
      (∀ w ∈ F '' halfDisk r, w ∈ thickening a (e.trace q)) → OddAcrossHyp[r, (g - M) ∘ F])
    {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1)) (hfi : InjOn f (halfDisk 1))
    (hfm : MapsTo (fun w => f w - z) (halfDisk 1) (points V \ e.trace q))
    (hfc : ∀ y ∈ Ioo (-1:ℝ) 1, ∀ L ⊆ points B \ H, IsCompact L →
      ∀ᶠ w in 𝓝[halfDisk 1] (y:ℂ), f w ∉ L)
    {x0 : ℝ} (hx0 : x0 ∈ Ioo (-1:ℝ) 1)
    (hlim : Tendsto f (𝓝[halfDisk 1] (x0:ℂ)) (𝓝 (e.η s + z))) :
    Tendsto (fun w => g (f w - z) - M (f w - z)) (𝓝[halfDisk 1] (x0:ℂ)) (𝓝 0) := by
  have hmem : e.η s ∈ e.trace q := mem_insert_of_mem _ ⟨s, hsq, rfl⟩
  have h1 : ∀ᶠ y in 𝓝[halfDisk 1] (x0:ℂ), dist (f y - z) (e.η s) < a := by
    have h2 : Tendsto (fun y => f y - z) (𝓝[halfDisk 1] (x0:ℂ)) (𝓝 (e.η s)) := by
      have h3 := hlim.sub_const z
      rwa [add_sub_cancel_right] at h3
    exact (Metric.tendsto_nhds.1 h2) a ha
  obtain ⟨ρ0, hρ0, hball⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set ρ : ℝ := min ρ0 (1 - |x0|) with hρdef
  have hx0' : |x0| < 1 := abs_lt.2 hx0
  have hρ : 0 < ρ := lt_min hρ0 (by linarith)
  set φ : ℂ → ℂ := fun w => (x0:ℂ) + (ρ:ℂ) * w with hφ
  have hφmem : ∀ w ∈ halfDisk 1, φ w ∈ halfDisk 1 ∧ dist (φ w) (x0:ℂ) < ρ := by
    intro w hw
    have hw1 : ‖w‖ < 1 := by
      have := hw.2
      rwa [mem_ball_zero_iff] at this
    have hdist : dist (φ w) (x0:ℂ) < ρ := by
      rw [dist_eq_norm]
      show ‖(x0:ℂ) + (ρ:ℂ) * w - x0‖ < ρ
      rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hρ.le]
      calc ρ * ‖w‖ < ρ * 1 := mul_lt_mul_of_pos_left hw1 hρ
        _ = ρ := mul_one ρ
    refine ⟨⟨?_, ?_⟩, hdist⟩
    · have him : (φ w).im = ρ * w.im := by
        show ((x0:ℂ) + (ρ:ℂ) * w).im = ρ * w.im
        simp
      show 0 < (φ w).im
      rw [him]
      exact mul_pos hρ hw.1
    · rw [mem_ball_zero_iff]
      have h2 : ‖φ w‖ ≤ ‖(x0:ℂ)‖ + dist (φ w) (x0:ℂ) := by
        rw [dist_eq_norm]
        have := norm_add_le (x0:ℂ) (φ w - x0)
        rwa [add_sub_cancel] at this
      have h3 : ‖(x0:ℂ)‖ = |x0| := Complex.norm_real x0
      have h4 : ρ ≤ 1 - |x0| := min_le_right _ _
      linarith
  set F : ℂ → ℂ := fun w => f (φ w) - z with hF
  have hφd : Differentiable ℂ φ := (differentiable_const _).add (differentiable_id.const_mul _)
  have hφin : MapsTo φ (halfDisk 1) (halfDisk 1) := fun w hw => (hφmem w hw).1
  have hBC : BankChartHyp[points A, (1:ℝ), F] := by
    refine ⟨one_pos, (hfd.comp hφd.differentiableOn hφin).sub_const z, ?_, ?_, ?_⟩
    · intro w1 hw1 w2 hw2 h
      have h2 := hfi (hφin hw1) (hφin hw2) (sub_left_inj.1 h)
      have h3 : (ρ:ℂ) * w1 = (ρ:ℂ) * w2 := add_left_cancel h2
      exact mul_left_cancel₀ (ofReal_ne_zero.2 hρ.ne') h3
    · intro w hw
      rw [hA]
      exact hfm (hφin hw)
    · intro x1 hx1 L hL hLc
      have hx1' : |x1| < 1 := abs_lt.2 hx1
      have hy : x0 + ρ * x1 ∈ Ioo (-1:ℝ) 1 := by
        refine abs_lt.1 ?_
        have h4 : ρ ≤ 1 - |x0| := min_le_right _ _
        have h5 : |ρ * x1| < ρ := by
          rw [abs_mul, abs_of_pos hρ]
          calc ρ * |x1| < ρ * 1 := mul_lt_mul_of_pos_left hx1' hρ
            _ = ρ := mul_one ρ
        have h6 := abs_add_le x0 (ρ * x1)
        linarith
      have hL' : (fun w => w + z) '' L ⊆ points B \ H := by
        rintro _ ⟨v, hv, rfl⟩
        have hv' : v ∈ points V \ e.trace q := hA ▸ hL hv
        refine ⟨hB v hv'.1, fun hmemH => ?_⟩
        obtain ⟨u, hu, huv⟩ := hH hmemH
        have h2 : u = v := add_right_cancel huv
        exact hv'.2 (h2 ▸ hu)
      have h7 := hfc _ hy _ hL' (hLc.image (continuous_id.add continuous_const))
      have h8 : Tendsto φ (𝓝[halfDisk 1] (x1:ℂ)) (𝓝[halfDisk 1] ((x0 + ρ * x1 : ℝ) : ℂ)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h9 : φ (x1:ℂ) = ((x0 + ρ * x1 : ℝ) : ℂ) := by
            show (x0:ℂ) + (ρ:ℂ) * (x1:ℂ) = _
            push_cast
            rfl
          rw [← h9]
          exact (hφd.continuous.tendsto _).mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall hφin
      filter_upwards [h8.eventually h7] with w hw hmemL
      exact hw ⟨_, hmemL, sub_add_cancel _ _⟩
  have hnear : ∀ w ∈ F '' halfDisk 1, w ∈ thickening a (e.trace q) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hmw, hd⟩ := hφmem w hw
    have h2 : dist (f (φ w) - z) (e.η s) < a :=
      hball ⟨lt_of_lt_of_le hd (min_le_left _ _), hmw⟩
    exact mem_thickening_iff.2 ⟨_, hmem, h2⟩
  obtain ⟨u, hu, hue, huodd⟩ := hodd hBC hnear
  have hu0 : u 0 = 0 := by
    have h2 := huodd 0 (mem_ball_self one_pos)
    rw [star_zero] at h2
    linarith
  have hucont : Tendsto u (𝓝[halfDisk 1] 0) (𝓝 0) := by
    have h2 := (hu 0 (mem_ball_self one_pos)).1.continuousAt
    have h3 : Tendsto u (𝓝 0) (𝓝 (u 0)) := h2
    rw [hu0] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  set ψ : ℂ → ℂ := fun y => (y - x0) / ρ with hψ
  have hψmem : ∀ᶠ y in 𝓝[halfDisk 1] (x0:ℂ), ψ y ∈ halfDisk 1 ∧ φ (ψ y) = y := by
    have hb : ∀ᶠ y in 𝓝[halfDisk 1] (x0:ℂ), dist y (x0:ℂ) < ρ :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ)
    filter_upwards [hb, self_mem_nhdsWithin] with y hy hyH
    have h2 : φ (ψ y) = y := by
      show (x0:ℂ) + (ρ:ℂ) * ((y - x0) / ρ) = y
      rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 hρ.ne'), add_sub_cancel]
    refine ⟨⟨?_, ?_⟩, h2⟩
    · show 0 < ((y - x0) / (ρ:ℂ)).im
      rw [Complex.div_ofReal_im]
      have h3 : (y - (x0:ℂ)).im = y.im := by simp
      rw [h3]
      exact div_pos hyH.1 hρ
    · rw [mem_ball_zero_iff]
      show ‖(y - x0) / (ρ:ℂ)‖ < 1
      rw [norm_div, Complex.norm_of_nonneg hρ.le, div_lt_one hρ, ← dist_eq_norm]
      exact hy
  have hψt : Tendsto ψ (𝓝[halfDisk 1] (x0:ℂ)) (𝓝[halfDisk 1] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hψmem.mono fun y hy => hy.1⟩
    have h2 : Continuous ψ := (continuous_id.sub continuous_const).div_const _
    have h3 : ψ (x0:ℂ) = 0 := by simp [hψ]
    rw [← h3]
    exact (h2.tendsto _).mono_left nhdsWithin_le_nhds
  refine (hucont.comp hψt).congr' ?_
  filter_upwards [hψmem] with y hy
  have h2 := hue hy.1
  show u (ψ y) = g (f y - z) - M (f y - z)
  rw [h2]
  show (g - M) (f (φ (ψ y)) - z) = _
  rw [hy.2]
  rfl

/-! ### The proper domain -/

/-- **Bank values, proper domain.** -/
theorem proper_banks {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {O : Window} {d : View Ω} (hd : d.valid P k O) (hU : d.b.U ≠ ⊤) :
    ∀ᵐ x ∂P, ∀ (q : ℚ) (i : BankIndex) (m : ℤ) (dir : Bool) (s0 s1 : ℝ) (τ : ℝ → ℝ),
      Config d O x q i m dir s0 s1 τ →
      BankData d O k x m dir τ (bankMap (history d x q) i) := by
  have hd' := hd
  obtain ⟨hpg, hpq, hfits, -, hsample, hOU, -⟩ := hd'
  obtain ⟨hzU, -, hs⟩ := hsample
  dsimp only at hs
  rw [if_neg hU] at hs
  set V := around d.b.U d.l.z with hVdef
  set mV : ℂ → ℝ := fun w => d.b.m (w + d.l.z) + d.θ * d.p.σ with hmV
  have hlaw : HasLawOn P (fun x => (d.γ x, moveField V d.l.z (d.θ * d.p.σ) (d.h x)))
      (maximal d.p V mV) := hs
  have hq4 : d.p.q < 4 := by
    rw [hpq]
    exact hk.2
  have hprop : properData V mV := N25_1.properData_around hfits.1 hfits.2.1 hU hzU _
  have h22 : N27_1.H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  have hEx := N27_1.exhausts_exhauster h22 hpg hprop
  have hMax := N27_1.maximal_spec h22 hpg hprop
  have hV : ∀ v, v ∈ points V ↔ v + d.l.z ∈ points d.b.U := fun v => points_around_iff
  have hmap : ∀ Q : MaxPair V → Prop, (∀ᵐ y ∂maximal d.p V mV, Q y) →
      ∀ᵐ x ∂P, Q (d.γ x, moveField V d.l.z (d.θ * d.p.σ) (d.h x)) := by
    intro Q hQ
    rw [← hlaw.2] at hQ
    exact ae_of_ae_map hlaw.1 hQ
  have hsrc := hmap _ (maximal_good_sources hpg hq4 hprop hEx hMax)
  have hcons : ∀ᵐ x ∂P, Ray.consistent (exhauster V) (d.γ x) := hmap _ hMax.2.1
  have hreg : ∀ᵐ x ∂P, N27_1.Q025.Items.Versions.goodRay (exhauster V) (d.γ x) := by
    have h := N27_1.Q025.Items.Versions.proper_goodRay hpg hq4 hprop hEx
    exact hmap _ (ae_of_ae_map measurable_fst.aemeasurable h)
  have hstage := fun (q : ℚ) (n : ℕ) => proper_stage hpg hprop hlaw n (q:ℝ)
  choose Y _ hYG hYr using hstage
  have hγm : ∀ n, AEMeasurable (fun x => d.γ x n) P := fun n =>
    (measurable_pi_apply n).comp_aemeasurable (measurable_fst.comp_aemeasurable hlaw.1)
  have hres : ∀ᵐ x ∂P, ∀ (q : ℚ) (n : ℕ) (i : BankIndex), (0 : ℝ) < i.sc → d.l.z ∉ i.disk →
      (∀ w ∈ i.disk, w - d.l.z ∈ points V) →
      (q:ℝ) ≤ (d.γ x n).exitTime (exhauster V n) →
      qpt i.a ∈ i.disk \ pastSet (d.γ x n).η d.l.z q →
      bankChart (pastSet (d.γ x n).η d.l.z q)ᶜ 1 (bankMap (pastSet (d.γ x n).η d.l.z q) i) →
      Tendsto (fun m =>
        pullAdd (hCap 1) (fun w => bankMap (pastSet (d.γ x n).η d.l.z q) i w - d.l.z) (fun _ => 0)
          (Y q n x) (bankTest (hCap 1) (bumpIn (Ioo (1/2) 1)) m)) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun n => ae_all_iff.2 fun i => ?_
    by_cases hi : (0 : ℝ) < i.sc ∧ d.l.z ∉ i.disk ∧ (∀ w ∈ i.disk, w - d.l.z ∈ points V)
    · have hcont : ∀ᵐ x ∂P, d.γ x n ∈ N20_0.planeCont ∧ Tendsto (d.γ x n).η atBot (𝓝 0) :=
        hreg.mono fun x h => h.2.1 n
      filter_upwards [ae_level_residual (γ := d.γ) (hγm n) hcont q (hYG q n) d.l.z i hi.1 hi.2.1
        hi.2.2] with x hx _ _ _
      exact hx
    · exact Eventually.of_forall fun x h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hi
  filter_upwards [hsrc, hcons, hreg, ae_all_iff.2 (fun q => ae_all_iff.2 (fun n => hYr q n)),
    hres] with x hsr hc hg hG hr q i m dir s0 s1 τ hcfg
  have hdisk : i.disk ⊆ points O := hcfg.1.1
  have hlive : Ray.live V (d.γ x) q := hcfg.1.2.2.1
  have ho : ∀ n, Ray.endTime V (d.γ x) n < Ray.endTime V (d.γ x) (n+1) ∧
      ∀ t ≤ Ray.endTime V (d.γ x) n, (d.γ x n).absolute t = (d.γ x (n+1)).absolute t :=
    fun n => N27_1.StageOrder hEx hc hg.2.1 n
  obtain ⟨n0, hn0⟩ := hlive
  obtain ⟨N, hqN⟩ : ∃ N, (q:ℝ) < Ray.endTime V (d.γ x) N :=
    ⟨n0 + 1, lt_of_le_of_lt hn0 (ho n0).1⟩
  obtain ⟨e, he, j, hγ⟩ := hsr N
  have hγ' : d.γ x N = (e.addIndex j).exitRay (exhauster V N) := hγ
  have hWin := (hEx.1 N).1
  have hWV : points (exhauster V N) ⊆ points V := subset_closure.trans hWin.2.2.2
  have hηj : (e.addIndex j).η = e.η := rfl
  have htrj : (e.addIndex j).trace q = e.trace q := rfl
  have hhit : ∃ t, e.η t ∉ points (exhauster V N) :=
    N22_1.generated_has_exit he.generated hWin.1 (hWin.2.2.1.isBounded.subset subset_closure)
  set T := (e.addIndex j).exitTime (exhauster V N) with hTdef
  have hstop := N22_1.exitRay_stopped_of_hit (e := e.addIndex j) (V := exhauster V N) hWin.1
    he.log.cont he.log.zero hhit
  have hend : Ray.endTime V (d.γ x) N = T := by
    show (d.γ x N).exitTime (exhauster V N) = T
    rw [hγ']
    exact hstop.1
  have hqT : (q:ℝ) < T := hend ▸ hqN
  have hγabs : d.γ x N = (e.addIndex j).absolute T := hγ'
  have hηN : ∀ t ≤ (q:ℝ), (d.γ x N).η t = e.η t := by
    intro t ht
    rw [hγabs]
    show e.η (min T t) = e.η t
    rw [min_eq_right (ht.trans hqT.le)]
  have hlog : ∀ t ≤ (q:ℝ), Ray.logPath V (d.γ x) t = deck j (e.tipLog t) := by
    intro t ht
    rw [(N27_1.ReadLogStage ho (ht.trans hqN.le)).1, hγabs,
      N29_1.tipLog_absolute (ht.trans hqT.le), N29_1.tipLog_addIndex]
  have hpos : ∀ n : ℤ, ∀ t ≤ (q:ℝ), (d.line x n).pos t = e.η t + d.l.z := by
    intro n t ht
    change Complex.exp (deck n (Ray.logPath V (d.γ x) t)) + d.l.z = _
    rw [hlog t ht, N29_1.exp_deck, N29_1.exp_deck, he.exp_tip]
  have hI : ∀ n : ℤ, Iic (q : ℝ) ⊆ (d.line x n).I := by
    intro n t ht
    change Ray.live V (d.γ x) t
    exact ⟨N, (mem_Iic.1 ht).trans hqN.le⟩
  -- the lifted secant angles
  have hsec : ∀ u w : ℝ, u < w → w ≤ q →
      logSecants {t | Ray.live V (d.γ x) t} (Ray.logPath V (d.γ x)) u w =
        logSecants univ e.tipLog u w := by
    have hR := N27_1.ClockLog ho hEx hg.2.2.2
    obtain ⟨hJo, hJne, hJd, hJc, hJi, hJlo, -⟩ := hR
    intro u w huw hwq
    have hqJ : (q:ℝ) ∈ {t | Ray.live V (d.γ x) t} := ⟨N, hqN.le⟩
    have h1 := logSecants_restrict (J := {t | Ray.live V (d.γ x) t}) (L := Ray.logPath V (d.γ x))
      (L' := deck j ∘ e.tipLog) (T := q) hJo hJne hJd hJc hJi hJlo hqJ
      (fun t ht => (hlog t ht).symm) u w huw hwq
    have h2 := logSecants_restrict (J := univ) (L := e.tipLog) (L' := e.tipLog) (T := q)
      isOpen_univ univ_nonempty (fun _ _ => subset_univ _) he.cont_tip.continuousOn
      he.inj_tip.injOn he.lo_tip (mem_univ _) (fun _ _ => rfl) u w huw hwq
    rw [← h1, N29_1.logSecants_deck, h2]
  have harg : ∀ n : ℤ, ∀ t t' : ℝ, t < t' → t' ≤ q →
      (d.line x n).arg t t' = (oldLine (e.addIndex j) q).arg t t' + (n:ℝ) * (2 * π) := by
    intro n t t' htt ht'
    change logSecants {t | Ray.live V (d.γ x) t} (deck n ∘ Ray.logPath V (d.γ x)) t t' +
        expTurn (deck n (Ray.logPath V (d.γ x) t)) (deck n (Ray.logPath V (d.γ x) t')) = _
    rw [he.oldLine_arg j htt ht', N29_1.logSecants_deck, hsec t t' htt ht',
      hlog t (htt.le.trans ht'), hlog t' ht']
    rw [expTurn_deck, expTurn_deck]
    push_cast
    ring
  -- the stage field
  have hGN := hG q N
  have hmin : min (q:ℝ) ((d.γ x N).exitTime (exhauster V N)) = q :=
    min_eq_left (hqN.le : (q:ℝ) ≤ (d.γ x N).exitTime (exhauster V N))
  have hgr := hGN.2
  rw [hmin] at hgr
  have hbanksN : (d.γ x N).hasBanks d.p q := hgr.1
  have habs : ((e.addIndex j).absolute T).hasBanks d.p q := hγabs ▸ hbanksN
  have hcη : Continuous (e.addIndex j).η := he.log.cont
  have h0η : Tendsto (e.addIndex j).η atBot (𝓝 0) := he.log.zero
  obtain ⟨hmeanabs, hbanksj⟩ := banks_of_absolute hqT.le d.p h0η hcη.continuousOn habs
  have hK : IsCompact (e.trace q) := he.compact_trace q
  have hbanks : e.hasBanks d.p q := by
    have h1 := (N26_1.addIndex_hasBanks_and_mean hpg (-j) (s := q) (e := e.addIndex j)
      (htrj ▸ hK.isClosed) hbanksj).1
    rwa [N26_1.addIndex_cancel e j (-j) (by ring)] at h1
  have htr : (d.γ x N).trace q = e.trace q := by
    rw [hγabs, N22_1.trace_absolute, min_eq_right hqT.le, htrj]
  have hKV : e.trace q ⊆ points V := by
    refine insert_subset hprop.2.2.1 ?_
    rintro _ ⟨t, ht, rfl⟩
    refine hWV ?_
    by_contra hnot
    have hbdd : BddBelow {s | (e.addIndex j).η s ∉ points (exhauster V N)} := by
      have h1 : ∀ᶠ s in atBot, (e.addIndex j).η s ∈ points (exhauster V N) :=
        h0η.eventually ((exhauster V N).isOpen.mem_nhds hWin.1)
      obtain ⟨b, hb⟩ := eventually_atBot.1 h1
      exact ⟨b, fun s hs => le_of_not_ge fun h => hs (hb s h)⟩
    have h2 : T ≤ t := csInf_le hbdd hnot
    exact absurd (h2.trans (mem_Iic.1 ht)) (not_le.2 hqT)
  set A : Window := win (points V \ e.trace q) with hAdef
  have hAp : points A = points V \ e.trace q :=
    (V.isOpen.sdiff hK.isClosed).interior_eq
  have hAV : A ≤ V := fun v hv => (hAp ▸ hv : v ∈ points V \ e.trace q).1
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open V.isOpen hKV
  obtain ⟨ψ, hψ, hψ1, -⟩ := N22_1.exists_supported_seam_plateau (L := e.trace q) hK
    Subset.rfl (U := V) (a := δ / 2) (b := δ) (by linarith) (by linarith) hδV
  have hgr2 := N25_6.grounded_common_banks (e := d.γ x N) (U := V) (A := A) d.p q hprop.1.1
    hprop.1.2 hAV (htr ▸ hAp) (m := mV) (ψ := ψ) hprop.2.2.2.2 (htr ▸ hK) (htr ▸ hKV)
    (htr ▸ hψ) hgr
  obtain ⟨g, hgh, hrep, hodd, -⟩ := hgr2
  have hgc : ContinuousOn g (points V \ e.trace q) := by
    intro v hv
    exact (hgh v (hAp ▸ hv)).1.continuousAt.continuousWithinAt
  -- the history is the shifted past
  have hhist : history d x q ⊆ (fun w => w + d.l.z) '' e.trace q := by
    refine closure_minimal ?_ ((Homeomorph.addRight d.l.z).isClosedMap _ hK.isClosed)
    rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
    exact ⟨e.η t, mem_insert_of_mem _ ⟨t, ht, rfl⟩, (hpos 0 t ht).symm⟩
  have hpN : pastSet (d.γ x N).η d.l.z q = pastSet e.η d.l.z q := by
    have h1 : (fun t => (d.γ x N).η t + d.l.z) '' Iic (q:ℝ) =
        (fun t => e.η t + d.l.z) '' Iic (q:ℝ) := by
      refine image_congr fun t ht => ?_
      rw [hηN t (mem_Iic.1 ht)]
    unfold pastSet
    rw [h1]
  refine ray_config (e := e) (i₀ := j) (V := V) (Y := Y q N x) hd x he hV q hbanks
    (M := g) hgc (hAp ▸ hrep) i m dir s0 s1 τ ?_ hI hpos harg (fun n => rfl) ?_ hcfg ?_
  · intro f hfd hfi hfm hfc x0 hx0 s hsq hlim
    refine bank_boundary (e := e) (z := d.l.z) (V := V) (A := A) (B := d.b.U)
      (H := history d x q) (q := q) (s := s) hsq hAp (fun v hv => (hV v).1 hv) hK.isClosed hhist
      (g := g) (M := (e.addIndex j).mean d.p q) (a := δ / 2) (by linarith) ?_ hfd hfi hfm hfc
      hx0 hlim
    intro r F hF hnear
    have h1 := hodd hF (fun w hw => hψ1 (hnear w hw))
    obtain ⟨u, hu, hue, huo⟩ := h1
    refine ⟨u, hu, fun w hw => ?_, huo⟩
    rw [hue hw]
    have h2 : F w ∈ points V \ e.trace q := hAp ▸ hF.2.2.2.1 hw
    have h3 : (d.γ x N).mean d.p q (F w) = (e.addIndex j).mean d.p q (F w) := by
      rw [hγabs]
      exact hmeanabs h2.2
    show g (F w) - (d.γ x N).mean d.p q (F w) = g (F w) - (e.addIndex j).mean d.p q (F w)
    rw [h3]
  · rintro - ⟨s, hs, hmark⟩ hsq
    refine ⟨s, hs, ?_⟩
    have hsq' := hsq s hs
    have h1 : Ray.atPoint d.b.U d.l.z (d.γ x) s = e.η s + d.l.z := by
      change (Ray.atClock V (d.γ x) s).η s + d.l.z = _
      rw [(N27_1.ReadLogStage ho (hsq'.trans hqN.le)).2]
      show (d.γ x N).η (min s s) + d.l.z = _
      rw [min_self, hηN s hsq']
    have h3 : Ray.logPath V (d.γ x) s = (e.addIndex j).tipLog s := by
      rw [hlog s hsq', N29_1.tipLog_addIndex]
    unfold Sheet.marked at hmark
    rw [h1, ← hVdef, h3] at hmark
    rw [hmark]
    unfold deck fullTurn
    push_cast
    ring
  · have h1 := hr q N i
    rw [hpN] at h1
    exact h1 hcfg.1.2.2.2.2.2.1 hcfg.1.2.2.2.2.1
      (fun w hw => (hV _).2 (by rw [sub_add_cancel]; exact hOU (hdisk hw))) hqN.le

/-! ### All domains -/

theorem sample_banks {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (O : Window) (d : View Ω) [IsProbabilityMeasure P] (hd : d.valid P k O) :
    ∀ᵐ x ∂P, ∀ (q : ℚ) (i : BankIndex) (m : ℤ) (dir : Bool) (s0 s1 : ℝ) (τ : ℝ → ℝ),
      Config d O x q i m dir s0 s1 τ →
      BankData d O k x m dir τ (bankMap (history d x q) i) := by
  by_cases hU : d.b.U = ⊤
  · exact plane_banks hk hd hU
  · exact proper_banks hk hd hU

end IGBlueprint.Lib.N27_5
