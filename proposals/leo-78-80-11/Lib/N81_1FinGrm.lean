import IGBlueprint.Lib.N81_1FinGrmA

/-!
# Node 81.1: the curves with a first end are a Borel set, and prefixes are read from longer ones

Taken over from `81.1/FirstEndExists.lean` of the other group (lines 4577 to 5104), text and names unchanged.
-/

section GermFile

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real unitInterval

namespace IGBlueprint.Root811.Germ

open IGBlueprint.Lib.N81_1Fin (NC run_iso rep_nc)

section Read
open TopologicalSpace (NonemptyCompacts)
attribute [local instance] IGBlueprint.Lib.N21_3.ncSigma IGBlueprint.Lib.N21_3.ncBorel

theorem stub_read (t : ℝ) : ∃ g : Curve → Curve, Measurable g ∧
    ∀ (e : PlaneRay) (T : ℝ), e.geometricTo T → t ≤ T → g (e.prefixTo T) = e.prefixTo t := by
  obtain ⟨gcap, hg, hge⟩ := IGBlueprint.Lib.N77_2Fin.exists_cap_read
  set G : ℝ → Curve → ℝ := fun x A => gcap (limUnder atTop fun n =>
    IGBlueprint.Lib.N21_3.gridNC (IGBlueprint.Lib.N77_2Fin.hl x A) 0 n) with hGdef
  have hGm (x : ℝ) : Measurable (G x) := by
    refine hg.comp (MeasureTheory.StronglyMeasurable.limUnder fun n =>
      ((IGBlueprint.Lib.N21_3.continuous_finNC _).measurable.comp
        (measurable_pi_iff.2 fun i => IGBlueprint.Lib.N1_1.measurable_value.comp
          (IGBlueprint.Lib.N1_1.measurable_run _))).stronglyMeasurable).measurable
  let Q := {q : ℚ // (q : ℝ) ∈ Ioo (0 : ℝ) 1}
  have : Nonempty Q := ⟨⟨1/2, by constructor <;> norm_num⟩⟩
  set Y : Curve → ℝ := fun A => ⨆ q : Q, if G (q : ℚ) A < t then ((q : ℚ) : ℝ) else 0 with hYdef
  have hYm : Measurable Y :=
    Measurable.iSup fun q => Measurable.ite (measurableSet_lt (hGm _) measurable_const)
      measurable_const measurable_const
  refine ⟨fun A => A.part 0 (Y A), ?_, fun e T hgT ht => ?_⟩
  · exact IGBlueprint.Lib.CurveMeas.measurable_part.comp
      (measurable_id.prodMk (measurable_const.prodMk hYm))
  obtain ⟨d, hd⟩ := pre_run hgT
  set A := e.prefixTo T with hA
  set φ : ℝ → ℝ := ext d.symm with hφ
  have hdφ {x : ℝ} (hx : x ∈ unitInterval) : ext d (φ x) = x := ext_symm d hx
  have hφd {x : ℝ} (hx : x ∈ unitInterval) : φ (ext d x) = x := by
    have := ext_symm d.symm hx
    rwa [d.symm_symm] at this
  have hrun (u : ℝ) (hu : u ∈ unitInterval) : A.run u = pre e T (φ u) := by
    have := hd (φ u) (ext_mem _ _)
    rwa [hdφ hu] at this
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hφ0 : φ 0 = 0 := ext_zero _
  have hφpos {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) : 0 < φ u := by
    have := ext_mono d.symm h0I (⟨hu.1.le, hu.2⟩ : u ∈ unitInterval) hu.1
    rwa [← hφ, hφ0] at this
  have hφle (u : ℝ) : φ u ≤ 1 := (ext_mem _ _).2
  have key (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : G x A = T + Real.log (φ x) := by
    have hxI : x ∈ unitInterval := ⟨hx.1.le, hx.2.le⟩
    have hmem (r : ℝ) : x * Real.exp (min r 0) ∈ Ioc (0 : ℝ) 1 := by
      have h1 : Real.exp (min r 0) ≤ 1 := Real.exp_le_one_iff.2 (min_le_right _ _)
      exact ⟨mul_pos hx.1 (Real.exp_pos _), (mul_le_of_le_one_right hx.1.le h1).trans hx.2.le⟩
    have hmemI (r : ℝ) : x * Real.exp (min r 0) ∈ unitInterval := ⟨(hmem r).1.le, (hmem r).2⟩
    set ρ : ℝ → ℝ := fun r => T + Real.log (φ (x * Real.exp (min r 0))) with hρ
    have hρT (r : ℝ) : ρ r ≤ T := by
      have := Real.log_nonpos (hφpos (hmem r)).le (hφle (x * Real.exp (min r 0)))
      simp only [hρ]; linarith
    have hη : (IGBlueprint.Lib.N77_2Fin.hl x A).η = fun r => e.η (ρ r) := by
      funext r
      change value (A.run (x * Real.exp (min r 0))) = _
      rw [hrun _ (hmemI r), pre, if_neg (not_le.2 (hφpos (hmem r)))]
      rfl
    have hray : IGBlueprint.Lib.N21_3.GoodRay (IGBlueprint.Lib.N77_2Fin.hl x A) := by
      have hin : Continuous fun r : ℝ => x * Real.exp (min r 0) := by fun_prop
      constructor
      · rw [hη]
        refine hgT.2.2.1.comp_continuous ?_ hρT
        exact continuous_const.add (((ext_cont d.symm).comp hin).log fun r => (hφpos (hmem r)).ne')
      · rw [hη]
        refine hgT.1.comp (tendsto_atBot_add_const_left _ T (Real.tendsto_log_nhdsGT_zero.comp ?_))
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun r => hφpos (hmem r)⟩
        have h1 : Tendsto (fun r : ℝ => x * Real.exp (min r 0)) atBot (𝓝 0) := by
          have h2 : Tendsto (fun r : ℝ => x * Real.exp r) atBot (𝓝 (x * 0)) :=
            Real.tendsto_exp_atBot.const_mul x
          rw [mul_zero] at h2
          exact h2.congr' (by filter_upwards [eventually_le_atBot 0] with r hr; rw [min_eq_left hr])
        have h3 := ((ext_cont d.symm).tendsto 0).comp h1
        rwa [← hφ, hφ0] at h3
    set S := T + Real.log (φ x) with hS
    have hxoc : x ∈ Ioc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have hST : S ≤ T := by
      have := Real.log_nonpos (hφpos hxoc).le (hφle x)
      linarith
    have himg : (fun r => e.η (ρ r)) '' Iic 0 = e.η '' Iic S := by
      ext w
      constructor
      · rintro ⟨r, -, rfl⟩
        refine ⟨ρ r, ?_, rfl⟩
        have h1 : x * Real.exp (min r 0) ≤ x :=
          mul_le_of_le_one_right hx.1.le (Real.exp_le_one_iff.2 (min_le_right _ _))
        have h2 : φ (x * Real.exp (min r 0)) ≤ φ x :=
          (ext_mono d.symm).monotoneOn (hmemI r) hxI h1
        have h3 := Real.log_le_log (hφpos (hmem r)) h2
        simp only [mem_Iic, hρ, hS]; linarith
      · rintro ⟨q, hq, rfl⟩
        set s := Real.exp (q - T) with hs
        have hs0 : 0 < s := Real.exp_pos _
        have hsx : s ≤ φ x := by
          rw [← Real.exp_log (hφpos hxoc)]
          refine Real.exp_le_exp.2 ?_
          have : q ≤ S := hq
          rw [hS] at this; linarith
        have hsI : s ∈ unitInterval := ⟨hs0.le, hsx.trans (hφle x)⟩
        set u := ext d s with hu
        have hux : u ≤ x := by
          have h1 := (ext_mono d).monotoneOn hsI (ext_mem d.symm x) hsx
          rwa [← hφ, hdφ hxI] at h1
        have hu0 : 0 < u := by
          have := ext_mono d h0I hsI hs0
          rwa [ext_zero] at this
        have h1 : u / x ≤ 1 := (div_le_one hx.1).2 hux
        have h2 : 0 < u / x := div_pos hu0 hx.1
        have hr : Real.log (u / x) ≤ 0 := Real.log_nonpos h2.le h1
        refine ⟨Real.log (u / x), hr, ?_⟩
        have hxu : x * Real.exp (min (Real.log (u / x)) 0) = u := by
          rw [min_eq_left hr, Real.exp_log h2, mul_div_cancel₀ _ hx.1.ne']
        have : ρ (Real.log (u / x)) = q := by
          simp only [hρ]
          rw [hxu, hu, hφd hsI, hs, Real.log_exp]; ring
        simp only [this]
    have htr : (IGBlueprint.Lib.N77_2Fin.hl x A).trace 0 = e.trace S := by
      unfold PlaneRay.trace
      rw [hη, himg]
    have hH := IGBlueprint.Lib.N24_3Fin.hull_trace hgT hST
    have hK : ((IGBlueprint.Lib.N21_3.hullNC (IGBlueprint.Lib.N77_2Fin.hl x A) 0 : NonemptyCompacts ℂ) :
        Set ℂ) = e.trace S := by
      rw [IGBlueprint.Lib.N21_3.coe_hullNC hray, htr, hH.comp.isClosed.closure_eq]
    simp only [hGdef]
    rw [(IGBlueprint.Lib.N21_3.tendsto_gridNC hray 0).limUnder_eq, hge _ (by rw [hK]; exact hH), hK,
      IGBlueprint.Lib.N24_3Fin.capOf_trace hgT hST]
  set c := Real.exp (t - T) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hcI : c ∈ unitInterval := ⟨hc0.le, hc1⟩
  set y := ext d c with hy
  have hyI : y ∈ unitInterval := ext_mem _ _
  have hy0 : 0 < y := by
    have := ext_mono d h0I hcI hc0
    rwa [ext_zero] at this
  have hφy : φ y = c := hφd hcI
  have hiff (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : G x A < t ↔ x < y := by
    have hxI : x ∈ unitInterval := ⟨hx.1.le, hx.2.le⟩
    have hp := hφpos (u := x) ⟨hx.1, hx.2.le⟩
    rw [key x hx]
    have h1 : T + Real.log (φ x) < t ↔ φ x < c := by
      rw [hc, ← Real.log_lt_iff_lt_exp hp]
      constructor <;> intro h <;> linarith
    rw [h1, ← hφy]
    exact (ext_mono d.symm).lt_iff_lt hxI hyI
  have hY : Y A = y := by
    refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun q => ?_) (fun w hw => ?_)
    · split_ifs with h
      · exact ((hiff _ q.2).1 h).le
      · exact hy0.le
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hw hy0)
      have hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1 :=
        ⟨(le_max_right _ _).trans_lt hq1, hq2.trans_le hyI.2⟩
      refine ⟨⟨q, hq⟩, ?_⟩
      rw [if_pos ((hiff _ hq).2 hq2)]
      exact (le_max_left _ _).trans_lt hq1
  change A.part 0 (Y A) = e.prefixTo t
  rw [hY, prefix_eq e t]
  have hgt := IGBlueprint.Lib.N30_1PastGeometry.geometricTo_mono hgT ht
  set ψ : ℝ → ℝ := fun s => φ (y * s) / c with hψ
  have hys (s : ℝ) (hs : s ∈ unitInterval) : y * s ∈ unitInterval :=
    ⟨mul_nonneg hy0.le hs.1, mul_le_one₀ hyI.2 hs.1 hs.2⟩
  have h1 : A.part 0 y = Curve.ofFun (pre e t ∘ ψ) := by
    have hcong : ∀ u : unitInterval, A.run (0 + (y - 0) * u) = (pre e t ∘ ψ) u := by
      intro u
      rw [zero_add, sub_zero, hrun _ (hys u u.2), Function.comp_apply]
      have hw : 0 ≤ φ (y * u) := (ext_mem _ _).1
      rcases hw.eq_or_lt with h0 | h0
      · have : ψ u = 0 := by simp only [hψ, ← h0, zero_div]
        rw [this, ← h0, pre, pre, if_pos le_rfl, if_pos le_rfl]
      · have h2 : 0 < ψ u := div_pos h0 hc0
        rw [pre, pre, if_neg (not_le.2 h0), if_neg (not_le.2 h2)]
        congr 2
        simp only [hψ]
        rw [Real.log_div h0.ne' hc0.ne', hc, Real.log_exp]; ring
    have e1 : (fun p : RawCurve => ∀ u : unitInterval, p u = A.run (0 + (y - 0) * u)) =
        (fun p => ∀ u : unitInterval, p u = (pre e t ∘ ψ) u) :=
      funext fun p => propext ⟨fun hp u => (hp u).trans (hcong u),
        fun hp u => (hp u).trans (hcong u).symm⟩
    unfold Curve.part Curve.ofFun
    rw [e1]
  rw [h1]
  refine IGBlueprint.Lib.StrongMarkov.ofFun_comp' (pre_cont hgt) (fun u hu => ?_) ?_ ?_ ?_ ?_
  · refine ⟨div_nonneg (ext_mem _ _).1 hc0.le, (div_le_one hc0).2 ?_⟩
    rw [← hφy]
    exact (ext_mono d.symm).monotoneOn (hys u hu) hyI (mul_le_of_le_one_right hy0.le hu.2)
  · exact (((ext_cont d.symm).comp (continuous_const.mul continuous_id)).div_const _).continuousOn
  · intro a ha b hb hab
    refine div_le_div_of_nonneg_right ?_ hc0.le
    exact (ext_mono d.symm).monotoneOn (hys a ha) (hys b hb) (mul_le_mul_of_nonneg_left hab hy0.le)
  · simp only [hψ, mul_zero, hφ0, zero_div]
  · simp only [hψ, mul_one, hφy, div_self hc0.ne']

end Read

/-! ## The germ set is Borel -/

/-- The winding of a curve about zero from the time `δ/2`. -/
def wnd (δ : ℝ) (A : Curve) (t : ℝ) : ℝ :=
  limUnder atTop fun m : ℕ => ∑ k ∈ Finset.range m,
    Complex.arg (value (A.run (δ/2 + (t - δ/2) * ((k+1 : ℕ) : ℝ) / m)) /
      value (A.run (δ/2 + (t - δ/2) * (k : ℝ) / m)))

theorem meas_wnd {Z : Type} [MeasurableSpace Z] (δ : ℝ) {A : Z → Curve} {t : Z → ℝ}
    (hA : Measurable A) (ht : Measurable t) : Measurable fun z => wnd δ (A z) (t z) := by
  refine (MeasureTheory.StronglyMeasurable.limUnder fun m => Measurable.stronglyMeasurable ?_).measurable
  refine Finset.measurable_sum _ fun k _ => Complex.measurable_arg.comp ?_
  have h (j : ℕ) : Measurable fun z => value ((A z).run (δ/2 + (t z - δ/2) * (j : ℝ) / m)) := by
    refine IGBlueprint.Lib.N1_1.measurable_value.comp (IGBlueprint.Lib.N77_2Fin.meas_runs.comp
      (hA.prodMk ?_))
    exact measurable_const.add (((ht.sub measurable_const).mul measurable_const).div_const _)
  exact (h (k+1)).div (h k)

theorem wnd_eq {δ : ℝ} (hδ : 0 < δ) {A : Curve} {θ : ℝ → ℝ} (h : germLift A δ θ) {t : ℝ}
    (ht : t ∈ Ioo 0 δ) : wnd δ A t = θ t - θ (δ/2) := by
  set t0 := δ/2 with ht0
  have h0 : t0 ∈ Ioo 0 δ := ⟨by rw [ht0]; linarith, by rw [ht0]; linarith⟩
  set K := uIcc t0 t with hK
  have hKs : K ⊆ Ioo 0 δ := Set.OrdConnected.uIcc_subset ordConnected_Ioo h0 ht
  have hu : UniformContinuousOn θ K :=
    isCompact_uIcc.uniformContinuousOn_of_continuous (h.1.mono hKs)
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 hu Real.pi Real.pi_pos
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  have hsm : ∀ᶠ m : ℕ in atTop, |t - t0| / m < η :=
    (tendsto_const_div_atTop_nhds_zero_nat (|t - t0|)).eventually (Iio_mem_nhds hη)
  filter_upwards [hsm, eventually_gt_atTop 0] with m hm hm0
  have hmr : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  set u : ℕ → ℝ := fun j => t0 + (t - t0) * (j : ℝ) / m with huu
  have hmem (j : ℕ) (hj : j ≤ m) : u j ∈ K := by
    have h1 : (j : ℝ) / m ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hmr.le, (div_le_one hmr).2 (Nat.cast_le.2 hj)⟩
    have h2 : u j = t0 + (j : ℝ) / m * (t - t0) := by simp only [huu]; ring
    rw [hK, ← segment_eq_uIcc, segment_eq_image']
    exact ⟨_, h1, by rw [h2]; rfl⟩
  have hstep : ∀ k ∈ Finset.range m, Complex.arg (value (A.run (u (k+1))) / value (A.run (u k))) =
      θ (u (k+1)) - θ (u k) := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have m1 := hmem k hk'.le
    have m2 := hmem (k+1) hk'
    have hd : |θ (u (k+1)) - θ (u k)| < Real.pi := by
      refine hu _ m2 _ m1 ?_
      have : u (k+1) - u k = (t - t0) / m := by simp only [huu]; push_cast; ring
      rwa [Real.dist_eq, this, abs_div, Nat.abs_cast]
    have hw (j : ℝ) (hj : j ∈ Ioo 0 δ) : value (A.run j) ≠ 0 ∧
        value (A.run j) = (‖value (A.run j)‖ : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I) := by
      obtain ⟨hp, hz, hc⟩ := h.2 j hj
      have hne : value (A.run j) ≠ 0 := fun h0 => by
        revert hp hz h0
        induction A.run j using OnePoint.rec with
        | infty => exact fun hp _ _ => hp rfl
        | coe z => exact fun _ hz h0 => hz (congrArg pt h0)
      refine ⟨hne, ?_⟩
      rw [show Complex.exp ((θ j : ℂ) * Complex.I) = cis (θ j) from rfl, hc,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne))]
    obtain ⟨n1, e1⟩ := hw _ (hKs m1)
    obtain ⟨n2, e2⟩ := hw _ (hKs m2)
    set r1 := ‖value (A.run (u k))‖ with hr1
    set r2 := ‖value (A.run (u (k+1)))‖ with hr2
    have p1 : 0 < r1 := norm_pos_iff.2 n1
    have p2 : 0 < r2 := norm_pos_iff.2 n2
    set D := θ (u (k+1)) - θ (u k) with hD
    have hq : value (A.run (u (k+1))) / value (A.run (u k)) =
        ((r2/r1 : ℝ) : ℂ) * (Complex.cos D + Complex.sin D * Complex.I) := by
      rw [e1, e2, ← Complex.exp_mul_I, hD]
      push_cast
      rw [sub_mul, Complex.exp_sub]
      ring
    rw [hq, Complex.arg_mul_cos_add_sin_mul_I (div_pos p2 p1)]
    exact ⟨(abs_lt.1 hd).1, (abs_lt.1 hd).2.le⟩
  have hsum : ∑ k ∈ Finset.range m, Complex.arg (value (A.run (u (k+1))) / value (A.run (u k))) =
      θ t - θ t0 := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun j => θ (u j))]
    have e1 : u m = t := by simp only [huu]; rw [mul_div_assoc, div_self hmr.ne']; ring
    have e0 : u 0 = t0 := by simp only [huu, Nat.cast_zero, mul_zero, zero_div, add_zero]
    simp only [e0, e1]
  exact hsum.symm

def Clear (δ : ℝ) (A : Curve) : Prop := ∀ t ∈ Ioo (0 : ℝ) δ, A.run t ≠ pole ∧ A.run t ≠ pt 0

theorem meas_clear {δ : ℝ} (hδ : δ ≤ 1) : MeasurableSet {A : Curve | Clear δ A} := by
  set U : Set Sph := {pole, pt 0}ᶜ with hU
  have hUo : IsOpen U := (Set.toFinite _).isClosed.isOpen_compl
  have hUm (q : Sph) : q ∈ U ↔ q ≠ pole ∧ q ≠ pt 0 := by
    simp only [hU, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
  let K : ℚ → ℚ → Set unitInterval := fun a b => Subtype.val ⁻¹' Icc (a : ℝ) b
  have e : {A : Curve | Clear δ A} = ⋂ (a : ℚ) (b : ℚ) (_ : (0 : ℝ) < a) (_ : (b : ℝ) < δ),
      Curve.rep ⁻¹' {f : RawCurve | MapsTo f (K a b) U} := by
    ext A
    simp only [mem_setOf_eq, mem_iInter, mem_preimage]
    constructor
    · intro h a b ha hb s hs
      have h1 := h s ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb⟩
      rw [IGBlueprint.Lib.N17_2Window.run_eq, projIcc_val] at h1
      exact (hUm _).2 h1
    · intro h t ht
      obtain ⟨a, a0, at'⟩ := exists_rat_btwn ht.1
      obtain ⟨b, tb, bd⟩ := exists_rat_btwn ht.2
      have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le.trans hδ⟩
      have h1 := (hUm _).1 (h a b a0 bd (show (⟨t, htI⟩ : unitInterval) ∈ K a b from ⟨at'.le, tb.le⟩))
      rw [IGBlueprint.Lib.N17_2Window.run_eq, projIcc_of_mem _ htI]
      exact h1
  rw [e]
  refine .iInter fun a => .iInter fun b => .iInter fun _ => .iInter fun _ => ?_
  refine (IsOpen.measurableSet ?_).preimage IGBlueprint.Lib.CurveRepMeasurable.measurable_rep
  exact ContinuousMap.isOpen_setOf_mapsTo (isClosed_Icc.preimage continuous_subtype_val).isCompact hUo

theorem exists_germLift {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {A : Curve} (hA : Clear δ A) :
    ∃ θ, germLift A δ θ := by
  set J := Ioo (0 : ℝ) δ with hJ
  have h2J : δ/2 ∈ J := ⟨by linarith, by linarith⟩
  have hsc : ContractibleSpace J := (convex_Ioo (0 : ℝ) δ).contractibleSpace ⟨δ/2, h2J⟩
  have hlp : LocallyPathConnectedSpace J := isOpen_Ioo.locallyPathConnectedSpace
  have hv : ∀ t : J, value (A.run t) ≠ 0 := fun t h0 => by
    have h2 := hA t t.2
    refine h2.2 ?_
    induction hq : A.run t using OnePoint.rec with
    | infty => exact absurd hq h2.1
    | coe z =>
      rw [hq] at h0
      exact congrArg pt h0
  have hsub : J ⊆ Ioo 0 1 := Ioo_subset_Ioo_right hδ1
  have hvc : Continuous fun t : J => value (A.run t) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 : ContinuousAt A.run (t : ℝ) :=
      (IGBlueprint.Lib.N1_2.continuousOn_run A).continuousAt (Icc_mem_nhds (hsub t.2).1 (hsub t.2).2)
    exact ContinuousAt.comp (g := value) (f := fun t : J => A.run t) (contAt_value (hA t t.2).1)
      (ContinuousAt.comp (g := A.run) (f := Subtype.val) h1 continuousAt_subtype_val)
  have hmem : ∀ t : J, value (A.run t) / (‖value (A.run t)‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := fun t => by
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (hv t))]
  let f : C(J, Circle) := ⟨fun t => ⟨_, hmem t⟩,
    (hvc.div (Complex.continuous_ofReal.comp hvc.norm) fun t =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hv t))).subtype_mk hmem⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f ⟨δ/2, h2J⟩
    (Complex.arg (f ⟨δ/2, h2J⟩ : ℂ)) (Circle.exp_arg _)
  set θ : ℝ → ℝ := fun x => if hx : x ∈ J then F ⟨x, hx⟩ else 0 with hθ
  have hθF : ∀ t : J, θ t = F t := fun t => by simp only [hθ, dif_pos t.2]
  refine ⟨θ, ?_, fun t ht => ⟨(hA t ht).1, (hA t ht).2, ?_⟩⟩
  · rw [continuousOn_iff_continuous_restrict]
    exact F.continuous.congr fun t => (hθF t).symm
  · rw [show θ t = F ⟨t, ht⟩ from hθF ⟨t, ht⟩]
    exact congrArg (fun z : Circle => (z : ℂ)) (congrFun hF ⟨t, ht⟩)

theorem isClosed_radiusSet (r : ℝ) : IsClosed (radiusSet r) := by
  have e : {z : ℂ | ‖z‖ = r} = Metric.sphere (0 : ℂ) r := by
    ext z; rw [mem_setOf_eq, mem_sphere_zero_iff_norm]
  unfold radiusSet
  rw [e]
  exact ((isCompact_sphere (0 : ℂ) r).image OnePoint.continuous_coe).isClosed

/-- The first end read from the winding, along rational radii. -/
def Fq (p : PairParameters) (δ : ℝ) (q : ℚ) (A : Curve) : ℝ :=
  -(AnnularCut.γ p) * wnd δ A (A.firstRadius q) / Real.log q

def ratLim : Filter ℚ := comap (fun q : ℚ => (q : ℝ)) (𝓝[>] 0)

theorem germ_iff (p : PairParameters) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {A : Curve} (hA0 : A.run 0 = pt 0)
    {θ : ℝ → ℝ} (hθ : germLift A δ θ) (c : ℝ) :
    Tendsto (fun r => -(AnnularCut.γ p)*θ (A.firstRadius r)/Real.log r) (𝓝[>] 0) (𝓝 c) ↔
      Tendsto (fun q => Fq p δ q A) ratLim (𝓝 c) := by
  set γ := AnnularCut.γ p with hγ
  set f : ℝ → ℝ := fun r => -γ*θ (A.firstRadius r)/Real.log r with hf
  have h2 : δ/2 ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  set ρ := ‖value (A.run (δ/2))‖ with hρ
  have hρ0 : 0 < ρ := by
    obtain ⟨hp, hz, -⟩ := hθ.2 _ h2
    refine norm_pos_iff.2 fun h0 => ?_
    revert hp hz h0
    induction A.run (δ/2) using OnePoint.rec with
    | infty => exact fun hp _ _ => hp rfl
    | coe z => exact fun _ hz h0 => hz (congrArg pt h0)
  have h01 : Icc 0 (δ/2) ⊆ unitInterval := Icc_subset_Icc_right (by linarith)
  have hfin : ∀ s ∈ Icc 0 (δ/2), A.run s ≠ pole := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, hA0]; exact OnePoint.coe_ne_infty _
    · exact (hθ.2 s ⟨h, lt_of_le_of_lt hs.2 h2.2⟩).1
  set w : ℝ → ℝ := fun s => ‖value (A.run s)‖ with hw
  have hwc : ContinuousOn w (Icc 0 (δ/2)) := fun s hs =>
    ((contAt_value (hfin s hs)).comp_continuousWithinAt
      (((IGBlueprint.Lib.N1_2.continuousOn_run A) s (h01 hs)).mono h01)).norm
  have hw0 : w 0 = 0 := by simp only [hw, hA0, value_pt, norm_zero]
  have hfr : ∀ r ∈ Ioo 0 ρ, A.firstRadius r ∈ Ioc 0 (δ/2) := fun r hr =>
    first_hit h2.1 (by linarith) hA0 hfin hr.1 hr.2
  -- the first time of radius `r`
  have hval : ∀ r ∈ Ioo 0 ρ, w (A.firstRadius r) = r ∧ ∀ s ∈ Ico 0 (A.firstRadius r), w s < r := by
    intro r hr
    have hT := hfr r hr
    set S := {t ∈ unitInterval | A.run t ∈ radiusSet r} with hS
    have hSc : IsClosed S := by
      have : S = unitInterval ∩ A.run ⁻¹' radiusSet r := rfl
      rw [this]
      exact (IGBlueprint.Lib.N1_2.continuousOn_run A).preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_radiusSet r)
    have hmem : A.firstRadius r ∈ insert 1 S :=
      (show IsClosed (insert (1 : ℝ) S) by
        rw [insert_eq]; exact isClosed_singleton.union hSc).csInf_mem (insert_nonempty _ _)
        ((bddBelow_Icc.mono fun t ht => ht.1 : BddBelow S).insert 1)
    have hne1 : A.firstRadius r ≠ 1 := fun h => by
      have := hT.2; rw [h] at this; linarith
    have hmem' : A.firstRadius r ∈ S := hmem.resolve_left hne1
    refine ⟨((mem_radiusSet hr.1).1 hmem'.2).2, fun s hs => ?_⟩
    by_contra hn
    push Not at hn
    have hsI : Icc 0 s ⊆ Icc 0 (δ/2) := Icc_subset_Icc_right (hs.2.le.trans hT.2)
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc hs.1 (hwc.mono hsI)
      (show r ∈ Icc (w 0) (w s) from ⟨by rw [hw0]; exact hr.1.le, hn⟩)
    have huS : u ∈ S := ⟨h01 (hsI hu), (mem_radiusSet hr.1).2 ⟨hfin u (hsI hu), he⟩⟩
    have : A.firstRadius r ≤ u :=
      csInf_le ((bddBelow_Icc.mono fun t ht => ht.1 : BddBelow S).insert 1) (Or.inr huS)
    linarith [hu.2, hs.2]
  -- left continuity
  have hleft : ∀ r ∈ Ioo 0 ρ, Tendsto A.firstRadius (𝓝[<] r) (𝓝 (A.firstRadius r)) := by
    intro r hr
    have hT := hfr r hr
    have hle : ∀ s ∈ Ioo 0 r, A.firstRadius s ≤ A.firstRadius r := by
      intro s hs
      have hs' : s ∈ Ioo 0 ρ := ⟨hs.1, hs.2.trans hr.2⟩
      by_contra hn
      push Not at hn
      have h1 := (hval s hs').2 _ ⟨hT.1.le, hn⟩
      rw [(hval r hr).1] at h1
      linarith [hs.2]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases lt_or_ge a 0 with h0 | h0
      · filter_upwards [Ioo_mem_nhdsLT hr.1] with s hs
        exact h0.trans (hfr s ⟨hs.1, hs.2.trans hr.2⟩).1
      have haI : Icc 0 a ⊆ Icc 0 (δ/2) := Icc_subset_Icc_right (ha.le.trans hT.2)
      obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h0) (hwc.mono haI)
      have hMr : w m < r := (hval r hr).2 m ⟨hm.1, lt_of_le_of_lt hm.2 ha⟩
      filter_upwards [Ioo_mem_nhdsLT (max_lt hMr hr.1)] with s hs
      have hs' : s ∈ Ioo 0 ρ := ⟨(le_max_right _ _).trans_lt hs.1, hs.2.trans hr.2⟩
      by_contra hn
      push Not at hn
      have h1 : w (A.firstRadius s) ≤ w m := hmax ⟨(hfr s hs').1.le, hn⟩
      rw [(hval s hs').1] at h1
      linarith [le_max_left (w m) 0, hs.1]
    · filter_upwards [Ioo_mem_nhdsLT hr.1] with s hs
      exact (hle s hs).trans_lt ha
  have hfleft : ∀ r ∈ Ioo 0 (min ρ 1), Tendsto f (𝓝[<] r) (𝓝 (f r)) := by
    intro r hr
    have hr' : r ∈ Ioo 0 ρ := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
    have hT := hfr r hr'
    have hTδ : A.firstRadius r ∈ Ioo 0 δ := ⟨hT.1, lt_of_le_of_lt hT.2 h2.2⟩
    have h1 : Tendsto (fun s => θ (A.firstRadius s)) (𝓝[<] r) (𝓝 (θ (A.firstRadius r))) :=
      (hθ.1.continuousAt (isOpen_Ioo.mem_nhds hTδ)).tendsto.comp (hleft r hr')
    have h3 : Tendsto Real.log (𝓝[<] r) (𝓝 (Real.log r)) :=
      (Real.continuousAt_log hr.1.ne').tendsto.mono_left nhdsWithin_le_nhds
    have hlog : Real.log r ≠ 0 := (Real.log_neg hr.1 (lt_of_lt_of_le hr.2 (min_le_right _ _))).ne
    exact (tendsto_const_nhds.mul h1).div h3 hlog
  -- the difference with `Fq`
  have hlogt : Tendsto (fun r : ℝ => γ*θ (δ/2)/Real.log r) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_log_nhdsGT_zero.const_div_atBot _
  have hdiff : ∀ᶠ q : ℚ in ratLim, Fq p δ q A = f q + γ*θ (δ/2)/Real.log q := by
    refine (show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 ρ from Ioo_mem_nhdsGT hρ0).comap _ |>.mono
      fun q hq => ?_
    have hT := hfr _ hq
    rw [Fq, wnd_eq hδ hθ ⟨hT.1, lt_of_le_of_lt hT.2 h2.2⟩]
    simp only [hf, ← hγ]
    ring
  have hQ : Tendsto (fun q : ℚ => γ*θ (δ/2)/Real.log q) ratLim (𝓝 0) := hlogt.comp tendsto_comap
  have hrat : Tendsto (fun q => Fq p δ q A) ratLim (𝓝 c) ↔ Tendsto (fun q : ℚ => f q) ratLim (𝓝 c) := by
    constructor
    · intro h
      have := h.sub hQ
      rw [sub_zero] at this
      refine this.congr' (hdiff.mono fun q hq => ?_)
      simp only [hq]; ring
    · intro h
      have := h.add hQ
      rw [add_zero] at this
      exact this.congr' (hdiff.mono fun q hq => hq.symm)
  rw [hrat]
  refine ⟨fun h => h.comp tendsto_comap, fun h => ?_⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := Metric.tendsto_nhds.1 h (ε/2) (half_pos hε)
  obtain ⟨S, hS, hSf⟩ := mem_comap.1 h1
  obtain ⟨η, hη, hηS⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hS
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη (lt_min hρ0 zero_lt_one))] with r hr
  have hrm : r ∈ Ioo 0 (min ρ 1) := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
  have hrη : r < η := lt_of_lt_of_le hr.2 (min_le_left _ _)
  have hq (n : ℕ) : ∃ q : ℚ, r - r/(n+2) < (q : ℝ) ∧ (q : ℝ) < r :=
    exists_rat_btwn (by have : 0 < r/((n : ℝ)+2) := div_pos hr.1 (by positivity); linarith)
  choose q hq1 hq2 using hq
  have hq0 (n : ℕ) : 0 < (q n : ℝ) := by
    have h2 : r/((n : ℝ)+2) ≤ r := div_le_self hr.1.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [hq1 n]
  have hqt : Tendsto (fun n => (q n : ℝ)) atTop (𝓝[<] r) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hq2⟩
    have h3 : Tendsto (fun n : ℕ => r - r/((n : ℝ)+2)) atTop (𝓝 (r - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    rw [sub_zero] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun n => (hq1 n).le)
      fun n => (hq2 n).le
  have hlim := ((hfleft r hrm).comp hqt).dist (tendsto_const_nhds (x := c))
  have h4 : dist (f r) c ≤ ε/2 := by
    refine le_of_tendsto' hlim fun n => ?_
    exact (hSf (show q n ∈ (fun q : ℚ => (q : ℝ)) ⁻¹' S from
      hηS ⟨hq0 n, (hq2 n).trans hrη⟩)).le
  linarith

theorem meas_germ (p : PairParameters) : MeasurableSet {A : Curve | ∃ c, germEnd p A c} := by
  have hδ (n : ℕ) : (0 : ℝ) < 1/((n : ℝ)+1) := by positivity
  have hδ1 (n : ℕ) : 1/((n : ℝ)+1) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have : ratLim.IsCountablyGenerated := by unfold ratLim; infer_instance
  have e : {A : Curve | ∃ c, germEnd p A c} = {A : Curve | A.run 0 = pt 0} ∩
      ⋃ n : ℕ, ({A : Curve | Clear (1/((n : ℝ)+1)) A} ∩
        {A : Curve | ∃ c, Tendsto (fun q => Fq p (1/((n : ℝ)+1)) q A) ratLim (𝓝 c)}) := by
    ext A
    simp only [mem_setOf_eq, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨c, hA0, δ, hd, hd1, θ, hθ, hlim⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
      have hθn : germLift A (1/((n : ℝ)+1)) θ :=
        ⟨hθ.1.mono (Ioo_subset_Ioo_right hn.le), fun t ht => hθ.2 t ⟨ht.1, ht.2.trans hn⟩⟩
      exact ⟨hA0, n, fun t ht => ⟨(hθn.2 t ht).1, (hθn.2 t ht).2.1⟩, c,
        (germ_iff p (hδ n) (hδ1 n) hA0 hθn c).1 hlim⟩
    · rintro ⟨hA0, n, hC, c, hlim⟩
      obtain ⟨θ, hθ⟩ := exists_germLift (hδ n) (hδ1 n) hC
      exact ⟨c, hA0, _, hδ n, hδ1 n, θ, hθ, (germ_iff p (hδ n) (hδ1 n) hA0 hθ c).2 hlim⟩
  rw [e]
  refine MeasurableSet.inter ?_ (.iUnion fun n => (meas_clear (hδ1 n)).inter ?_)
  · exact (measurableSet_singleton (pt 0)).preimage
      (IGBlueprint.Lib.N77_2Fin.meas_runs.comp (measurable_id.prodMk measurable_const))
  refine MeasureTheory.measurableSet_exists_tendsto fun q => ?_
  have hfr : Measurable fun A : Curve => A.firstRadius q :=
    IGBlueprint.Lib.N2_9.measurable_firstTime (isClosed_radiusSet q)
  exact (measurable_const.mul (meas_wnd _ measurable_id hfr)).div_const _

end IGBlueprint.Root811.Germ

end
end GermFile
