import IGBlueprint.Lib.N30_2FinB1

/-!
# Node 30.2, step B1: moving the plate increment, and the stopped trace of a record

`back_plateU`: moved back to `U`, the plate increment of a closed set `K` of `around U z` is the plate
increment of `K + z`. `pre`: the stopped trace, as a measurable function of the record of one ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_2FinB1

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N30_2Fin
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

/-! ## The plate increment -/

theorem negLap_shift (g : ℂ → ℝ) (z w : ℂ) : negLap (fun w => g (w + z)) w = negLap g (w + z) := by
  have h : ∀ v : ℂ, d2 (fun w => g (w + z)) v w = d2 g v (w + z) := fun v => by
    unfold d2
    have e : (fun w => fderiv ℝ (fun w => g (w + z)) w v) = fun w => (fun w => fderiv ℝ g w v) (w + z) := by
      funext w; rw [fderiv_comp_add_right]
    rw [e]
    exact congrArg (fun L => L v) (fderiv_comp_add_right (𝕜 := ℝ) (x := w) (f := fun w => fderiv ℝ g w v) z)
  unfold negLap
  rw [h, h]

variable {U : Window} {z : ℂ} {c : ℝ} {K : Set ℂ} {g : ℂ → ℝ}

theorem plateau_shift {a : ℝ} (hg : plateau K (around U z) g a) :
    plateau ((· + z) '' K) U (fun w => g (w + -z)) a := by
  obtain ⟨h1, h2, h3, O, hO, hKO, hgO⟩ := hg
  have hc : Continuous fun w : ℂ => w + -z := continuous_id.add continuous_const
  refine ⟨h1.comp (contDiff_id.add contDiff_const), h2.comp_homeomorph (Homeomorph.addRight (-z)), ?_,
    (fun w => w + -z) ⁻¹' O, hO.preimage hc, ?_, fun w hw => hgO hw⟩
  · rw [N30_2Around.tsupport_translate]
    intro w hw
    have := around_maps (U := U) (z := z) _ (h3 hw)
    simpa using this
  · rintro _ ⟨w, hw, rfl⟩
    show w + z + -z ∈ O
    rw [add_neg_cancel_right]; exact hKO hw

/-- **The plate increment in moved coordinates.** -/
theorem plateU_shift (hU : ZBAdmissible U) (hUne : (U : Set ℂ).Nonempty) (hK : IsClosed K)
    (hg : plateau K (around U z) g 1) (χ : Test U) :
    plateU (around U z) K g (bk (-z) maps_around χ) =
      plateU U ((· + z) '' K) (fun w => g (w + -z)) χ := by
  have hV : ZBAdmissible (around U z) := N30_2Around.zbAdmissible_translate (U := U) (V := around U z) z hU
    (by ext w; exact N25_1Fin.mem_around)
  have hVne : ((around U z : Window) : Set ℂ).Nonempty := by
    obtain ⟨w, hw⟩ := hUne; exact ⟨_, maps_around w hw⟩
  have hK' : IsClosed ((· + z) '' K) := (Homeomorph.addRight z).isClosedMap _ hK
  have hg' := plateau_shift hg
  rw [plateU_off hV hVne hK hg hg, plateU_off hU hUne hK' hg' hg']
  have hd : ∀ w : ℂ, deriv (fun w : ℂ => w + z) w = 1 := fun w => by simp
  have hb : BijOn (fun w : ℂ => w + z) (points (around U z)) (points U) :=
    ⟨fun w hw => around_maps w hw, fun a _ b _ h => add_right_cancel h, fun w hw =>
      ⟨w + -z, maps_around w hw, by ring⟩⟩
  have push : ∀ {φ : Test (around U z)} {ψ : Test U}, (∀ w, ψ (w + z) = φ w) →
      N21_2Fin.IsPush (fun w : ℂ => w + z) (around U z) φ ψ := fun {φ ψ} h => by
    refine ⟨fun y hy => ?_, fun w _ => ?_⟩
    · rw [hb.image_eq] at hy
      exact image_eq_zero_of_notMem_tsupport fun h => hy (ψ.tsupport_subset h)
    · rw [hd, h]; simp
  have p1 := push (φ := cmTestOn (⟨g, zs_plateau hg⟩ : zsSub ((around U z : Window) : Set ℂ)))
    (ψ := cmTestOn (⟨_, zs_plateau hg'⟩ : zsSub (U : Set ℂ))) fun w => by
      rw [coe_cmTestOn, coe_cmTestOn, negLap_shift, add_neg_cancel_right]
  have p2 := push (φ := bk (-z) maps_around χ) (ψ := χ) fun w => by
    rw [bk_apply, sub_neg_eq_add]
  have h1 := N24_3Fin.green_push (by fun_prop) hb hK' hK (fun w _ =>
    ⟨fun ⟨a, ha, e⟩ => by rwa [← add_right_cancel e], fun h => ⟨w, h, rfl⟩⟩) p1 p2
  rw [coe_cmTestOn, coe_cmTestOn] at h1
  rw [h1]
  congr 1
  rw [← integral_add_right_eq_self (fun w => g (w + -z) * χ w) z]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  beta_reduce
  rw [bk_apply, add_neg_cancel_right, sub_neg_eq_add]

theorem back_plateU (hU : ZBAdmissible U) (hUne : (U : Set ℂ).Nonempty) (hK : IsClosed K)
    (hg : plateau K (around U z) g 1) (N : Fld (around U z)) (a : ℝ) :
    moveField U (-z) (-c) (N + a • plateU (around U z) K g) =
      moveField U (-z) (-c) N + a • plateU U ((· + z) '' K) (fun w => g (w + -z)) := by
  refine N25_2.fld_ext fun χ => ?_
  show _ = moveField U (-z) (-c) N χ + a * plateU U ((· + z) '' K) (fun w => g (w + -z)) χ
  rw [N27_3K1.back_apply, N27_3K1.back_apply, ← plateU_shift hU hUne hK hg]
  show N _ + a * plateU (around U z) K g _ + _ = _
  ring

/-- The increment of a closed set does not depend on the plateau. -/
theorem plateU_indep (hU : ZBAdmissible U) (hUne : (U : Set ℂ).Nonempty) (hK : IsClosed K)
    {f ψ : ℂ → ℝ} (hf : plateau K U f 1) (hψ : plateau K U ψ 1) : plateU U K f = plateU U K ψ :=
  N25_2.fld_ext fun φ => by rw [plateU_off hU hUne hK hf hψ, plateU_off hU hUne hK hψ hψ]

/-! ## The stopped trace of a record -/

/-- Records of continuous rays which start at zero. -/
def StartsR : Set Rcd := {r | r.2 ∈ Starts}

theorem meas_startsR : MeasurableSet StartsR := measurable_snd measurableSet_starts

/-- The stopped trace of a record. -/
def pre (r : Rcd) : Curve :=
  if h : r ∈ StartsR then
    Curve.ofRaw (N30_1PrefixParts.prefixRaw r.2.η 0 r.1 h.1.2.1.continuousOn (Starts.tendsto h))
  else default

theorem pre_eq {r : Rcd} (h : r ∈ StartsR) : pre r = r.2.prefixTo r.1 := by
  unfold pre
  rw [dite_eq_left h]
  symm
  apply N17_2Chart.ofFun_eq
  intro u
  change pt (N30_1PrefixParts.prefixParam r.2.η 0 r.1 u) = _
  unfold N30_1PrefixParts.prefixParam
  by_cases h : (u : ℝ) ≤ 0
  · simp [h]
  · simp [h]

attribute [-instance] curveTopology in
theorem meas_pre : Measurable pre := by
  refine Measurable.dite (s := StartsR) (f := fun r : StartsR =>
    Curve.ofRaw (N30_1PrefixParts.prefixRaw r.1.2.η 0 r.1.1 r.2.1.2.1.continuousOn (Starts.tendsto r.2)))
    (g := fun _ => default) ?_ measurable_const meas_startsR
  borelize RawCurve
  refine (CurveBorel.continuous_ofRaw.measurable).comp ?_
  have key : Measurable fun r : StartsR =>
      (N30_1PrefixParts.prefixRaw r.1.2.η 0 r.1.1 r.2.1.2.1.continuousOn (Starts.tendsto r.2) :
        RawCurve) := by
    borelize Sph
    have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    show Measurable fun r : StartsR => pt (N30_1PrefixParts.prefixParam r.1.2.η 0 r.1.1 u)
    unfold N30_1PrefixParts.prefixParam
    by_cases hu : (u : ℝ) ≤ 0
    · simp only [hu, ite_true]; exact measurable_const
    · simp only [hu, ite_false]
      refine (OnePoint.continuous_coe.measurable).comp ?_
      have h1 := N27_3K2.meas_at (u := fun e => e.η) (fun e he => he.2.1) measurable_rayη
        (τ := fun r : N27_3K2.GoodR => r.1.1 + Real.log u)
        ((measurable_fst.comp measurable_subtype_coe).add_const (Real.log u))
      exact h1.comp (measurable_subtype_coe.subtype_mk (h := fun r : StartsR => r.2.1))
  exact key

/-- The record keeps the stopped trace, also after some turns. -/
theorem pre_record {e : PlaneRay} {t : ℝ} (hg : e ∈ Good) (h0 : Tendsto e.η atBot (𝓝 0))
    (h : e.geometricTo t) (n : ℤ) : pre (t, (e.absolute t).addIndex n) = e.prefixTo t := by
  have h1 := good_absolute hg t
  have hη : EqOn e.η (e.absolute t).η (Iic t) := (SamePast.absolute e t).η
  have h2 : Tendsto (e.absolute t).η atBot (𝓝 0) := by
    refine h0.congr' ?_
    filter_upwards [Iic_mem_atBot t] with s hs using hη hs
  have h3 : (e.absolute t).addIndex n ∈ Starts :=
    starts_of ⟨h1.1.add continuous_const, h1.2.1, h1.2.2⟩ h2
  rw [pre_eq h3]
  exact prefix_congr h hη

theorem pre_rcd {e : PlaneRay} {T : PlaneRay → ℝ} (hg : e ∈ Good) (h0 : Tendsto e.η atBot (𝓝 0))
    (h : e.geometricTo (T e)) : pre (rcdAt T e) = e.prefixTo (T e) := by
  have := pre_record hg h0 h 0
  rwa [N26_1Fin.addIndex_zero] at this

/-- **Harmonic distributions in moved coordinates.** -/
theorem harmonic_back {N : Fld (around U z)} (h : HarmonicDist N (points (around U z) \ K)) :
    HarmonicDist (moveField U (-z) (-c) N) (points U \ (· + z) '' K) := by
  obtain ⟨g, g1, g2⟩ := h
  have hmv : ∀ w : ℂ, w ∈ points U \ (· + z) '' K ↔ w - z ∈ points (around U z) \ K := by
    intro w
    have e1 : w - z ∈ points (around U z) ↔ w ∈ points U := by rw [N25_1Fin.mem_around, sub_add_cancel]
    have e2 : w ∈ (· + z) '' K ↔ w - z ∈ K :=
      ⟨fun ⟨a, ha, e⟩ => by rw [← e]; simpa using ha, fun h => ⟨_, h, sub_add_cancel w z⟩⟩
    rw [Set.mem_sdiff, Set.mem_sdiff, e1, e2]
  refine ⟨fun w => g (w - z) - c, ?_, fun φ hφ => ?_⟩
  · intro w hw
    have h2 := g1 (w - z) ((hmv w).1 hw)
    have h3 : InnerProductSpace.HarmonicAt (fun w => g (w + -z)) w :=
      N30_2Around.harmonicAt_comp_add_const (by rwa [← sub_eq_add_neg])
    simp only [← sub_eq_add_neg] at h3
    exact h3.sub (InnerProductSpace.harmonicAt_const _)
  · rw [N27_3K1.back_apply]
    have hs' : tsupport (bk (-z) maps_around φ : Test (around U z)) ⊆ points (around U z) \ K := by
      have e : ((bk (-z) maps_around φ : Test (around U z)) : ℂ → ℝ) = fun w => φ (w + z) := by
        funext w; rw [bk_apply, sub_neg_eq_add]
      rw [e, N25_1Fin.tsupport_mv]
      intro w hw
      have := (hmv _).1 (hφ hw)
      simpa using this
    rw [g2 _ hs']
    have i1 := N27_1Fin.integrable_harm (fun w hw => (g1 w hw).1.continuousAt.continuousWithinAt)
      (bk (-z) maps_around φ) hs'
    have e0 : ∀ w, g (w - z) * bk (-z) (maps_around (U := U) (z := z)) φ (w - z) = g (w - z) * φ w :=
      fun w => by rw [bk_apply]; congr 2; ring
    have e1 : ∫ w, g w * bk (-z) (maps_around (U := U) (z := z)) φ w = ∫ w, g (w - z) * φ w := by
      rw [← integral_sub_right_eq_self (fun w => g w * bk (-z) (maps_around (U := U) (z := z)) φ w) z]
      exact integral_congr_ae (ae_of_all _ e0)
    have i2 : Integrable fun w => g (w - z) * φ w :=
      (i1.comp_sub_right z).congr (ae_of_all _ e0)
    have i3 : Integrable fun w => c * φ w :=
      (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).const_mul _
    rw [e1, show mass φ = ∫ w, φ w from rfl]
    simp only [sub_mul]
    rw [integral_sub i2 i3, integral_const_mul]
    ring

end IGBlueprint.Lib.N30_2FinB1
