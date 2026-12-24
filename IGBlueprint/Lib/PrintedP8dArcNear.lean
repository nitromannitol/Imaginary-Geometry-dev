import IGBlueprint.Lib.PrintedP5S6aDefs
import IGBlueprint.Lib.PrintedP5S6aArc
import IGBlueprint.Lib.PrintedP5S6aTrace
import IGBlueprint.Lib.N29_7WallsSingle
import IGBlueprint.Lib.N29_7FinSwal
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N11_4GeoArcs
import IGBlueprint.Lib.N17_2Chart

/-!
A simple piece of a ray and a second ray which draws the same arc.

Near a point which the ray visits only once, both sides of the arc are in the exterior domain of a
slightly later time. A ray whose history is the arc draws it at increasing times. So the two rays can
be compared by the statement about two rays through a common arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7

/-- Two rays through a common arc: near an interior point their means differ by a whole number of
periods, on the whole neighbourhood of that point. -/
def CommonArc : Prop :=
  ∀ (k : ℝ), 0 < k → k < 4 →
    ∀ (arc : ℝ → ℂ), ContinuousOn arc (Icc 0 1) → InjOn arc (Icc 0 1) →
    ∀ τ₀ ∈ Ioo (0 : ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      arc 0 ∉ closedBall (arc τ₀) ρ → arc 1 ∉ closedBall (arc τ₀) ρ →
    ∀ (e₁ e₂ : PlaneRay) (T₁ T₂ : ℝ) (q₁ q₂ : ℂ),
      ArcRay e₁ T₁ q₁ arc (arc τ₀) ρ → ArcRay e₂ T₂ q₂ arc (arc τ₀) ρ →
      ∃ n : ℤ, ∃ δ ∈ Ioc 0 ρ, ∀ y ∈ arc '' Icc 0 1 ∩ ball (arc τ₀) δ,
        Tendsto (fun z => e₁.mean (Seed.flow k 0 0) T₁ (z - q₁) -
            e₂.mean (Seed.flow k 0 0) T₂ (z - q₂))
          (𝓝[ball (arc τ₀) δ \ arc '' Icc 0 1] y) (𝓝 (n * period k))

/-- A simple finite arc of a lifted line is, after translation to the origin, the history of a
canonical ray with banks. -/
def ArcCanon : Prop :=
  ∀ (a : OffRay) (s r : ℝ), s < r → ContinuousOn a.pos (Icc s r) → InjOn a.pos (Icc s r) →
    ∃ (E : PlaneRay) (T : ℝ),
      E.canonicalTo T ∧ (∀ k : ℝ, 0 < k → E.hasBanks (Seed.flow k 0 0) T) ∧
        E.prefixTo T = (a.piece s r).map (translate (-a.pos s))

/-! ## Equal curves, one of them simple -/

section Reparam
open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable
attribute [local instance] sphMetric

theorem exists_monotone_of_ofFun_eq {F G : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1))
    (hG : ContinuousOn G (Icc 0 1)) (hGi : InjOn G (Icc 0 1)) (h : Curve.ofFun F = Curve.ofFun G) :
    ∃ φ : unitInterval → unitInterval, Continuous φ ∧ Monotone φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ u : unitInterval, F u = G (φ u) := by
  set p : RawCurve := ⟨fun u : unitInterval => F u, hF.restrict⟩ with hp
  set q : RawCurve := ⟨fun u : unitInterval => G u, hG.restrict⟩ with hq
  have h1 : Curve.ofFun F = Curve.ofRaw p := N17_2Chart.ofFun_eq fun _ => rfl
  have h2 : Curve.ofFun G = Curve.ofRaw q := N17_2Chart.ofFun_eq fun _ => rfl
  rw [h1, h2] at h
  have h0 : matchCost p q = 0 := matchCost_eq_zero_of_ofRaw_eq h
  have hex : ∀ k : ℕ, ∃ e : unitInterval ≃o unitInterval, mc p q e < 1 / ((k : ℝ) + 1) :=
    fun k => exists_mc_lt (by rw [h0]; positivity)
  choose e he using hex
  have hqi : Function.Injective q := fun x y hxy => Subtype.ext (hGi x.2 y.2 hxy)
  have hlim : ∀ u, Tendsto (fun k => q (e k u)) atTop (𝓝 (p u)) := by
    intro u
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [dist_comm]
    have h2 : dist (p u) (q (e k u)) ≤ sdist (p u) (q (e k u)) := by
      rw [sph_dist, CurveBorel.sdist_eq]
      have h0 : 0 ≤ Real.arcsin (sarg (p u) (q (e k u))) := Real.arcsin_nonneg.2 (sarg_nonneg _ _)
      have h1 := Real.sin_le h0
      rw [Real.sin_arcsin (by linarith [sarg_nonneg (p u) (q (e k u))]) (sarg_le_one _ _)] at h1
      linarith
    exact h2.trans ((le_mc p q (e k) u).trans (he k).le)
  have hsub : ∀ (u : unitInterval) (ns : ℕ → ℕ), Tendsto ns atTop atTop →
      ∃ a, ∃ ms : ℕ → ℕ, q a = p u ∧ Tendsto (fun k => e (ns (ms k)) u) atTop (𝓝 a) := by
    intro u ns hns
    obtain ⟨a, -, ms, hms, ha⟩ := isCompact_univ.tendsto_subseq (x := fun k => e (ns k) u)
      (fun _ => mem_univ _)
    refine ⟨a, ms, ?_, ha⟩
    exact tendsto_nhds_unique ((q.continuous.tendsto a).comp ha)
      ((hlim u).comp (hns.comp hms.tendsto_atTop))
  have hval : ∀ u, ∃ a, q a = p u := fun u => by
    obtain ⟨a, -, ha, -⟩ := hsub u id tendsto_id
    exact ⟨a, ha⟩
  choose φ hφ using hval
  have hconv : ∀ u, Tendsto (fun k => e k u) atTop (𝓝 (φ u)) := by
    intro u
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨a, ms, ha, hat⟩ := hsub u ns hns
    have : a = φ u := hqi (ha.trans (hφ u).symm)
    exact ⟨ms, this ▸ hat⟩
  refine ⟨φ, ?_, ?_, ?_, ?_, fun u => (hφ u).symm⟩
  · have hemb := (q.continuous.isClosedEmbedding hqi).isInducing
    rw [hemb.continuous_iff]
    have : (q ∘ φ) = p := funext hφ
    rw [this]
    exact p.continuous
  · intro x y hxy
    exact le_of_tendsto_of_tendsto' (hconv x) (hconv y) fun k => (e k).monotone hxy
  · refine tendsto_nhds_unique (hconv 0) (tendsto_const_nhds.congr fun k => ?_)
    exact ((e k).map_bot).symm
  · refine tendsto_nhds_unique (hconv 1) (tendsto_const_nhds.congr fun k => ?_)
    exact ((e k).map_top).symm

end Reparam

/-! ## The second ray draws the arc at increasing times -/

/-- A canonical ray whose history is the arc `A` on `[s, r]`, translated to the origin. -/
theorem exists_times {A : ℝ → ℂ} {s r : ℝ} (hsr : s < r) (hc : ContinuousOn A (Icc s r))
    (hi : InjOn A (Icc s r)) {E : PlaneRay} {T : ℝ} (hg : E.geometricTo T)
    (hpre : E.prefixTo T = (Curve.ofFun fun u => pt (A (s + (r - s) * u))).map (translate (-A s))) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Iic T) ∧ StrictMonoOn ψ (Iic T) ∧ MapsTo ψ (Iic T) (Ioc s r) ∧
      SurjOn ψ (Iic T) (Ioc s r) ∧ ∀ w ≤ T, E.η w = A (ψ w) - A s := by
  have hrs : 0 < r - s := sub_pos.2 hsr
  have haff : MapsTo (fun u : ℝ => s + (r - s) * u) (Icc 0 1) (Icc s r) := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  set H : ℝ → Sph := fun u => pt (A (s + (r - s) * u)) with hH
  have hHc : ContinuousOn H (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn (hc.comp (by fun_prop) haff)
  have hHi : InjOn H (Icc 0 1) := fun x hx y hy h => by
    have := hi (haff hx) (haff hy) (OnePoint.coe_injective h)
    exact mul_left_cancel₀ hrs.ne' (add_left_cancel this)
  obtain ⟨θ, hθm, hθc, hθI, hθ0, hθ1, -, hrun⟩ := N11_4Ar.run_ofFun_inj hHc hHi
  set G : ℝ → Sph := fun x => pt (A (s + (r - s) * θ x) - A s) with hG
  have hrunG : ∀ x ∈ Icc (0:ℝ) 1, translate (-A s) ((Curve.ofFun H).run x) = G x := by
    intro x hx
    rw [hrun x hx, hG, hH]
    show pt (_ + -A s) = _
    rw [← sub_eq_add_neg]
  have hGc : ContinuousOn G (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn
      ((hc.comp ((continuousOn_const.mul hθc).const_add s) (haff.comp hθI)).sub continuousOn_const)
  have hGi : InjOn G (Icc 0 1) := fun x hx y hy h => by
    have h' := sub_left_injective (OnePoint.coe_injective h)
    have h2 := hi (haff (hθI hx)) (haff (hθI hy)) h'
    exact hθm.injOn hx hy (mul_left_cancel₀ hrs.ne' (add_left_cancel h2))
  set F : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (E.η (T + Real.log t)) with hF
  have hηc : ContinuousOn E.η (Iic T) := hg.2.2.1
  have hFc : ContinuousOn F (Icc 0 1) := by
    have hext : ContinuousOn (fun t : ℝ => if t ≤ 0 then (0:ℂ) else E.η (T + Real.log t))
        (Icc 0 1) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · subst h0
        have hlim : Tendsto (fun t => E.η (T + Real.log t)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
          hg.1.comp (tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero)
        have : ContinuousWithinAt (fun t : ℝ => if t ≤ 0 then (0:ℂ) else E.η (T + Real.log t))
            (Ici 0) 0 := by
          rw [← continuousWithinAt_Ioi_iff_Ici]
          unfold ContinuousWithinAt
          simp only [le_refl, if_true]
          refine hlim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          rw [if_neg (not_le.2 hu)]
        exact this.mono Icc_subset_Ici_self
      · have hle : ∀ u ∈ Ioc (0:ℝ) 1, T + Real.log u ≤ T := fun u hu => by
          have := Real.log_nonpos hu.1.le hu.2
          linarith
        have h1 : ContinuousOn (fun u => E.η (T + Real.log u)) (Ioc (0:ℝ) 1) :=
          hηc.comp ((Real.continuousOn_log.mono fun u hu => ne_of_gt hu.1).const_add T) hle
        have h2 : ContinuousWithinAt (fun u => E.η (T + Real.log u)) (Icc 0 1) t := by
          refine (h1 t ⟨h0, ht.2⟩).mono_of_mem_nhdsWithin ?_
          exact mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds h0))
            fun u hu => ⟨hu.2, hu.1.2⟩
        refine h2.congr_of_eventuallyEq ?_ (if_neg (not_le.2 h0))
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h0)] with u hu
        rw [if_neg (not_le.2 hu)]
    refine (OnePoint.continuous_coe.comp_continuousOn hext).congr fun t _ => ?_
    simp only [hF, Function.comp_apply]
    split <;> rfl
  have heq : Curve.ofFun F = Curve.ofFun G := by
    have h1 : (Curve.ofFun H).map (translate (-A s))
        = Curve.ofFun (translate (-A s) ∘ (Curve.ofFun H).run) := rfl
    have h2 : E.prefixTo T = Curve.ofFun F := rfl
    rw [← h2, hpre, h1]
    exact N17_2Chart.ofFun_congr fun x => hrunG x x.2
  obtain ⟨φ, hφc, hφm, hφ0, hφ1, hφ⟩ := exists_monotone_of_ofFun_eq hFc hGc hGi heq
  have hexp : ∀ w ≤ T, Real.exp (w - T) ∈ Icc (0:ℝ) 1 := fun w hw =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  set c : ℝ → unitInterval := fun w => projIcc 0 1 zero_le_one (Real.exp (w - T)) with hcdef
  have hcv : ∀ w ≤ T, (c w : ℝ) = Real.exp (w - T) := fun w hw => by
    rw [hcdef]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one (hexp w hw))
  set ψ : ℝ → ℝ := fun w => s + (r - s) * θ (φ (c w)) with hψ
  have hval : ∀ w ≤ T, E.η w = A (ψ w) - A s := by
    intro w hw
    have h1 := hφ (c w)
    rw [hF] at h1
    simp only [hcv w hw, if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp] at h1
    rw [add_sub_cancel] at h1
    exact OnePoint.coe_injective h1
  have hθφ : Continuous fun w => θ (φ (c w)) :=
    hθc.comp_continuous (continuous_subtype_val.comp (hφc.comp
      (continuous_projIcc.comp (Real.continuous_exp.comp (continuous_id.sub continuous_const)))))
      fun w => (φ (c w)).2
  have hψc : Continuous ψ := (hθφ.const_mul _).const_add _
  have hψm : MonotoneOn ψ (Iic T) := by
    intro x _ y _ hxy
    have h1 : φ (c x) ≤ φ (c y) := hφm (monotone_projIcc _ (Real.exp_le_exp.2 (by linarith)))
    have h2 := hθm.monotoneOn (φ (c x)).2 (φ (c y)).2 h1
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hrs.le)
  have hψs : StrictMonoOn ψ (Iic T) := by
    intro x hx y hy hxy
    refine (hψm hx hy hxy.le).lt_of_ne fun h => hxy.ne ?_
    refine IGBlueprint.PrintedP5.trace_strict hg hxy.le hy fun v hv => ?_
    have hvT : v ≤ T := hv.2.trans hy
    have h1 := hψm hx hvT hv.1.le
    have h2 := hψm hvT hy hv.2
    have h3 : ψ v = ψ x := le_antisymm (h ▸ h2) h1
    rw [hval v hvT, h3, ← hval x hx]
    exact mem_insert_of_mem _ (mem_image_of_mem _ self_mem_Iic)
  have hψT : ψ T = r := by
    have h1 : c T = 1 := Subtype.ext (by rw [hcv T le_rfl, sub_self, Real.exp_zero]; rfl)
    simp only [hψ, h1, hφ1]
    have : θ ((1 : unitInterval) : ℝ) = 1 := hθ1
    rw [this]
    ring
  have hψb : Tendsto ψ atBot (𝓝 s) := by
    have h1 : Tendsto c atBot (𝓝 0) := by
      have h2 : Tendsto (fun w => Real.exp (w - T)) atBot (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        simpa only [sub_eq_add_neg, id_eq] using tendsto_atBot_add_const_right atBot (-T) (tendsto_id (α := ℝ))
      have h3 := (continuous_projIcc (h := zero_le_one' ℝ)).tendsto 0
      rw [projIcc_left] at h3
      exact h3.comp h2
    have h4 : Tendsto (fun w => (φ (c w) : ℝ)) atBot (𝓝 0) := by
      have h5 := (continuous_subtype_val.comp hφc).tendsto 0
      simp only [Function.comp_apply, hφ0] at h5
      exact h5.comp h1
    have h6 : Tendsto (fun w => θ (φ (c w))) atBot (𝓝 0) := by
      have h7 : Tendsto θ (𝓝[Icc 0 1] 0) (𝓝 0) := by
        have := hθc 0 ⟨le_rfl, zero_le_one⟩
        unfold ContinuousWithinAt at this
        rwa [hθ0] at this
      exact h7.comp (tendsto_nhdsWithin_iff.2 ⟨h4, Eventually.of_forall fun w => (φ (c w)).2⟩)
    have h8 := (h6.const_mul (r - s)).const_add s
    rwa [mul_zero, add_zero] at h8
  have hψgt : ∀ w ≤ T, s < ψ w := by
    intro w hw
    have h1 : s ≤ ψ (w - 1) := by
      refine le_of_tendsto hψb ?_
      filter_upwards [eventually_le_atBot (w - 1)] with v hv
      exact hψm (hv.trans (by linarith)) (show w - 1 ≤ T by linarith) hv
    exact h1.trans_lt (hψs (show w - 1 ≤ T by linarith) hw (by linarith))
  refine ⟨ψ, hψc.continuousOn, hψs, fun w hw => ⟨hψgt w hw, ?_⟩, fun y hy => ?_, hval⟩
  · exact hψT ▸ hψm hw (self_mem_Iic)  hw
  · obtain ⟨w0, hw0, hw0T⟩ := ((hψb.eventually (gt_mem_nhds hy.1)).and
      (eventually_le_atBot T)).exists
    have h1 : y ∈ Icc (ψ w0) (ψ T) := ⟨hw0.le, hψT ▸ hy.2⟩
    obtain ⟨w, hw, hwy⟩ := intermediate_value_Icc hw0T hψc.continuousOn h1
    exact ⟨w, hw.2, hwy⟩

end IGBlueprint.PrintedIV.P8d
