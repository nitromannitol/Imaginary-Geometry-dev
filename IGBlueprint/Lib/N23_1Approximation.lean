import IGBlueprint.Lib.N23_1Capacity
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.RadSewC
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N17_2

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint
attribute [local instance] CurveBorel.sphMetric

/-- The literal finite trace of a generated plane ray's capacity portion
contains exactly its physical tips on the closed capacity interval. -/
theorem portion_finiteTrace_of_geometricTo {e : PlaneRay} {T s t : ℝ}
    (he : e.geometricTo T) (hst : s ≤ t) (htT : t ≤ T) :
    (e.portion s t).finiteTrace = e.η '' Icc s t := by
  let f := fun u : ℝ => pt (e.η (s+(t-s)*u))
  have htime {u : ℝ} (hu : u ∈ unitInterval) : s+(t-s)*u ∈ Iic T := by
    apply le_trans _ htT
    nlinarith [mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 hu.2)]
  have hfc : ContinuousOn f unitInterval := OnePoint.continuous_coe.continuousOn.comp
    (he.2.2.1.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (fun u hu => htime hu)) (fun _ _ => mem_univ _)
  let p := N1_1.rawOf hfc
  have hp : e.portion s t = Curve.ofRaw p := N1_1.ofFun_eq_rawOf _
  ext z
  constructor
  · intro hz
    change pt z ∈ (e.portion s t).trace at hz
    rw [hp,N4_7Dim.trace_ofRaw] at hz
    obtain ⟨u,hu⟩ := hz
    have htime : s+(t-s)*(u : ℝ) ∈ Icc s t := by
      constructor <;> nlinarith [u.2.1,u.2.2,mul_nonneg (sub_nonneg.2 hst) u.2.1,
        mul_nonneg (sub_nonneg.2 hst) (sub_nonneg.2 u.2.2)]
    exact ⟨_,htime,OnePoint.coe_injective hu⟩
  · rintro ⟨v,hv,rfl⟩
    change pt (e.η v) ∈ (e.portion s t).trace
    rw [hp,N4_7Dim.trace_ofRaw]
    by_cases h : s=t
    · have hv' : v=s := by linarith [hv.1,hv.2]
      refine ⟨0,?_⟩
      change pt (e.η (s+(t-s)*0)) = pt (e.η v)
      simp [hv']
    · have hd : 0 < t-s := sub_pos.2 (lt_of_le_of_ne hst h)
      let u := (v-s)/(t-s)
      have hu : u ∈ unitInterval := ⟨div_nonneg (sub_nonneg.2 hv.1) hd.le,
        (div_le_one hd).2 (sub_le_sub_right hv.2 s)⟩
      refine ⟨⟨u,hu⟩,?_⟩
      change pt (e.η (s+(t-s)*u)) = pt (e.η v)
      have heq : s+(t-s)*u = v := by dsimp [u]; field_simp; ring
      rw [heq]

/-- The generated case of the exact finite portion trace identity. -/
theorem portion_finiteTrace {e : PlaneRay} (he : e.generated) {s t : ℝ} (hst : s ≤ t) :
    (e.portion s t).finiteTrace = e.η '' Icc s t :=
  portion_finiteTrace_of_geometricTo (he t) hst le_rfl

/-- Contracting the actual reciprocal restart segment towards the center
of its disk yields arbitrarily close curves lying entirely in the open
complement of the past, including both endpoints of the approximation. -/
theorem exists_portion_approximation_of_geometricTo {e : PlaneRay} {T s t ε : ℝ}
    (he : e.geometricTo T) (hst : s < t) (htT : t ≤ T) (hε : 0 < ε) : ∃ c : Curve, c.fd (e.portion s t) < ε ∧ c.trace ⊆ e.domain s := by
  let r := e.inward s
  let clock := fun u : ℝ => ((t-s)*u).toNNReal
  let γ := fun u : ℝ => r.tip (clock u)
  let f := fun z : ℂ => e.inv s (pt z)
  have hclock : Continuous clock := continuous_real_toNNReal.comp (continuous_const.mul continuous_id)
  have hclock_eq {u : ℝ} (hu : u ∈ unitInterval) : (clock u : ℝ) = (t-s)*u :=
    Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.2 hst.le) hu.1)
  have hclock_bound {u : ℝ} (hu : u ∈ unitInterval) : s+(clock u : ℝ) ≤ t := by
    rw [hclock_eq hu]
    nlinarith [mul_nonneg (sub_nonneg.2 hst.le) (sub_nonneg.2 hu.2)]
  have hgeo := he.2.2.2 s (hst.le.trans htT)
  have hγc : ContinuousOn γ unitInterval := hgeo.2.2.1.comp hclock.continuousOn
    (fun _ hu => (hclock_bound hu).trans htT)
  have hγD {u : ℝ} (hu : u ∈ unitInterval) : γ u ∈ closure D := by
    have hgen := (hgeo.2.2.2 (clock u) ((hclock_bound hu).trans htT)).1
    have hm : MapsTo (r.inv (clock u)) D D := fun z hz =>
      RadSew.radialDomain_subset_D (hgen.2.2.1.mapsTo hz)
    exact (hm.closure_of_continuousOn hgen.1) (RadSew.mem_closure_D_cis _)
  have hγnorm {u : ℝ} (hu : u ∈ unitInterval) : ‖γ u‖ ≤ 1 := by
    have hg := hγD hu
    rw [D,closure_ball (0 : ℂ) one_ne_zero,mem_closedBall,dist_zero_right] at hg
    exact hg
  have hread {u : ℝ} (hu : u ∈ unitInterval) : f (γ u) = pt (e.η (s+(t-s)*u)) := by
    have hh := (hgeo.2.2.2 (clock u) ((hclock_bound hu).trans htT)).2.1
    change f (γ u) = pt (e.η (s+(clock u : ℝ))) at hh
    rwa [hclock_eq hu] at hh
  have hExt : Extended (e.inv s) disc (e.domain s) := hgeo.2.1.1.1
  have hf : ContinuousOn f (closure D) := hExt.2.comp OnePoint.continuous_coe.continuousOn
    (fun z hz => image_closure_subset_closure_image OnePoint.continuous_coe ⟨z,hz,rfl⟩)
  have hcompact : IsCompact (closure D) := by
    rw [D,closure_ball (0 : ℂ) one_ne_zero]
    exact isCompact_closedBall _ _
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.1
    (hcompact.uniformContinuousOn_of_continuous hf) (ε/4) (by positivity)
  let α := min (1/2 : ℝ) (δ/2)
  let R := 1-α
  have hα : 0 < α := lt_min (by norm_num) (by positivity)
  have hαhalf : α ≤ 1/2 := min_le_left _ _
  have hαδ : α ≤ δ/2 := min_le_right _ _
  have hR : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  let γR := fun u : ℝ => (R : ℂ)*γ u
  have hγRc : ContinuousOn γR unitInterval := continuousOn_const.mul hγc
  have hγRD {u : ℝ} (hu : u ∈ unitInterval) : γR u ∈ D := by
    rw [D,mem_ball,dist_zero_right]
    change ‖(R : ℂ)*γ u‖ < 1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (mul_le_of_le_one_right hR.le (hγnorm hu)).trans_lt hR1
  have hγRclose : MapsTo γR unitInterval (closure D) := fun u hu => subset_closure (hγRD hu)
  have happroxC : ContinuousOn (f ∘ γR) unitInterval := hf.comp hγRc hγRclose
  have hactualC : ContinuousOn (fun u : ℝ => pt (e.η (s+(t-s)*u))) unitInterval :=
    OnePoint.continuous_coe.continuousOn.comp
      (he.2.2.1.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn (fun u hu => by
        apply le_trans _ htT
        nlinarith [mul_nonneg (sub_nonneg.2 hst.le) (sub_nonneg.2 hu.2)])) (fun _ _ => mem_univ _)
  let p := N1_1.rawOf hactualC
  let q := N1_1.rawOf happroxC
  have hp : e.portion s t = Curve.ofRaw p := N1_1.ofFun_eq_rawOf _
  refine ⟨Curve.ofRaw q,?_,?_⟩
  · rw [hp,CurveBorel.fd_ofRaw]
    have hcost : matchCost q p ≤ ε/2 := by
      refine IGBlueprint.Lib.matchCost_le q p (OrderIso.refl _) (ε/2) fun u => ?_
      change sdist (f (γR u)) (pt (e.η (s+(t-s)*(u : ℝ)))) ≤ ε/2
      rw [← hread u.2]
      have hd : dist (γR u) (γ u) < δ := by
        rw [dist_eq_norm]
        change ‖(R : ℂ)*γ u - γ u‖ < δ
        rw [show (R : ℂ)*γ u - γ u = ((R : ℂ)-1)*γ u by rw [sub_mul,one_mul],norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.2 hR1.le)]
        have hh : -(R-1) = α := by dsimp [R]; ring
        rw [hh]
        exact (mul_le_of_le_one_right hα.le (hγnorm u.2)).trans_lt (hαδ.trans_lt (by linarith))
      have h := hclose (γR u) (hγRclose u.2) (γ u) (hγD u.2) hd
      calc
        sdist (f (γR u)) (f (γ u)) ≤ π/2*dist (f (γR u)) (f (γ u)) := CurveBorel.sdist_le_dist _ _
        _ ≤ π/2*(ε/4) := mul_le_mul_of_nonneg_left h.le (by positivity)
        _ ≤ ε/2 := by nlinarith [mul_le_mul_of_nonneg_right Real.pi_le_four hε.le]
    exact hcost.trans_lt (by linarith)
  · rw [N4_7Dim.trace_ofRaw]
    rintro _ ⟨u,rfl⟩
    change e.inv s (pt (γR u)) ∈ e.domain s
    exact hExt.1.2.2.1.mapsTo ⟨γR u,hγRD u.2,rfl⟩

/-- The generated case of the finite-horizon complement approximation. -/
theorem exists_portion_approximation {e : PlaneRay} (he : e.generated) {s t ε : ℝ}
    (hst : s < t) (hε : 0 < ε) : ∃ c : Curve, c.fd (e.portion s t) < ε ∧ c.trace ⊆ e.domain s :=
  exists_portion_approximation_of_geometricTo (he t) hst le_rfl hε

/-- Non-retracing and the complement approximation hold simultaneously at
all pairs of capacity cuts of a generated ray. This is the entire
no-crossing clause of the frozen ordinary prefix definition. -/
theorem noCross_of_geometricTo {e : PlaneRay} {T : ℝ} (he : e.geometricTo T) :
    ∀ s t, s < t → t ≤ T →
    ¬ (e.portion s t).finiteTrace ⊆ e.trace s ∧
    ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (e.portion s t) < ε ∧ c.trace ⊆ e.domain s := by
  intro s t hst htT
  refine ⟨?_,fun ε hε => exists_portion_approximation_of_geometricTo he hst htT hε⟩
  rw [portion_finiteTrace_of_geometricTo he hst.le htT]
  exact N29_1.not_retrace_of_atTip hst (he.2.2.2 s (hst.le.trans htT)).2.1 (he.2.2.2 t htT).2.1

/-- The full generated ray satisfies the no-crossing clause at every cut. -/
theorem noCross_of_generated {e : PlaneRay} (he : e.generated) (T : ℝ) :
    ∀ s t, s < t → t ≤ T →
    ¬ (e.portion s t).finiteTrace ⊆ e.trace s ∧
    ∀ ε : ℝ, 0 < ε → ∃ c : Curve, c.fd (e.portion s t) < ε ∧ c.trace ⊆ e.domain s :=
  noCross_of_geometricTo (he T)

end IGBlueprint.Lib.N23_1
