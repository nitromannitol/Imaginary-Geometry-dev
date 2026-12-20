import IGBlueprint.Lib.N20_0Plane
import IGBlueprint.Lib.N20_2ColD
import IGBlueprint.Lib.N20_0CausalTrace
import IGBlueprint.Lib.N22_1Clip

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N22_1
open N20_0

open SphereRiemann

/-- Two generated exterior traces with the same driver obey the common-cut comparison
on the original capacity clock. -/
theorem trace_distance_of_shared_prefix {a b : PlaneRay} {T : ℝ} (ha : a.geometricTo T) (hb : b.geometricTo T)
    (hU : EqOn a.U b.U (Iic T)) {s t : ℝ} (hst : s ≤ t) (ht : t≤T) :
    ‖a.η t - b.η t‖ ≤ 10 * Real.exp s := by
  let u := (t - s).toNNReal
  have hu : (u : ℝ) = t - s := Real.coe_toNNReal _ (sub_nonneg.2 hst)
  have he : s + (u : ℝ) = t := by rw [hu]; ring
  have hstepA := (ha.2.2.2 s (hst.trans ht)).2.2.2 u (he.le.trans ht)
  have hstepB := (hb.2.2.2 s (hst.trans ht)).2.2.2 u (he.le.trans ht)
  have hw (v : ℝ≥0) (hv : v≤u) : cis ((a.inward s).W v) = cis ((b.inward s).W v) := by
    have hsv : s+(v:ℝ)≤T := by linarith [show (v:ℝ)≤u from NNReal.coe_le_coe.2 hv]
    simp only [PlaneRay.inward, PlaneRay.w, hU (mem_Iic.2 (hst.trans ht)), hU (mem_Iic.2 hsv)]
  let z := (a.inward s).tip u
  have hsub : radialDomain (a.inward s).W u ⊆ D := by
    rintro w ⟨y, hy0, hyD, _⟩
    rw [← hy0]
    exact hyD ⟨le_rfl, u.coe_nonneg⟩
  have hz : z ∈ closure D := closure_mono hsub (N20_2.radialTip_mem_closure hstepA.1)
  have hAz : a.inv s (pt z) = pt (a.η t) := by simpa only [he] using hstepA.2.1
  have hBz : b.inv s (pt z) = pt (b.η t) := by
    have hz' : (b.inward s).tip u = z := ((radial_geometry_prefix_of_cis hw u le_rfl).2.2.2).symm
    simpa only [hz', he] using hstepB.2.1
  have hz₀ : z ≠ 0 := by
    intro h
    have hA₀ : a.inv s (pt 0) = pole := (ha.2.2.2 s (hst.trans ht)).2.1.1.2.1
    rw [h, hA₀] at hAz
    exact pt_ne_pole _ hAz.symm
  let k := (Real.exp s : ℂ) / z
  have hA : ‖a.η t - k‖ ≤ 5 * Real.exp s := by
    simpa only [hAz, value_pt, k] using (KoebeAreaBound.exterior_estimates (ha.2.2.2 s (hst.trans ht)).2.1.1 (mem_insert _ _)).2 z hz hz₀
  have hB : ‖b.η t - k‖ ≤ 5 * Real.exp s := by
    simpa only [hBz, value_pt, k] using (KoebeAreaBound.exterior_estimates (hb.2.2.2 s (hst.trans ht)).2.1.1 (mem_insert _ _)).2 z hz hz₀
  calc
    ‖a.η t - b.η t‖ = ‖(a.η t - k) + -(b.η t - k)‖ := by congr 1; ring
    _ ≤ ‖a.η t - k‖ + ‖b.η t - k‖ := by
      simpa only [norm_neg] using (norm_add_le (a.η t - k) (-(b.η t - k)))
    _ ≤ 10 * Real.exp s := by linarith

/-- The causal trace of a generated whole-plane chain is determined by its driver. -/
theorem trace_unique_of_shared_prefix {a b : PlaneRay} {T : ℝ} (ha : a.geometricTo T) (hb : b.geometricTo T)
    (hU : EqOn a.U b.U (Iic T)) : EqOn a.η b.η (Iic T) := by
  intro t ht
  have hlim : Tendsto (fun s : ℝ => 10 * Real.exp s) atBot (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_atBot.const_mul (10 : ℝ)
  have hl : ‖a.η t - b.η t‖ ≤ 0 := ge_of_tendsto hlim
    ((eventually_le_atBot t).mono fun s hs => trace_distance_of_shared_prefix ha hb hU hs ht)
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hl (norm_nonneg _)))


/-- Agreement of the angles through the earlier exit identifies the two
entire stopped rays, including the exit clock. -/
theorem stopped_unique_of_shared_prefix {a b : PlaneRay} {V : Window}
    (ha : a.stoppedAt V) (hb : b.stoppedAt V)
    (hga : a.geometricTo (a.exitTime V)) (hgb : b.geometricTo (b.exitTime V))
    (hU : EqOn a.U b.U (Iic (min (a.exitTime V) (b.exitTime V))))
    (hX : EqOn a.X b.X (Iic (min (a.exitTime V) (b.exitTime V)))) : a=b := by
  let T:=min (a.exitTime V) (b.exitTime V)
  have hη : EqOn a.η b.η (Iic T) :=
    trace_unique_of_shared_prefix
      (N30_1PastGeometry.geometricTo_mono hga (min_le_left _ _))
      (N30_1PastGeometry.geometricTo_mono hgb (min_le_right _ _)) hU
  have ht : a.exitTime V=b.exitTime V := by
    apply le_antisymm
    · by_contra! h
      have hT : T=b.exitTime V := min_eq_right h.le
      have he := hη (show b.exitTime V∈Iic T by rw [hT];exact mem_Iic.2 le_rfl)
      exact hb.1 (he ▸ ha.2.1 _ h)
    · by_contra! h
      have hT : T=a.exitTime V := min_eq_left h.le
      have he := hη (show a.exitTime V∈Iic T by rw [hT];exact mem_Iic.2 le_rfl)
      exact ha.1 (he.symm ▸ hb.2.1 _ h)
  have hT : T=a.exitTime V := by dsimp [T];rw [ht,min_self]
  have hU' : a.U=b.U := by
    funext t
    have ha' := congrFun (congrArg PlaneRay.U ha.2.2) t
    have hb' := congrFun (congrArg PlaneRay.U hb.2.2) t
    change a.U (min (a.exitTime V) t)=a.U t at ha'
    change b.U (min (b.exitTime V) t)=b.U t at hb'
    rw [←ha',←hb',←ht]
    exact hU (by change _≤T;rw [hT];exact min_le_left _ _)
  have hX' : a.X=b.X := by
    funext t
    have ha' := congrFun (congrArg PlaneRay.X ha.2.2) t
    have hb' := congrFun (congrArg PlaneRay.X hb.2.2) t
    change a.X (min (a.exitTime V) t)=a.X t at ha'
    change b.X (min (b.exitTime V) t)=b.X t at hb'
    rw [←ha',←hb',←ht]
    exact hX (by change _≤T;rw [hT];exact min_le_left _ _)
  have hη' : a.η=b.η := by
    funext t
    have ha' := congrFun (congrArg PlaneRay.η ha.2.2) t
    have hb' := congrFun (congrArg PlaneRay.η hb.2.2) t
    change a.η (min (a.exitTime V) t)=a.η t at ha'
    change b.η (min (b.exitTime V) t)=b.η t at hb'
    rw [←ha',←hb',←ht]
    exact hη (by change _≤T;rw [hT];exact min_le_left _ _)
  cases a
  cases b
  congr

end IGBlueprint.Lib.N22_1
