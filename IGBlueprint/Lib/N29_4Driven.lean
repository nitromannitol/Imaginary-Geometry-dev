import IGBlueprint.Lib.N29_4CapacityLoewner
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.Foundations.Loewner.YuanCorollary13Slit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- The capacity of a valid trace tending to infinity cannot be eventually
constant, even before unbounded total capacity is known. -/
theorem cap_has_later {a : HalfPath} (ha : a.valid) (t : ℝ≥0) : ∃ s, a.cap t < a.cap s := by
  obtain ⟨R,hR⟩ := (prefix_hull ha t).2.1.subset_closedBall (0 : ℂ)
  have hcc : Tendsto a.η atTop (cocompact ℂ) := by
    rw [← coclosedCompact_eq_cocompact,← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 ha.2.2.2.1
  have hlim := tendsto_norm_cocompact_atTop.comp hcc
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hlim.eventually_gt_atTop R)
  obtain ⟨s,hs,hH⟩ := ha.2.2.2.2.inter_open_nonempty (Ioi (max T t)) isOpen_Ioi
    ⟨max T t+1,by simp⟩
  have ht : t ≤ s := (le_max_right _ _).trans hs.le
  have hnot : a.η s ∉ fillH (a.track t) := by
    intro h
    have hR' := hR h
    rw [mem_closedBall,dist_zero_right] at hR'
    exact (not_le_of_gt (hT s ((le_max_left _ _).trans hs.le))) hR'
  have hm : a.η s ∈ fillH (a.track s) := mem_fillH_of_mem_closure hH
    (subset_closure ⟨s,⟨zero_le,le_rfl⟩,rfl⟩)
  refine ⟨s,lt_of_le_of_ne ((n29_3 a ha).2.2.2.1 ht) (fun he => ?_)⟩
  exact hnot ((actual_hull_eq_of_cap_eq ha ht he).symm ▸ hm)

/-- The integrated equation and capacity-continuous driver imply the
frozen driven-path predicate, including the full finite-capacity range. -/
theorem driven_of_clock_equation {a : HalfPath} (ha : a.valid) {V : ℝ≥0 → ℝ}
    (hV : Continuous V) (hV0 : V 0 = 0) (hcap : a.capContinuous V)
    (heq : ∀ t : ℝ≥0, ∀ z ∈ a.exterior t, a.g t z-z =
      (1/2 : ℂ)*(∫ u in Ioc 0 t, (a.g u z-(V u : ℂ))⁻¹ ∂
        (continuousClock (fun v (_ : Unit) => 4*(a.cap v : ℝ)) ()).measure)) :
    a.driven V := by
  obtain ⟨w,hw,hVw⟩ := hcap
  refine ⟨hV0,⟨w,hw,hVw⟩,w,hVw,fun t => ?_⟩
  have h := capacity_hull_of_clock_equation ha hV hV0 hw hVw heq t
  obtain ⟨s,hs⟩ := cap_has_later ha t
  let W := fun r : ℝ => w r.toNNReal
  let Wt := fun r : ℝ => w (min r.toNNReal (a.cap t))
  let Ws := fun r : ℝ => w (min r.toNNReal (a.cap s))
  have hc (u : ℝ≥0) : Continuous (fun r : ℝ => w (min r.toNNReal (a.cap u))) :=
    hw.comp_continuous (continuous_real_toNNReal.min continuous_const) fun r => by
      obtain ⟨v,_,hv⟩ := cap_range_Icc ha (min_le_right r.toNNReal (a.cap u))
      exact ⟨v,hv⟩
  have h1 : QuantumZipper.fwdHull Wt (a.cap t) = QuantumZipper.fwdHull Ws (a.cap t) :=
    YuanCorollary13.fwdHull_eq_of_eqOn_Icc (hc t) (hc s) (a.cap t).coe_nonneg fun r hr => by
      have hr' := Real.toNNReal_le_iff_le_coe.2 hr.2
      simp [Wt,Ws,min_eq_left hr',min_eq_left (hr'.trans hs.le)]
  have h2 : QuantumZipper.fwdHull Ws (a.cap t) = QuantumZipper.fwdHull W (a.cap t) :=
    fwdHull_eq_of_eqOn (a.cap t).coe_nonneg (by exact_mod_cast hs) fun r hr => by
      simp [W,Ws,min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr.2)]
  rw [h,h1,h2]

/-- The Green-bracket branch recovers an actual Loewner driver. -/
theorem green_driven {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath}
    (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ) {M : ChordMeans Ω}
    (hc : GreenBrackets P F X M) {S : Ω → Set ℝ≥0} {V : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ}
    {E : ℝ} (hE : 0 ≤ E)
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ Continuous (V x) ∧ |e x| ≤ E ∧
      ∀ t ∈ S x, (X x).formula q w b t (V x t) (e x) (M x t))
    (hVa : ∀ t, ∃ v : Ω → ℝ, Measurable[usualAugmentation F P t] v ∧ (fun x => V x t) =ᵐ[P] v)
    (hcap : ∀ᵐ x ∂P, (X x).capContinuous (V x)) :
    ∀ᵐ x ∂P, (X x).driven (V x) := by
  filter_upwards [hX,hs,hcap,green_global_loewner hX hA hq hw b hc hE hs hVa] with x ha hS hC he
  have hdriver := continuous_driver_between_edges ha hS.1 hS.2.1 (fun t ht => (hS.2.2.2 t ht).1)
  have h0 : V x 0 = 0 := by
    have h := hdriver 0
    rw [((n29_3 (X x) ha).2.2.2.2.2.1 .left).1,
      ((n29_3 (X x) ha).2.2.2.2.2.1 .right).1] at h
    exact le_antisymm h.2 h.1
  apply driven_of_clock_equation ha hS.2.1 h0 hC
  intro t z hz
  have hclock : continuousClock (fun v (_ : Unit) => 4*((X x).cap v : ℝ)) () =
      continuousClock (fun v x => 4*((X x).cap v : ℝ)) x := by
    ext u
    have hc' : Continuous (fun v => 4*((X x).cap v : ℝ)) :=
      continuous_const.mul (NNReal.continuous_coe.comp (n29_3 (X x) ha).2.2.1)
    have hm' : Monotone (fun v => 4*((X x).cap v : ℝ)) := fun i j hij =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast (n29_3 (X x) ha).2.2.2.1 hij) (by norm_num)
    rw [continuousClock_apply ⟨hc',hm'⟩,continuousClock_apply ⟨hc',hm'⟩]
  rw [hclock]
  exact he t z hz

end IGBlueprint.Lib.N29_4
