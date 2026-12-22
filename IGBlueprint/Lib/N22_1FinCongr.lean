import IGBlueprint.CompactExits
import IGBlueprint.Lib.N21_3Fixed
import IGBlueprint.Lib.N21_3Adm
import IGBlueprint.Lib.N30_1PastGeometry

/-!
# Node 22.1: the mean of a ray at a time depends on its past only

Two rays with the same coordinates on `(-∞, T]` have the same traces, charts, means, banks and
grounded fields at every time `s ≤ T`, and the same coherence and passivity up to `T`
(`SamePast`). A nonzero point lies in the exterior at early times (`starts_exterior`), so the loss
time of a point outside the trace only involves the past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint IGBlueprint.Lib.N21_3 SphereTopology

/-- Equal coordinates up to time `T`. -/
structure SamePast (a b : PlaneRay) (T : ℝ) : Prop where
  U : EqOn a.U b.U (Iic T)
  X : EqOn a.X b.X (Iic T)
  η : EqOn a.η b.η (Iic T)

namespace SamePast

variable {a b : PlaneRay} {T s : ℝ}

theorem symm (h : SamePast a b T) : SamePast b a T := ⟨h.U.symm, h.X.symm, h.η.symm⟩

theorem mono {S : ℝ} (h : SamePast a b T) (hS : S ≤ T) : SamePast a b S :=
  ⟨h.U.mono (Iic_subset_Iic.2 hS), h.X.mono (Iic_subset_Iic.2 hS),
    h.η.mono (Iic_subset_Iic.2 hS)⟩

theorem absolute (a : PlaneRay) (T : ℝ) : SamePast a (a.absolute T) T :=
  ⟨fun t ht => by change a.U t = a.U (min T t); rw [min_eq_right ht],
    fun t ht => by change a.X t = a.X (min T t); rw [min_eq_right ht],
    fun t ht => by change a.η t = a.η (min T t); rw [min_eq_right ht]⟩

variable (h : SamePast a b T)
include h

theorem absolute_eq (hs : s ≤ T) : a.absolute s = b.absolute s := by
  have hm : ∀ t, min s t ∈ Iic T := fun t => (min_le_left _ _).trans hs
  unfold PlaneRay.absolute
  congr 1
  · funext t; exact h.U (hm t)
  · funext t; exact h.X (hm t)
  · funext t; exact h.η (hm t)

theorem trace (hs : s ≤ T) : a.trace s = b.trace s := by
  unfold PlaneRay.trace
  rw [(h.η.mono (Iic_subset_Iic.2 hs)).image_eq]

theorem outside (hs : s ≤ T) : a.outside s = b.outside s := by
  unfold PlaneRay.outside; rw [h.trace hs]

theorem exterior (hs : s ≤ T) : a.exterior s = b.exterior s := by
  unfold PlaneRay.exterior PlaneRay.domain; rw [h.trace hs]

theorem inv (hs : s ≤ T) : a.inv s = b.inv s := by
  unfold PlaneRay.inv; rw [h.trace hs]

theorem jCoord (hs : s ≤ T) : a.jCoord s = b.jCoord s := by
  unfold PlaneRay.jCoord PlaneRay.j; rw [h.inv hs]

theorem extLog (hs : s ≤ T) (f : ℂ → ℂ) : a.extLog s f = b.extLog s f := by
  unfold PlaneRay.extLog; rw [h.exterior hs]

theorem lifted (hs : s ≤ T) (ρ : ℝ) : a.lifted ρ s = b.lifted ρ s := by
  unfold PlaneRay.lifted PlaneRay.V
  rw [h.U (mem_Iic.2 hs), h.X (mem_Iic.2 hs)]

theorem extMean (hs : s ≤ T) (p : Seed) : a.extMean p s = b.extMean p s := by
  funext z
  unfold PlaneRay.extMean PlaneRay.chartTerm
  rw [h.lifted hs, h.jCoord hs, h.extLog hs, h.extLog hs]

theorem cut (hs : s ≤ T) : a.cut s = b.cut s := by
  unfold PlaneRay.cut; rw [h.X (mem_Iic.2 hs)]

theorem oldPoint {t x y : ℝ} (ht : t ≤ T) (ho : a.oldPoint s t x y) (hst : s ≤ t) :
    b.oldPoint s t x y := by
  obtain ⟨g, h1, h2, h3⟩ := ho
  have hU : ∀ u ≤ t, a.U u = b.U u := fun u hu => h.U (mem_Iic.2 (hu.trans ht))
  refine ⟨g, by rw [← hU s hst]; exact h1, by rw [← hU t le_rfl]; exact h2, fun u hu => ?_⟩
  rw [← hU u hu.2]
  exact h3 u hu

theorem coherentTo (hc : a.coherentTo T) : b.coherentTo T := fun s t hst ht x y ho => by
  rw [← h.cut (hst.le.trans ht), ← h.cut ht]
  exact hc s t hst ht x y (h.symm.oldPoint ht ho hst.le)

theorem passiveTo (hc : a.passiveTo T) : b.passiveTo T := by
  refine ⟨h.coherentTo hc.1, fun s t hst ht => ?_⟩
  have hS : ∀ x y, a.oldPoint s t x y ↔ b.oldPoint s t x y := fun x y =>
    ⟨fun ho => h.oldPoint ht ho hst.le, fun ho => h.symm.oldPoint ht ho hst.le⟩
  have := hc.2 s t hst ht
  simp only [hS, h.cut (hst.le.trans ht), h.cut ht] at this
  exact this

theorem geometricTo (hc : a.geometricTo T) : b.geometricTo T :=
  N30_1PastGeometry.geometricTo_congr_past h.U h.X h.η hc

theorem admissibleTo (hc : a.admissibleTo T) : b.admissibleTo T :=
  ⟨h.geometricTo hc.1, h.coherentTo hc.2⟩

end SamePast

theorem negLap_congr {f g : ℂ → ℝ} {z : ℂ} (hfg : f =ᶠ[𝓝 z] g) : negLap f z = negLap g z := by
  have h1 : ∀ v : ℂ, (fun w => fderiv ℝ f w v) =ᶠ[𝓝 z] fun w => fderiv ℝ g w v := fun v =>
    (hfg.fderiv (𝕜 := ℝ)).mono fun w hw => by simp only [hw]
  unfold negLap d2
  rw [(h1 1).fderiv_eq, (h1 Complex.I).fderiv_eq]

/-- A nonzero point is in the exterior at early times. -/
theorem starts_exterior {e : PlaneRay} (he : Tendsto e.η atBot (𝓝 0)) {x : ℂ} (hx : x ≠ 0) :
    ∃ t, ∀ s ≤ t, x ∈ e.exterior s := by
  have hp := norm_pos_iff.mpr hx
  obtain ⟨t,ht⟩ := eventually_atBot.1 (he.eventually (ball_mem_nhds _ hp))
  have hsmall : e.trace t ⊆ ball 0 ‖x‖ := by
    rintro z (rfl|⟨s,hs,rfl⟩)
    · exact mem_ball_self hp
    · exact ht s hs
  let f := fun w : ℂ => invert (pt w)
  let C := closedBall (0 : ℂ) ‖x⁻¹‖
  have hc : IsPreconnected (f '' C) :=
    (convex_closedBall (0 : ℂ) ‖x⁻¹‖).isPreconnected.image f continuous_invPt.continuousOn
  have h0 : pole ∈ f '' C := ⟨0,mem_closedBall_self (norm_nonneg _),invert_pt_zero⟩
  have hsub : f '' C ⊆ (pt '' e.trace t)ᶜ := by
    rintro _ ⟨w,hw,rfl⟩ ⟨z,hz,hzw⟩
    change pt z = invert (pt w) at hzw
    by_cases hw0 : w = 0
    · rw [hw0,invert_pt_zero] at hzw
      exact pt_ne_pole z hzw
    rw [invert_pt_of_ne hw0] at hzw
    obtain rfl := pt_injective hzw
    have hu := hsmall hz
    rw [mem_ball,dist_zero_right,norm_inv] at hu
    unfold C at hw
    rw [mem_closedBall,dist_zero_right,norm_inv] at hw
    exact (inv_anti₀ (norm_pos_iff.mpr hw0) hw).not_gt (by simpa using hu)
  have hmem : x ∈ e.exterior t := by
    refine hc.subset_connectedComponentIn h0 hsub ⟨x⁻¹,?_,?_⟩
    · exact mem_closedBall.2 (by rw [dist_zero_right])
    · unfold f
      rw [invert_pt_of_ne (inv_ne_zero hx),inv_inv]
  exact ⟨t, fun s hs => unboundedComp_anti (trace_mono e hs) hmem⟩

theorem exterior_anti (e : PlaneRay) {s t : ℝ} (h : s ≤ t) : e.exterior t ⊆ e.exterior s :=
  fun _ hx => unboundedComp_anti (trace_mono e h) hx

theorem bddAbove_exterior {e : PlaneRay} {s : ℝ} {x : ℂ} (hx : x ∉ e.exterior s) :
    BddAbove {t | x ∈ e.exterior t} :=
  ⟨s, fun _ ht => le_of_not_gt fun h => hx (exterior_anti e h.le ht)⟩

theorem loss_le {e : PlaneRay} (he : Tendsto e.η atBot (𝓝 0)) {s : ℝ} {x : ℂ} (hx0 : x ≠ 0)
    (hx : x ∉ e.exterior s) : e.loss x ≤ s := by
  obtain ⟨t, ht⟩ := starts_exterior he hx0
  exact csSup_le ⟨t, ht t le_rfl⟩ fun u hu => le_of_not_gt fun h => hx (exterior_anti e h.le hu)

theorem ne_zero_of_outside {e : PlaneRay} {s : ℝ} {z : ℂ} (hz : z ∈ e.outside s) : z ≠ 0 :=
  fun h => hz (h ▸ mem_insert _ _)

namespace SamePast

variable {a b : PlaneRay} {T s : ℝ} (h : SamePast a b T) (ha : Tendsto a.η atBot (𝓝 0))
include h ha

theorem tendsto : Tendsto b.η atBot (𝓝 0) :=
  ha.congr' (by filter_upwards [eventually_le_atBot T] with s hs using h.η hs)

omit ha in
theorem loss (hs : s ≤ T) {z : ℂ} (hz : z ∉ a.exterior s) : a.loss z = b.loss z := by
  have hz' : z ∉ b.exterior s := by rwa [← h.exterior hs]
  unfold PlaneRay.loss
  congr 1
  ext u
  constructor
  · intro hu
    have hus : u ≤ s := le_of_not_gt fun hh => hz (exterior_anti a hh.le hu)
    show z ∈ b.exterior u
    rw [← h.exterior (hus.trans hs)]; exact hu
  · intro hu
    have hus : u ≤ s := le_of_not_gt fun hh => hz' (exterior_anti b hh.le hu)
    show z ∈ a.exterior u
    rw [h.exterior (hus.trans hs)]; exact hu

theorem tail_eq (hs : s ≤ T) (p : Seed) {z : ℂ} (hz0 : z ≠ 0) (hz : z ∉ a.exterior s) :
    (fun t => a.extMean p t z) =ᶠ[𝓝[<] (a.loss z)] fun t => b.extMean p t z := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : t ≤ T := (le_of_lt ht).trans ((loss_le ha hz0 hz).trans hs)
  rw [h.extMean this]

theorem mean (hs : s ≤ T) (p : Seed) {z : ℂ} (hz : z ≠ 0) : a.mean p s z = b.mean p s z := by
  unfold PlaneRay.mean
  rw [← h.exterior hs, h.extMean hs]
  split_ifs with hzs
  · rfl
  · rw [← h.loss hs hzs]
    unfold limUnder
    rw [Filter.map_congr (h.tail_eq ha hs p hz hzs)]

theorem hasBanks (hc : ContinuousOn a.η (Iic T)) (hs : s ≤ T) (p : Seed) (hb : a.hasBanks p s) : b.hasBanks p s := by
  have hoe : a.outside s = b.outside s := h.outside hs
  have hopen : EqOn (a.mean p s) (b.mean p s) (a.outside s) := fun z hz =>
    h.mean ha hs p (ne_zero_of_outside hz)
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [← hoe] at hz
    have hoc : a.outside s ∈ 𝓝 z :=
      (isClosed_trace a s ha (hc.mono (Iic_subset_Iic.2 hs))).isOpen_compl.mem_nhds hz
    exact (InnerProductSpace.harmonicAt_congr_nhds
      (eventually_of_mem hoc hopen)).1 (hb.1 z hz)
  · rw [← hoe, ← h.exterior hs] at hz
    have hz0 := ne_zero_of_outside hz.1
    rw [← h.mean ha hs p hz0, ← h.loss hs hz.2]
    exact (hb.2 z hz).congr' (h.tail_eq ha hs p hz0 hz.2)

omit h in
theorem isOpen_outside (hc : ContinuousOn a.η (Iic T)) (hs : s ≤ T) : IsOpen (a.outside s) :=
  (isClosed_trace a s ha (hc.mono (Iic_subset_Iic.2 hs))).isOpen_compl

theorem sourceTerm (hc : ContinuousOn a.η (Iic T)) (hs : s ≤ T) (p : Seed) (m ψ : ℂ → ℝ) :
    a.sourceTerm p s m ψ = b.sourceTerm p s m ψ := by
  unfold PlaneRay.sourceTerm
  rw [← h.outside hs]
  refine indicator_congr fun z hz => ?_
  congr 1
  refine negLap_congr ?_
  filter_upwards [(isOpen_outside ha hc hs).mem_nhds hz] with w hw
  simp only [Pi.mul_apply, Pi.sub_apply]
  rw [h.mean ha hs p (ne_zero_of_outside hw)]

theorem grounded (hc : ContinuousOn a.η (Iic T)) (hs : s ≤ T) (p : Seed) {U : Window}
    {m : ℂ → ℝ} {M : Fld U} (hg : a.grounded p m s M) : b.grounded p m s M := by
  obtain ⟨hb, hM⟩ := hg
  refine ⟨h.hasBanks ha hc hs p hb, fun ψ hψ φ hφ => ?_⟩
  rw [← h.trace hs] at hψ hφ
  rw [hM ψ hψ φ hφ, ← h.sourceTerm ha hc hs, ← h.trace hs]
  congr 1
  unfold against
  refine MeasureTheory.integral_congr_ae (.of_forall fun z => ?_)
  by_cases hz : z ∈ a.trace s
  · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hh => (hφ hh).2 hz
    simp [this]
  · simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    rw [h.mean ha hs p (ne_zero_of_outside hz)]

end SamePast

end IGBlueprint.Lib.N22_1Fin
