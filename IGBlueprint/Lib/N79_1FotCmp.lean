import IGBlueprint.Lib.N79_1FotOwn
import IGBlueprint.Lib.N79_1Foe2Shf
import IGBlueprint.Lib.N77_4FinChtDsk
import IGBlueprint.Lib.N23_1DiskAccess
import IGBlueprint.Lib.N20_0ExteriorBoundary

/-!
# Node 79.1, second line: the outer chart of the first line composed with an inverse map of the disc

`ext_cmp`: the composition is a chart of its image. `Fit`: what is used of the driver `W` of the second line read in the disc: the chart `g` of the outside of the first line,
turned by `a`, carries the tip at the time `t` to the point `e₂.η (R t)`. `Fit.read`: this holds also at the times when the tip is on the circle.
`Fit.before`: the points of the second line up to the time `R s` are not in the image of the disc by the composition at the time `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fot

open IGBlueprint IGBlueprint.Lib

theorem ext_cmp {g : SphereMap} {U : Region} (hX : Extended g disc U) {h : ℂ → ℂ} (hc : ContinuousOn h (closure D)) (hd : DifferentiableOn ℂ h D)
    (hi : InjOn h D) (hm : MapsTo h D D) (ho : IsOpen (h '' D)) :
    Extended (fun x => g (pt (h (value x)))) disc ((fun x => g (pt (h (value x)))) '' disc) := by
  have hsub : closure disc ⊆ pt '' closure D := by
    refine closure_minimal (image_mono subset_closure) ?_
    exact (((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure (closure_ball (0 : ℂ) one_ne_zero).le).image OnePoint.continuous_coe).isClosed
  have hsup : pt '' closure D ⊆ closure disc := image_closure_subset_closure_image OnePoint.continuous_coe
  have hmc : MapsTo h (closure D) (closure D) := hm.closure_of_continuousOn hc
  have hcl : ContinuousOn (fun x => g (pt (h (value x)))) (closure disc) := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hsub hx
    have h1 : ContinuousWithinAt (fun x => pt (h (value x))) (closure disc) (pt z) := by
      refine OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt ?_
      refine ContinuousWithinAt.comp (t := closure D) (hc z hz) (N4_5.continuousAt_value (OnePoint.coe_ne_infty z)).continuousWithinAt fun y hy => ?_
      obtain ⟨w, hw, rfl⟩ := hsub hy; exact hw
    refine ContinuousWithinAt.comp (t := closure disc) (hX.2 _ (hsup (mem_image_of_mem pt (hmc hz)))) h1 fun y hy => ?_
    obtain ⟨w, hw, rfl⟩ := hsub hy; exact hsup (mem_image_of_mem pt (hmc hw))
  have hdisc := hX.1.1
  have him : (fun x => g (pt (h (value x)))) '' disc = g '' (pt '' (h '' D)) := by
    ext y; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨⟨hdisc, ⟨?_, hdisc.2.image _ (hcl.mono subset_closure)⟩, ⟨mapsTo_image _ _, ?_, surjOn_image _ _⟩, hcl.mono subset_closure, fun z hz hp => ?_⟩, hcl⟩
  · rw [him]
    exact N77_4Cht.isOpen_chart hX (OnePoint.isOpenMap_coe _ ho) (image_mono hm.image_subset)
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    exact congrArg pt (hi hz hw (OnePoint.coe_injective (hX.1.2.2.1.injOn (mem_image_of_mem pt (hm hz)) (mem_image_of_mem pt (hm hw)) he)))
  · have hzD : z ∈ D := by obtain ⟨u, hu, he⟩ := hz; rwa [OnePoint.coe_injective he] at hu
    have h1 := hX.1.2.2.2.2 (h z) (mem_image_of_mem pt (hm hzD)) hp
    exact DifferentiableAt.comp (g := localCoord g) z h1 (hd.differentiableAt (isOpen_ball.mem_nhds hzD))

/-- The tip of the driver `W`, read outside the first line, is the second line. -/
structure Fit (e₁ e₂ : PlaneRay) (a : ℝ) (W : Angle) (R : ℝ≥0 → ℝ) : Prop where
  g1 : e₁.generated
  g2 : e₂.generated
  ne1 : ∀ t, e₁.η t ≠ 0
  ne2 : ∀ t, e₂.η t ≠ 0
  cont : Continuous W
  gen : ∀ t, diskGenerated W t
  tip : Continuous (radialTip W)
  zero : ‖radialTip W 0‖ = 1
  inside : ∀ b c : ℝ≥0, b < c → ∃ u ∈ Ioo b c, ‖radialTip W u‖ < 1
  Rc : ContinuousOn R (Ioi 0)
  Rm : StrictMonoOn R (Ioi 0)
  read' : ∀ t, 0 < t → ‖radialTip W t‖ < 1 → e₁.inv 1 (pt (cis a * radialTip W t)) = pt (e₂.η (R t))
  late : ∀ u, (∀ t, 0 < t → u < R t) → ∀ y ∈ D, e₁.inv 1 (pt (cis a * y)) ≠ pt (e₂.η u)

theorem ncis (t : ℝ) : ‖cis t‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I t

theorem rot_mem {a : ℝ} {z : ℂ} (hz : z ∈ D) : cis a * z ∈ D := by
  refine mem_ball_zero_iff.2 ?_
  rw [norm_mul, ncis, one_mul]; exact mem_ball_zero_iff.1 hz

/-- The composition of the time `s`. -/
def cmp (e₁ : PlaneRay) (a : ℝ) (W : Angle) (s : ℝ≥0) : SphereMap := fun x => e₁.inv 1 (pt (cis a * radialInv W s (value x)))

namespace Fit

variable {e₁ e₂ : PlaneRay} {a : ℝ} {W : Angle} {R : ℝ≥0 → ℝ} (F : Fit e₁ e₂ a W R)
include F

theorem ext1 : Extended (e₁.inv 1) disc (e₁.domain 1) := (N24_5Ray.atTip_of_generated F.g1 1).1.1

theorem tip_mem (t : ℝ≥0) : radialTip W t ∈ closure D :=
  RadSew.radialInv_mem_closure F.cont (F.gen t).1 (RadSew.mem_closure_D_cis _)

theorem maps (s : ℝ≥0) {z : ℂ} (hz : z ∈ D) : radialInv W s z ∈ radialDomain W s ∧ radialInv W s z ∈ D ∧ ∀ u ≤ s, radialInv W s z ≠ radialTip W u := by
  have h1 := (F.gen s).2.2.1.mapsTo hz
  have h2 := h1
  rw [(F.gen s).2.2.2.2.2] at h2
  have h3 := connectedComponentIn_subset _ _ h2
  exact ⟨h1, h3.1, fun u hu he => h3.2 ⟨u, ⟨zero_le, hu⟩, he.symm⟩⟩

/-- On the circle the chart of the first line has its values on the trace. -/
theorem circle {z : ℂ} (hz : ‖z‖ = 1) : e₁.inv 1 (pt (cis a * z)) ∈ pt '' e₁.trace 1 := by
  obtain ⟨y, hy, h⟩ := ArcNonconstancy.mapsTo_of_isComp (N23_1.prefix_continuum F.g1 1 (F.ne1 1)).1.isClosed (U := e₁.domain 1) ⟨pole, fun ⟨z, _, he⟩ => OnePoint.coe_ne_infty z he, rfl⟩ F.ext1
    (mem_image_of_mem pt (show cis a * z ∈ sphere (0 : ℂ) 1 by rw [mem_sphere_zero_iff_norm, norm_mul, ncis, hz, one_mul]))
  exact ⟨y, hy, h⟩

theorem circle_not {z : ℂ} (hz : ‖z‖ = 1) : e₁.inv 1 (pt (cis a * z)) ∉ e₁.domain 1 := fun h =>
  connectedComponentIn_subset _ _ h (F.circle hz)

theorem read {t : ℝ≥0} (ht : 0 < t) : e₁.inv 1 (pt (cis a * radialTip W t)) = pt (e₂.η (R t)) := by
  by_contra hne
  have h1 : Continuous fun t => e₁.inv 1 (pt (cis a * radialTip W t)) := by
    refine F.ext1.2.comp_continuous (OnePoint.continuous_coe.comp (continuous_const.mul F.tip)) fun t => ?_
    refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt ?_)
    have h3 := F.tip_mem t
    rw [N79_1Foe2.clD, mem_closedBall_zero_iff] at h3 ⊢
    rwa [norm_mul, ncis, one_mul]
  have h2 : ContinuousAt (fun t => pt (e₂.η (R t))) t :=
    (OnePoint.continuous_coe.comp (N24_5.continuous_η_of_generated F.g2)).continuousAt.comp (F.Rc.continuousAt (Ioi_mem_nhds ht))
  obtain ⟨l, hl, hs⟩ := exists_Ico_subset_of_mem_nhds ((h1.continuousAt.prodMk h2).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hne)) ⟨t + 1, lt_add_one t⟩
  obtain ⟨u, hu, hu1⟩ := F.inside t l hl
  exact hs ⟨hu.1.le, hu.2⟩ (F.read' u (ht.trans hu.1) hu1)

/-- **The second line up to the time `R s` is not in the image of the disc of the time `s`.** -/
theorem before {s : ℝ≥0} (hs : 0 < s) {u : ℝ} (hu : u ≤ R s) {z : ℂ} (hz : z ∈ D) : e₁.inv 1 (pt (cis a * radialInv W s z)) ≠ pt (e₂.η u) := by
  intro he
  obtain ⟨-, hy, hoff⟩ := F.maps s hz
  by_cases hl : ∀ t, 0 < t → u < R t
  · exact F.late u hl _ hy he
  · push Not at hl
    obtain ⟨t₀, ht₀, h0⟩ := hl
    have h1 : min t₀ s ≤ s := min_le_right _ _
    have h2 : 0 < min t₀ s := lt_min ht₀ hs
    have h3 : R (min t₀ s) ≤ u := by
      rcases le_total t₀ s with h | h
      · rwa [min_eq_left h]
      · rw [min_eq_right h]; exact (F.Rm.monotoneOn hs ht₀ h).trans h0
    obtain ⟨t', ht', rfl⟩ := intermediate_value_Icc h1 (F.Rc.mono fun x hx => h2.trans_le hx.1) ⟨h3, hu⟩
    rw [← F.read (h2.trans_le ht'.1)] at he
    have h4 := F.tip_mem t'
    rw [N79_1Foe2.clD, mem_closedBall_zero_iff] at h4
    rcases h4.lt_or_eq with h5 | h5
    · have h6 := OnePoint.coe_injective (F.ext1.1.2.2.1.injOn (mem_image_of_mem pt (rot_mem (a := a) hy))
        (mem_image_of_mem pt (rot_mem (a := a) (mem_ball_zero_iff.2 h5))) he)
      exact hoff t' ht'.2 (mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [ncis]; exact one_ne_zero)) h6)
    · exact F.circle_not h5 (he ▸ F.ext1.1.2.2.1.mapsTo (mem_image_of_mem pt (rot_mem hy)))

theorem ext_s (s : ℝ≥0) : Extended (cmp e₁ a W s) disc (cmp e₁ a W s '' disc) := by
  have hc := F.gen s
  have hne : cis a ≠ 0 := norm_ne_zero_iff.1 (by rw [ncis]; exact one_ne_zero)
  refine ext_cmp F.ext1 (h := fun z => cis a * radialInv W s z) (continuousOn_const.mul hc.1) (hc.2.1.const_mul _)
    (fun z hz w hw he => hc.2.2.1.injOn hz hw (mul_left_cancel₀ hne he)) (fun z hz => rot_mem (F.maps s hz).2.1) ?_
  have h1 := (Homeomorph.mulLeft₀ (cis a) hne).isOpenMap _ (RadGen.isOpen_radialDomain (RadSew.contW F.cont s))
  rw [← hc.2.2.1.image_eq, image_image] at h1
  exact h1

theorem sub1 (s : ℝ≥0) : cmp e₁ a W s '' disc ⊆ e₁.domain 1 := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact F.ext1.1.2.2.1.mapsTo (mem_image_of_mem pt (rot_mem (F.maps s hz).2.1))

theorem zero_not (s : ℝ≥0) : pt 0 ∉ cmp e₁ a W s '' disc := fun h =>
  connectedComponentIn_subset _ _ (F.sub1 s h) (mem_image_of_mem pt (mem_insert _ _))

theorem sub2 {s : ℝ≥0} (hs : 0 < s) {q : ℝ} (hq : q ≤ R s) : cmp e₁ a W s '' disc ⊆ e₂.domain q := by
  have hE := F.ext_s s
  refine hE.1.2.1.2.isPreconnected.subset_connectedComponentIn ⟨pt 0, mem_image_of_mem pt (mem_ball_self one_pos), ?_⟩ ?_
  · show e₁.inv 1 (pt (cis a * radialInv W s 0)) = pole
    rw [radialInv_zero (RadSew.contW F.cont s), mul_zero]
    exact (N24_5Ray.atTip_of_generated F.g1 1).1.2.1
  · rintro x hx ⟨y, hy, rfl⟩
    rcases hy with rfl | ⟨u, hu, rfl⟩
    · exact F.zero_not s hx
    · obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hx
      exact F.before hs (hu.trans hq) hz he

end Fit

end IGBlueprint.Lib.N79_1Fot
