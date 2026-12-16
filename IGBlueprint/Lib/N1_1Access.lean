import IGBlueprint.Lib.N1_1First
import IGBlueprint.Lib.N1_1Curve
import IGBlueprint.Lib.N17_2Chart
import InteractingSLE.Spec.Supplement.S7ArcUnion
import InteractingSLE.Foundations.Topology.Jordan.Complex
import QuantumZipper.Proofs.Complex.BasicsReflection

/-!
# Node 1.1: no double access to the target (IG.tex 161-186)

`noDoubleAccess : NoDoubleAccess`. Let `a` be a path from `0` that reaches `∞` only at its end,
`U` a component of `half \ a.trace` and `f` a chord chart of `U` with `f 0 = f ∞ = ∞`.
1. The image `J` of the closed imaginary axis is a Jordan curve through `∞`. In the chart
   `p ↦ 1/(p + i)` it is the union of two arcs, so Leo's Jordan curve theorem applies.
2. The images of the two quadrants lie in different components of the complement of `J`: one
   component would otherwise miss `U`, but `J \ {∞} ⊆ U` lies in its frontier.
3. The boundary values of `f` on `ℝ` lie in `{∞} ∪ ℝ ∪ a.run '' [0,1)`. This set minus `∞` is
   connected and misses `J`, so it lies in one component, and the half-axis of the other quadrant
   is sent to `∞`.
4. Then `1/f` vanishes on a real interval, so it vanishes identically by Schwarz reflection
   (QuantumZipper `eqOn_const_of_eq_const_on_Ioo`), which is impossible.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N1_1

open IGBlueprint

/-! ### Points of the half plane on the sphere -/

theorem continuous_pt : Continuous pt := OnePoint.continuous_coe

theorem pt_mem_half_iff {z : ℂ} : pt z ∈ half ↔ 0 < z.im := by
  constructor
  · rintro ⟨w, hw, hwz⟩
    have : w = z := OnePoint.coe_injective hwz
    subst this
    exact hw
  · intro h
    exact ⟨z, h, rfl⟩

theorem pole_not_mem_half : pole ∉ half := by
  rintro ⟨w, -, hw⟩
  exact OnePoint.coe_ne_infty w hw

theorem isOpen_half : IsOpen half :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H

theorem pt_mem_cl {z : ℂ} (h : 0 ≤ z.im) : pt z ∈ closure half := by
  have hind : Topology.IsInducing ((↑) : ℂ → OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isInducing
  have hz : z ∈ closure QuantumZipper.H := by
    rw [show closure QuantumZipper.H = QuantumZipper.Hbar from Complex.closure_setOfPred_lt_im 0]
    exact h
  rw [hind.closure_eq_preimage_closure_image] at hz
  exact hz

theorem mem_cl_cases {p : Sph} (hp : p ∈ closure half) :
    p = pole ∨ ∃ z : ℂ, 0 ≤ z.im ∧ p = pt z := by
  induction p using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe z => exact Or.inr ⟨z, mem_closure_half hp, rfl⟩

theorem re_xt (x t : ℝ) : ((x : ℂ) + (t : ℂ) * I).re = x := by simp
theorem im_xt (x t : ℝ) : ((x : ℂ) + (t : ℂ) * I).im = t := by simp

theorem tendsto_up' (x : ℝ) :
    Tendsto (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) (𝓝[>] 0) (𝓝[QuantumZipper.Hbar] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) (𝓝 0)
        (𝓝 ((x : ℂ) + ((0 : ℝ) : ℂ) * I)) :=
      (continuous_const.add (continuous_ofReal.mul continuous_const)).tendsto 0
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    show (0 : ℝ) ≤ ((x : ℂ) + (t : ℂ) * I).im
    rw [im_xt]
    exact le_of_lt (mem_Ioi.1 ht)

theorem tendsto_pt_within (z : ℂ) :
    Tendsto pt (𝓝[QuantumZipper.Hbar] z) (𝓝[closure half] (pt z)) :=
  tendsto_nhdsWithin_iff.2 ⟨(continuous_pt.tendsto z).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun w hw => pt_mem_cl hw⟩

theorem tendsto_up (x : ℝ) :
    Tendsto (fun t : ℝ => pt ((x : ℂ) + (t : ℂ) * I)) (𝓝[>] 0) (𝓝[closure half] (pt x)) :=
  (tendsto_pt_within (x : ℂ)).comp (tendsto_up' x)

theorem tendsto_pole_of_norm {α : Type*} {l : Filter α} {g : α → ℂ}
    (h : Tendsto (fun x => ‖g x‖) l atTop) : Tendsto (fun x => pt (g x)) l (𝓝 pole) := by
  have h1 : Tendsto g l (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_norm_atTop_iff_cobounded.1 h
  have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
  rw [coclosedCompact_eq_cocompact] at h2
  exact h2.comp h1

theorem eventually_far {α : Type*} {l : Filter α} {φ : α → Sph} (h : Tendsto φ l (𝓝 pole))
    (R : ℝ) : ∀ᶠ x in l, ∀ w : ℂ, φ x = pt w → R < ‖w‖ := by
  have hK : ((↑) : ℂ → OnePoint ℂ) '' (Metric.closedBall (0 : ℂ) R)ᶜ ∪ {OnePoint.infty} ∈
      𝓝 (OnePoint.infty : OnePoint ℂ) :=
    OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
  filter_upwards [h hK] with x hx w hw
  have hx' : φ x ∈ ((↑) : ℂ → OnePoint ℂ) '' (Metric.closedBall (0 : ℂ) R)ᶜ ∪
      {OnePoint.infty} := hx
  rw [hw] at hx'
  rcases hx' with ⟨v, hv, hvw⟩ | hx'
  · have : v = w := OnePoint.coe_injective hvw
    subst this
    simpa using hv
  · exact absurd (mem_singleton_iff.1 hx') (OnePoint.coe_ne_infty w)

/-! ### The chart `p ↦ 1/(p + i)` -/

/-- Sends `∞` to `0` and is a homeomorphism from the closed half plane into `ℂ`. -/
def psi (p : Sph) : ℂ := OnePoint.elim p 0 (fun w => (w + I)⁻¹)

theorem psi_pole : psi pole = 0 := rfl
theorem psi_pt (w : ℂ) : psi (pt w) = (w + I)⁻¹ := rfl

theorem add_I_ne {w : ℂ} (h : 0 ≤ w.im) : w + I ≠ 0 := by
  intro h0
  have := congrArg Complex.im h0
  simp at this
  linarith

theorem psi_injOn : InjOn psi (closure half) := by
  intro p hp q hq hpq
  rcases mem_cl_cases hp with rfl | ⟨z, hz, rfl⟩ <;>
    rcases mem_cl_cases hq with rfl | ⟨w, hw, rfl⟩
  · rfl
  · rw [psi_pole, psi_pt] at hpq
    exact absurd hpq.symm (inv_ne_zero (add_I_ne hw))
  · rw [psi_pole, psi_pt] at hpq
    exact absurd hpq (inv_ne_zero (add_I_ne hz))
  · rw [psi_pt, psi_pt, inv_inj, add_left_inj] at hpq
    rw [hpq]

theorem psi_continuousAt {p : Sph} (hp : p ∈ closure half) : ContinuousAt psi p := by
  rcases mem_cl_cases hp with rfl | ⟨z, hz, rfl⟩
  · show ContinuousAt psi (OnePoint.infty : OnePoint ℂ)
    rw [OnePoint.continuousAt_infty']
    have h1 : Tendsto (fun w : ℂ => ‖w + I‖) (Bornology.cobounded ℂ) atTop := by
      refine tendsto_atTop_mono (fun w => ?_)
        (tendsto_atTop_add_const_right _ (-1) tendsto_norm_cobounded_atTop)
      have h := norm_sub_norm_le w (-I)
      simp only [norm_neg, Complex.norm_I, sub_neg_eq_add] at h
      linarith
    have h2 : Tendsto (fun w : ℂ => (w + I)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
      tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 h1)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact h2
  · show ContinuousAt psi ((z : OnePoint ℂ))
    rw [OnePoint.continuousAt_coe]
    have : psi ∘ ((↑) : ℂ → OnePoint ℂ) = fun w => (w + I)⁻¹ := rfl
    rw [this]
    exact (continuousAt_id.add continuousAt_const).inv₀ (add_I_ne hz)

/-! ### The second half of the axis -/

/-- `t ↦ i/t`, with `0 ↦ ∞`. -/
def q2 (t : ℝ) : Sph := if t = 0 then pole else pt (((t⁻¹ : ℝ) : ℂ) * I)

theorem q2_ne {t : ℝ} (ht : t ≠ 0) : q2 t = pt (((t⁻¹ : ℝ) : ℂ) * I) := by
  simp [q2, ht]

theorem q2_zero : q2 0 = pole := by simp [q2]

theorem p1_half {s : ℝ} (hs : 0 < s) : pt ((s : ℂ) * I) ∈ half :=
  pt_mem_half_iff.2 (by simpa using hs)

theorem q2_half {t : ℝ} (ht : 0 < t) : q2 t ∈ half := by
  rw [q2_ne ht.ne']
  exact p1_half (inv_pos.2 ht)

theorem q2_mem_cl {t : ℝ} (ht : 0 ≤ t) : q2 t ∈ closure half := by
  rcases ht.lt_or_eq with h | h
  · exact subset_closure (q2_half h)
  · rw [← h, q2_zero]
    exact N17_2Chart.pole_mem

theorem continuousAt_q2_ne {s : ℝ} (hs : s ≠ 0) : ContinuousAt q2 s := by
  have heq : q2 =ᶠ[𝓝 s] fun r => pt (((r⁻¹ : ℝ) : ℂ) * I) := by
    filter_upwards [isOpen_ne.mem_nhds hs] with r hr
    exact q2_ne hr
  have h1 : ContinuousAt (fun r : ℝ => r⁻¹) s := continuousAt_inv₀ hs
  have h2 : ContinuousAt (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) * I) s :=
    (continuous_ofReal.continuousAt.comp h1).mul continuousAt_const
  exact (continuous_pt.continuousAt.comp h2).congr heq.symm

theorem continuousAt_q2_zero : ContinuousAt q2 0 := by
  have h1 : Tendsto (fun r : ℝ => pt (((r⁻¹ : ℝ) : ℂ) * I)) (𝓝[≠] 0) (𝓝 pole) := by
    refine tendsto_pole_of_norm ?_
    have : (fun r : ℝ => ‖(((r⁻¹ : ℝ) : ℂ) * I)‖) = fun r : ℝ => ‖r⁻¹‖ := by
      funext r
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    rw [this]
    exact tendsto_norm_inv_nhdsNE_zero_atTop
  have h2 : Tendsto q2 (𝓝[≠] 0) (𝓝 pole) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (q2_ne hr).symm
  rw [ContinuousAt, ← nhdsNE_sup_pure (0 : ℝ), q2_zero]
  refine tendsto_sup.2 ⟨h2, ?_⟩
  rw [← q2_zero]
  exact tendsto_pure_nhds q2 0

theorem continuousOn_q2 : ContinuousOn q2 (Icc 0 1) := by
  intro s hs
  rcases hs.1.lt_or_eq with h | h
  · exact (continuousAt_q2_ne h.ne').continuousWithinAt
  · rw [← h]
    exact continuousAt_q2_zero.continuousWithinAt

/-! ### The data of a double access -/

/-- A first-visit path, a component of the complement of its trace and a chord chart sending
both `0` and `∞` to `∞`. -/
structure Setup (a : Curve) (U : Region) (f : SphereMap) : Prop where
  hs : a.start = pt 0
  hfin : a.finish = pole
  htr : a.trace ⊆ closure half
  hrep : ∀ u : unitInterval, (u : ℝ) < 1 → a.rep u ≠ pole
  hcomp : IsComp (half \ a.trace) U
  hUo : IsOpen U
  hbij : BijOn f half U
  hdiff : ∀ z, pt z ∈ half → f (pt z) ≠ pole → DifferentiableAt ℂ (localCoord f) z
  hcont : ContinuousOn f (closure half)
  h0 : f (pt 0) = pole
  hinf : f pole = pole

variable {a : Curve} {U : Region} {f : SphereMap}

theorem Setup.sub (hS : Setup a U f) : U ⊆ half \ a.trace := by
  obtain ⟨z₀, -, hz⟩ := hS.hcomp
  rw [hz]
  exact connectedComponentIn_subset _ _

theorem Setup.Uh (hS : Setup a U f) : U ⊆ half := fun _ hp => (hS.sub hp).1

theorem Setup.Ut (hS : Setup a U f) {p : Sph} (hp : p ∈ U) : p ∉ a.trace := (hS.sub hp).2

theorem Setup.maps (hS : Setup a U f) : MapsTo f (closure half) (closure half) := by
  intro p hp
  have := hS.hcont.image_closure (mem_image_of_mem f hp)
  rw [hS.hbij.image_eq] at this
  exact closure_mono hS.Uh this

theorem run_ne_pole (hS : Setup a U f) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) : a.run u ≠ pole := by
  have hmem : u ∈ unitInterval := ⟨hu.1, hu.2.le⟩
  have : a.run u = a.rep ⟨u, hmem⟩ := by rw [Curve.run, dif_pos hmem]
  rw [this]
  exact hS.hrep ⟨u, hmem⟩ hu.2

theorem f_pt (hS : Setup a U f) {z : ℂ} (hz : 0 < z.im) :
    f (pt z) = pt (localCoord f z) ∧ 0 < (localCoord f z).im := by
  have hm : f (pt z) ∈ half := hS.Uh (hS.hbij.mapsTo (pt_mem_half_iff.2 hz))
  obtain ⟨w, hw, hwe⟩ := hm
  have hF : localCoord f z = w := by
    show value (f (pt z)) = w
    rw [← hwe]
    rfl
  rw [hF, ← hwe]
  exact ⟨rfl, hw⟩

theorem F_injOn (hS : Setup a U f) : InjOn (localCoord f) QuantumZipper.H := by
  intro z hz w hw h
  have h1 := (f_pt hS hz).1
  have h2 := (f_pt hS hw).1
  have h3 : f (pt z) = f (pt w) := by rw [h1, h2, h]
  have := hS.hbij.injOn (pt_mem_half_iff.2 hz) (pt_mem_half_iff.2 hw) h3
  exact OnePoint.coe_injective this

theorem F_ne_zero (hS : Setup a U f) {z : ℂ} (hz : 0 < z.im) : localCoord f z ≠ 0 := by
  intro h0
  have := (f_pt hS hz).2
  rw [h0] at this
  simp at this

theorem F_diffOn (hS : Setup a U f) : DifferentiableOn ℂ (localCoord f) QuantumZipper.H := by
  intro z hz
  have hp : pt z ∈ half := pt_mem_half_iff.2 hz
  have hne : f (pt z) ≠ pole := fun h =>
    pole_not_mem_half (by rw [← h]; exact hS.Uh (hS.hbij.mapsTo hp))
  exact (hS.hdiff z hp hne).differentiableWithinAt

theorem F_isOpen (hS : Setup a U f) {s : Set ℂ} (hs : s ⊆ QuantumZipper.H) (ho : IsOpen s) :
    IsOpen (localCoord f '' s) := by
  have hA := (F_diffOn hS).analyticOnNhd QuantumZipper.isOpen_H
  have hconn : IsPreconnected QuantumZipper.H := (convex_halfSpace_im_gt 0).isPreconnected
  rcases hA.is_constant_or_isOpen hconn with ⟨c, hc⟩ | hopen
  · exfalso
    have h1 : (I : ℂ) ∈ QuantumZipper.H := by show (0 : ℝ) < I.im; simp
    have h2 : (2 * I : ℂ) ∈ QuantumZipper.H := by show (0 : ℝ) < (2 * I).im; simp
    have := F_injOn hS h1 h2 ((hc I h1).trans (hc _ h2).symm)
    have := congrArg Complex.im this
    simp at this
  · exact hopen s hs ho

theorem im_gt_of_mem_ball {v w : ℂ} {r : ℝ} (h : v ∈ Metric.ball w r) : w.im - r < v.im := by
  have h1 : |(v - w).im| ≤ ‖v - w‖ := Complex.abs_im_le_norm _
  rw [Metric.mem_ball, dist_eq_norm] at h
  rw [Complex.sub_im] at h1
  have := (abs_lt.1 (lt_of_le_of_lt h1 h)).1
  linarith

/-- Boundary values on `ℝ` are not in `U` (open mapping). -/
theorem not_mem_U (hS : Setup a U f) (x : ℝ) : f (pt x) ∉ U := by
  intro hx
  obtain ⟨p, hp, hpx⟩ := hS.hbij.surjOn hx
  obtain ⟨w, hw, rfl⟩ := hp
  have hw' : 0 < w.im := hw
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = w.im / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  have hball : Metric.ball w r ⊆ QuantumZipper.H := by
    intro q hq
    show 0 < q.im
    have := im_gt_of_mem_ball hq
    linarith
  have hopen : IsOpen (pt '' (localCoord f '' Metric.ball w r)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (F_isOpen hS hball Metric.isOpen_ball)
  have hmem : f (pt x) ∈ pt '' (localCoord f '' Metric.ball w r) := by
    rw [← hpx, (f_pt hS hw').1]
    exact ⟨_, ⟨w, Metric.mem_ball_self hr0, rfl⟩, rfl⟩
  have ht : Tendsto (fun t : ℝ => f (pt ((x : ℂ) + (t : ℂ) * I))) (𝓝[>] 0) (𝓝 (f (pt x))) :=
    (hS.hcont (pt x) (pt_mem_cl (by simp))).tendsto.comp (tendsto_up x)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      f (pt ((x : ℂ) + (t : ℂ) * I)) ∈ pt '' (localCoord f '' Metric.ball w r) :=
    ht (hopen.mem_nhds hmem)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r := nhdsWithin_le_nhds (Iio_mem_nhds hr0)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨t, ⟨_, ⟨v, hv, rfl⟩, hq⟩, htr, htpos⟩ := (hev.and (hsmall.and hpos)).exists
  have htpos' : 0 < t := htpos
  have hz : 0 < ((x : ℂ) + (t : ℂ) * I).im := by rw [im_xt]; exact htpos'
  rw [(f_pt hS hz).1] at hq
  have h2 : localCoord f v = localCoord f ((x : ℂ) + (t : ℂ) * I) := OnePoint.coe_injective hq
  have h3 := F_injOn hS (hball hv) hz h2
  have h4 : v.im = t := by rw [h3, im_xt]
  have h5 := im_gt_of_mem_ball hv
  linarith

/-- Boundary values on `ℝ`: `∞`, a real point, or a point of the path before its end. -/
theorem bdry_cases (hS : Setup a U f) (x : ℝ) :
    f (pt x) = pole ∨ (∃ y : ℝ, f (pt x) = pt y) ∨ f (pt x) ∈ a.run '' Ico 0 1 := by
  have hcl : f (pt x) ∈ closure U := by
    have ht : Tendsto (fun t : ℝ => f (pt ((x : ℂ) + (t : ℂ) * I))) (𝓝[>] 0) (𝓝 (f (pt x))) :=
      (hS.hcont (pt x) (pt_mem_cl (by simp))).tendsto.comp (tendsto_up x)
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hS.hbij.mapsTo (pt_mem_half_iff.2 (by rw [im_xt]; exact mem_Ioi.1 ht))
  rcases mem_cl_cases (closure_mono hS.Uh hcl) with h | ⟨w, hw, hwe⟩
  · exact Or.inl h
  rcases hw.lt_or_eq with hw | hw
  · right; right
    by_cases hwt : pt w ∈ a.trace
    · obtain ⟨u, hu, hue⟩ := hwt
      rcases hu.2.lt_or_eq with hu1 | hu1
      · exact ⟨u, ⟨hu.1, hu1⟩, hue.trans hwe.symm⟩
      · exfalso
        rw [hu1] at hue
        have h1 : a.run 1 = pole := hS.hfin
        rw [h1] at hue
        exact OnePoint.coe_ne_infty w hue.symm
    · exfalso
      apply not_mem_U hS x
      rw [hwe]
      have hA : IsOpen (half \ a.trace) :=
        isOpen_half.sdiff (isCompact_Icc.image (N17_2Window.continuous_run a)).isClosed
      have hwA : pt w ∈ half \ a.trace := ⟨pt_mem_half_iff.2 hw, hwt⟩
      have hpre : IsOpen (pt ⁻¹' (half \ a.trace)) := hA.preimage continuous_pt
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hpre w hwA
      have hBo : IsOpen (pt '' Metric.ball w ε) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
      have hBw : pt w ∈ pt '' Metric.ball w ε := ⟨w, Metric.mem_ball_self hε, rfl⟩
      have hcl' : pt w ∈ closure U := hwe ▸ hcl
      obtain ⟨q, hqB, hqU⟩ := mem_closure_iff.1 hcl' _ hBo hBw
      have hBpre : IsPreconnected (pt '' Metric.ball w ε) :=
        (convex_ball w ε).isPreconnected.image _ continuous_pt.continuousOn
      have hBsub : pt '' Metric.ball w ε ⊆ half \ a.trace := by
        rintro _ ⟨v, hv, rfl⟩
        exact hball hv
      obtain ⟨z₀, -, hz⟩ := hS.hcomp
      rw [hz] at hqU ⊢
      rw [connectedComponentIn_eq hqU]
      exact hBpre.subset_connectedComponentIn hqB hBsub hBw
  · right; left
    refine ⟨w.re, hwe.trans ?_⟩
    congr 1
    exact Complex.ext (by simp) (by simp [← hw])

/-! ### The image of the imaginary axis is a Jordan curve -/

theorem psif_ne_zero (hS : Setup a U f) {p : Sph} (hp : p ∈ half) : psi (f p) ≠ 0 := by
  obtain ⟨w, hw, hwe⟩ := hS.Uh (hS.hbij.mapsTo hp)
  rw [← hwe, psi_pt]
  exact inv_ne_zero (add_I_ne (le_of_lt (hw : 0 < w.im)))

theorem psif_inj (hS : Setup a U f) {p q : Sph} (hp : p ∈ half) (hq : q ∈ half)
    (h : psi (f p) = psi (f q)) : p = q :=
  hS.hbij.injOn hp hq (psi_injOn (subset_closure (hS.Uh (hS.hbij.mapsTo hp)))
    (subset_closure (hS.Uh (hS.hbij.mapsTo hq))) h)

/-- The lower half `[0, i]` of the axis. -/
def arc1 (f : SphereMap) (s : unitInterval) : ℂ := psi (f (pt (((s : ℝ) : ℂ) * I)))

/-- The upper half `[i, ∞]` of the axis. -/
def arc2 (f : SphereMap) (s : unitInterval) : ℂ := psi (f (q2 s))

/-- The curve `J`. -/
def Jf (f : SphereMap) : Set ℂ := range (arc1 f) ∪ range (arc2 f)

/-- The field in the chart. -/
def Gf (f : SphereMap) (z : ℂ) : ℂ := psi (f (pt z))

theorem arc1_of_zero (hS : Setup a U f) {s : unitInterval} (hs : (s : ℝ) = 0) : arc1 f s = 0 := by
  show psi (f (pt (((s : ℝ) : ℂ) * I))) = 0
  rw [hs, Complex.ofReal_zero, zero_mul, hS.h0]
  rfl

theorem arc2_of_zero (hS : Setup a U f) {t : unitInterval} (ht : (t : ℝ) = 0) : arc2 f t = 0 := by
  show psi (f (q2 t)) = 0
  rw [ht, q2_zero, hS.hinf]
  rfl

theorem arc1_one : arc1 f 1 = psi (f (pt I)) := by simp [arc1]

theorem arc2_one : arc2 f 1 = psi (f (pt I)) := by simp [arc2, q2]

theorem arc1_pos (hS : Setup a U f) {s : unitInterval} (hs : 0 < (s : ℝ)) : arc1 f s ≠ 0 :=
  psif_ne_zero hS (p1_half hs)

theorem arc2_pos (hS : Setup a U f) {t : unitInterval} (ht : 0 < (t : ℝ)) : arc2 f t ≠ 0 :=
  psif_ne_zero hS (q2_half ht)

theorem continuous_arc1 (hS : Setup a U f) : Continuous (arc1 f) := by
  have hp : Continuous (fun s : unitInterval => pt (((s : ℝ) : ℂ) * I)) :=
    continuous_pt.comp (by fun_prop)
  have hpm : ∀ s : unitInterval, pt (((s : ℝ) : ℂ) * I) ∈ closure half := fun s =>
    pt_mem_cl (by simpa using s.2.1)
  have hfp : Continuous (fun s : unitInterval => f (pt (((s : ℝ) : ℂ) * I))) :=
    hS.hcont.comp_continuous hp hpm
  exact continuous_iff_continuousAt.2 fun s =>
    (psi_continuousAt (hS.maps (hpm s))).comp
      (f := fun s : unitInterval => f (pt (((s : ℝ) : ℂ) * I))) hfp.continuousAt

theorem continuous_arc2 (hS : Setup a U f) : Continuous (arc2 f) := by
  have hq : Continuous (fun s : unitInterval => q2 s) :=
    continuousOn_q2.comp_continuous continuous_subtype_val (fun s => s.2)
  have hqm : ∀ s : unitInterval, q2 s ∈ closure half := fun s => q2_mem_cl s.2.1
  have hfq : Continuous (fun s : unitInterval => f (q2 s)) := hS.hcont.comp_continuous hq hqm
  exact continuous_iff_continuousAt.2 fun s =>
    (psi_continuousAt (hS.maps (hqm s))).comp
      (f := fun s : unitInterval => f (q2 s)) hfq.continuousAt

theorem arc1_inj (hS : Setup a U f) : Function.Injective (arc1 f) := by
  intro s t hst
  rcases (s.2.1 : (0 : ℝ) ≤ s).lt_or_eq with hs | hs <;>
    rcases (t.2.1 : (0 : ℝ) ≤ t).lt_or_eq with ht | ht
  · have h := psif_inj hS (p1_half hs) (p1_half ht) hst
    have h2 := congrArg Complex.im (OnePoint.coe_injective h)
    exact Subtype.ext (by simpa using h2)
  · exact absurd (hst.trans (arc1_of_zero hS ht.symm)) (arc1_pos hS hs)
  · exact absurd (hst.symm.trans (arc1_of_zero hS hs.symm)) (arc1_pos hS ht)
  · exact Subtype.ext (hs.symm.trans ht)

theorem arc2_inj (hS : Setup a U f) : Function.Injective (arc2 f) := by
  intro s t hst
  rcases (s.2.1 : (0 : ℝ) ≤ s).lt_or_eq with hs | hs <;>
    rcases (t.2.1 : (0 : ℝ) ≤ t).lt_or_eq with ht | ht
  · have h := psif_inj hS (q2_half hs) (q2_half ht) hst
    rw [q2_ne hs.ne', q2_ne ht.ne'] at h
    have h2 := congrArg Complex.im (OnePoint.coe_injective h)
    exact Subtype.ext (inv_injective (by simpa using h2))
  · exact absurd (hst.trans (arc2_of_zero hS ht.symm)) (arc2_pos hS hs)
  · exact absurd (hst.symm.trans (arc2_of_zero hS hs.symm)) (arc2_pos hS ht)
  · exact Subtype.ext (hs.symm.trans ht)

theorem inter_eq (hS : Setup a U f) : range (arc1 f) ∩ range (arc2 f) = {arc1 f 0, arc1 f 1} := by
  ext ζ
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    rcases (s.2.1 : (0 : ℝ) ≤ s).lt_or_eq with hs | hs
    · rcases (t.2.1 : (0 : ℝ) ≤ t).lt_or_eq with ht0 | ht0
      · have h := psif_inj hS (q2_half ht0) (p1_half hs) ht
        rw [q2_ne ht0.ne'] at h
        have h2 := congrArg Complex.im (OnePoint.coe_injective h)
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero] at h2
        have h3 : 1 ≤ (t : ℝ)⁻¹ := (one_le_inv₀ ht0).2 t.2.2
        have hs1 : (s : ℝ) = 1 := by linarith [s.2.2]
        have : s = 1 := Subtype.ext hs1
        rw [this]
        simp
      · exact absurd (ht.symm.trans (arc2_of_zero hS ht0.symm)) (arc1_pos hS hs)
    · have : s = 0 := Subtype.ext hs.symm
      rw [this]
      simp
  · intro hζ
    simp only [mem_insert_iff, mem_singleton_iff] at hζ
    rcases hζ with rfl | rfl
    · exact ⟨⟨0, rfl⟩, ⟨0, (arc2_of_zero hS rfl).trans (arc1_of_zero hS rfl).symm⟩⟩
    · exact ⟨⟨1, rfl⟩, ⟨1, arc2_one.trans arc1_one.symm⟩⟩

theorem jordan_J (hS : Setup a U f) : LQGMetric.JordanMap.IsJordanCurve (Jf f) :=
  InteractingSLE.Supp7.ArcUnion.jordanCurve_union_of_arcs (continuous_arc1 hS) (arc1_inj hS)
    (continuous_arc2 hS) (arc2_inj hS)
    ((arc1_of_zero hS rfl).trans (arc2_of_zero hS rfl).symm) (arc1_one.trans arc2_one.symm)
    (inter_eq hS)

theorem isClosed_J (hS : Setup a U f) : IsClosed (Jf f) :=
  ((isCompact_range (continuous_arc1 hS)).union (isCompact_range (continuous_arc2 hS))).isClosed

/-- Points of `J` are images of `∞` or of points of `U`. -/
theorem J_cases (hS : Setup a U f) {ζ : ℂ} (hζ : ζ ∈ Jf f) :
    ∃ v, ζ = psi v ∧ (v = pole ∨ v ∈ U) := by
  rcases hζ with ⟨s, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨f (pt (((s : ℝ) : ℂ) * I)), rfl, ?_⟩
    rcases (s.2.1 : (0 : ℝ) ≤ s).lt_or_eq with hs | hs
    · exact Or.inr (hS.hbij.mapsTo (p1_half hs))
    · left
      rw [← hs, Complex.ofReal_zero, zero_mul, hS.h0]
  · refine ⟨f (q2 t), rfl, ?_⟩
    rcases (t.2.1 : (0 : ℝ) ≤ t).lt_or_eq with ht | ht
    · exact Or.inr (hS.hbij.mapsTo (q2_half ht))
    · left
      rw [← ht, q2_zero, hS.hinf]

/-- `G z ∈ J` forces `z` onto the axis. -/
theorem mem_J_re (hS : Setup a U f) {z : ℂ} (hz : 0 < z.im) (hJ : Gf f z ∈ Jf f) : z.re = 0 := by
  have hzh : pt z ∈ half := pt_mem_half_iff.2 hz
  rcases hJ with ⟨s, hs⟩ | ⟨t, ht⟩
  · rcases (s.2.1 : (0 : ℝ) ≤ s).lt_or_eq with hs0 | hs0
    · have h1 := psif_inj hS (p1_half hs0) hzh hs
      have h2 : ((s : ℝ) : ℂ) * I = z := OnePoint.coe_injective h1
      rw [← h2]
      simp
    · exact absurd (hs.symm.trans (arc1_of_zero hS hs0.symm)) (psif_ne_zero hS hzh)
  · rcases (t.2.1 : (0 : ℝ) ≤ t).lt_or_eq with ht0 | ht0
    · have h1 := psif_inj hS (q2_half ht0) hzh ht
      rw [q2_ne ht0.ne'] at h1
      have h2 : (((t : ℝ)⁻¹ : ℝ) : ℂ) * I = z := OnePoint.coe_injective h1
      rw [← h2]
      simp
    · exact absurd (ht.symm.trans (arc2_of_zero hS ht0.symm)) (psif_ne_zero hS hzh)

/-- The open axis lies in `J`. -/
theorem axis_mem_J {y : ℝ} (hy : 0 < y) : Gf f ((y : ℂ) * I) ∈ Jf f := by
  rcases le_or_gt y 1 with h1 | h1
  · exact Or.inl ⟨⟨y, hy.le, h1⟩, rfl⟩
  · refine Or.inr ⟨⟨y⁻¹, (inv_pos.2 hy).le, inv_le_one_of_one_le₀ h1.le⟩, ?_⟩
    show psi (f (q2 y⁻¹)) = psi (f (pt ((y : ℂ) * I)))
    rw [q2_ne (inv_ne_zero hy.ne'), inv_inv]

theorem continuousOn_Gf (hS : Setup a U f) : ContinuousOn (Gf f) QuantumZipper.Hbar := by
  intro z hz
  have hz' : pt z ∈ closure half := pt_mem_cl hz
  have h1 : ContinuousWithinAt (fun z => f (pt z)) QuantumZipper.Hbar z :=
    (hS.hcont (pt z) hz').comp continuous_pt.continuousWithinAt (fun w hw => pt_mem_cl hw)
  exact (psi_continuousAt (hS.maps hz')).comp_continuousWithinAt (f := fun z => f (pt z)) h1

theorem isOpen_GH (hS : Setup a U f) : IsOpen (Gf f '' QuantumZipper.H) := by
  have heq : Gf f '' QuantumZipper.H =
      {ζ : ℂ | ζ ≠ 0} ∩ (fun ζ => pt (ζ⁻¹ - I)) ⁻¹' U := by
    ext ζ
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hfz, him⟩ := f_pt hS hz
      have hne : localCoord f z + I ≠ 0 := add_I_ne him.le
      refine ⟨?_, ?_⟩
      · show psi (f (pt z)) ≠ 0
        rw [hfz, psi_pt]
        exact inv_ne_zero hne
      · show pt ((psi (f (pt z)))⁻¹ - I) ∈ U
        rw [hfz, psi_pt, inv_inv, add_sub_cancel_right, ← hfz]
        exact hS.hbij.mapsTo (pt_mem_half_iff.2 hz)
    · rintro ⟨hne, hU⟩
      obtain ⟨p, hp, hpe⟩ := hS.hbij.surjOn hU
      obtain ⟨z, hz, rfl⟩ := hp
      refine ⟨z, hz, ?_⟩
      show psi (f (pt z)) = ζ
      rw [hpe, psi_pt, sub_add_cancel, inv_inv]
  rw [heq]
  refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ne hS.hUo
  intro ζ hζ
  have h1 : ContinuousAt (fun x : ℂ => x⁻¹ - I) ζ :=
    (continuousAt_inv₀ hζ).sub continuousAt_const
  exact (continuous_pt.continuousAt.comp h1).continuousWithinAt

/-! ### The two quadrants lie on different sides of `J` -/

/-- The right quadrant. -/
def QR : Set ℂ := {z | 0 < z.re} ∩ {z | 0 < z.im}

/-- The left quadrant. -/
def QL : Set ℂ := {z | z.re < 0} ∩ {z | 0 < z.im}

theorem quad_sub (hS : Setup a U f) {Q : Set ℂ} (hQc : Convex ℝ Q) (hQH : ∀ z ∈ Q, 0 < z.im)
    (hQre : ∀ z ∈ Q, z.re ≠ 0) {z₁ : ℂ} (hz₁ : z₁ ∈ Q) :
    Gf f '' Q ⊆ connectedComponentIn (Jf f)ᶜ (Gf f z₁) := by
  have hsub : Gf f '' Q ⊆ (Jf f)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hJ
    exact hQre z hz (mem_J_re hS (hQH z hz) hJ)
  exact (hQc.isPreconnected.image _ ((continuousOn_Gf hS).mono fun z hz =>
    (le_of_lt (hQH z hz) : (0 : ℝ) ≤ z.im))).subset_connectedComponentIn ⟨z₁, hz₁, rfl⟩ hsub

theorem quadR_sub (hS : Setup a U f) : Gf f '' QR ⊆ connectedComponentIn (Jf f)ᶜ (Gf f (1 + I)) :=
  quad_sub hS ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0))
    (fun z hz => hz.2) (fun z hz => (ne_of_lt hz.1).symm) ⟨by simp, by simp⟩

theorem quadL_sub (hS : Setup a U f) :
    Gf f '' QL ⊆ connectedComponentIn (Jf f)ᶜ (Gf f (-1 + I)) :=
  quad_sub hS ((convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_gt 0))
    (fun z hz => hz.2) (fun z hz => ne_of_lt hz.1) ⟨by simp, by simp⟩

/-- Both quadrants cannot lie on one side: the other side would miss `U`. -/
theorem false_of_one_side (hS : Setup a U f) {C C' : Set ℂ} (hdisj : Disjoint C C')
    (hJC' : Jf f ⊆ closure C') (hC' : C' ⊆ (Jf f)ᶜ) (hR : Gf f '' QR ⊆ C)
    (hL : Gf f '' QL ⊆ C) : False := by
  have hax : Gf f (((1 : ℝ) : ℂ) * I) ∈ Jf f := axis_mem_J one_pos
  have hH : ((1 : ℝ) : ℂ) * I ∈ QuantumZipper.H := by show (0 : ℝ) < _; simp
  obtain ⟨_, ⟨z, hz, rfl⟩, hζ⟩ := mem_closure_iff.1 (hJC' hax) _ (isOpen_GH hS) ⟨_, hH, rfl⟩
  have hzim : 0 < z.im := hz
  rcases lt_trichotomy z.re 0 with h | h | h
  · exact Set.disjoint_left.1 hdisj (hL ⟨z, ⟨h, hzim⟩, rfl⟩) hζ
  · apply hC' hζ
    have : z = ((z.im : ℝ) : ℂ) * I := Complex.ext (by simp [h]) (by simp)
    rw [this]
    exact axis_mem_J hzim
  · exact Set.disjoint_left.1 hdisj (hR ⟨z, ⟨h, hzim⟩, rfl⟩) hζ

/-! ### The boundary values on one half-axis are `∞` -/

/-- The real line and the path before its end. -/
def S0 (a : Curve) : Set Sph := range (fun y : ℝ => pt y) ∪ a.run '' Ico 0 1

theorem S0_cl (hS : Setup a U f) : S0 a ⊆ closure half := by
  rintro p (⟨y, rfl⟩ | ⟨u, hu, rfl⟩)
  · exact pt_mem_cl (by simp)
  · exact hS.htr ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩

theorem S_sub (hS : Setup a U f) : psi '' S0 a ⊆ (Jf f)ᶜ := by
  rintro _ ⟨p, hp, rfl⟩ hJ
  obtain ⟨v, hv, hvc⟩ := J_cases hS hJ
  have hvcl : v ∈ closure half := by
    rcases hvc with rfl | hvU
    · exact N17_2Chart.pole_mem
    · exact subset_closure (hS.Uh hvU)
  have hpv := psi_injOn (S0_cl hS hp) hvcl hv
  rcases hvc with rfl | hvU
  · rcases hp with ⟨y, rfl⟩ | ⟨u, hu, rfl⟩
    · exact OnePoint.coe_ne_infty (y : ℂ) hpv
    · exact run_ne_pole hS hu hpv
  · rw [← hpv] at hvU
    rcases hp with ⟨y, rfl⟩ | ⟨u, hu, rfl⟩
    · have := pt_mem_half_iff.1 (hS.Uh hvU)
      simp at this
    · exact hS.Ut hvU ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩

theorem S_pre (hS : Setup a U f) : IsPreconnected (psi '' S0 a) := by
  have h1 : IsPreconnected (range (fun y : ℝ => pt y)) :=
    isPreconnected_range (continuous_pt.comp continuous_ofReal)
  have h2 : IsPreconnected (a.run '' Ico 0 1) :=
    isPreconnected_Ico.image _ (N17_2Window.continuous_run a).continuousOn
  have h0 : pt 0 ∈ a.run '' Ico 0 1 := ⟨0, ⟨le_refl _, zero_lt_one⟩, hS.hs⟩
  have hU := IsPreconnected.union (pt 0) (⟨0, by simp⟩ : pt 0 ∈ range (fun y : ℝ => pt y)) h0 h1 h2
  exact hU.image psi (fun p hp => (psi_continuousAt (S0_cl hS hp)).continuousWithinAt)

theorem pole_of_sep (hS : Setup a U f) {W W' : Set ℂ} (hWo : IsOpen W) (hdisj : Disjoint W W')
    (hSW : psi '' S0 a ⊆ W) (x : ℝ)
    (hQ : ∀ t : ℝ, 0 < t → Gf f ((x : ℂ) + (t : ℂ) * I) ∈ W') : f (pt x) = pole := by
  by_contra hne
  have hval : psi (f (pt x)) ∈ psi '' S0 a := by
    rcases bdry_cases hS x with h | ⟨y, hy⟩ | hy
    · exact absurd h hne
    · exact ⟨_, Or.inl ⟨y, hy.symm⟩, rfl⟩
    · exact ⟨_, Or.inr hy, rfl⟩
  have hlim : Tendsto (fun t : ℝ => Gf f ((x : ℂ) + (t : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (Gf f (x : ℂ))) := by
    have hc := continuousOn_Gf hS (x : ℂ) (by show (0 : ℝ) ≤ (x : ℂ).im; simp)
    exact hc.tendsto.comp (tendsto_up' x)
  have hcl : Gf f (x : ℂ) ∈ closure W' := by
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hQ t ht
  exact Set.disjoint_left.1 (hdisj.closure_right hWo) (hSW hval) hcl

/-! ### Schwarz reflection -/

theorem false_of_pole_on_Ioo (hS : Setup a U f) {a' b : ℝ} (hab : a' < b)
    (h : ∀ x ∈ Ioo a' b, f (pt x) = pole) : False := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a' + b) / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (b - a') / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  set g : ℂ → ℂ := fun z => if 0 < z.im then (localCoord f z)⁻¹ else 0 with hg
  have hgd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z := by
    intro z hz
    have heq : g =ᶠ[𝓝 z] fun w => (localCoord f w)⁻¹ := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
      simp only [hg, if_pos (show 0 < w.im from hw)]
    have hdz : DifferentiableAt ℂ (fun w => (localCoord f w)⁻¹) z :=
      ((F_diffOn hS z hz).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).inv
        (F_ne_zero hS hz)
    exact hdz.congr_of_eventuallyEq heq
  have hd : DifferentiableOn ℂ g (QuantumZipper.H ∩ Metric.ball (c : ℂ) r) :=
    fun z hz => (hgd z hz.1).differentiableWithinAt
  have hcont : ContinuousOn g (QuantumZipper.Hbar ∩ Metric.ball (c : ℂ) r) := by
    intro z hz
    rcases (show (0 : ℝ) ≤ z.im from hz.1).lt_or_eq with hzH | hz0
    · exact (hgd z hzH).continuousAt.continuousWithinAt
    · have hzre : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← hz0])
      have hx : z.re ∈ Ioo a' b := by
        have h1 := Complex.abs_re_le_norm (z - (c : ℂ))
        have h2 := hz.2
        rw [Metric.mem_ball, dist_eq_norm] at h2
        rw [Complex.sub_re, Complex.ofReal_re] at h1
        have h3 := abs_lt.1 (lt_of_le_of_lt h1 h2)
        constructor <;> linarith [h3.1, h3.2]
      have hpole : f (pt z) = pole := by rw [hzre]; exact h _ hx
      have hgz : g z = 0 := by
        simp only [hg, if_neg (show ¬ (0 < z.im) by rw [← hz0]; exact lt_irrefl 0)]
      have ht := ((hS.hcont (pt z) (pt_mem_cl hz.1)).comp continuous_pt.continuousWithinAt
        (s := QuantumZipper.Hbar ∩ Metric.ball (c : ℂ) r)
        (fun w (hw : w ∈ QuantumZipper.Hbar ∩ Metric.ball (c : ℂ) r) => pt_mem_cl hw.1)).tendsto
      have hpz : (f ∘ pt) z = pole := hpole
      rw [hpz] at ht
      show Tendsto g _ (𝓝 (g z))
      rw [hgz, Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [eventually_far ht (1 / ε)] with w hw
      by_cases hwH : 0 < w.im
      · have h2 := hw _ (f_pt hS hwH).1
        simp only [hg, if_pos hwH, dist_zero_right, norm_inv]
        have hpos : 0 < ‖localCoord f w‖ := lt_trans (one_div_pos.2 hε) h2
        rw [inv_lt_comm₀ hpos hε]
        rwa [one_div] at h2
      · simp only [hg, if_neg hwH, dist_self]
        exact hε
  have hreal : ∀ z ∈ Metric.ball (c : ℂ) r, z.im = 0 → (g z).im = 0 := by
    intro z _ hz0
    simp only [hg, if_neg (show ¬ (0 < z.im) by rw [hz0]; exact lt_irrefl 0), Complex.zero_im]
  have hI : ∀ t ∈ Ioo a' b, (t : ℂ) ∈ Metric.ball (c : ℂ) r ∧ g t = 0 := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    · simp only [hg, Complex.ofReal_im, lt_irrefl, if_false]
  have hall := QuantumZipper.CA.eqOn_const_of_eq_const_on_Ioo hd hcont hreal hab hI
  have him : 0 < ((c : ℂ) + ((r / 2 : ℝ) : ℂ) * I).im := by
    rw [im_xt]; linarith
  have hz : ((c : ℂ) + ((r / 2 : ℝ) : ℂ) * I) ∈ QuantumZipper.Hbar ∩ Metric.ball (c : ℂ) r := by
    refine ⟨le_of_lt him, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have h0 := hall _ hz
  simp only [hg, if_pos him] at h0
  exact F_ne_zero hS him (inv_eq_zero.1 h0)

/-! ### Assembly -/

theorem false_of_setup (hS : Setup a U f) : False := by
  have hJ := jordan_J hS
  have hJc := isClosed_J hS
  obtain ⟨x₁, -, x₀, -, -, -, hdisj, hunion, hfr₁, hfr₀⟩ :=
    InteractingSLE.jordan_curve_components hJ
  have hcc : ∀ y ∈ (Jf f)ᶜ, connectedComponentIn (Jf f)ᶜ y = connectedComponentIn (Jf f)ᶜ x₁ ∨
      connectedComponentIn (Jf f)ᶜ y = connectedComponentIn (Jf f)ᶜ x₀ := by
    intro y hy
    rcases hunion.subset hy with h | h
    · exact Or.inl (connectedComponentIn_eq h).symm
    · exact Or.inr (connectedComponentIn_eq h).symm
  have hR1 : Gf f (1 + I) ∈ (Jf f)ᶜ := fun h => by
    have := mem_J_re hS (by simp) h
    simp at this
  have hL1 : Gf f (-1 + I) ∈ (Jf f)ᶜ := fun h => by
    have := mem_J_re hS (by simp) h
    simp at this
  have hcl₀ : Jf f ⊆ closure (connectedComponentIn (Jf f)ᶜ x₀) := fun ζ hζ =>
    frontier_subset_closure (by rw [hfr₀]; exact hζ)
  have hcl₁ : Jf f ⊆ closure (connectedComponentIn (Jf f)ᶜ x₁) := fun ζ hζ =>
    frontier_subset_closure (by rw [hfr₁]; exact hζ)
  obtain ⟨WR, hWR⟩ : ∃ W, W = connectedComponentIn (Jf f)ᶜ (Gf f (1 + I)) := ⟨_, rfl⟩
  obtain ⟨WL, hWL⟩ : ∃ W, W = connectedComponentIn (Jf f)ᶜ (Gf f (-1 + I)) := ⟨_, rfl⟩
  have hQR : Gf f '' QR ⊆ WR := by rw [hWR]; exact quadR_sub hS
  have hQL : Gf f '' QL ⊆ WL := by rw [hWL]; exact quadL_sub hS
  have hsep : Disjoint WR WL := by
    rw [Set.disjoint_left]
    intro ζ hζR hζL
    rw [hWR] at hζR
    rw [hWL] at hζL
    have hRL : connectedComponentIn (Jf f)ᶜ (Gf f (1 + I)) =
        connectedComponentIn (Jf f)ᶜ (Gf f (-1 + I)) :=
      (connectedComponentIn_eq hζR).trans (connectedComponentIn_eq hζL).symm
    have hQR' := quadR_sub hS
    have hQL' : Gf f '' QL ⊆ connectedComponentIn (Jf f)ᶜ (Gf f (1 + I)) := by
      rw [hRL]; exact quadL_sub hS
    rcases hcc _ hR1 with h | h
    · rw [h] at hQR' hQL'
      exact false_of_one_side hS hdisj hcl₀ (connectedComponentIn_subset _ _) hQR' hQL'
    · rw [h] at hQR' hQL'
      exact false_of_one_side hS hdisj.symm hcl₁ (connectedComponentIn_subset _ _) hQR' hQL'
  have hRne : WR ≠ WL := by
    intro h
    have hm : Gf f (1 + I) ∈ WR := by rw [hWR]; exact mem_connectedComponentIn hR1
    exact Set.disjoint_left.1 hsep hm (h ▸ hm)
  have hs₀ : psi (pt 0) ∈ psi '' S0 a := ⟨pt 0, Or.inl ⟨0, by simp⟩, rfl⟩
  have hs₀J : psi (pt 0) ∈ (Jf f)ᶜ := S_sub hS hs₀
  have hSsub : psi '' S0 a ⊆ connectedComponentIn (Jf f)ᶜ (psi (pt 0)) :=
    (S_pre hS).subset_connectedComponentIn hs₀ (S_sub hS)
  have hside : connectedComponentIn (Jf f)ᶜ (psi (pt 0)) = WR ∨
      connectedComponentIn (Jf f)ᶜ (psi (pt 0)) = WL := by
    rcases hcc _ hs₀J with h1 | h1 <;> rcases hcc _ hR1 with h2 | h2 <;>
      rcases hcc _ hL1 with h3 | h3 <;> rw [← hWR] at h2 <;> rw [← hWL] at h3
    all_goals first
      | exact Or.inl (h1.trans h2.symm)
      | exact Or.inr (h1.trans h3.symm)
      | exact absurd (h2.trans h3.symm) hRne
  have hWRo : IsOpen WR := by rw [hWR]; exact hJc.isOpen_compl.connectedComponentIn
  have hWLo : IsOpen WL := by rw [hWL]; exact hJc.isOpen_compl.connectedComponentIn
  rcases hside with h | h
  · refine false_of_pole_on_Ioo hS (show (-2 : ℝ) < -1 by norm_num) fun x hx => ?_
    refine pole_of_sep hS hWRo hsep (by rw [← h]; exact hSsub) x fun t ht =>
      hQL ⟨_, ⟨?_, ?_⟩, rfl⟩
    · show ((x : ℂ) + (t : ℂ) * I).re < 0
      rw [re_xt]; linarith [hx.2]
    · show 0 < ((x : ℂ) + (t : ℂ) * I).im
      rw [im_xt]; exact ht
  · refine false_of_pole_on_Ioo hS (show (1 : ℝ) < 2 by norm_num) fun x hx => ?_
    refine pole_of_sep hS hWLo hsep.symm (by rw [← h]; exact hSsub) x fun t ht =>
      hQR ⟨_, ⟨?_, ?_⟩, rfl⟩
    · show 0 < ((x : ℂ) + (t : ℂ) * I).re
      rw [re_xt]; linarith [hx.1]
    · show 0 < ((x : ℂ) + (t : ℂ) * I).im
      rw [im_xt]; exact ht

/-- **No double access** (IG.tex 161-186). -/
theorem noDoubleAccess : NoDoubleAccess := by
  intro a hs hfin htr hrep U f hU hf
  rw [hfin] at hf
  obtain ⟨⟨⟨-, ⟨hUo, -⟩, hbij, -, hdiff⟩, hcont⟩, h0, hinf⟩ := hf
  exact false_of_setup ⟨hs, hfin, htr, hrep, hU, hUo, hbij, hdiff, hcont, h0, hinf⟩

end IGBlueprint.Lib.N1_1
