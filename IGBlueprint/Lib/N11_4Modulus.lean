import IGBlueprint.Geometry
import IGBlueprint.Lib.N10_9FinWolff
import IGBlueprint.Lib.N6_3Iso
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N19_2Ker
import IGBlueprint.Lib.N24_5I
import IGBlueprint.Lib.N5_3FinDisk
import IGBlueprint.Lib.N6_1Word
import IGBlueprint.Lib.N14_2FinReturn
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import QuantumZipper.Proofs.Complex.TopoJaniszewski
import IGBlueprint.Lib.N74_1Cross
import IGBlueprint.Lib.SphereRiemann
import Mathlib.Analysis.Complex.Schwarz

/-!
# Node 11.4: room — the charts are equicontinuous at the points reached inside the window

`C` is any closed set containing the lower side, `U` a component of its complement.  Inside an open
set `W` the cut is uniformly locally connected with the modulus `m`; nothing is asked of `C` outside
`W`.  The charts are normalized at one interior point.  Then they are uniformly continuous at every
point `x` of the closed half plane which is reached from `pt I` by a curve whose image stays in
`V ⋐ W`.  (The curve cannot be dropped: a neck of `C` outside `W` can cut off a part of `V` with
arbitrarily small harmonic measure.)  Intended proof: `N10_9FinWolff.wolff` gives a short crosscut
about a small half disc, which the curve must cross, so it lies near `V`; its ends are joined in `C`
by a small continuum, and Janiszewski keeps the cut off part small.  Near `pt I` use normality, the
charts omitting the lower half plane.
-/

noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4F.Room



/-- Two points of `C ∩ W` closer than `m ε` are joined in `C` within `ε`. -/
def locallyJoined (C W : Set Sph) (m : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∀ a ∈ C ∩ W, ∀ b ∈ C ∩ W, sdist a b < m ε →
    ∃ α : Set Sph, IsPreconnected α ∧ a ∈ α ∧ b ∈ α ∧ α ⊆ C ∩ sBall a ε

section RoomHelpers

attribute [local instance] CurveBorel.sphMetric

open N5_3Fin (toRound)

/-- A crosscut about `x`: an open piece `N` of the half plane containing everything near `x`,
whose relative boundary lies in a compact arc `Γ` with at most two ends on the real line, and
whose image under `g` is small in the round chart. -/
def CrossData (g : SphereMap) (ω : ℝ) (x : Sph) (δ : ℝ) : Prop :=
  ∃ N Γ : Set Sph, ∃ e₁ e₂ : Sph, IsOpen N ∧ N ⊆ half ∧ closure N ∩ half ⊆ N ∪ Γ ∧
    pt I ∉ N ∧ pt I ∉ Γ ∧ Γ ⊆ closure half ∧ IsCompact Γ ∧
    e₁ ∈ Γ ∧ e₂ ∈ Γ ∧ e₁ ∉ half ∧ e₂ ∉ half ∧ (∀ p ∈ Γ, p ∉ half → p = e₁ ∨ p = e₂) ∧
    (∀ p ∈ Γ, ∀ q ∈ Γ, ‖toRound (g p) - toRound (g q)‖ ≤ ω) ∧ sBall x δ ∩ half ⊆ N

/-- The open upper half plane on the sphere is open. -/
theorem half_open : IsOpen half :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ QuantumZipper.isOpen_H

/-- The pole does not lie in the open upper half plane. -/
theorem pole_not_half : pole ∉ half := by
  rintro ⟨z, -, h⟩
  exact OnePoint.coe_ne_infty _ h

/-- A finite point lies in the upper half plane exactly when its coordinate does. -/
theorem pt_half_iff {v : ℂ} : pt v ∈ half ↔ v ∈ H := by
  constructor
  · rintro ⟨w, hw, e⟩
    rwa [← OnePoint.coe_injective e]
  · exact fun h => ⟨v, h, rfl⟩

/-- An injective holomorphic chart sends open subsets of the half plane to open sets. -/
theorem chart_open {f : SphereMap} {V : Set Sph} (h : IsUniformization f half V) (hV : pole ∉ V)
    {B : Set ℂ} (hB : IsOpen B) (hBH : B ⊆ H) : IsOpen (f '' (pt '' B)) := by
  obtain ⟨-, -, hb, -, hd⟩ := h
  have hfin : ∀ z ∈ H, f (pt z) ≠ pole := fun z hz e => hV (e ▸ hb.mapsTo ⟨z, hz, rfl⟩)
  have hF : DifferentiableOn ℂ (localCoord f) H := fun z hz =>
    (hd z ⟨z, hz, rfl⟩ (hfin z hz)).differentiableWithinAt
  have hv : ∀ z ∈ H, pt (localCoord f z) = f (pt z) := fun z hz => N14_2Fin.pt_value_eq (hfin z hz)
  have hi : InjOn (localCoord f) H := fun z hz w hw e =>
    OnePoint.coe_injective (hb.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
      ((hv z hz).symm.trans ((congrArg pt e).trans (hv w hw))))
  have e : f '' (pt '' B) = pt '' (localCoord f '' B) := by
    rw [image_image, image_image]
    exact image_congr fun z hz => (hv z (hBH hz)).symm
  rw [e]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _
    (QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H hF hi hB hBH)

/-- The coordinate expression of the chart is an injective holomorphic self map of `H`. -/
theorem chart_coord {f : SphereMap} {V : Set Sph} (h : IsUniformization f half V) (hV : V ⊆ half) :
    DifferentiableOn ℂ (localCoord f) H ∧ InjOn (localCoord f) H ∧
      (∀ z ∈ H, f (pt z) = pt (localCoord f z)) ∧ MapsTo (localCoord f) H H := by
  obtain ⟨-, -, hb, -, hd⟩ := h
  have hfin : ∀ z ∈ H, f (pt z) ≠ pole := fun z hz e =>
    pole_not_half (hV (e ▸ hb.mapsTo ⟨z, hz, rfl⟩))
  have hv : ∀ z ∈ H, pt (localCoord f z) = f (pt z) := fun z hz => N14_2Fin.pt_value_eq (hfin z hz)
  refine ⟨fun z hz => (hd z ⟨z, hz, rfl⟩ (hfin z hz)).differentiableWithinAt, fun z hz w hw e =>
    OnePoint.coe_injective (hb.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
      ((hv z hz).symm.trans ((congrArg pt e).trans (hv w hw)))),
    fun z hz => (hv z hz).symm, fun z hz => ?_⟩
  have h1 : pt (localCoord f z) ∈ half := (hv z hz) ▸ hV (hb.mapsTo ⟨z, hz, rfl⟩)
  exact pt_half_iff.1 h1

/-- A point of the closed half plane whose image lies in the open image region is interior. -/
theorem chart_bd {f : SphereMap} {V : Set Sph} (h : Extended f half V) (hV : pole ∉ V) :
    ∀ x ∈ closure half, f x ∈ V → x ∈ half := by
  intro x hx hf
  obtain ⟨y, hy, hyx⟩ := h.1.2.2.1.surjOn hf
  by_contra hn
  have hne : x ≠ y := fun e => hn (e ▸ hy)
  obtain ⟨N, M, oN, oM, mN, mM, hd⟩ := t2_separation hne
  obtain ⟨w, hw, rfl⟩ := hy
  have hB : IsOpen (H ∩ pt ⁻¹' M) :=
    QuantumZipper.isOpen_H.inter (oM.preimage OnePoint.continuous_coe)
  have h1 := (chart_open h.1 hV hB inter_subset_left).mem_nhds ⟨pt w, ⟨w, ⟨hw, mM⟩, rfl⟩, hyx⟩
  have h2 : ∀ᶠ p in 𝓝[closure half] x, f p ∈ f '' (pt '' (H ∩ pt ⁻¹' M)) := h.2 x hx h1
  have h3 : ∃ᶠ p in 𝓝 x, p ∈ half := mem_closure_iff_frequently.1 hx
  obtain ⟨p, hp, hp1, hp2⟩ :=
    (h3.and_eventually ((eventually_nhdsWithin_iff.1 h2).and (oN.mem_nhds mN))).exists
  obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := hp1 (subset_closure hp)
  have e2 := h.1.2.2.1.injOn ⟨v, hv.1, rfl⟩ hp e
  exact hd.le_bot ⟨hp2, e2 ▸ hv.2⟩

/-- The image of a point of the closed half plane lies in the closure of the image region. -/
theorem chart_closure_region {g : SphereMap} {U : Set Sph} (hg : Extended g half U) :
    ∀ x ∈ closure half, g x ∈ closure U := by
  intro x hx
  have h1 := ((hg.2 x hx).mono subset_closure).mem_closure_image hx
  refine closure_mono ?_ h1
  rintro _ ⟨w, hw, rfl⟩
  exact hg.1.2.2.1.mapsTo hw

/-- The chart maps the closed half plane into itself. -/
theorem chart_closure {g : SphereMap} {U : Set Sph} (hg : Extended g half U) (hU : U ⊆ half) :
    ∀ x ∈ closure half, g x ∈ closure half := fun x hx =>
  closure_mono hU (chart_closure_region hg x hx)

/-- The chart maps the real line into the cut. -/
theorem chart_edge {g : SphereMap} {C U : Set Sph} (hC : IsClosed C) (hCU : IsComp Cᶜ U)
    (hg : Extended g half U) (hU : U ⊆ half) :
    ∀ x ∈ closure half, x ∉ half → g x ∈ C := by
  intro x hx hxh
  have h1 := chart_closure_region hg x hx
  have h2 : g x ∉ U := fun h => hxh (chart_bd hg (fun hp => pole_not_half (hU hp)) x hx h)
  have hUo : IsOpen U := hg.1.2.1.1
  refine SphereTopology.frontier_subset_of_isComp_compl hC hCU ?_
  rw [frontier, hUo.interior_eq]
  exact ⟨h1, h2⟩

/-- Closeness in the round chart gives closeness on the sphere, uniformly. -/
theorem sdist_lt_of_round (τ : ℝ) (hτ : 0 < τ) : ∃ ω > 0, ∀ p ∈ closure half, ∀ q ∈ closure half,
    ‖toRound p - toRound q‖ ≤ ω → sdist p q < τ := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hu := hK.uniformContinuousOn_of_continuous N5_3Fin.continuousOn_ofRound
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨κ, hκ, hκ'⟩ := hu (τ / 2) (by positivity)
  refine ⟨κ / 2, by positivity, fun p hp q hq hpq => ?_⟩
  have h1 := hκ' (toRound p) (mem_closedBall_zero_iff.2 (N5_3Fin.norm_toRound hp))
    (toRound q) (mem_closedBall_zero_iff.2 (N5_3Fin.norm_toRound hq))
    (by rw [dist_eq_norm]; linarith)
  rw [N5_3Fin.ofRound_toRound hp, N5_3Fin.ofRound_toRound hq] at h1
  have h2 := CurveBorel.sdist_le_dist p q
  have h3 : Real.pi / 2 * dist p q < Real.pi / 2 * (τ / 2) :=
    mul_lt_mul_of_pos_left h1 (by positivity)
  have h4 : Real.pi / 2 * (τ / 2) ≤ τ := by nlinarith [Real.pi_le_four]
  linarith

/-- A uniform margin between `V` and the complement of `W`. -/
theorem margin {W V : Set Sph} (hW : IsOpen W) (hV : closure V ⊆ W) :
    ∃ η > 0, ∀ v ∈ V, ∀ w, sdist v w < η → w ∈ W := by
  have hK : IsCompact (closure V) := isClosed_closure.isCompact
  obtain ⟨η, hη, hsub⟩ := hK.exists_thickening_subset_open hW hV
  refine ⟨η, hη, fun v hv w hw => hsub ?_⟩
  rw [Metric.mem_thickening_iff]
  exact ⟨v, subset_closure hv, by rw [dist_comm]; exact (CurveBorel.dist_le_sdist v w).trans_lt hw⟩

/-- Points near a bounded finite point are finite and near in the plane. -/
theorem near_pt (M κ : ℝ) (hκ : 0 < κ) : ∃ δ > 0, ∀ z : ℂ, ‖z‖ ≤ M → ∀ y : Sph,
    sdist (pt z) y < δ → ∃ w : ℂ, y = pt w ∧ ‖w - z‖ < κ := by
  have hK : IsCompact (pt '' Metric.closedBall (0 : ℂ) M) :=
    (isCompact_closedBall 0 M).image OnePoint.continuous_coe
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun i : ℂ => pt '' Metric.ball i (κ / 2))
    (fun i => OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
    (by
      rintro _ ⟨z, -, rfl⟩
      exact mem_iUnion.2 ⟨z, z, Metric.mem_ball_self (by positivity), rfl⟩)
  refine ⟨δ, hδ, fun z hz y hy => ?_⟩
  obtain ⟨i, hi⟩ := hleb (pt z) ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hi (show dist y (pt z) < δ by
    rw [dist_comm]; exact (CurveBorel.dist_le_sdist _ _).trans_lt hy)
  obtain ⟨z', hz', e⟩ := hi (Metric.mem_ball_self hδ)
  have e' : z' = z := OnePoint.coe_injective e
  subst e'
  refine ⟨w, rfl, ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw hz'
  have e2 : w - z' = (w - i) - (z' - i) := by ring
  rw [e2]
  exact (norm_sub_le _ _).trans_lt (by linarith)

/-- Points near a far point are far. -/
theorem far_pt (M : ℝ) (hM : 0 < M) : ∃ δ > 0, ∀ x : Sph, (∀ z : ℂ, x = pt z → 2 * M ≤ ‖z‖) →
    ∀ y : Sph, sdist x y < δ → ∀ w : ℂ, y = pt w → M < ‖w‖ := by
  have hK : IsCompact (pt '' Metric.closedBall (0 : ℂ) M) :=
    (isCompact_closedBall 0 M).image OnePoint.continuous_coe
  have hO : IsOpen (pt '' Metric.ball (0 : ℂ) (2 * M)) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hKO : pt '' Metric.closedBall (0 : ℂ) M ⊆ pt '' Metric.ball (0 : ℂ) (2 * M) :=
    image_mono (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hO hKO
  refine ⟨δ, hδ, fun x hx y hy w hw => ?_⟩
  by_contra hle
  have hle' : ‖w‖ ≤ M := not_lt.1 hle
  have hxT : x ∈ Metric.thickening δ (pt '' Metric.closedBall (0 : ℂ) M) := by
    rw [Metric.mem_thickening_iff]
    exact ⟨y, ⟨w, mem_closedBall_zero_iff.2 hle', hw.symm⟩,
      (CurveBorel.dist_le_sdist x y).trans_lt hy⟩
  obtain ⟨z, hz, rfl⟩ := hsub hxT
  have h1 := hx z rfl
  rw [mem_ball_zero_iff] at hz
  linarith

/-- The point `I` is at distance at least one from every real point. -/
theorem one_le_norm_I_sub (x₀ : ℝ) : 1 ≤ ‖I - (x₀ : ℂ)‖ := by
  have h := Complex.abs_im_le_norm (I - (x₀ : ℂ))
  rwa [Complex.sub_im, Complex.I_im, Complex.ofReal_im, sub_zero, abs_one] at h

/-- Real points do not lie in the open upper half plane. -/
theorem real_not_half (a : ℝ) : pt (a : ℂ) ∉ half := fun h => by
  have h1 : 0 < (a : ℂ).im := pt_half_iff.1 h
  rw [Complex.ofReal_im] at h1
  exact lt_irrefl 0 h1

/-- A point of the closed half plane outside the open half plane is real. -/
theorem real_of_not_half {w : ℂ} (hw : 0 ≤ w.im) (hn : pt w ∉ half) : w = ((w.re : ℝ) : ℂ) := by
  have him : w.im = 0 := by
    rcases hw.eq_or_lt with h | h
    · exact h.symm
    · exact (hn ⟨w, h, rfl⟩).elim
  exact Complex.ext (by simp) (by simp [him])

/-- The translations by real numbers are injective holomorphic self maps of the half plane. -/
theorem shift_props (x₀ : ℝ) :
    DifferentiableOn ℂ (fun u : ℂ => (x₀ : ℂ) + u) H ∧ InjOn (fun u : ℂ => (x₀ : ℂ) + u) H ∧
      MapsTo (fun u : ℂ => (x₀ : ℂ) + u) H H ∧
      ContinuousOn (fun u : ℂ => (x₀ : ℂ) + u) {z | 0 ≤ z.im ∧ z ≠ 0} ∧
      MapsTo (fun u : ℂ => (x₀ : ℂ) + u) {z | 0 ≤ z.im ∧ z ≠ 0} {z | 0 ≤ z.im} := by
  refine ⟨(by fun_prop : Differentiable ℂ (fun u : ℂ => (x₀ : ℂ) + u)).differentiableOn,
    fun u _ v _ e => add_left_cancel (a := (x₀ : ℂ)) e, fun u hu => ?_,
    (by fun_prop : Continuous (fun u : ℂ => (x₀ : ℂ) + u)).continuousOn, fun u hu => ?_⟩
  · show 0 < ((x₀ : ℂ) + u).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add]
    exact hu
  · show 0 ≤ ((x₀ : ℂ) + u).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add]
    exact hu.1

/-- The map `u ↦ -1/u` is an injective holomorphic self map of the half plane. -/
theorem inv_props :
    DifferentiableOn ℂ (fun u : ℂ => -u⁻¹) H ∧ InjOn (fun u : ℂ => -u⁻¹) H ∧
      MapsTo (fun u : ℂ => -u⁻¹) H H ∧
      ContinuousOn (fun u : ℂ => -u⁻¹) {z | 0 ≤ z.im ∧ z ≠ 0} ∧
      MapsTo (fun u : ℂ => -u⁻¹) {z | 0 ≤ z.im ∧ z ≠ 0} {z | 0 ≤ z.im} := by
  have hne : ∀ u ∈ H, u ≠ 0 := fun u hu h => by
    have h1 : 0 < u.im := hu
    rw [h, Complex.zero_im] at h1
    exact lt_irrefl 0 h1
  refine ⟨fun u hu => ((differentiableAt_id.inv (hne u hu)).neg).differentiableWithinAt,
    fun u _ v _ e => ?_, fun u hu => ?_,
    fun u hu => ((continuousAt_id.inv₀ hu.2).neg).continuousWithinAt, fun u hu => ?_⟩
  · have e' : u⁻¹ = v⁻¹ := neg_injective e
    exact inv_injective e'
  · show 0 < (-u⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hu (Complex.normSq_pos.2 (hne u hu))
  · show 0 ≤ (-u⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_nonneg hu.1 (Complex.normSq_nonneg u)

/-- Wolff's lemma for injective holomorphic maps of the upper half plane into the unit disc:
some semicircle about `0` of radius between `ρ ^ 2` and `ρ` has an image of diameter at most `ω`. -/
theorem wolff_semicircle (ω : ℝ) (hω : 0 < ω) : ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ G : ℂ → ℂ,
    DifferentiableOn ℂ G H → InjOn G H → MapsTo G H (Metric.ball 0 1) →
    ContinuousOn G {z | 0 ≤ z.im ∧ z ≠ 0} →
    ∃ r ∈ Ioo (ρ ^ 2) ρ, ∀ z w : ℂ, 0 ≤ z.im → ‖z‖ = r → 0 ≤ w.im → ‖w‖ = r →
      ‖G z - G w‖ ≤ ω := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      2 * Real.pi ^ 2 * (1 : ℝ) ^ 2 / Real.log (1 / ρ) ≤ (ω / 2) ^ 2 := by
    refine ⟨Real.exp (-(2 * Real.pi ^ 2 / (ω / 2) ^ 2)), Real.exp_pos _, ?_, ?_⟩
    · rw [Real.exp_lt_one_iff, neg_lt_zero]; positivity
    · rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp, one_pow, mul_one,
        div_div_cancel₀ (by positivity)]
  refine ⟨ρ, ⟨hρ0, hρ1⟩, fun G hgd hgi hgm hgc => ?_⟩
  have hgb : G '' H ⊆ Metric.ball 0 1 := hgm.image_subset
  obtain ⟨r, hr, hfin, hb⟩ := QuantumZipper.CA.Car.exists_short_semicircle_finite
    QuantumZipper.isOpen_H hgd hgi hgb (x₀ := 0) hρ0 hρ1 fun z hz => hz.1
  simp only [Complex.ofReal_zero, zero_add] at hfin hb
  have hr0 : 0 < r := (pow_pos hρ0 2).trans hr.1
  set L := ∫⁻ θ in Ioo 0 Real.pi, ‖deriv G (r * Complex.exp (θ * Complex.I))‖ₑ * ENNReal.ofReal r
    with hL
  have hlog : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ0).2 hρ1)
  have hLle : L.toReal ≤ ω / 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (div_nonneg (by positivity) hlog.le)] at h1
    exact le_of_sq_le_sq (h1.trans hρ) (by positivity)
  have hin : ∀ z ∈ H, ‖z‖ = r → ‖G z - G (r * Complex.I)‖ ≤ ω / 2 := by
    intro w hw hwr
    have hwim : 0 < w.im := hw
    have hθ : Complex.arg w ∈ Ioo 0 Real.pi :=
      ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hwim.le) fun h =>
        hwim.ne' (Complex.arg_eq_zero_iff.1 h.symm).2, Complex.arg_lt_pi_iff.2 (Or.inr hwim.ne')⟩
    have hw_eq : (r : ℂ) * Complex.exp (Complex.arg w * Complex.I) = w := by
      rw [← hwr]; exact Complex.norm_mul_exp_arg_mul_I w
    have hi_eq : (r : ℂ) * Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = r * Complex.I := by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    have hpi2 : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have key : ENNReal.ofReal ‖G w - G (r * Complex.I)‖ ≤ L := by
      rcases le_total (Complex.arg w) (Real.pi / 2) with h | h
      · have := QuantumZipper.RS.ofReal_norm_sub_le_semicircle hgd hr0 hθ.1 h hpi2.2
        rwa [hw_eq, hi_eq, norm_sub_rev] at this
      · have := QuantumZipper.RS.ofReal_norm_sub_le_semicircle hgd hr0 hpi2.1 h hθ.2
        rwa [hw_eq, hi_eq] at this
    exact ((ENNReal.ofReal_le_iff_le_toReal hfin.ne).1 key).trans hLle
  have hall : ∀ w : ℂ, 0 ≤ w.im → ‖w‖ = r → ‖G w - G (r * Complex.I)‖ ≤ ω / 2 := by
    intro w hwim hwr
    set β : ℝ → ℂ := fun t =>
      w * Complex.exp ((t * (Real.pi / 2 - Complex.arg w) : ℝ) * Complex.I) with hβ
    have hβc : Continuous β := by fun_prop
    have hβ0 : β 0 = w := by simp [hβ]
    have harg0 : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.2 hwim
    have hβr : ∀ t, ‖β t‖ = r := fun t => by
      simp only [hβ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hwr]
    have hβH : ∀ t ∈ Ioc (0 : ℝ) 1, β t ∈ H := fun t ht => by
      have e : β t = (r : ℂ) *
          Complex.exp (((1 - t) * Complex.arg w + t * (Real.pi / 2) : ℝ) * Complex.I) := by
        simp only [hβ]
        have e1 : w = (r : ℂ) * Complex.exp (Complex.arg w * Complex.I) := by
          rw [← hwr]; exact (Complex.norm_mul_exp_arg_mul_I w).symm
        calc w * Complex.exp ((t * (Real.pi / 2 - Complex.arg w) : ℝ) * Complex.I) =
            (r : ℂ) * Complex.exp (Complex.arg w * Complex.I) *
              Complex.exp ((t * (Real.pi / 2 - Complex.arg w) : ℝ) * Complex.I) := by rw [← e1]
          _ = _ := by
            rw [mul_assoc, ← Complex.exp_add]
            congr 2
            push_cast; ring
      rw [e]
      refine QuantumZipper.RS.ofReal_mul_exp_mem_H hr0 ⟨?_, ?_⟩
      · have h1 : 0 ≤ (1 - t) * Complex.arg w := mul_nonneg (by linarith [ht.2]) harg0
        have h2 : 0 < t * (Real.pi / 2) := mul_pos ht.1 (by positivity)
        linarith
      · have h1 : (1 - t) * Complex.arg w ≤ (1 - t) * Real.pi :=
          mul_le_mul_of_nonneg_left (Complex.arg_le_pi w) (by linarith [ht.2])
        have h2 : t * (Real.pi / 2) < t * Real.pi :=
          mul_lt_mul_of_pos_left (by linarith [Real.pi_pos]) ht.1
        linarith
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := fun t ht => by
      refine ⟨?_, fun h => ?_⟩
      · rcases ht.1.eq_or_lt with h | h
        · rw [← h, hβ0]; exact hwim
        · exact (show 0 < (β t).im from hβH t ⟨h, ht.2⟩).le
      · have := hβr t
        rw [h, norm_zero] at this
        exact hr0.ne this
    have hc : ContinuousOn (fun t => G (β t)) (Icc 0 1) := hgc.comp hβc.continuousOn hm
    have h0 := (hc 0 ⟨le_rfl, zero_le_one⟩).mono Ioc_subset_Icc_self
    have h1 : Tendsto (fun t => ‖G (β t) - G (r * Complex.I)‖) (𝓝[Ioc 0 1] 0)
        (𝓝 ‖G w - G (r * Complex.I)‖) := by
      have := (h0.tendsto.sub_const (G (r * Complex.I))).norm
      simpa only [hβ0] using this
    have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]; infer_instance
    refine le_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hin _ (hβH t ht) (hβr t)
  refine ⟨r, hr, fun z w hz hzr hw hwr => ?_⟩
  calc ‖G z - G w‖ = ‖(G z - G (r * Complex.I)) - (G w - G (r * Complex.I))‖ := by
        congr 1; ring
    _ ≤ _ := (norm_sub_le _ _).trans (by linarith [hall z hz hzr, hall w hw hwr])

/-- The chart composed with a self map of the half plane, read in the round chart. -/
theorem chart_comp {g : SphereMap} {U : Set Sph} (hg : Extended g half U) (hU : U ⊆ half)
    {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H) (hm : MapsTo φ H H)
    (hc : ContinuousOn φ {z | 0 ≤ z.im ∧ z ≠ 0})
    (hc' : MapsTo φ {z | 0 ≤ z.im ∧ z ≠ 0} {z | 0 ≤ z.im}) :
    DifferentiableOn ℂ (fun z => toRound (g (pt (φ z)))) H ∧
      InjOn (fun z => toRound (g (pt (φ z)))) H ∧
      MapsTo (fun z => toRound (g (pt (φ z)))) H (Metric.ball 0 1) ∧
      ContinuousOn (fun z => toRound (g (pt (φ z)))) {z | 0 ≤ z.im ∧ z ≠ 0} := by
  obtain ⟨hF, -, hFv, hFm⟩ := chart_coord hg.1 hU
  have hφ : ∀ z ∈ H, toRound (g (pt (φ z))) = N10_9Fin.cay (localCoord g (φ z)) := fun z hz => by
    rw [hFv _ (hm hz)]; rfl
  have hmem : ∀ z ∈ H, g (pt (φ z)) ∈ closure half := fun z hz =>
    subset_closure (hU (hg.1.2.2.1.mapsTo ⟨φ z, hm hz, rfl⟩))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (N10_9Fin.cayley_diff.comp (hF.comp hd hm) fun z hz => hFm (hm hz)).congr
      fun z hz => hφ z hz
  · intro z hz w hw e
    exact hi hz hw (OnePoint.coe_injective (hg.1.2.2.1.injOn ⟨φ z, hm hz, rfl⟩ ⟨φ w, hm hw, rfl⟩
      (N5_3Fin.injOn_toRound (hmem z hz) (hmem w hw) e)))
  · intro z hz
    show toRound (g (pt (φ z))) ∈ Metric.ball 0 1
    rw [hφ z hz]
    exact QuantumZipper.CA.cayley_mem_ball (hFm (hm hz))
  · exact N5_3Fin.continuousOn_toRound.comp
      (hg.2.comp (OnePoint.continuous_coe.comp_continuousOn hc)
        fun z hz => N6_1.pt_mem_closure_half' (hc' hz))
      fun z hz => chart_closure hg hU _ (N6_1.pt_mem_closure_half' (hc' hz))

/-- The Schwarz lemma away from the real line. -/
theorem schwarz_step {g : SphereMap} {U : Set Sph} (hg : Extended g half U) (hU : U ⊆ half)
    {z w : ℂ} {s : ℝ} (hs : 0 < s) (hz : s ≤ z.im) (hw : ‖w - z‖ < s) :
    ‖toRound (g (pt z)) - toRound (g (pt w))‖ ≤ 2 / s * ‖w - z‖ := by
  obtain ⟨hF, -, hFv, hFm⟩ := chart_coord hg.1 hU
  have hball : Metric.ball z s ⊆ H := fun u hu => by
    rw [Metric.mem_ball, dist_eq_norm] at hu
    show 0 < u.im
    have h1 := Complex.abs_im_le_norm (u - z)
    rw [Complex.sub_im] at h1
    have h2 := neg_abs_le (u.im - z.im)
    linarith
  set G : ℂ → ℂ := fun u => N10_9Fin.cay (localCoord g u) with hG
  have hGd : DifferentiableOn ℂ G (Metric.ball z s) :=
    (N10_9Fin.cayley_diff.comp hF hFm).mono hball
  have hGb : ∀ u ∈ H, ‖G u‖ < 1 := fun u hu =>
    mem_ball_zero_iff.1 (QuantumZipper.CA.cayley_mem_ball (hFm hu))
  have hzH : z ∈ H := hball (Metric.mem_ball_self hs)
  have hmaps : MapsTo G (Metric.ball z s) (Metric.closedBall (G z) 2) := fun u hu => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖G u - G z‖ ≤ ‖G u‖ + ‖G z‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith [hGb u (hball hu), hGb z hzH]
  have hwb : w ∈ Metric.ball z s := by rw [Metric.mem_ball, dist_eq_norm]; exact hw
  have key := Complex.dist_le_div_mul_dist_of_mapsTo_ball hGd hmaps hwb
  have e : ∀ u ∈ H, toRound (g (pt u)) = G u := fun u hu => by rw [hFv u hu]; rfl
  rw [e z hzH, e w (hball hwb), norm_sub_rev]
  rwa [dist_eq_norm, dist_eq_norm] at key

/-- A short semicircle about a real point gives a crosscut. -/
theorem disc_cross {g : SphereMap} {ω x₀ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hd : ∀ z w : ℂ, 0 ≤ z.im → ‖z‖ = r → 0 ≤ w.im → ‖w‖ = r →
      ‖toRound (g (pt ((x₀ : ℂ) + z))) - toRound (g (pt ((x₀ : ℂ) + w)))‖ ≤ ω)
    {x : Sph} {δ : ℝ} (hx : sBall x δ ∩ half ⊆ pt '' {w | 0 < w.im ∧ ‖w - x₀‖ < r}) :
    CrossData g ω x δ := by
  have hrI : ∀ v : ℂ, pt v = pt I → r < ‖v - x₀‖ := fun v e => by
    rw [OnePoint.coe_injective e]
    exact hr1.trans_le (one_le_norm_I_sub x₀)
  have hNo : IsOpen ({w : ℂ | 0 < w.im} ∩ {w : ℂ | ‖w - x₀‖ < r}) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (f := fun w : ℂ => ‖w - (x₀ : ℂ)‖) (by fun_prop) continuous_const)
  have hSc : IsClosed ({w : ℂ | 0 ≤ w.im} ∩ {w : ℂ | ‖w - x₀‖ = r}) :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_eq (f := fun w : ℂ => ‖w - (x₀ : ℂ)‖) (by fun_prop) continuous_const)
  refine ⟨pt '' {w : ℂ | 0 < w.im ∧ ‖w - x₀‖ < r}, pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w - x₀‖ = r},
    pt ((x₀ - r : ℝ) : ℂ), pt ((x₀ + r : ℝ) : ℂ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, hx⟩
  · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hNo
  · rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw.1, rfl⟩
  · rintro q ⟨hq, ⟨v, hv, rfl⟩⟩
    have hT : IsClosed (pt '' Metric.closedBall (x₀ : ℂ) r) :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have hNT : pt '' {w : ℂ | 0 < w.im ∧ ‖w - x₀‖ < r} ⊆ pt '' Metric.closedBall (x₀ : ℂ) r :=
      image_mono fun w hw => by rw [Metric.mem_closedBall, dist_eq_norm]; exact hw.2.le
    obtain ⟨v', hv', e⟩ := closure_minimal hNT hT hq
    rw [OnePoint.coe_injective e, Metric.mem_closedBall, dist_eq_norm] at hv'
    have hv0 : 0 < v.im := hv
    rcases hv'.lt_or_eq with h | h
    · exact Or.inl ⟨v, ⟨hv0, h⟩, rfl⟩
    · exact Or.inr ⟨v, ⟨hv0.le, h⟩, rfl⟩
  · rintro ⟨v, hv, e⟩; exact lt_asymm hv.2 (hrI v e)
  · rintro ⟨v, hv, e⟩; exact (hrI v e).ne' hv.2
  · rintro _ ⟨w, hw, rfl⟩; exact N6_1.pt_mem_closure_half' hw.1
  · exact ((isCompact_closedBall (x₀ : ℂ) r).of_isClosed_subset hSc
      fun w hw => by rw [Metric.mem_closedBall, dist_eq_norm]; exact hw.2.le).image
      OnePoint.continuous_coe
  · refine ⟨_, ⟨by simp, ?_⟩, rfl⟩
    rw [show ((x₀ - r : ℝ) : ℂ) - x₀ = ((-r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos hr0]
  · refine ⟨_, ⟨by simp, ?_⟩, rfl⟩
    rw [show ((x₀ + r : ℝ) : ℂ) - x₀ = ((r : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr0]
  · exact real_not_half _
  · exact real_not_half _
  · rintro _ ⟨w, ⟨hw0, hwr⟩, rfl⟩ hn
    have hw := real_of_not_half hw0 hn
    rw [hw, show ((w.re : ℝ) : ℂ) - x₀ = ((w.re - x₀ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs] at hwr
    rcases (abs_eq hr0.le).1 hwr with h | h
    · right; rw [hw, show w.re = x₀ + r by linarith]
    · left; rw [hw, show w.re = x₀ - r by linarith]
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨u, hu, rfl⟩
    have h := hd (v - x₀) (u - x₀) (by simpa using hv.1) hv.2 (by simpa using hu.1) hu.2
    simpa using h

/-- A short semicircle about `0`, seen from the pole, gives a crosscut about the pole. -/
theorem outer_cross {g : SphereMap} {ω r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hd : ∀ z w : ℂ, 0 ≤ z.im → ‖z‖ = r → 0 ≤ w.im → ‖w‖ = r →
      ‖toRound (g (pt (-z⁻¹))) - toRound (g (pt (-w⁻¹)))‖ ≤ ω)
    {x : Sph} {δ : ℝ} (hx : sBall x δ ∩ half ⊆ pt '' {w | 0 < w.im ∧ r⁻¹ < ‖w‖}) :
    CrossData g ω x δ := by
  have hri : 1 < r⁻¹ := (one_lt_inv₀ hr0).2 hr1
  have hri0 : 0 < r⁻¹ := inv_pos.2 hr0
  have hNo : IsOpen ({w : ℂ | 0 < w.im} ∩ {w : ℂ | r⁻¹ < ‖w‖}) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt continuous_const continuous_norm)
  have hSc : IsClosed ({w : ℂ | 0 ≤ w.im} ∩ {w : ℂ | ‖w‖ = r⁻¹}) :=
    (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_eq continuous_norm continuous_const)
  have key : ∀ v : ℂ, 0 ≤ v.im → ‖v‖ = r⁻¹ →
      0 ≤ (-v⁻¹).im ∧ ‖-v⁻¹‖ = r ∧ -(-v⁻¹)⁻¹ = v := by
    intro v hv hvr
    refine ⟨?_, ?_, ?_⟩
    · rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
      exact div_nonneg hv (Complex.normSq_nonneg v)
    · rw [norm_neg, norm_inv, hvr, inv_inv]
    · rw [inv_neg, inv_inv, neg_neg]
  have hrI : ∀ v : ℂ, pt v = pt I → ‖v‖ < r⁻¹ := fun v e => by
    rw [OnePoint.coe_injective e, Complex.norm_I]; exact hri
  refine ⟨pt '' {w : ℂ | 0 < w.im ∧ r⁻¹ < ‖w‖}, pt '' {w : ℂ | 0 ≤ w.im ∧ ‖w‖ = r⁻¹},
    pt ((r⁻¹ : ℝ) : ℂ), pt ((-r⁻¹ : ℝ) : ℂ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, hx⟩
  · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hNo
  · rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw.1, rfl⟩
  · rintro q ⟨hq, ⟨v, hv, rfl⟩⟩
    have hT : IsClosed (pt '' Metric.ball (0 : ℂ) r⁻¹)ᶜ :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).isClosed_compl
    have hNT : pt '' {w : ℂ | 0 < w.im ∧ r⁻¹ < ‖w‖} ⊆ (pt '' Metric.ball (0 : ℂ) r⁻¹)ᶜ := by
      rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
      rw [OnePoint.coe_injective e, mem_ball_zero_iff] at hw'
      exact lt_asymm hw.2 hw'
    have h1 := closure_minimal hNT hT hq
    have h2 : r⁻¹ ≤ ‖v‖ := by
      by_contra h
      exact h1 ⟨v, mem_ball_zero_iff.2 (not_le.1 h), rfl⟩
    have hv0 : 0 < v.im := hv
    rcases h2.lt_or_eq with h | h
    · exact Or.inl ⟨v, ⟨hv0, h⟩, rfl⟩
    · exact Or.inr ⟨v, ⟨hv0.le, h.symm⟩, rfl⟩
  · rintro ⟨v, hv, e⟩; exact lt_asymm hv.2 (hrI v e)
  · rintro ⟨v, hv, e⟩; exact (hrI v e).ne hv.2
  · rintro _ ⟨w, hw, rfl⟩; exact N6_1.pt_mem_closure_half' hw.1
  · exact ((isCompact_closedBall (0 : ℂ) r⁻¹).of_isClosed_subset hSc
      fun w hw => mem_closedBall_zero_iff.2 hw.2.le).image OnePoint.continuous_coe
  · refine ⟨_, ⟨by simp, ?_⟩, rfl⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hri0]
  · refine ⟨_, ⟨by simp, ?_⟩, rfl⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hri0]
  · exact real_not_half _
  · exact real_not_half _
  · rintro _ ⟨w, ⟨hw0, hwr⟩, rfl⟩ hn
    have hw := real_of_not_half hw0 hn
    rw [hw, Complex.norm_real, Real.norm_eq_abs] at hwr
    rcases (abs_eq hri0.le).1 hwr with h | h
    · left; rw [hw, h]
    · right; rw [hw, h]
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨u, hu, rfl⟩
    obtain ⟨hv1, hv2, hv3⟩ := key v hv.1 hv.2
    obtain ⟨hu1, hu2, hu3⟩ := key u hu.1 hu.2
    have h := hd _ _ hv1 hv2 hu1 hu2
    rwa [hv3, hu3] at h

/-- Every point of the closed half plane is either a point of uniform continuity of all the charts
or the centre of a crosscut. -/
theorem split (ω : ℝ) (hω : 0 < ω) : ∃ δ > 0, ∀ (g : SphereMap) (U : Set Sph), Extended g half U →
    U ⊆ half → ∀ x ∈ closure half,
      (∀ y ∈ closure half, sdist x y < δ → ‖toRound (g x) - toRound (g y)‖ ≤ ω) ∨
        CrossData g ω x δ := by
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hW⟩ := wolff_semicircle ω hω
  have ha0 : 0 < ρ ^ 2 := by positivity
  obtain ⟨κ, hκ0, hκa, hκω⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ ρ ^ 2 / 4 ∧ κ ≤ ω * (ρ ^ 2 / 2) / 4 :=
    ⟨min _ _, lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ₁, hδ₁, hnear⟩ := near_pt (2 * (1 / ρ ^ 2)) κ hκ0
  obtain ⟨δ₂, hδ₂, hfar⟩ := far_pt (1 / ρ ^ 2) (by positivity)
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ :=
    ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, min_le_left _ _, min_le_right _ _⟩
  refine ⟨δ, hδ, fun g U hg hU x hx => ?_⟩
  have houter : (∀ z : ℂ, x = pt z → 2 * (1 / ρ ^ 2) ≤ ‖z‖) → CrossData g ω x δ := by
    intro hxf
    obtain ⟨hid, hii, him, hic, hic'⟩ := inv_props
    obtain ⟨h1, h2, h3, h4⟩ := chart_comp hg hU hid hii him hic hic'
    obtain ⟨r, hr, hr'⟩ := hW _ h1 h2 h3 h4
    have hr0 : 0 < r := ha0.trans hr.1
    have hr1 : r < 1 := hr.2.trans hρ1
    refine outer_cross hr0 hr1 hr' ?_
    rintro y ⟨hy, w, hw, rfl⟩
    refine ⟨w, ⟨hw, ?_⟩, rfl⟩
    have h5 := hfar x hxf _ ((show sdist x (pt w) < δ from hy).trans_le hδ2) w rfl
    have h6 : r⁻¹ < 1 / ρ ^ 2 := by rw [one_div]; exact inv_strictAnti₀ ha0 hr.1
    linarith
  rcases N5_3Fin.closed_half_cases hx with rfl | ⟨z, hz0, rfl⟩
  · exact Or.inr (houter fun z hz => (OnePoint.infty_ne_coe z hz).elim)
  by_cases hbig : 2 * (1 / ρ ^ 2) ≤ ‖z‖
  · exact Or.inr (houter fun w hw => by rw [← OnePoint.coe_injective hw]; exact hbig)
  have hbig' : ‖z‖ ≤ 2 * (1 / ρ ^ 2) := (not_le.1 hbig).le
  by_cases hlow : z.im < ρ ^ 2 / 2
  · right
    obtain ⟨hid, hii, him, hic, hic'⟩ := shift_props z.re
    obtain ⟨h1, h2, h3, h4⟩ := chart_comp hg hU hid hii him hic hic'
    obtain ⟨r, hr, hr'⟩ := hW _ h1 h2 h3 h4
    have hr0 : 0 < r := ha0.trans hr.1
    have hr1 : r < 1 := hr.2.trans hρ1
    refine disc_cross hr0 hr1 hr' ?_
    rintro y ⟨hy, w, hw, rfl⟩
    obtain ⟨w', hw', hww⟩ := hnear z hbig' _ ((show sdist (pt z) (pt w) < δ from hy).trans_le hδ1)
    rw [← OnePoint.coe_injective hw'] at hww
    refine ⟨w, ⟨hw, ?_⟩, rfl⟩
    have hzre : z - (z.re : ℂ) = (z.im : ℂ) * I := by
      apply Complex.ext <;> simp
    have hzn : ‖z - (z.re : ℂ)‖ = z.im := by
      rw [hzre, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hz0]
    calc ‖w - (z.re : ℂ)‖ = ‖(w - z) + (z - z.re)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖w - z‖ + ‖z - z.re‖ := norm_add_le _ _
      _ < r := by linarith [hr.1]
  · left
    have hlow' : ρ ^ 2 / 2 ≤ z.im := not_lt.1 hlow
    intro y hy hxy
    obtain ⟨w, rfl, hww⟩ := hnear z hbig' y (hxy.trans_le hδ1)
    have hs : 0 < ρ ^ 2 / 2 := by positivity
    have hlt : ‖w - z‖ < ρ ^ 2 / 2 := by linarith
    have h := schwarz_step hg hU hs hlow' hlt
    have hc : 2 / (ρ ^ 2 / 2) * (ω * (ρ ^ 2 / 2) / 4) = ω / 2 := by
      field_simp
      try ring
    calc _ ≤ 2 / (ρ ^ 2 / 2) * ‖w - z‖ := h
      _ ≤ 2 / (ρ ^ 2 / 2) * (ω * (ρ ^ 2 / 2) / 4) :=
        mul_le_mul_of_nonneg_left (hww.le.trans hκω) (by positivity)
      _ ≤ ω := by linarith

/-- A curve from outside `N` which ends inside `N` crosses the relative boundary of `N`. -/
theorem crossing {c : Curve} {N Γ : Set Sph} {δ : ℝ} (hδ : 0 < δ) (hN : IsOpen N)
    (_hNh : N ⊆ half) (hNΓ : closure N ∩ half ⊆ N ∪ Γ) (hs : c.start ∉ N)
    (hrun : c.run '' Ico 0 1 ⊆ half) (hx : sBall c.finish δ ∩ half ⊆ N) :
    ∃ t ∈ Ico (0 : ℝ) 1, c.run t ∈ Γ := by
  have hcont := N17_2Window.continuous_run c
  have hO : IsOpen (sBall c.finish δ) :=
    isOpen_lt (N19_2.continuous_sdist_right _) continuous_const
  have hmem : c.finish ∈ sBall c.finish δ :=
    show sdist c.finish c.finish < δ by rw [CurveBorel.sdist_self]; exact hδ
  have hev : ∀ᶠ t in 𝓝 (1 : ℝ), c.run t ∈ sBall c.finish δ :=
    hcont.continuousAt.preimage_mem_nhds (hO.mem_nhds hmem)
  obtain ⟨e, he, hb⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨t₁, ht₁0, ht₁1, hd⟩ : ∃ t₁ : ℝ, 0 ≤ t₁ ∧ t₁ < 1 ∧ dist t₁ 1 < e := by
    refine ⟨1 - min (e / 2) (1 / 2), ?_, ?_, ?_⟩
    · linarith [min_le_right (e / 2) (1 / 2)]
    · linarith [lt_min (half_pos he) (one_half_pos (α := ℝ))]
    · have h1 := min_le_left (e / 2) (1 / 2)
      have h2 := lt_min (half_pos he) (one_half_pos (α := ℝ))
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  have hrun1 : c.run t₁ ∈ N := hx ⟨hb hd, hrun ⟨t₁, ⟨ht₁0, ht₁1⟩, rfl⟩⟩
  by_contra hno'
  have hno : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ∉ Γ := fun t ht h => hno' ⟨t, ht, h⟩
  have hP : IsPreconnected (c.run '' Icc 0 t₁) := isPreconnected_Icc.image _ hcont.continuousOn
  have hPh : c.run '' Icc 0 t₁ ⊆ half := (image_mono (Icc_subset_Ico_right ht₁1)).trans hrun
  have hPΓ : ∀ q ∈ c.run '' Icc 0 t₁, q ∉ Γ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hno t ⟨ht.1, ht.2.trans_lt ht₁1⟩
  have hsplit : c.run '' Icc 0 t₁ ⊆ N ∪ (half \ closure N) := by
    intro q hq
    by_cases hqN : q ∈ closure N
    · rcases hNΓ ⟨hqN, hPh hq⟩ with h | h
      · exact Or.inl h
      · exact absurd h (hPΓ q hq)
    · exact Or.inr ⟨hPh hq, hqN⟩
  have hsub := hP.subset_left_of_subset_union hN (half_open.sdiff isClosed_closure)
    (Set.disjoint_left.2 fun q hq hq' => hq'.2 (subset_closure hq)) hsplit
    ⟨c.run t₁, ⟨t₁, ⟨ht₁0, le_rfl⟩, rfl⟩, hrun1⟩
  exact hs (hsub ⟨0, ⟨le_rfl, ht₁0⟩, rfl⟩)

/-- A finite point lies in the image of a plane set exactly when its coordinate lies in the set. -/
theorem jpt_mem_image {A : Set ℂ} {z : ℂ} : pt z ∈ pt '' A ↔ z ∈ A :=
  ⟨fun ⟨_, h, he⟩ => OnePoint.coe_injective he ▸ h, fun h => ⟨z, h, rfl⟩⟩

/-- The pole is not in the image of a plane set. -/
theorem jpole_not_image {A : Set ℂ} : pole ∉ pt '' A := fun ⟨_, _, he⟩ =>
  OnePoint.coe_ne_infty _ he

/-- Components of plane sets are components of their images on the sphere. -/
theorem jpt_image_cc (S : Set ℂ) (z : ℂ) :
    pt '' connectedComponentIn S z = connectedComponentIn (pt '' S) (pt z) := by
  have hp : pole ∉ connectedComponentIn (pt '' S) (pt z) := fun h => by
    obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ h
    exact OnePoint.coe_ne_infty w hw
  have h1 := SphereRiemann.preimage_pt_connectedComponentIn hp
  rw [preimage_image_eq (f := pt) S OnePoint.coe_injective] at h1
  rw [← h1, image_preimage_eq_of_subset]
  intro x hx
  obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hx
  exact ⟨w, hw⟩

/-- A plane component lies in the corresponding component on the sphere. -/
theorem jcomp_sub {A : Set ℂ} (x : ℂ) :
    pt '' connectedComponentIn Aᶜ x ⊆ connectedComponentIn (pt '' A)ᶜ (pt x) := by
  rw [jpt_image_cc]
  refine connectedComponentIn_mono _ ?_
  rintro _ ⟨z, hz, rfl⟩ h
  exact hz (jpt_mem_image.1 h)

open Metric in
/-- The outside of a closed disc is not empty. -/
theorem jout_ne (R : ℝ) (hR : 0 ≤ R) : ((closedBall (0 : ℂ) R)ᶜ).Nonempty := by
  refine ⟨((R + 1 : ℝ) : ℂ), fun h => ?_⟩
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h
  linarith

open Metric in
/-- The outside of a disk together with the pole is connected on the sphere. -/
theorem jout_conn (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected (insert pole (pt '' (closedBall c R)ᶜ)) := by
  have h1 : IsPreconnected (closedBall c R)ᶜ := N74_1Cross.isPreconnected_compl_closedBall c hR
  refine (h1.image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _)
    (insert_subset ?_ subset_closure)
  have hlim : Tendsto (fun s : ℝ => pt (c + (s : ℂ))) atTop (𝓝 pole) := by
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact]
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop c ?_
    refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hs]; rfl
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop R] with s hs
  refine ⟨_, fun h => ?_, rfl⟩
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
    Real.norm_of_nonneg (hR.trans hs.le)] at h
  linarith

open Metric in
/-- A bounded component of the plane is a component of the sphere. -/
theorem jcomp_bdd {A : Set ℂ} (hA : IsCompact A) {x y : ℂ} (hx : x ∉ A)
    (hb : Bornology.IsBounded (connectedComponentIn Aᶜ x))
    (h : pt y ∈ connectedComponentIn (pt '' A)ᶜ (pt x)) :
    y ∈ connectedComponentIn Aᶜ x := by
  set E := connectedComponentIn Aᶜ x
  have hEo : IsOpen E := hA.isClosed.isOpen_compl.connectedComponentIn
  have hxE : x ∈ E := mem_connectedComponentIn hx
  have hcl : IsCompact (closure E) := hb.isCompact_closure
  have hclE : closure E ⊆ E ∪ A := fun z hz => by
    by_cases hzA : z ∈ A
    · exact Or.inr hzA
    · left
      have h1 : IsPreconnected (insert z E) :=
        isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
          (insert_subset hz subset_closure)
      exact h1.subset_connectedComponentIn (Or.inr hxE)
        (insert_subset hzA (connectedComponentIn_subset _ _)) (Or.inl rfl)
  by_contra hy
  have h2 := (isPreconnected_connectedComponentIn (F := (pt '' A)ᶜ) (x := pt x)).subset_or_subset
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ hEo)
    (hcl.image OnePoint.continuous_coe).isClosed.isOpen_compl
    (disjoint_left.2 fun _ h1 h2 => h2 (image_mono subset_closure h1)) (fun z hz => by
      by_cases h1 : z ∈ pt '' closure E
      · obtain ⟨w, hw, rfl⟩ := h1
        rcases hclE hw with h1 | h1
        · exact Or.inl ⟨w, h1, rfl⟩
        · exact (connectedComponentIn_subset _ _ hz ⟨w, h1, rfl⟩).elim
      · exact Or.inr h1)
  rcases h2 with h2 | h2
  · exact hy (jpt_mem_image.1 (h2 h))
  · exact h2 (mem_connectedComponentIn fun h => hx (jpt_mem_image.1 h)) ⟨x, subset_closure hxE, rfl⟩

open Metric in
/-- The components of the plane are read on the sphere. -/
theorem jcomp_iff {A : Set ℂ} (hA : IsCompact A) {x y : ℂ}
    (h : pt y ∈ connectedComponentIn (pt '' A)ᶜ (pt x)) : y ∈ connectedComponentIn Aᶜ x := by
  have hx : x ∉ A := fun h1 => (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩) (mem_image_of_mem _ h1)
  have hy : y ∉ A := fun h1 => connectedComponentIn_subset _ _ h (mem_image_of_mem _ h1)
  by_cases hbx : Bornology.IsBounded (connectedComponentIn Aᶜ x)
  · exact jcomp_bdd hA hx hbx h
  have h' : pt x ∈ connectedComponentIn (pt '' A)ᶜ (pt y) := by
    rw [← connectedComponentIn_eq h]; exact mem_connectedComponentIn fun h => hx (jpt_mem_image.1 h)
  by_cases hby : Bornology.IsBounded (connectedComponentIn Aᶜ y)
  · have h1 := jcomp_bdd hA hy hby h'
    rw [← connectedComponentIn_eq h1]
    exact mem_connectedComponentIn hy
  obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall 0
  have hout : IsPreconnected (closedBall (0 : ℂ) (max R 0))ᶜ :=
    N74_1Cross.isPreconnected_compl_closedBall 0 (le_max_right _ _)
  have hsub : (closedBall (0 : ℂ) (max R 0))ᶜ ⊆ Aᶜ :=
    compl_subset_compl.2 (hR.trans (closedBall_subset_closedBall (le_max_left _ _)))
  have key : ∀ v, v ∉ A → ¬ Bornology.IsBounded (connectedComponentIn Aᶜ v) →
      (closedBall (0 : ℂ) (max R 0))ᶜ ⊆ connectedComponentIn Aᶜ v := fun v hv hb => by
    obtain ⟨w, hw, hwo⟩ : ∃ w ∈ connectedComponentIn Aᶜ v, w ∉ closedBall (0 : ℂ) (max R 0) := by
      by_contra! h0; exact hb (isBounded_closedBall.subset h0)
    rw [connectedComponentIn_eq hw]
    exact hout.subset_connectedComponentIn hwo hsub
  obtain ⟨p, hp⟩ := jout_ne (max R 0) (le_max_right _ _)
  rw [connectedComponentIn_eq (key x hx hbx hp), ← connectedComponentIn_eq (key y hy hby hp)]
  exact mem_connectedComponentIn hy

open Metric in
/-- Janiszewski's theorem for compact plane sets, read on the sphere. -/
theorem jan_sph' {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) (hAB : IsPreconnected (A ∩ B))
    {x y : Sph} (hx : x ∉ pt '' (A ∪ B)) (hy : y ∉ pt '' (A ∪ B))
    (h1 : y ∈ connectedComponentIn (pt '' A)ᶜ x) (h2 : y ∈ connectedComponentIn (pt '' B)ᶜ x) :
    y ∈ connectedComponentIn (pt '' (A ∪ B))ᶜ x := by
  -- every point is joined to a point of the plane
  have rep : ∀ v : Sph, v ∉ pt '' (A ∪ B) →
      ∃ w : ℂ, pt w ∈ connectedComponentIn (pt '' (A ∪ B))ᶜ v := by
    intro v hv
    induction v using OnePoint.rec with
    | coe w => exact ⟨w, mem_connectedComponentIn hv⟩
    | infty =>
      obtain ⟨R, hR⟩ := (hA.union hB).isBounded.subset_closedBall 0
      have hR' := hR.trans (closedBall_subset_closedBall (le_max_left R 0))
      obtain ⟨p, hp⟩ := jout_ne (max R 0) (le_max_right _ _)
      refine ⟨p, (jout_conn 0 (le_max_right R 0)).subset_connectedComponentIn (Or.inl rfl) ?_
        (Or.inr ⟨p, hp, rfl⟩)⟩
      rintro _ (rfl | ⟨w, hw, rfl⟩) h
      · exact jpole_not_image h
      · exact hw (hR' (jpt_mem_image.1 h))
  obtain ⟨x', hx'⟩ := rep x hx
  obtain ⟨y', hy'⟩ := rep y hy
  have move : ∀ C ⊆ A ∪ B, y ∈ connectedComponentIn (pt '' C)ᶜ x →
      pt y' ∈ connectedComponentIn (pt '' C)ᶜ (pt x') := by
    intro C hC h
    have hm : (pt '' (A ∪ B))ᶜ ⊆ (pt '' C)ᶜ := compl_subset_compl.2 (image_mono hC)
    rw [← connectedComponentIn_eq (connectedComponentIn_mono _ hm hx'), connectedComponentIn_eq h]
    exact connectedComponentIn_mono _ hm hy'
  have h3 := QuantumZipper.CA.Topo.janiszewski hA hB hAB (a := x') (b := y')
    (fun h => connectedComponentIn_subset _ _ hx' (jpt_mem_image.2 h))
    (fun h => connectedComponentIn_subset _ _ hy' (jpt_mem_image.2 h))
    (jcomp_iff hA (move A subset_union_left h1)) (jcomp_iff hB (move B subset_union_right h2))
  have h4 : pt y' ∈ connectedComponentIn (pt '' (A ∪ B))ᶜ (pt x') :=
    jcomp_sub x' (mem_image_of_mem _ h3)
  rw [connectedComponentIn_eq hx', connectedComponentIn_eq h4, ← connectedComponentIn_eq hy']
  exact mem_connectedComponentIn hy

/-- The exchange of `0` and the pole as a homeomorphism of the sphere. -/
def exchHomeo : Sph ≃ₜ Sph where
  toFun := exchange
  invFun := exchange
  left_inv := fun x => N3_2.exchange_exchange x
  right_inv := fun x => N3_2.exchange_exchange x
  continuous_toFun := N17_2Rev.continuous_exchange
  continuous_invFun := N17_2Rev.continuous_exchange

/-- A homeomorphism of the sphere sending the finite point `pt z₀` to the pole. -/
def sendHomeo (z₀ : ℂ) : Sph ≃ₜ Sph :=
  (Homeomorph.addRight (-z₀)).onePointCongr.trans exchHomeo

theorem sendHomeo_pt (z₀ : ℂ) : sendHomeo z₀ (pt z₀) = pole := by
  show exchange (pt (z₀ + -z₀)) = pole
  rw [add_neg_cancel]
  exact N6_3.exchange_zero

/-- Janiszewski's theorem on the sphere, for closed sets missing a point which a homeomorphism
sends to the pole. -/
theorem jan_gen (M : Sph ≃ₜ Sph) {q : Sph} (hq : M q = pole) {A B : Set Sph} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : IsPreconnected (A ∩ B)) (h0 : q ∉ A ∪ B) {x y : Sph}
    (hx : x ∉ A ∪ B) (hy : y ∉ A ∪ B) (h1 : y ∈ connectedComponentIn Aᶜ x)
    (h2 : y ∈ connectedComponentIn Bᶜ x) : y ∈ connectedComponentIn (A ∪ B)ᶜ x := by
  let P : Set Sph → Set ℂ := fun K => pt ⁻¹' (M '' K)
  have hP : ∀ K : Set Sph, q ∉ K → pt '' P K = M '' K := fun K hK => by
    refine Subset.antisymm (image_preimage_subset _ _) ?_
    rintro _ ⟨k, hk, rfl⟩
    have hne : M k ≠ pole := fun e => hK (by
      have e1 : k = q := M.injective (e.trans hq.symm)
      exact e1 ▸ hk)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    exact ⟨z, show pt z ∈ M '' K from (show pt z = M k from hz) ▸ ⟨k, hk, rfl⟩, hz⟩
  have hc : ∀ K : Set Sph, q ∉ K → IsClosed K → IsCompact (P K) := fun K hK hcl => by
    have h3 : IsCompact (pt '' P K) := by rw [hP K hK]; exact hcl.isCompact.image M.continuous
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff).2 h3
  have ha : q ∉ A := fun h => h0 (Or.inl h)
  have hb : q ∉ B := fun h => h0 (Or.inr h)
  have hcomp : ∀ (K : Set Sph) (u v : Sph), u ∉ K →
      (v ∈ connectedComponentIn Kᶜ u ↔ M v ∈ connectedComponentIn (M '' K)ᶜ (M u)) :=
    fun K u v hu => by
      have e : (M '' K)ᶜ = M '' Kᶜ := (image_compl_eq M.bijective).symm
      rw [e, ← M.image_connectedComponentIn (show u ∈ Kᶜ from hu)]
      exact (M.injective.mem_set_image).symm
  have hPi : P A ∩ P B = P (A ∩ B) := by
    show pt ⁻¹' _ ∩ pt ⁻¹' _ = pt ⁻¹' _
    rw [← preimage_inter, ← image_inter M.injective]
  have hPu : P A ∪ P B = P (A ∪ B) := by
    show pt ⁻¹' _ ∪ pt ⁻¹' _ = pt ⁻¹' _
    rw [← preimage_union, ← image_union]
  have hi : IsPreconnected (P A ∩ P B) := by
    rw [hPi]
    have h3 : IsPreconnected (pt '' P (A ∩ B)) := by
      rw [hP _ fun h => ha h.1]; exact hAB.image _ M.continuous.continuousOn
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image).1 h3
  have key := jan_sph' (x := M x) (y := M y) (hc A ha hA) (hc B hb hB) hi
    (by rw [hPu, hP _ h0]; exact fun h => hx (M.injective.mem_set_image.1 h))
    (by rw [hPu, hP _ h0]; exact fun h => hy (M.injective.mem_set_image.1 h))
    (by rw [hP _ ha]; exact (hcomp A x y fun h => hx (Or.inl h)).1 h1)
    (by rw [hP _ hb]; exact (hcomp B x y fun h => hx (Or.inr h)).1 h2)
  rw [hPu, hP _ h0] at key
  exact (hcomp _ x y hx).2 key

/-- The chart sends open subsets of the half plane to open sets. -/
theorem chart_open_sph {f : SphereMap} {V : Set Sph} (h : IsUniformization f half V)
    (hV : pole ∉ V) {S : Set Sph} (hS : IsOpen S) (hSh : S ⊆ half) : IsOpen (f '' S) := by
  have e : pt '' (pt ⁻¹' S) = S := by
    rw [image_preimage_eq_iff]
    intro x hx
    obtain ⟨z, -, rfl⟩ := hSh hx
    exact ⟨z, rfl⟩
  have hB : IsOpen (pt ⁻¹' S) := hS.preimage OnePoint.continuous_coe
  have h1 := chart_open h hV hB (fun z hz => pt_half_iff.1 (hSh hz))
  rwa [e] at h1

/-- Janiszewski: the image of the cut off piece is separated from `p₀` by the image of the
crosscut together with a continuum of the cut joining its ends. -/
theorem janiszewski {g : SphereMap} {U N Γ α : Set Sph} {e₁ e₂ p₀ : Sph}
    (hg : Extended g half U) (hU : U ⊆ half) (hp : g (pt I) = p₀) (hN : IsOpen N)
    (hNh : N ⊆ half) (hNΓ : closure N ∩ half ⊆ N ∪ Γ) (hIN : pt I ∉ N) (hIΓ : pt I ∉ Γ)
    (hΓ : Γ ⊆ closure half) (hΓc : IsCompact Γ) (hΓe : ∀ p ∈ Γ, p ∉ half → p = e₁ ∨ p = e₂)
    (hα : IsPreconnected α) (hαU : Disjoint (closure α) U) (h₁ : g e₁ ∈ α) (h₂ : g e₂ ∈ α) :
    ∀ n ∈ N, g n ∉ connectedComponentIn (g '' Γ ∪ closure α)ᶜ p₀ := by
  intro n hn hcomp
  have hUo : IsOpen U := hg.1.2.1.1
  have hUc : IsConnected U := hg.1.2.1.2
  have hbij := hg.1.2.2.1
  have hV : pole ∉ U := fun h => pole_not_half (hU h)
  have hIh : pt I ∈ half := ⟨I, by show (0 : ℝ) < Complex.I.im; rw [Complex.I_im]; exact one_pos, rfl⟩
  have hp₀U : p₀ ∈ U := by rw [← hp]; exact hbij.mapsTo hIh
  have hgΓ : ∀ p ∈ Γ, g p ∉ U → p = e₁ ∨ p = e₂ := fun p hp' hpU =>
    hΓe p hp' fun h => hpU (hbij.mapsTo h)
  have hAc : IsClosed (g '' Γ ∪ closure α) :=
    ((hΓc.image_of_continuousOn (hg.2.mono hΓ)).isClosed).union isClosed_closure
  have hAB : (g '' Γ ∪ closure α) ∩ Uᶜ = closure α := by
    apply Subset.antisymm
    · rintro q ⟨⟨p, hp', rfl⟩ | hq, hqU⟩
      · rcases hgΓ p hp' hqU with rfl | rfl
        · exact subset_closure h₁
        · exact subset_closure h₂
      · exact hq
    · intro q hq
      exact ⟨Or.inr hq, Set.disjoint_left.1 hαU hq⟩
  have hp₀A : p₀ ∉ g '' Γ ∪ closure α := by
    rintro (⟨p, hp', e⟩ | h)
    · have hpU : g p ∈ U := by rw [e]; exact hp₀U
      have hph : p ∈ half := chart_bd hg hV p (hΓ hp') hpU
      have e2 : p = pt I := hbij.injOn hph hIh (e.trans hp.symm)
      exact hIΓ (by rw [← e2]; exact hp')
    · exact Set.disjoint_left.1 hαU h hp₀U
  have hgnU : g n ∈ U := hbij.mapsTo (hNh hn)
  have hgnA : g n ∉ g '' Γ ∪ closure α := connectedComponentIn_subset _ _ hcomp
  have h2 : g n ∈ connectedComponentIn Uᶜᶜ p₀ := by
    rw [compl_compl]
    exact hUc.isPreconnected.subset_connectedComponentIn hp₀U subset_rfl hgnU
  have hp0 : p₀ ∉ (g '' Γ ∪ closure α) ∪ Uᶜ := fun h => h.elim hp₀A fun h' => h' hp₀U
  obtain ⟨z₀, -, hz₀⟩ := hU hp₀U
  have hM : sendHomeo z₀ p₀ = pole := by rw [← hz₀]; exact sendHomeo_pt z₀
  have key := jan_gen (sendHomeo z₀) hM hAc hUo.isClosed_compl
    (by rw [hAB]; exact hα.closure) hp0 hp0 (fun h => h.elim hgnA fun h' => h' hgnU) hcomp h2
  have hO₁ : IsOpen (g '' N) := chart_open_sph hg.1 hV hN hNh
  have hO₂ : IsOpen (g '' (half \ closure N)) :=
    chart_open_sph hg.1 hV (half_open.sdiff isClosed_closure) sdiff_subset
  have hdisj : Disjoint (g '' N) (g '' (half \ closure N)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    have e2 : b = a := hbij.injOn hb.1 (hNh ha) e
    exact hb.2 (by rw [e2]; exact subset_closure ha)
  have hQsub : connectedComponentIn ((g '' Γ ∪ closure α) ∪ Uᶜ)ᶜ p₀ ⊆
      g '' N ∪ g '' (half \ closure N) := by
    intro u hu
    have hu' := connectedComponentIn_subset _ _ hu
    have huA : u ∉ g '' Γ ∪ closure α := fun h => hu' (Or.inl h)
    have huU : u ∈ U := by
      by_contra h
      exact hu' (Or.inr h)
    obtain ⟨v, hv, rfl⟩ := hbij.surjOn huU
    by_cases hcl : v ∈ closure N
    · rcases hNΓ ⟨hcl, hv⟩ with h1 | h1
      · exact Or.inl ⟨v, h1, rfl⟩
      · exact (huA (Or.inl ⟨v, h1, rfl⟩)).elim
    · exact Or.inr ⟨v, ⟨hv, hcl⟩, rfl⟩
  have hIcl : pt I ∉ closure N := fun h => by
    rcases hNΓ ⟨h, hIh⟩ with h1 | h1
    · exact hIN h1
    · exact hIΓ h1
  have hp₀O₂ : p₀ ∈ g '' (half \ closure N) := ⟨pt I, ⟨hIh, hIcl⟩, hp⟩
  have hsub := isPreconnected_connectedComponentIn.subset_right_of_subset_union hO₁ hO₂ hdisj
    hQsub ⟨p₀, mem_connectedComponentIn hp0, hp₀O₂⟩
  exact Set.disjoint_left.1 hdisj ⟨n, hn, rfl⟩ (hsub key)

/-- Every point of the sphere is a point of the closed unit disc, or is sent into it by the
exchange of `0` and the pole. -/
theorem sph_cases (a : Sph) : (∃ z : ℂ, a = pt z ∧ ‖z‖ ≤ 1) ∨ (∃ z : ℂ, exchange a = pt z ∧ ‖z‖ ≤ 1) := by
  induction a using OnePoint.rec with
  | infty => exact Or.inr ⟨0, N6_3.exchange_pole, by simp⟩
  | coe z =>
    by_cases hz : ‖z‖ ≤ 1
    · exact Or.inl ⟨z, rfl, hz⟩
    · have hz1 : 1 < ‖z‖ := not_le.1 hz
      have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz1; linarith
      refine Or.inr ⟨-z⁻¹, N6_3.exchange_pt hz0, ?_⟩
      rw [norm_neg, norm_inv]
      exact ((inv_lt_one₀ (by linarith)).2 hz1).le

/-- Near a point of the closed unit disc, a small set does not separate two points far from it. -/
theorem far_core (R : ℝ) (hR : 0 < R) : ∃ Rk > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ (p w : Sph) (K : Set Sph),
    K ⊆ sBall (pt z) Rk → R ≤ sdist (pt z) p → R ≤ sdist (pt z) w →
      w ∈ connectedComponentIn Kᶜ p := by
  obtain ⟨δ, hδ, hnear⟩ := near_pt 1 (R / 8) (by positivity)
  refine ⟨δ, hδ, fun z hz p w K hK hp hw => ?_⟩
  have hS := jout_conn z (show (0 : ℝ) ≤ R / 8 by positivity)
  have h4 : Real.pi * (R / 8) ≤ R / 2 := by nlinarith [Real.pi_le_four]
  have hmem : ∀ y : Sph, R ≤ sdist (pt z) y →
      y ∈ insert pole (pt '' (Metric.closedBall z (R / 8))ᶜ) := by
    intro y hy
    induction y using OnePoint.rec with
    | infty => exact Set.mem_insert _ _
    | coe v =>
      refine Set.mem_insert_of_mem _ ⟨v, fun hv => ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      have h1 := N24_5.sdist_pt_le z v
      rw [norm_sub_rev] at h1
      have h2 : Real.pi * ‖v - z‖ ≤ Real.pi * (R / 8) :=
        mul_le_mul_of_nonneg_left hv Real.pi_pos.le
      have h3 : sdist (pt z) (↑v) ≤ R / 2 := by
        have : sdist (pt z) (↑v) = sdist (pt z) (pt v) := rfl
        linarith
      linarith
  have hSK : insert pole (pt '' (Metric.closedBall z (R / 8))ᶜ) ⊆ Kᶜ := by
    intro y hy hyK
    obtain ⟨v, rfl, hv⟩ := hnear z hz y (hK hyK)
    rcases hy with h | ⟨u, hu, e⟩
    · exact OnePoint.coe_ne_infty v h
    · rw [OnePoint.coe_injective e] at hu
      exact hu (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith)
  exact hS.subset_connectedComponentIn (hmem p hp) hSK (hmem w hw)

/-- A small set does not separate two points far from it. -/
theorem far_joined (R : ℝ) (hR : 0 < R) : ∃ Rk > 0, ∀ (a p w : Sph) (K : Set Sph),
    K ⊆ sBall a Rk → R ≤ sdist a p → R ≤ sdist a w → w ∈ connectedComponentIn Kᶜ p := by
  obtain ⟨Rk, hRk, hcore⟩ := far_core R hR
  refine ⟨Rk, hRk, fun a p w K hK hp hw => ?_⟩
  rcases sph_cases a with ⟨z, rfl, hz⟩ | ⟨z, hz', hz⟩
  · exact hcore z hz p w K hK hp hw
  have hK' : exchange '' K ⊆ sBall (pt z) Rk := by
    rintro _ ⟨k, hk, rfl⟩
    show sdist (pt z) (exchange k) < Rk
    rw [← hz', N6_3.iso_exchange]
    exact hK hk
  have hp' : R ≤ sdist (pt z) (exchange p) := by rw [← hz', N6_3.iso_exchange]; exact hp
  have hw' : R ≤ sdist (pt z) (exchange w) := by rw [← hz', N6_3.iso_exchange]; exact hw
  have h := hcore z hz _ _ _ hK' hp' hw'
  have hpre := (isPreconnected_connectedComponentIn (F := (exchange '' K)ᶜ)
    (x := exchange p)).image exchange N17_2Rev.continuous_exchange.continuousOn
  have hpin : exchange p ∈ connectedComponentIn (exchange '' K)ᶜ (exchange p) :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)
  refine hpre.subset_connectedComponentIn ⟨_, hpin, N3_2.exchange_exchange p⟩ ?_
    ⟨_, h, N3_2.exchange_exchange w⟩
  rintro _ ⟨y, hy, rfl⟩ hyK
  exact connectedComponentIn_subset _ _ hy ⟨_, hyK, N3_2.exchange_exchange y⟩

end RoomHelpers

theorem window_equicontinuity {W V : Set Sph} (hW : IsOpen W) (hV : closure V ⊆ W)
    {m : ℝ → ℝ} (hm : ∀ ε > 0, 0 < m ε) {p₀ : Sph} {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ ε > 0, ∃ δ > 0, ∀ C U : Set Sph, IsClosed C → halfᶜ ⊆ C → locallyJoined C W m →
      IsComp Cᶜ U → Disjoint (sBall p₀ ρ) C → p₀ ∈ U →
      ∀ g : SphereMap, Extended g half U → g (pt I) = p₀ →
        ∀ c : Curve, c.start = pt I → c.run '' Ico 0 1 ⊆ half → c.finish ∈ closure half →
          g '' c.trace ⊆ V →
          ∀ y ∈ closure half, sdist c.finish y < δ → sdist (g c.finish) (g y) < ε := by
  intro ε hε
  obtain ⟨η, hη, hηW⟩ := margin hW hV
  set R := min (ε / 3) ρ with hRdef
  have hR : 0 < R := lt_min (by positivity) hρ
  have hRε : R ≤ ε / 3 := min_le_left _ _
  have hRρ : R ≤ ρ := min_le_right _ _
  obtain ⟨Rk, hRk, hfar⟩ := far_joined R hR
  set ε' := Rk / 2 with hε'def
  have hε' : 0 < ε' := by positivity
  set μ := min (min η (m ε')) (min (Rk / 2) ε) with hμdef
  have hμ : 0 < μ := lt_min (lt_min hη (hm ε' hε')) (lt_min (by positivity) hε)
  have hμ1 : μ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hμ2 : μ ≤ m ε' := (min_le_left _ _).trans (min_le_right _ _)
  have hμ3 : μ ≤ Rk / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hμ4 : μ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ω, hω, hround⟩ := sdist_lt_of_round μ hμ
  obtain ⟨δ, hδ, hsplit⟩ := split ω hω
  refine ⟨δ, hδ, ?_⟩
  intro C U hC hCh hJ hCU hρC hp₀ g hg hgp c hcs hcrun hcf hcV y hy hxy
  have hUC : U ⊆ Cᶜ := by
    obtain ⟨z, -, rfl⟩ := hCU
    exact connectedComponentIn_subset _ _
  have hU : U ⊆ half := fun u hu => by
    by_contra hn
    exact hUC hu (hCh hn)
  have hgcl := chart_closure hg hU
  rcases hsplit g U hg hU c.finish hcf with hcase |
      ⟨N, Γ, e₁, e₂, hN, hNh, hNΓ, hIN, hIΓ, hΓ, hΓc, he₁, he₂, he₁h, he₂h, hΓe, hdiam, hball⟩
  · exact (hround _ (hgcl _ hcf) _ (hgcl _ hy) (hcase y hy hxy)).trans_le hμ4
  obtain ⟨t, ht, htΓ⟩ := crossing hδ hN hNh hNΓ (by rw [hcs]; exact hIN) hcrun hball
  have htr : c.run t ∈ c.trace := (mem_image_of_mem c.run (Ico_subset_Icc_self ht) :)
  have hγV : g (c.run t) ∈ V := hcV (mem_image_of_mem g htr)
  have ha : g e₁ ∈ C := chart_edge hC hCU hg hU e₁ (hΓ he₁) he₁h
  have hb : g e₂ ∈ C := chart_edge hC hCU hg hU e₂ (hΓ he₂) he₂h
  have hsd : ∀ p ∈ Γ, ∀ q ∈ Γ, sdist (g p) (g q) < μ := fun p hp q hq =>
    hround _ (hgcl _ (hΓ hp)) _ (hgcl _ (hΓ hq)) (hdiam p hp q hq)
  have haW : g e₁ ∈ W := hηW _ hγV _ ((hsd _ htΓ _ he₁).trans_le hμ1)
  have hbW : g e₂ ∈ W := hηW _ hγV _ ((hsd _ htΓ _ he₂).trans_le hμ1)
  obtain ⟨α, hα, haα, hbα, hαC⟩ :=
    hJ ε' hε' (g e₁) ⟨ha, haW⟩ (g e₂) ⟨hb, hbW⟩ ((hsd _ he₁ _ he₂).trans_le hμ2)
  have hαcl : closure α ⊆ C := closure_minimal (fun q hq => (hαC hq).1) hC
  have hαU : Disjoint (closure α) U :=
    Set.disjoint_left.2 fun q hq hqU => hUC hqU (hαcl hq)
  have hjan := janiszewski hg hU hgp hN hNh hNΓ hIN hIΓ hΓ hΓc hΓe hα hαU haα hbα
  have hK : g '' Γ ∪ closure α ⊆ sBall (g e₁) Rk := by
    rintro q (⟨p, hp, rfl⟩ | hq)
    · show sdist (g e₁) (g p) < Rk
      have := hsd _ he₁ _ hp
      linarith
    · show sdist (g e₁) q < Rk
      have hsub : closure α ⊆ {q | sdist (g e₁) q ≤ ε'} :=
        closure_minimal (fun q hq => show sdist (g e₁) q ≤ ε' from le_of_lt (hαC hq).2)
          (isClosed_le (N19_2.continuous_sdist_right _) continuous_const)
      have : sdist (g e₁) q ≤ ε' := hsub hq
      linarith
  have hp₀far : R ≤ sdist (g e₁) p₀ := by
    by_contra hlt'
    have hlt : sdist (g e₁) p₀ < R := not_le.1 hlt'
    have h1 : g e₁ ∈ sBall p₀ ρ := by
      show sdist p₀ (g e₁) < ρ
      rw [CurveBorel.sdist_comm]
      linarith
    exact Set.disjoint_left.1 hρC h1 ha
  have hNball : ∀ n ∈ N, sdist (g e₁) (g n) ≤ R := by
    intro n hn
    by_contra hge'
    have hge : R < sdist (g e₁) (g n) := not_le.1 hge'
    exact hjan n hn (hfar _ _ _ _ hK hp₀far hge.le)
  have hclose : ∀ q ∈ closure half, sdist c.finish q < δ → sdist (g e₁) (g q) ≤ R := by
    intro q hq hqd
    have hO : IsOpen (sBall c.finish δ) :=
      isOpen_lt (N19_2.continuous_sdist_right _) continuous_const
    have hq1 : q ∈ closure (sBall c.finish δ ∩ half) := hO.inter_closure ⟨hqd, hq⟩
    have hcont : ContinuousWithinAt g (sBall c.finish δ ∩ half) q :=
      (hg.2 q hq).mono (inter_subset_right.trans subset_closure)
    have hq2 := hcont.mem_closure_image hq1
    have hsub : g '' (sBall c.finish δ ∩ half) ⊆ {w | sdist (g e₁) w ≤ R} := by
      rintro _ ⟨n, hn, rfl⟩
      exact hNball n (hball hn)
    exact closure_minimal hsub (isClosed_le (N19_2.continuous_sdist_right _) continuous_const) hq2
  have h1 := hclose c.finish hcf (by rw [CurveBorel.sdist_self]; exact hδ)
  have h2 := hclose y hy hxy
  have h3 := CurveBorel.sdist_triangle (g c.finish) (g e₁) (g y)
  have h4 := CurveBorel.sdist_comm (g c.finish) (g e₁)
  linarith

end Lib.N11_4F.Room
end IGBlueprint
#print axioms IGBlueprint.Lib.N11_4F.Room.window_equicontinuity
