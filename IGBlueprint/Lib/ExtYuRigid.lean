import IGBlueprint.Lib.ExtYuBranch
import IGBlueprint.Lib.ExtYuPocket
import InteractingSLE.Spec.Sec5.Aux61TwoSReflect

/-!
# Two curves that share an arc

If two chords of the half-plane agree near a point of `ℍ` and there two functions with the pocket means of
the two chords have a constant difference `a`, then `a` is `(±1 ± 1) λ` up to a multiple of `2πχ`: the two
charts differ near the point by a map with a positive real derivative.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Complex
open scoped Real Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N6_6Region IGBlueprint.Lib.N4_5J
open InteractingSLE

variable {c : Curve} {p : Pocket}

theorem value_cont (z : ℂ) : ContinuousAt value (pt z) :=
  OnePoint.continuousAt_coe.2 (by
    have h : (value ∘ fun x : ℂ => (x : OnePoint ℂ)) = id := rfl
    rw [h]; exact continuousAt_id)

theorem coord_tendsto (hp : p.ofChord c) {y : ℂ} (hy : y ∈ QuantumZipper.Hbar) {z : ℂ} (h : p.chart (pt y) = pt z) :
    ContinuousWithinAt (localCoord p.chart) QuantumZipper.Hbar y := by
  have h1 : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have h2 : ContinuousWithinAt (fun y : ℂ => p.chart (pt y)) QuantumZipper.Hbar y :=
    ContinuousWithinAt.comp (f := pt) (g := p.chart) (h1 _ (mem_Hbar_iff.2 hy))
      ptCont.continuousAt.continuousWithinAt fun y hy => mem_Hbar_iff.2 hy
  exact ContinuousAt.comp_continuousWithinAt (f := fun y : ℂ => p.chart (pt y)) (h ▸ value_cont z) h2

theorem undo_tendsto (hp : p.ofChord c) {z : ℂ} (hz : pt z ∈ closure (onSphere p.dom)) (hne : pt z ≠ p.exit) :
    ContinuousWithinAt (undo p) {y | pt y ∈ closure (onSphere p.dom)} z := by
  have h1 : ContinuousWithinAt (InverseOn p.chart (closure half)) (closure (onSphere p.dom)) (pt z) :=
    N6_6Branch.inverse_continuous hp _ hz
  obtain ⟨-, h2⟩ := inverse_mem hp hz
  have h3 : InverseOn p.chart (closure half) (pt z) ≠ pole := fun h => hne (by rw [← h2, h]; rfl)
  have h4 : ContinuousAt value (InverseOn p.chart (closure half) (pt z)) := by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h3
    rw [← hw]
    exact value_cont w
  have h5 : ContinuousWithinAt (fun y : ℂ => InverseOn p.chart (closure half) (pt y))
      {y | pt y ∈ closure (onSphere p.dom)} z :=
    ContinuousWithinAt.comp (f := pt) (g := InverseOn p.chart (closure half)) h1 ptCont.continuousAt.continuousWithinAt
      fun y hy => hy
  exact ContinuousAt.comp_continuousWithinAt (f := fun y : ℂ => InverseOn p.chart (closure half) (pt y)) h4 h5

/-- The reading of an interior point of the chord on the boundary of a pocket. -/
theorem undo_side (hp : p.ofChord c) {z : ℂ} (hz : pt z ∈ closure (onSphere p.dom)) (hzH : z ∈ QuantumZipper.H)
    (hzc : pt z ∈ c.trace) :
    ∃ x : ℝ, undo p z = x ∧ x ≠ 0 ∧ x ∉ p.side.ray ∧ p.chart (pt x) = pt z := by
  obtain ⟨hf, hl⟩ := left_contacts hp rfl
  have hsh : ∀ y : Sph, y ∈ shore p.side → pt z ≠ y := by
    rintro y hy rfl
    rcases shore_cases hy with h | ⟨x, -, h⟩
    · exact OnePoint.coe_ne_infty _ h
    · have : z = (x : ℂ) := ptInj h
      rw [this] at hzH; exact lt_irrefl (0:ℝ) hzH
  have hent : pt z ≠ p.entry := by
    have h1 : p.entry = c.run p.first := hp.2.2.2.2.1.1.2.1
    exact hsh _ (h1 ▸ hf.2)
  have hex : pt z ≠ p.exit := by
    have h1 : p.exit = c.run p.last := hp.2.2.2.2.1.1.2.2
    exact hsh _ (h1 ▸ hl.2)
  obtain ⟨h1, h2⟩ := undo_spec hp hz hex
  have him : (undo p z).im = 0 := by
    refine le_antisymm (not_lt.1 fun h3 => ?_) h1
    have h4 := (coord_mem hp (z := undo p z) h3)
    have h5 : z ∈ points p.dom := by
      have := h4.2; rw [h2] at this; rw [ptInj this]; exact h4.1
    exact (dom_in hp (mem_image_of_mem pt h5)).2 hzc
  have hre : undo p z = ((undo p z).re : ℂ) := Complex.ext rfl (by simpa using him)
  rw [hre] at h2
  refine ⟨_, hre, fun h0 => hent ?_, fun h0 => ?_, h2⟩
  · rw [← h2, h0]; simp [Pocket.entry]
  · refine disjoint_left.1 hp.2.2.2.2.2.2.1 (?_ : pt z ∈ p.base) hzc
    exact ⟨realPt (undo p z).re, ⟨_, h0, rfl⟩, h2⟩

/-- The mean at a trace side point. -/
theorem side_mean {κ : ℝ} {w : Word} {m : ℂ → ℝ} (hm : PointMean κ w p m) {x : ℝ} (hx0 : x ≠ 0)
    (hx : x ∉ p.side.ray) : Tendsto (fun y => m (localCoord p.chart y) - chi κ * p.arg y) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝 (p.side.sign * lam κ)) := by
  obtain ⟨u, hu, hmu⟩ := hm
  have h1 := hu.2.2 x (by
    rintro (h | h)
    · exact hx0 h
    · exact hx h.1)
  have h2 : p.pocketHeights w κ x = p.side.sign * lam κ := by unfold Pocket.pocketHeights; rw [ite_eq_right hx]
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [hmu y hy]; ring

/-- **The rigidity of the angle.** -/
theorem angle_rigid {c₁ c₂ : Curve} (g₁ : Good c₁)
    (hcomp : ∀ A, IsComp (H \ c₂.finiteTrace) A → ∃ p : Pocket, p.ofChord c₂ ∧ A = points p.dom)
    {z₀ : ℂ} (hz : z₀ ∈ QuantumZipper.H) (ht : pt z₀ ∈ c₁.trace) {r : ℝ} (hr : 0 < r)
    (hag : c₁.finiteTrace ∩ ball z₀ r = c₂.finiteTrace ∩ ball z₀ r) {κ : ℝ} {w₁ w₂ : Word} {m₁ m₂ : ℂ → ℝ}
    (hm₁ : ∀ p : Pocket, p.ofChord c₁ → PointMean κ w₁ p m₁) (hm₂ : ∀ p : Pocket, p.ofChord c₂ → PointMean κ w₂ p m₂)
    {a : ℝ} (hlim : Tendsto (fun z => m₁ z - m₂ z) (𝓝[QuantumZipper.H \ (c₁.finiteTrace ∪ c₂.finiteTrace)] z₀) (𝓝 a)) :
    ∃ (e₁ e₂ : Side) (n : ℤ), (e₁.sign - e₂.sign) * lam κ + chi κ * (2 * π * n) = a := by
  -- the right pocket of the first chord
  obtain ⟨t, htI, ht0⟩ := ht
  have hnc : t ∉ contacts .right c₁ := fun h => by
    have h1 := h.2
    change c₁.run t ∈ shore .right at h1
    rw [ht0] at h1
    rcases shore_cases h1 with h | ⟨x, -, h⟩
    · exact OnePoint.coe_ne_infty _ h
    · have : z₀ = (x : ℂ) := ptInj h
      rw [this] at hz; exact lt_irrefl (0:ℝ) hz
  obtain ⟨u, hu, v, hv, htuv, hd⟩ := gap_ends g₁ htI hnc
  obtain ⟨p, hp, hps, hpu, hpv⟩ := between_contacts g₁ hu hv (htuv.1.trans htuv.2) hd
  have hzp : pt z₀ ∈ closure (onSphere p.dom) := by
    rw [← ht0, run_mem hp g₁.1 htI, hpu, hpv]; exact ⟨htuv.1.le, htuv.2.le⟩
  have hzc : pt z₀ ∈ c₁.trace := ⟨t, htI, ht0⟩
  obtain ⟨x, -, hx0, hxr, hxz⟩ := undo_side hp hzp hz hzc
  obtain ⟨d1, d2, d3, d4, d5⟩ := pocket_facts hp
  set F := localCoord p.chart with hF
  have hFx : F x = z₀ := by show value (p.chart (pt x)) = z₀; rw [hxz]; rfl
  have hxH : (x : ℂ) ∈ QuantumZipper.Hbar := by simp [QuantumZipper.Hbar]
  -- the ball
  obtain ⟨r', hr', hball⟩ : ∃ r' > 0, ball z₀ r' ⊆ ball z₀ r ∩ QuantumZipper.H :=
    Metric.isOpen_iff.1 (isOpen_ball.inter QuantumZipper.isOpen_H) z₀ ⟨mem_ball_self hr, hz⟩
  obtain ⟨δ, hδ, hδF⟩ := Metric.continuousWithinAt_iff.1 (coord_tendsto hp hxH hxz) r' hr'
  have hFm : ∀ y ∈ QuantumZipper.Hbar, y ∈ ball (x : ℂ) δ → F y ∈ ball z₀ r ∩ QuantumZipper.H := fun y hy hyb => by
    have := hδF hy hyb
    rw [← hF, hFx] at this
    exact hball this
  have hchart : ∀ y ∈ QuantumZipper.Hbar, y ∈ ball (x : ℂ) δ → p.chart (pt y) = pt (F y) := fun y hy hyb => by
    have h1 := (hFm y hy hyb).2
    refine (ptValue fun h => ?_).symm
    rw [show F y = value (p.chart (pt y)) from rfl, h] at h1
    exact lt_irrefl (0:ℝ) h1
  have hsub : QuantumZipper.H ⊆ QuantumZipper.Hbar := fun y hy => le_of_lt (show (0:ℝ) < y.im from hy)
  have hoff : ∀ y ∈ QuantumZipper.H ∩ ball (x : ℂ) δ, F y ∈ QuantumZipper.H \ (c₁.finiteTrace ∪ c₂.finiteTrace) := by
    intro y hy
    have h1 := hFm y (hsub hy.1) hy.2
    have h2 : F y ∉ c₁.finiteTrace := (dom_in hp (mem_image_of_mem pt (coord_mem hp hy.1).1)).2
    refine ⟨h1.2, ?_⟩
    rintro (h | h)
    · exact h2 h
    · exact h2 (hag.symm.subset ⟨h, h1.1⟩).1
  have hon : ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) δ → F y ∈ c₂.finiteTrace := by
    intro y hy
    have hyH : (y : ℂ) ∈ QuantumZipper.Hbar := by simp [QuantumZipper.Hbar]
    have h1 := hFm y hyH hy
    have h2 : F y ∈ c₁.finiteTrace := by
      by_contra h3
      have h4 : pt (F y) ∈ closure (onSphere p.dom) := by
        rw [← hchart y hyH hy, ← N6_6Branch.closed_image hp]; exact mem_image_of_mem _ (mem_Hbar_iff.2 hyH)
      obtain ⟨w, hw, hwe⟩ := dom_closed hp ⟨h4, ⟨mem_image_of_mem pt h1.2, h3⟩⟩
      have h5 := undo_mem_H hp hw
      rw [ptInj hwe, undo_chart hp hyH (hchart y hyH hy)] at h5
      exact lt_irrefl (0:ℝ) h5
    exact (hag.subset ⟨h2, h1.1⟩).1
  -- the pocket of the second chord
  set O := QuantumZipper.H ∩ ball (x : ℂ) δ with hO
  have hOo : IsOpen O := QuantumZipper.isOpen_H.inter isOpen_ball
  have hOpre : IsPreconnected O :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  have hy₀ : (x : ℂ) + ((δ / 2 : ℝ) : ℂ) * I ∈ O := by
    refine ⟨?_, ?_⟩
    · show (0:ℝ) < ((x : ℂ) + ((δ / 2 : ℝ) : ℂ) * I).im
      simp; linarith
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
  set y₀ := (x : ℂ) + ((δ / 2 : ℝ) : ℂ) * I
  have hy₀' : F y₀ ∈ H \ c₂.finiteTrace := ⟨(hoff y₀ hy₀).1, fun h => (hoff y₀ hy₀).2 (Or.inr h)⟩
  obtain ⟨q, hq, hqA⟩ := hcomp _ ⟨F y₀, hy₀', rfl⟩
  have hFq : ∀ y ∈ O, F y ∈ points q.dom := fun y hy => by
    rw [← hqA]
    refine (hOpre.image F (d1.continuousOn.mono inter_subset_left)).subset_connectedComponentIn
      (mem_image_of_mem F hy₀) ?_ (mem_image_of_mem F hy)
    rintro _ ⟨z, hz', rfl⟩
    exact ⟨(hoff z hz').1, fun h => (hoff z hz').2 (Or.inr h)⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := pocket_facts hq
  set E := localCoord q.chart with hE
  set φ : ℂ → ℂ := fun y => undo q (F y) with hφ
  have hφH : MapsTo φ O QuantumZipper.H := fun y hy => undo_mem_H hq (hFq y hy)
  have hEφ : ∀ y ∈ O, E (φ y) = F y := fun y hy => by
    have h1 := hFq y hy
    rw [← e4] at h1
    obtain ⟨w, hw, hwe⟩ := h1
    have h2 : φ y = w := undo_chart hq (hsub hw) (by rw [← hwe]; exact (coord_mem hq hw).2)
    rw [h2, hwe]
  have hφd : DifferentiableOn ℂ φ O := by
    set G := (QuantumZipper.CA.univalentOPH QuantumZipper.isOpen_H e1 e3).symm
    have hG : DifferentiableOn ℂ G (E '' QuantumZipper.H) :=
      QuantumZipper.CA.differentiableOn_univalentOPH_symm QuantumZipper.isOpen_H e1 e3
    refine (hG.comp (d1.mono inter_subset_left) fun y hy => ?_).congr fun y hy => ?_
    · rw [e4]; exact hFq y hy
    · show φ y = G (F y)
      rw [← hEφ y hy]
      exact (QuantumZipper.CA.univalentOPH_symm_apply_apply QuantumZipper.isOpen_H e1 e3 (hφH hy)).symm
  have hφi : InjOn φ O := fun y hy y' hy' h => d3 hy.1 hy'.1 (by
    rw [← hEφ y hy, ← hEφ y' hy', h])
  -- boundary values
  have hbd : ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) δ → ∃ x' : ℝ, x' ≠ 0 ∧ x' ∉ q.side.ray ∧
      Tendsto φ (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (x' : ℂ)) := by
    intro y hy
    have hyH : (y : ℂ) ∈ QuantumZipper.Hbar := by simp [QuantumZipper.Hbar]
    have h1 : Tendsto F (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (F y)) :=
      (coord_tendsto hp hyH (hchart y hyH hy)).mono_left (nhdsWithin_mono _ hsub)
    have hOn : O ∈ 𝓝[QuantumZipper.H] (y : ℂ) := inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds hy)
    have hne : (𝓝[QuantumZipper.H] (y : ℂ)).NeBot := Exist.StagedLaw.neBot_nhdsWithin_H_real y
    have h2 : Tendsto (fun z => pt (F z)) (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (pt (F y))) :=
      (ptCont.tendsto _).comp h1
    have h3 : pt (F y) ∈ closure (onSphere q.dom) :=
      mem_closure_of_tendsto h2 (by filter_upwards [hOn] with z hz' using mem_image_of_mem pt (hFq z hz'))
    obtain ⟨x', h4, h5, h6, h7⟩ := undo_side hq h3 (hFm y hyH hy).2 (hon y hy)
    refine ⟨x', h5, h6, ?_⟩
    rw [← h4]
    have h8 : pt (F y) ≠ q.exit := fun h => by
      have h9 := hq.2.2.2.2.1.2 (mem_Hbar_iff.2 (show (x' : ℂ) ∈ QuantumZipper.Hbar by simp [QuantumZipper.Hbar]))
        N4_5.pole_mem_closure_half (h7.trans h)
      exact OnePoint.coe_ne_infty _ h9
    refine (undo_tendsto hq h3 h8).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
    filter_upwards [hOn] with z hz' using subset_closure (mem_image_of_mem pt (hFq z hz'))
  obtain ⟨G, hG⟩ := Sec5.Aux61TwoS.exists_isPosReflect hδ hφd hφH hφi fun y hy => by
    obtain ⟨x', -, -, h⟩ := hbd y hy
    have h1 := (Complex.continuous_im.tendsto _).comp h
    rw [Complex.ofReal_im] at h1
    exact h1
  have hlog := isDerivLog_pocket hp
  have hlogq := isDerivLog_pocket hq
  obtain ⟨n, hn⟩ := hG.exists_int_tendsto_im (L := fun y => pocketLog p y - pocketLog q (φ y))
    ((hlog.1.continuousOn.mono inter_subset_left).sub (hlogq.1.continuousOn.comp hφd.continuousOn hφH)) fun y hy => by
      have h1 : HasDerivAt φ (deriv φ y) y := (hφd.differentiableAt (hOo.mem_nhds hy)).hasDerivAt
      have h2 : HasDerivAt E (deriv E (φ y)) (φ y) :=
        (e1.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hφH hy))).hasDerivAt
      have h3 : deriv F y = deriv E (φ y) * deriv φ y := by
        rw [← (h2.comp y h1).deriv]
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [hOo.mem_nhds hy] with z hz' using (hEφ z hz').symm
      have h4 : deriv E (φ y) ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H e1 e3 (hφH hy)
      rw [Complex.exp_sub, hlog.2 y hy.1, hlogq.2 (φ y) (hφH hy), ← hF, ← hE, h3, mul_div_cancel_left₀ _ h4]
  obtain ⟨x', hx'0, hx'r, hx'⟩ := hbd x (mem_ball_self hδ)
  have hne : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := Exist.StagedLaw.neBot_nhdsWithin_H_real x
  have hOn : O ∈ 𝓝[QuantumZipper.H] (x : ℂ) := inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (mem_ball_self hδ))
  refine ⟨p.side, q.side, n, ?_⟩
  have l1 := side_mean (hm₁ p hp) hx0 hxr
  have l2 := (side_mean (hm₂ q hq) hx'0 hx'r).comp
    (tendsto_nhdsWithin_iff.2 ⟨hx', by filter_upwards [hOn] with z hz' using hφH hz'⟩)
  have l3 := (l1.sub l2).add (hn.const_mul (chi κ))
  have l4 : Tendsto (fun y => m₁ (F y) - m₂ (F y)) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 a) := by
    refine hlim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [hOn] with z hz' using hoff z hz'⟩)
    rw [← hFx]
    exact (coord_tendsto hp hxH hxz).mono_left (nhdsWithin_mono _ hsub)
  refine tendsto_nhds_unique ?_ l4
  have e : (p.side.sign - q.side.sign) * lam κ + chi κ * (2 * π * n) =
      p.side.sign * lam κ - q.side.sign * lam κ + chi κ * (2 * π * n) := by ring
  rw [e]
  refine l3.congr' ?_
  filter_upwards [hOn] with y hy
  simp only [Function.comp_apply, Complex.sub_im, pocketLog_im]
  rw [← hE, hEφ y hy, ← hF]; ring

end IGBlueprint.Lib.ExtYu
