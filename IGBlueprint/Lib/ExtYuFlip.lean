import IGBlueprint.Lib.ExtYuBranch
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N17_2Chart

/-!
# The mirror image of a pocket
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.ExtYu

open IGBlueprint IGBlueprint.Lib.N1_1 IGBlueprint.Lib.N5_4

/-- The mirror image of a curve. -/
abbrev mc : Curve → Curve := cmap iso_mirror

/-- The reflection of the plane in the imaginary axis. -/
def nu (z : ℂ) : ℂ := -(star z)

theorem pt_nu (z : ℂ) : pt (nu z) = mirror (pt z) := rfl
@[simp] theorem nu_nu (z : ℂ) : nu (nu z) = z := by simp [nu]
@[simp] theorem nu_im (z : ℂ) : (nu z).im = z.im := by simp [nu]
@[simp] theorem nu_re (z : ℂ) : (nu z).re = -z.re := by simp [nu]
theorem nu_real (x : ℝ) : nu (x : ℂ) = ((-x : ℝ) : ℂ) := by apply Complex.ext <;> simp
theorem nu_cont : Continuous nu := continuous_star.neg

def nuHomeo : ℂ ≃ₜ ℂ where
  toFun := nu
  invFun := nu
  left_inv := nu_nu
  right_inv := nu_nu
  continuous_toFun := nu_cont
  continuous_invFun := nu_cont

theorem value_mirror (x : Sph) : value (mirror x) = nu (value x) := by
  by_cases hx : x = pole
  · subst hx; rw [mirror_pole]; show (0 : ℂ) = nu 0; simp [nu]
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
    rfl

theorem mc_run (c : Curve) (t : ℝ) : (mc c).run t = mirror (c.run t) := N1_3.run_cmap iso_mirror c t
theorem mc_mc (c : Curve) : mc (mc c) = c := cmap_invol iso_mirror mirror_mirror c

theorem mirror_inj {x y : Sph} : mirror x = mirror y ↔ x = y :=
  ⟨fun h => by rw [← mirror_mirror x, h, mirror_mirror], fun h => by rw [h]⟩

theorem mirror_eq {x y : Sph} : mirror x = y ↔ x = mirror y := by rw [← mirror_inj, mirror_mirror]

theorem mem_mc_image (c : Curve) (S : Set ℝ) {x : Sph} : x ∈ (mc c).run '' S ↔ mirror x ∈ c.run '' S := by
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by rw [mc_run, mirror_mirror]⟩
  · rintro ⟨t, ht, h⟩; exact ⟨t, ht, by rw [mc_run, h, mirror_mirror]⟩

theorem mem_mc_trace (c : Curve) {x : Sph} : x ∈ (mc c).trace ↔ mirror x ∈ c.trace := mem_mc_image c _
theorem mem_mc_openTrace (c : Curve) {x : Sph} : x ∈ (mc c).openTrace ↔ mirror x ∈ c.openTrace := mem_mc_image c _
theorem mem_mc_finite (c : Curve) {z : ℂ} : z ∈ (mc c).finiteTrace ↔ nu z ∈ c.finiteTrace := mem_mc_trace c (x := pt z)

theorem mc_part (c : Curve) (a b : ℝ) : (mc c).part a b = mc (c.part a b) := by
  have h := ofFun_comp iso_mirror (g := fun s => c.run (a + (b - a) * s))
    ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  show Curve.ofFun _ = cmap iso_mirror (Curve.ofFun _)
  rw [← h]
  exact N17_2Chart.ofFun_congr fun u => mc_run c _

theorem mc_first (c : Curve) (x : Sph) : (mc c).firstTime {mirror x} = c.firstTime {x} := by
  unfold Curve.firstTime
  congr 2
  ext t
  simp only [mem_ofPred_eq, mem_singleton_iff, mc_run, mirror_inj]

theorem mc_between (c : Curve) (x y : Sph) : (mc c).between (mirror x) (mirror y) = mc (c.between x y) := by
  unfold Curve.between; rw [mc_first, mc_first, mc_part]

theorem mc_precedes {c : Curve} {x y : Sph} (h : c.precedes x y) : (mc c).precedes (mirror x) (mirror y) := by
  refine ⟨(mem_mc_trace c).2 (by rw [mirror_mirror]; exact h.1), (mem_mc_trace c).2 (by rw [mirror_mirror]; exact h.2.1), ?_⟩
  rw [mc_first, mc_first]; exact h.2.2

theorem mc_simple {c : Curve} (h : c.Simple) : (mc c).Simple := fun s hs t ht hst => h hs ht (by
  rw [mc_run, mc_run, mirror_inj] at hst; exact hst)

theorem mem_mirror_half (x : Sph) : mirror x ∈ half ↔ x ∈ half := mirror_mem_half_iff x

theorem mem_mirror_closure {S : Set Sph} {x : Sph} : mirror x ∈ closure S ↔ x ∈ closure (mirror ⁻¹' S) := by
  have h := mirrorHomeo.preimage_closure S
  show x ∈ mirrorHomeo ⁻¹' closure S ↔ x ∈ closure (mirrorHomeo ⁻¹' S)
  rw [h]

theorem mem_mirror_Hbar {x : Sph} : mirror x ∈ closure half ↔ x ∈ closure half := by
  rw [mem_mirror_closure, preimage_mirror_half]

theorem mc_halfChord {c : Curve} (h : halfChord c) : halfChord (mc c) := by
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · show (mc c).run 0 = _; rw [mc_run, show c.run 0 = pt 0 from h.1, mirror_pt_zero]
  · show (mc c).run 1 = _; rw [mc_run, show c.run 1 = pole from h.2.1, mirror_pole]
  · exact mem_mirror_Hbar.1 (h.2.2 ((mem_mc_trace c).1 hx))

theorem mem_opp_ray {s : Side} {x : ℝ} : x ∈ s.opp.ray ↔ -x ∈ s.ray := by
  cases s <;> simp [Side.ray, Side.sign, Side.opp]

theorem mem_opp_physical {s : Side} {x : Sph} : x ∈ s.opp.physicalRay ↔ mirror x ∈ s.physicalRay := by
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨-t, mem_opp_ray.1 ht, (mirror_realPt t).symm⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨-t, mem_opp_ray.2 (by simpa using ht), ?_⟩
    rw [← mirror_realPt, h, mirror_mirror]

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

/-- The mirror image of a pocket. -/
def flip (p : Pocket) : Pocket where
  side := p.side.opp
  first := p.first
  last := p.last
  dom := ⟨nu ⁻¹' p.dom, p.dom.isOpen.preimage nu_cont⟩
  chart := fun x => mirror (p.chart (mirror x))
  arg := fun z => -p.arg (nu z)

theorem flip_flip (p : Pocket) : flip (flip p) = p := by
  obtain ⟨s, a, b, d, f, g⟩ := p
  simp only [flip, opp_opp, mirror_mirror, nu_nu, neg_neg, Pocket.mk.injEq, true_and, and_true]
  ext z
  show nu (nu z) ∈ d ↔ z ∈ d
  rw [nu_nu]

theorem mem_flip_dom {p : Pocket} {x : Sph} : x ∈ onSphere (flip p).dom ↔ mirror x ∈ onSphere p.dom := by
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨nu z, hz, rfl⟩
  · rintro ⟨z, hz, h⟩
    refine ⟨nu z, show nu (nu z) ∈ p.dom by rw [nu_nu]; exact hz, ?_⟩
    rw [pt_nu, h, mirror_mirror]

theorem flip_coord (p : Pocket) (z : ℂ) : localCoord (flip p).chart z = nu (localCoord p.chart (nu z)) :=
  value_mirror _

theorem bank_flip (p : Pocket) (s : Side) {x : Sph} : x ∈ bank (flip p).chart s.opp ↔ mirror x ∈ bank p.chart s := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨mirror y, mem_opp_physical.1 hy, (mirror_mirror _).symm⟩
  · rintro ⟨y, hy, h⟩
    refine ⟨mirror y, mem_opp_physical.2 (by rwa [mirror_mirror]), ?_⟩
    show mirror (p.chart (mirror (mirror y))) = x
    rw [mirror_mirror, h, mirror_mirror]

theorem nu_deriv {f : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ f (nu z)) :
    HasDerivAt (fun w => nu (f (nu w))) (star (deriv f (nu z))) z := by
  have e : nu z = star (-z) := by simp [nu]
  have h1 : HasDerivAt f (deriv f (nu z)) (star (-z)) := e ▸ h.hasDerivAt
  have h2 := h1.conj_conj
  have h3 : HasDerivAt (fun w : ℂ => -w) (-1) z := (hasDerivAt_id z).neg
  have h4 : star (star (-z)) = -z := star_star _
  have h5 : HasDerivAt (star ∘ f ∘ star) (star (deriv f (nu z))) (-z) := by
    have := h2; rwa [show (starRingEnd ℂ) (star (-z)) = -z from h4] at this
  have h6 := (h5.comp z h3).neg
  have e2 : (fun w => nu (f (nu w))) = -((star ∘ f ∘ star) ∘ fun w => -w) := by
    funext w; simp [nu]
  rw [e2]
  simpa using h6

theorem flip_ofChord {c : Curve} {p : Pocket} (hp : p.ofChord c) : (flip p).ofChord (mc c) := by
  obtain ⟨h0, h1, h2, h3, ⟨⟨⟨⟨hU1, hU2, hB, hCo, hD⟩, hC⟩, hs, he⟩, hI⟩, h5, h6, h7, h8, ⟨h9, h9'⟩, h10⟩ := hp
  have hH : ∀ z, nu z ∈ IGBlueprint.H ↔ z ∈ IGBlueprint.H := fun z => by
    show 0 < (nu z).im ↔ 0 < z.im; rw [nu_im]
  refine ⟨h0, h1, h2, ?_, ⟨⟨⟨⟨hU1, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨z, hz, he⟩ := h3
    refine ⟨nu z, ⟨(hH z).2 hz.1, fun h => hz.2 (by rw [mem_mc_finite, nu_nu] at h; exact h)⟩, ?_⟩
    have e1 := nuHomeo.image_connectedComponentIn hz
    have e2 : nuHomeo '' (IGBlueprint.H \ c.finiteTrace) = IGBlueprint.H \ (mc c).finiteTrace := by
      ext y
      rw [nuHomeo.image_eq_preimage_symm]
      show (nu y ∈ IGBlueprint.H ∧ nu y ∉ c.finiteTrace) ↔ _
      rw [hH, ← mem_mc_finite]; rfl
    rw [e2] at e1
    show nu ⁻¹' points p.dom = _
    rw [he]
    refine Eq.trans ?_ e1
    rw [nuHomeo.image_eq_preimage_symm]; rfl
  · have e : onSphere (flip p).dom = mirrorHomeo ⁻¹' onSphere p.dom := by ext x; exact mem_flip_dom
    rw [e]
    exact ⟨hU2.1.preimage mirrorHomeo.continuous, mirrorHomeo.isConnected_preimage.2 hU2.2⟩
  · refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · rw [mem_flip_dom]
      show mirror (mirror (p.chart (mirror x))) ∈ _
      rw [mirror_mirror]; exact hB.1 ((mem_mirror_half x).2 hx)
    · exact mirror_inj.1 (hB.2.1 ((mem_mirror_half x).2 hx) ((mem_mirror_half y).2 hy) (mirror_inj.1 hxy))
    · obtain ⟨y, hy, hyx⟩ := hB.2.2 (mem_flip_dom.1 hx)
      refine ⟨mirror y, (mem_mirror_half y).2 hy, ?_⟩
      show mirror (p.chart (mirror (mirror y))) = x
      rw [mirror_mirror, hyx, mirror_mirror]
  · exact mirrorHomeo.continuous.comp_continuousOn (hCo.comp mirrorHomeo.continuous.continuousOn
      fun x hx => (mem_mirror_half x).2 hx)
  · intro z hz hne
    have h : DifferentiableAt ℂ (localCoord p.chart) (nu z) := hD _ ((mem_mirror_half (pt z)).2 hz) fun h => hne (by
      show mirror (p.chart (mirror (pt z))) = pole
      rw [show mirror (pt z) = pt (nu z) from rfl, h, mirror_pole])
    exact (nu_deriv h).differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun w => flip_coord p w)
  · exact mirrorHomeo.continuous.comp_continuousOn (hC.comp mirrorHomeo.continuous.continuousOn
      fun x hx => mem_mirror_Hbar.2 hx)
  · show mirror (p.chart (mirror (pt 0))) = (mc c).run p.first
    rw [mirror_pt_zero, hs, mc_run]
  · show mirror (p.chart (mirror pole)) = (mc c).run p.last
    rw [mirror_pole, he, mc_run]
  · exact fun x hx y hy hxy => mirror_inj.1 (hI (mem_mirror_Hbar.2 hx) (mem_mirror_Hbar.2 hy) (mirror_inj.1 hxy))
  · exact fun x hx => mem_opp_physical.2 (h5 ((bank_flip p p.side).1 hx))
  · refine disjoint_left.2 fun x hx hx' => disjoint_left.1 h6 ((bank_flip p p.side).1 hx) ((mem_mc_trace c).1 hx')
  · ext x
    have e : ((flip p).arc (mc c)).openTrace = (mc (p.arc c)).openTrace := by
      show ((mc c).part p.first p.last).openTrace = _; rw [mc_part]; rfl
    rw [e, mem_mc_openTrace, ← h7]
    exact bank_flip p p.side.opp
  · have e : (flip p).arc (mc c) = mc (p.arc c) := mc_part c _ _
    rw [e]; exact mc_simple h8
  · exact (h9.comp nu_cont.continuousOn fun z hz => (hH z).2 hz).neg
  · intro z hz
    obtain ⟨g1, g2⟩ := h9' (nu z) ((hH z).2 hz)
    have hdz : DifferentiableAt ℂ (localCoord p.chart) (nu z) := by
      by_contra hn
      exact g1 (deriv_zero_of_not_differentiableAt hn)
    have hd : deriv (localCoord (flip p).chart) z = star (deriv (localCoord p.chart) (nu z)) := by
      rw [show localCoord (flip p).chart = fun w => nu (localCoord p.chart (nu w)) from funext (flip_coord p)]
      exact (nu_deriv hdz).deriv
    rw [hd]
    refine ⟨star_ne_zero.2 g1, ?_⟩
    conv_lhs => rw [g2]
    rw [star_mul', norm_star]
    congr 1
    · exact Complex.conj_ofReal _
    · show (starRingEnd ℂ) (Complex.exp _) = Complex.exp _
      rw [← Complex.exp_conj]
      congr 1
      show (starRingEnd ℂ) _ = ((-p.arg (nu z) : ℝ) : ℂ) * Complex.I
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  · intro x hx
    have h := h10 (-x) (mem_opp_ray.1 hx)
    have h' : Tendsto nu (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝[IGBlueprint.H] ((-x : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using (hH z).2 hz⟩
      rw [← nu_real]
      exact (nu_cont.tendsto _).mono_left nhdsWithin_le_nhds
    have := (h.comp h').neg
    rwa [neg_zero] at this

end IGBlueprint.Lib.ExtYu
