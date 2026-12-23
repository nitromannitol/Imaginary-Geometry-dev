import IGBlueprint.Lib.N41_1FinDefs
import IGBlueprint.Lib.N41_1FinWind
import IGBlueprint.Lib.N21_1
import IGBlueprint.Lib.N28_1FinArc
import IGBlueprint.Lib.N24_5Ray
import IGBlueprint.Lib.N26_1FinIndex
import IGBlueprint.Lib.N30_1CollarRestriction
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.KoebeReciprocal

/-!
# Node 41.1: the word of one generated ray at one collision (`WordStep`)

At a collision the driver and the mark are the same boundary point, so the word has one open interval on which the harmonic mean
is linear with the height `±λ` (`harmonic_collision`). The inverse chart followed by the inversion is a disk map fixing zero; its
boundary walk covers the frontier of the target domain and winds once about zero (`winds_circle`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N41_1Fin
open IGBlueprint IGBlueprint.Lib

/-- **The height on the open interval.** -/
theorem harmonic_collision {p : Seed} (hq : 0 < p.q) {w v : ℝ} {s : Side} (h : w - v = s.select fullTurn 0)
    (hc : cis w = cis v) {x : ℝ} (hx : x ∈ Ioo v (v + fullTurn)) :
    (CircleWord.reciprocal w v p.ρ).harmonic p.q p.C (cis x) = (p.σ - p.a) * x + π * p.σ / 2 + s.sign * lam p.q := by
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq
  have hm : ∀ a b : ℝ, cis a * cis (-b) = cis (a - b) := fun a b => by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h1 : ∀ a b : ℝ, cis a = cis b → cis (-a) = cis (-b) := fun a b hab => by
    have e : ∀ y : ℝ, cis (-y) = (cis y)⁻¹ := fun y => by
      unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    rw [e, e, hab]
  have h2 : (1 - cis (x - v)).arg = (x - v) / 2 - π / 2 :=
    N21_1.arg_one_sub_cis ⟨by linarith [hx.1], by have := hx.2; unfold fullTurn at this; linarith⟩
  have hw : w = v + s.select fullTurn 0 := by linarith
  rw [N26_1Fin.harmonic_reciprocal, h1 w v hc, hm, h2, hw]
  unfold Seed.C Seed.a Seed.A Seed.r Seed.σ lam InteractingSLE.sleLambda fullTurn
  cases s
  · simp only [Side.select, Side.sign, ite_true]
    field_simp
    ring
  · simp only [Side.select, Side.sign, reduceCtorEq, ite_false]
    field_simp
    ring

theorem wordStep : WordStep := by
  intro e p s t hp hg hX hpo
  have hT := N24_5Ray.atTip_of_generated hg t
  have hR := hT.1
  have hf := hR.1
  have h0K : (0 : ℂ) ∈ e.trace t := mem_insert 0 _
  have hD : closure disc = pt '' closedBall (0 : ℂ) 1 := by
    rw [N20_0.closure_disc_eq_image, D, closure_ball _ one_ne_zero]
  have hwv : e.w t - e.v t = s.select fullTurn 0 := by rw [← hX]; unfold PlaneRay.v; ring
  have hcis : cis (e.w t) = cis (e.v t) := by
    have h : e.w t = e.v t + s.select fullTurn 0 := by linarith
    rw [h]
    cases s
    · exact cis_turn _
    · simp [Side.select]
  have hfc : ContinuousOn (e.intoTarget t) (closure disc) := SphereTopology.continuous_invert.comp_continuousOn hf.2
  -- the frontier of the target domain
  have hdom : e.targetDomain t = SphereTopology.invertHomeo '' (e.domain t) := by
    unfold PlaneRay.targetDomain PlaneRay.intoTarget
    rw [image_comp, hf.1.2.2.1.image_eq]; rfl
  have hfr : frontier (e.targetDomain t) = e.intoTarget t '' unitCircle := by
    rw [hdom, ← Homeomorph.image_frontier]
    have h1 : frontier (e.domain t) = e.inv t '' unitCircle :=
      (N30_1CollarRestriction.frontier_subset_image_unitCircle_sphere hf).antisymm
        (ArcNonconstancy.mapsTo_frontier hf).image_subset
    rw [h1]
    unfold PlaneRay.intoTarget
    rw [image_comp]; rfl
  have hopen : IsOpen (e.targetDomain t) := by
    rw [hdom]; exact SphereTopology.invertHomeo.isOpenMap _ hf.1.2.1.1
  have hin : ∀ z ∈ closedBall (0 : ℂ) 1, e.intoTarget t (pt z) ∈ closure (e.targetDomain t) := fun z hz =>
    ((mapsTo_image (e.intoTarget t) disc).closure_of_continuousOn hfc) (by rw [hD]; exact mem_image_of_mem pt hz)
  have hfin : ∀ z ∈ closedBall (0 : ℂ) 1, e.intoTarget t (pt z) = pt (localCoord (e.intoTarget t) z) := by
    intro z hz
    have h1 : e.intoTarget t (pt z) ≠ pole := fun h => hpo (h ▸ hin z hz)
    change e.intoTarget t (pt z) = pt (value (e.intoTarget t (pt z)))
    generalize e.intoTarget t (pt z) = y at h1
    induction y using OnePoint.rec with
    | infty => exact absurd rfl h1
    | coe y => rfl
  have hz0 : localCoord (e.intoTarget t) 0 = 0 := N74_1Ray.recip_zero hR
  have hf0 : e.intoTarget t (pt 0) = pt 0 := by rw [hfin 0 (mem_closedBall_self zero_le_one), hz0]
  have h0mem : pt 0 ∈ e.targetDomain t := ⟨pt 0, mem_image_of_mem pt (mem_ball_self one_pos), hf0⟩
  have h0fr : pt 0 ∉ frontier (e.targetDomain t) := fun h => by
    rw [hopen.frontier_eq] at h; exact h.2 h0mem
  have hgc : ContinuousOn (localCoord (e.intoTarget t)) (closedBall 0 1) := by
    intro z hz
    have h1 : e.intoTarget t (pt z) ≠ pole := fun h => hpo (h ▸ hin z hz)
    have h2 : ContinuousWithinAt (fun z => e.intoTarget t (pt z)) (closedBall 0 1) z :=
      (hfc (pt z) (by rw [hD]; exact mem_image_of_mem pt hz)).comp
        OnePoint.continuous_coe.continuousAt.continuousWithinAt (fun y hy => by rw [hD]; exact mem_image_of_mem pt hy)
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z => e.intoTarget t (pt z))
      (WindSwap.continuousAt_value h1) h2
  have hgne : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ 0 → localCoord (e.intoTarget t) z ≠ 0 := by
    intro z hz hz0' h
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
    · exact hz0' (N74_1Ray.injOn_recip hR h0K (mem_ball_zero_iff.2 h1) (mem_ball_self one_pos) (h.trans hz0.symm))
    · refine h0fr ?_
      rw [hfr]
      exact ⟨pt z, mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 h1), by rw [hfin z hz, h]⟩
  have hgd : DifferentiableAt ℂ (localCoord (e.intoTarget t)) 0 :=
    (N74_1Ray.differentiableOn_recip hR h0K).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hgd0 : deriv (localCoord (e.intoTarget t)) 0 ≠ 0 := by
    have h := hR.2.2
    change deriv (localCoord (e.intoTarget t)) 0 = _ at h
    rw [h]; exact_mod_cast (Real.exp_pos _).ne'
  -- the walk
  have hwalk : Continuous fun u : ℝ => e.intoTarget t (cpt (e.v t + u * fullTurn)) := by
    have h1 : Continuous fun u : ℝ => cpt (e.v t + u * fullTurn) :=
      OnePoint.continuous_coe.comp (continuous_cis.comp (by fun_prop))
    exact hfc.comp_continuous h1 fun u => by rw [hD]; exact mem_image_of_mem pt (cis_mem _)
  have htr : (e.circleWalk t).trace = frontier (e.targetDomain t) := by
    unfold PlaneRay.circleWalk
    rw [N30_2Trace.trace_ofFun hwalk.continuousOn, hfr]
    ext y
    constructor
    · rintro ⟨u, -, rfl⟩
      exact ⟨_, mem_image_of_mem pt (mem_sphere_zero_iff_norm.2 (norm_cis (e.v t + u * fullTurn))), rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨θ, hθ, rfl⟩ := N28_1Fin.exists_angle (e.v t) hz
      have hpos : 0 < fullTurn := by unfold fullTurn; positivity
      refine ⟨(θ - e.v t) / fullTurn, ⟨div_nonneg (by linarith [hθ.1]) hpos.le, (div_le_one hpos).2 ?_⟩, ?_⟩
      · have := hθ.2; unfold fullTurn; linarith
      · change e.intoTarget t (cpt (e.v t + (θ - e.v t) / fullTurn * fullTurn)) = _
        rw [div_mul_cancel₀ _ hpos.ne', add_sub_cancel]; rfl
  refine ⟨hwv, congrArg pt hcis, rfl, fun x hx => harmonic_collision hp.1 hwv hcis hx, hfc, ?_, htr, ?_, ?_⟩
  · unfold PlaneRay.circleWalk
    rw [N4_3Rep.start_ofFun hwalk.continuousOn, zero_mul, add_zero]
    unfold cpt
    rw [hcis]
  · rw [htr]; exact h0fr
  · have h1 := winds_circle hgc hz0 hgd hgd0 hgne (e.v t)
    have h2 : (fun u : ℝ => pt (localCoord (e.intoTarget t) (cis (e.v t + u * fullTurn)))) =
        fun u => e.intoTarget t (cpt (e.v t + u * fullTurn)) := funext fun u => (hfin _ (cis_mem _)).symm
    rw [h2] at h1
    exact h1

end IGBlueprint.Lib.N41_1Fin
