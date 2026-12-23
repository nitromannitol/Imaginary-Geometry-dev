import IGBlueprint.Lib.N35_3FinRebFld

/-!
# Node 35.3: the field and the inverse maps at a common cut
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

namespace Reb

variable {v u : ℂ}

theorem chart_hyp (hu : u ∈ H) (K : ℝ) :
    DifferentiableOn ℂ (localCoord (diskToHalf u)) (points dWin) ∧ InjOn (localCoord (diskToHalf u)) (points dWin) ∧
      MapsTo (localCoord (diskToHalf u)) (points dWin) (points hWin) ∧
      ContinuousOn (fun z : ℂ => -chi K*(π/2 - 2*(1-z).arg)) (points dWin) := by
  refine ⟨fun z hz => ((hasDerivAt_disk (mem_dWin.1 hz)).differentiableAt.congr_of_eventuallyEq
      (local_disk (mem_dWin.1 hz))).differentiableWithinAt, fun a ha b hb' h => ?_, fun z hz => ?_, ?_⟩
  · rw [localCoord_disk (mem_dWin.1 ha), localCoord_disk (mem_dWin.1 hb')] at h
    rw [← half_disk hu (mem_dWin.1 ha), ← half_disk hu (mem_dWin.1 hb'), h]
  · rw [localCoord_disk (mem_dWin.1 hz)]
    exact diskChart_mem hu (mem_dWin.1 hz)
  · refine continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul ?_))
    intro z hz
    have h := (N21_3.harmonicAt_arg_one_sub (norm_one (α := ℂ)) (z := z) (mem_dWin.1 hz)).1.continuousAt
    simp only [mul_one] at h
    exact h.continuousWithinAt

theorem inv_hyp {W : Angle} (hW : Continuous W) (p : ℝ≥0) (K : ℝ) :
    DifferentiableOn ℂ (radialInv W p) (points dWin) ∧ InjOn (radialInv W p) (points dWin) ∧
      MapsTo (radialInv W p) (points dWin) (points dWin) ∧
      ContinuousOn (fun z : ℂ => -chi K*(logDeriv D (radialInv W p) (-(p:ℝ)) z).im) (points dWin) := by
  have hw := wc hW p
  have e : points dWin = D := Set.ext fun z => mem_dWin
  rw [e]
  exact ⟨radialInv_differentiableOn hw, RadGen.injOn_radialInv hw,
    fun d hd => dom_D ((RadGen.bijOn_radialInv hw).mapsTo hd),
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (radialInv_logDeriv_spec hw).1.continuousOn)⟩

theorem mob_hyp {θ : ℝ} {c : ℂ} (hc : c ∈ D) (K : ℝ) :
    DifferentiableOn ℂ (mob35 θ c) (points dWin) ∧ InjOn (mob35 θ c) (points dWin) ∧
      MapsTo (mob35 θ c) (points dWin) (points dWin) ∧
      ContinuousOn (fun z : ℂ => -chi K*marg35 θ c z) (points dWin) := by
  have e : points dWin = D := Set.ext fun z => mem_dWin
  rw [e]
  refine ⟨fun d hd => (hasDerivAt_mob hc (mem_D.1 hd).le).differentiableAt.differentiableWithinAt,
    fun a ha b hb h => ?_, fun d hd => mob_lt hc hd, ?_⟩
  · have h1 := congrArg (mobi35 θ c) h
    rwa [mobi_mob hc (mem_D.1 ha).le, mobi_mob hc (mem_D.1 hb).le] at h1
  · refine continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul fun d hd => ?_))
    have h1 := sub_slit (neg_mem hc) (mem_D.1 hd).le
    rw [star_neg, neg_mul, sub_neg_eq_add] at h1
    exact (ContinuousAt.comp (f := fun d => 1 + star c * d) (g := Complex.arg) (Complex.continuousAt_arg h1)
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt).continuousWithinAt

theorem rechart_zero (r : Radial) (K : ℝ) (p : ℝ≥0) (f : DiskField) :
    r.rechart 0 (chi K) 0 p f =
      pullAdd dWin (radialInv r.W p) (fun z => -chi K*(logDeriv D (radialInv r.W p) (-(p:ℝ)) z).im) f := by
  unfold Radial.rechart
  congr 1
  funext z
  show 0*_ - chi K*_ + 0*_ = _
  rw [zero_mul, zero_mul, zero_sub, add_zero, neg_mul]
  rfl

/-- The local fields at a common cut. -/
theorem field_rebase (K : ℝ) (hv : v ∈ H) (hu : u ∈ H) {r r2 : Radial} (hW : Continuous r.W)
    (hW' : Continuous r2.W) {p σ : ℝ≥0} (ha : tgt v u ∈ radialDomain r.W p)
    (hdom : mob35 (ang0 v u) (cen0 v u) '' radialDomain r2.W σ = radialDomain r.W p) (h : HField) :
    r2.rechart 0 (chi K) 0 σ (diskTargetField K u h) =
      coordField dWin (mob35 (ang r.W (tgt v u) (ang0 v u) p) (cen r.W (tgt v u) (ang0 v u) p))
        (marg35 (ang r.W (tgt v u) (ang0 v u) p) (cen r.W (tgt v u) (ang0 v u) p)) (chi K)
        (r.rechart 0 (chi K) 0 p (diskTargetField K v h)) := by
  have harg := arg_rebase hv hu hW hW' ha hdom
  obtain ⟨-, hconj⟩ := conj_at hW hW' ha (ang0 v u) hdom
  set θ := ang r.W (tgt v u) (ang0 v u) p with hθ
  set c := cen r.W (tgt v u) (ang0 v u) p with hc
  have hcD : c ∈ D := cen_mem ha _ le_rfl
  obtain ⟨a1, a2, a3, a4⟩ := chart_hyp hu K
  obtain ⟨b1, b2, b3, b4⟩ := inv_hyp hW' σ K
  obtain ⟨c1, c2, c3, c4⟩ := chart_hyp hv K
  obtain ⟨d1, d2, d3, d4⟩ := inv_hyp hW p K
  obtain ⟨e1, e2, e3, e4⟩ := mob_hyp (θ := θ) hcD K
  rw [rechart_zero, rechart_zero]
  have h1 := N4_6FieldCompose.pullAdd_comp a1 a2 a3 a4 b1 b2 b3 b4 h
  have h2 := N4_6FieldCompose.pullAdd_comp c1 c2 c3 c4 d1 d2 d3 d4 h
  have h3 := N4_6FieldCompose.pullAdd_comp (c1.comp d1 d3) (c2.comp d2 d3) (c3.comp d3)
    ((c4.comp d1.continuousOn d3).add d4) e1 e2 e3 e4 h
  change pullAdd dWin (radialInv r2.W σ) (fun z => -chi K*(logDeriv D (radialInv r2.W σ) (-(σ:ℝ)) z).im)
      (pullAdd dWin (localCoord (diskToHalf u)) (fun z => -chi K*(π/2 - 2*(1-z).arg)) h) =
    pullAdd dWin (mob35 θ c) (fun z => -chi K*marg35 θ c z)
      (pullAdd dWin (radialInv r.W p) (fun z => -chi K*(logDeriv D (radialInv r.W p) (-(p:ℝ)) z).im)
        (pullAdd dWin (localCoord (diskToHalf v)) (fun z => -chi K*(π/2 - 2*(1-z).arg)) h))
  rw [h1, h2]
  refine Eq.trans ?_ h3.symm
  refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) h
  · have hz' := mem_dWin.1 hz
    show localCoord (diskToHalf u) (radialInv r2.W σ z) = localCoord (diskToHalf v) (radialInv r.W p (mob35 θ c z))
    have h5 := base_map hv hu (mem_D.1 (mem_dWin.1 (b3 hz))).le
    have h6 : mob35 (ang0 v u) (cen0 v u) (radialInv r2.W σ z) = radialInv r.W p (mob35 θ c z) := hconj z hz'
    rw [h6] at h5
    exact congrArg value h5
  · have h4 := harg z (mem_dWin.1 hz)
    show -chi K*(π/2 - 2*(1-radialInv r2.W σ z).arg) + -chi K*(logDeriv D (radialInv r2.W σ) (-(σ:ℝ)) z).im =
      -chi K*(π/2 - 2*(1-radialInv r.W p (mob35 θ c z)).arg) +
        -chi K*(logDeriv D (radialInv r.W p) (-(p:ℝ)) (mob35 θ c z)).im + -chi K*marg35 θ c z
    linear_combination -chi K*h4

/-- The inverse maps at a common cut, also on the circle. -/
theorem inv_rebase (hv : v ∈ H) (hu : u ∈ H) {r r2 : Radial} (hr : Full r) (hr2 : Full r2) (hW : Continuous r.W)
    (hW' : Continuous r2.W) {p σ : ℝ≥0} (ha : tgt v u ∈ radialDomain r.W p)
    (hdom : mob35 (ang0 v u) (cen0 v u) '' radialDomain r2.W σ = radialDomain r.W p) :
    ∀ d ∈ closure D, diskToHalf u (pt (radialInv r2.W σ d)) = diskToHalf v (pt (radialInv r.W p
      (mob35 (ang r.W (tgt v u) (ang0 v u) p) (cen r.W (tgt v u) (ang0 v u) p) d))) := by
  obtain ⟨-, hconj⟩ := conj_at hW hW' ha (ang0 v u) hdom
  set θ := ang r.W (tgt v u) (ang0 v u) p with hθ
  set c := cen r.W (tgt v u) (ang0 v u) p with hc
  have hcD : c ∈ D := cen_mem ha _ le_rfl
  have hc1 := (hr.gen p).1
  have hc2 := (hr2.gen σ).1
  have hT : MapsTo (mob35 θ c) (closure D) (closure D) := fun d hd => mem_clD.2 (mob_le hcD (mem_clD.1 hd))
  have hTc : ContinuousOn (mob35 θ c) (closure D) := fun d hd =>
    (hasDerivAt_mob hcD (mem_clD.1 hd)).continuousAt.continuousWithinAt
  refine EqOn.of_subset_closure (s := D) (fun d hd => ?_)
    (((N59_2.diskToHalf_continuous hu).comp OnePoint.continuous_coe).comp_continuousOn hc2)
    (((N59_2.diskToHalf_continuous hv).comp OnePoint.continuous_coe).comp_continuousOn (hc1.comp hTc hT))
    subset_closure subset_rfl
  have h5 := base_map hv hu (mem_clD.1 (inv_mem (hr2.gen σ) (subset_closure hd)))
  have h6 : mob35 (ang0 v u) (cen0 v u) (radialInv r2.W σ d) = radialInv r.W p (mob35 θ c d) := hconj d hd
  rw [h6] at h5
  exact h5

end Reb

end IGBlueprint.Lib.N35_3
