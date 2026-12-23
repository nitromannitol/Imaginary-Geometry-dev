import IGBlueprint.Lib.N43_3FinMirRay

/-!
# Node 43.3: the mirrored plane ray is generated

The exterior maps of `rv e` are `mirror ∘ e.inv s ∘ mirror`; the radial chain of the inward view is conjugated and turned by
half a turn. The labels stay coherent, since the cut of `rv e` is `2π - cut`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N43_3Fin.Mir

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N24_5Scale IGBlueprint.Lib.N24_5Ray
open IGBlueprint.Lib.N1_1 (mirror_mirror)

variable {e : PlaneRay}

theorem rv_inv (hg : e.generated) (s : ℝ) : (rv e).inv s = mirror ∘ e.inv s ∘ mirror := by
  have hspec := inv_spec hg s
  show exteriorInverse ((rv e).trace s) s = _
  rw [rv_trace]
  refine exteriorInverse_eq (show (0 : ℂ) ∈ sigma '' e.trace s from ⟨0, zero_mem_trace e _, sig_zero⟩)
    (rec_mir hspec.1) fun x hx => ?_
  show mirror (e.inv s (mirror x)) = pole
  rw [hspec.2 _ (mt mirror_cl.1 hx)]; rfl

theorem rv_atTip (hg : e.generated) (s : ℝ) : (rv e).atTip s := by
  have hspec := inv_spec hg s
  refine ⟨?_, ?_⟩
  · rw [rv_inv hg, rv_trace]
    exact rec_mir hspec.1
  · rw [rv_inv hg]
    show mirror (e.inv s (mirror (pt (cis ((rv e).w s))))) = pt (sigma (e.η s))
    rw [mirror_sig, rv_w, sigma_sigma]
    exact congrArg mirror (atTip_of_generated hg s).2

/-! ### The radial chain -/

theorem rv_driver (s : ℝ) (t : ℝ≥0) :
    ((rv e).inward s).W t = ((rv e).w s + e.w s) + -(e.inward s).W t := by
  show (rv e).w s - ((rv e).U (s + t) - (rv e).U s) = ((rv e).w s + e.w s) + -(e.w s - (e.U (s + t) - e.U s))
  obtain ⟨m, hm⟩ := rv_U e
  rw [hm, hm]; ring

theorem sol_neg {W : Angle} {T : ℝ≥0} {z : ℂ} {y : ℝ → ℂ} (h : DiskSol W T z y) {c : ℝ} (hc : cis c = -1) :
    DiskSol (fun t => c + -W t) T (sigma z) (fun u => sigma (y u)) := by
  have h1 := N20_1.DiskSol.rotate (N20_2.diskSol_conj h) c
  have e1 : ∀ z : ℂ, cis c * (starRingEnd ℂ) z = sigma z := fun z => by rw [hc, sigma_apply]; simp
  simp only [e1] at h1
  exact h1

section Chain

variable {W : Angle} {c : ℝ} {t : ℝ≥0}

/-- The reflected driver. -/
def nw (c : ℝ) (W : Angle) : Angle := fun t => c + -W t

theorem nw_nw : nw c (nw c W) = W := funext fun t => by unfold nw; ring

theorem dom_sig (hc : cis c = -1) {z : ℂ} : sigma z ∈ radialDomain (nw c W) t ↔ z ∈ radialDomain W t := by
  constructor
  · rintro ⟨y, hy⟩
    have h := sol_neg hy hc
    rw [sigma_sigma] at h
    exact ⟨_, by have e := nw_nw (c := c) (W := W); unfold nw at e h; rwa [e] at h⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, sol_neg hy hc⟩

theorem dom_image (hc : cis c = -1) : radialDomain (nw c W) t = sigma '' radialDomain W t := by
  ext z
  constructor
  · intro hz
    refine ⟨sigma z, ?_, sigma_sigma z⟩
    rwa [← dom_sig hc, sigma_sigma]
  · rintro ⟨z, hz, rfl⟩
    exact (dom_sig hc).2 hz

theorem map_sig (hc : cis c = -1) {z : ℂ} (hz : z ∈ radialDomain W t) :
    radialMap (nw c W) t (sigma z) = sigma (radialMap W t z) := by
  obtain ⟨y, hy⟩ := hz
  rw [radialMap_eq hy]
  exact radialMap_eq (sol_neg hy hc)

theorem inv_sig_D (hc : cis c = -1) (hg : diskGenerated W t) {v : ℂ} (hv : v ∈ D) :
    radialInv (nw c W) t v = sigma (radialInv W t (sigma v)) := by
  have h1 := hg.2.2.1.mapsTo (sig_D.2 hv)
  have h2 := map_sig hc h1
  have h3 : radialMap W t (radialInv W t (sigma v)) = sigma v := hg.2.2.2.1.1 (sig_D.2 hv)
  rw [h3, sigma_sigma] at h2
  have h4 := radialInv_radialMap ((dom_sig hc).2 h1)
  rwa [h2] at h4

theorem inv_sig (hc : cis c = -1) (hg : diskGenerated W t) {v : ℂ} (hv : v ∈ closure D) :
    radialInv (nw c W) t v = sigma (radialInv W t (sigma v)) := by
  by_cases hD : v ∈ D
  · exact inv_sig_D hc hg hD
  have h1 : radialInv (nw c W) t v = limUnder (𝓝[D] v) fun y =>
      Classical.epsilon fun z => z ∈ radialDomain (nw c W) t ∧ radialMap (nw c W) t z = y := by
    unfold radialInv
    exact ite_eq_right hD
  rw [h1]
  have h2 : ∀ y ∈ D, (Classical.epsilon fun z => z ∈ radialDomain (nw c W) t ∧ radialMap (nw c W) t z = y) =
      radialInv (nw c W) t y := fun y hy => by
    unfold radialInv
    exact (ite_eq_left hy).symm
  have : (𝓝[D] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  refine Tendsto.limUnder_eq ?_
  have h3 : Tendsto (fun y => sigma (radialInv W t (sigma y))) (𝓝[D] v) (𝓝 (sigma (radialInv W t (sigma v)))) := by
    have h4 : ContinuousOn (fun y => sigma (radialInv W t (sigma y))) (closure D) :=
      sigma.continuous.comp_continuousOn (hg.1.comp sigma.continuous.continuousOn fun y hy => sig_cl hy)
    exact (h4 v hv).mono subset_closure
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [h2 y hy, inv_sig_D hc hg hy]

theorem tip_sig (hc : cis c = -1) (hg : diskGenerated W t) : radialTip (nw c W) t = sigma (radialTip W t) := by
  have h1 : cis (nw c W t) = sigma (cis (W t)) := by
    unfold nw
    rw [N24_5Scale.cis_add, hc, N20_2.cis_neg_eq_conj, sigma_apply, neg_one_mul]; rfl
  have h2 : cis (W t) ∈ closure D := by
    rw [show D = Metric.ball (0 : ℂ) 1 from rfl, closure_ball _ one_ne_zero]
    exact mem_closedBall_zero_iff.2 (norm_cis _).le
  unfold radialTip
  rw [h1, inv_sig hc hg (sig_cl h2), sigma_sigma]

/-- **The reflected chain is generated.** -/
theorem gen_sig (hc : cis c = -1) (hW : Continuous W) (hg : ∀ s ≤ t, diskGenerated W s) : diskGenerated (nw c W) t := by
  have hgt := hg t le_rfl
  have hWc : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (t : ℝ)) := (hW.comp continuous_real_toNNReal).continuousOn
  have hinv := fun v (hv : v ∈ D) => inv_sig_D hc hgt hv
  have hbs : BijOn sigma D D := ⟨fun _ h => sig_D.2 h, sigma.injective.injOn, fun x hx => ⟨sigma x, sig_D.2 hx, sigma_sigma x⟩⟩
  refine ⟨?_, ?_, ?_, ⟨fun v hv => ?_, fun z hz => ?_⟩, ?_, ?_⟩
  · exact (sigma.continuous.comp_continuousOn (hgt.1.comp sigma.continuous.continuousOn fun y hy => sig_cl hy)).congr
      fun v hv => inv_sig hc hgt hv
  · intro v hv
    have h1 := (hgt.2.1.differentiableAt (isOpen_ball.mem_nhds (sig_D.2 hv))).hasDerivAt
    exact ((deriv_sig h1).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_ball.mem_nhds hv) hinv)).differentiableAt.differentiableWithinAt
  · rw [dom_image hc]
    exact ((sigma.injective.injOn.bijOn_image).comp (hgt.2.2.1.comp hbs)).congr fun v hv => (hinv v hv).symm
  · show radialMap (nw c W) t (radialInv (nw c W) t v) = v
    rw [hinv v hv, map_sig hc (hgt.2.2.1.mapsTo (sig_D.2 hv)), hgt.2.2.2.1.1 (sig_D.2 hv), sigma_sigma]
  · exact radialInv_radialMap hz
  · have h0 : (0 : ℂ) ∈ radialDomain W t := RadGen.zero_mem_radialDomain hWc
    have hne : deriv (radialMap W t) 0 ≠ 0 := by
      rw [hgt.2.2.2.2.1]; exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have h1 := (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
    rw [hgt.2.2.2.2.1, ← sig_zero] at h1
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), radialMap (nw c W) t z = sigma (radialMap W t (sigma z)) := by
      have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), sigma z ∈ radialDomain W t :=
        sigma.continuous.continuousAt.eventually_mem (by rw [sig_zero]; exact (RadGen.isOpen_radialDomain hWc).mem_nhds h0)
      filter_upwards [h3] with z hz
      rw [← map_sig hc hz, sigma_sigma]
    rw [((deriv_sig h1).congr_of_eventuallyEq h2).deriv, Complex.star_def, Complex.conj_ofReal]
  · have h1 : radialTip (nw c W) '' Icc 0 t = sigma '' (radialTip W '' Icc 0 t) := by
      rw [image_image]
      exact image_congr fun s hs => tip_sig hc (hg s hs.2)
    have h0 : (0 : ℂ) ∈ D \ radialTip W '' Icc 0 t := by
      have h2 : (0 : ℂ) ∈ radialDomain W t := RadGen.zero_mem_radialDomain hWc
      rw [hgt.2.2.2.2.2] at h2
      exact connectedComponentIn_subset _ _ h2
    have h2 := sigma.toHomeomorph.image_connectedComponentIn h0
    have h3 : (sigma.toHomeomorph : ℂ → ℂ) = sigma := rfl
    rw [h3, sig_zero, image_sdiff sigma.injective, hbs.image_eq] at h2
    rw [dom_image hc, hgt.2.2.2.2.2, h1, h2]

end Chain

/-! ### The reflected ray is generated -/

theorem driver_eq (e : PlaneRay) (s : ℝ) : ((rv e).inward s).W = nw ((rv e).w s + e.w s) (e.inward s).W :=
  funext fun t => rv_driver s t

theorem cont_W (hU : Continuous e.U) (s : ℝ) : Continuous (e.inward s).W := by
  show Continuous fun t : ℝ≥0 => e.w s - (e.U (s + t) - e.U s)
  exact continuous_const.sub ((hU.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)

theorem rv_generated (hg : e.generated) : (rv e).generated := by
  have hU := (N20_0.continuous_of_generated hg).1
  have hη := (N20_0.continuous_of_generated hg).2
  have hd : ∀ s (t : ℝ≥0), diskGenerated (e.inward s).W t := fun s t =>
    ((hg (s + t)).2.2.2 s (by simp)).2.2.2 t le_rfl |>.1
  intro T
  refine ⟨?_, ?_, ?_, fun s hs => ?_⟩
  · have h := (sigma.continuous.tendsto 0).comp (hg 0).1
    rw [sig_zero] at h
    exact h
  · exact (continuous_const.sub hU).continuousOn
  · exact (sigma.continuous.comp hη).continuousOn
  obtain ⟨hX, -, htip, hst⟩ := (hg T).2.2.2 s hs
  have hc := rv_ww e s
  refine ⟨⟨by show 0 ≤ fullTurn - e.X s; linarith [hX.2], by show fullTurn - e.X s ≤ fullTurn; linarith [hX.1]⟩,
    rv_atTip hg s, ?_, fun t ht => ?_⟩
  · refine (sigma.continuous.comp_continuousOn htip).congr fun t ht => ?_
    show radialTip ((rv e).inward s).W t = sigma (radialTip (e.inward s).W t)
    rw [driver_eq, tip_sig hc (hd s t)]
  · obtain ⟨h1, h2, h3⟩ := hst t ht
    refine ⟨?_, ?_, fun z hz => ?_⟩
    · show diskGenerated ((rv e).inward s).W t
      rw [driver_eq]
      exact gen_sig hc (cont_W hU s) fun r _ => hd s r
    · show (rv e).inv s (pt (radialTip ((rv e).inward s).W t)) = pt (sigma (e.η (s + t)))
      rw [driver_eq, tip_sig hc (hd s t), rv_inv hg]
      show mirror (e.inv s (mirror (pt (sigma _)))) = _
      rw [mirror_sig, sigma_sigma]
      exact congrArg mirror h2
    · show (rv e).inv (s + t) (pt z) = (rv e).inv s (pt (radialInv ((rv e).inward s).W t z))
      rw [driver_eq, inv_sig hc (hd s t) hz, rv_inv hg, rv_inv hg]
      show mirror (e.inv (s + t) (mirror (pt z))) = mirror (e.inv s (mirror (pt (sigma _))))
      rw [mirror_sig, mirror_sig, sigma_sigma]
      exact congrArg mirror (h3 _ (sig_cl hz))

/-! ### The labels -/

theorem rv_old {s t x y : ℝ} (h : (rv e).oldPoint s t x y) : e.oldPoint s t (fullTurn - x) (fullTurn - y) := by
  obtain ⟨g, hx, hy, hg⟩ := h
  have hU : ∀ u, (rv e).U u = (rv e).U 0 + e.U 0 - e.U u := fun u => by
    show fracTurn (-e.U 0 - π) + e.U 0 - e.U u = fracTurn (-e.U 0 - π) + e.U 0 - e.U 0 + e.U 0 - e.U u
    ring
  have hG : ∀ u, fullTurn - ((rv e).U 0 + e.U 0) - g u + e.U u = fullTurn - (g u + (rv e).U u) := fun u => by
    rw [hU u]; ring
  refine ⟨fun u => fullTurn - ((rv e).U 0 + e.U 0) - g u, (hG s).trans (by rw [hx]), (hG t).trans (by rw [hy]), fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := hg u hu
  simp only [hG u]
  refine ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, ?_⟩
  refine (h2.const_sub _).congr_deriv ?_
  rw [show (fullTurn - (g u + (rv e).U u)) / 2 = π - (g u + (rv e).U u) / 2 by unfold fullTurn; ring, N20_2.cot_pi_sub]

theorem rv_coherent {T : ℝ} (h : e.coherentTo T) : (rv e).coherentTo T := by
  intro s t hst ht x y hxy
  have h1 := h s t hst ht _ _ (rv_old hxy)
  have hc : ∀ u, (rv e).cut u = fullTurn - e.cut u := fun u => rfl
  rw [hc, hc]
  exact ⟨fun h2 => by linarith [h1.2 (by linarith)], fun h2 => by linarith [h1.1 (by linarith)]⟩

theorem rv_admissible (h : e.admissible) : (rv e).admissible :=
  ⟨rv_normalized e, fun T => ⟨rv_generated (fun T => (h.2 T).1) T, rv_coherent (h.2 T).2⟩⟩

end IGBlueprint.Lib.N43_3Fin.Mir
