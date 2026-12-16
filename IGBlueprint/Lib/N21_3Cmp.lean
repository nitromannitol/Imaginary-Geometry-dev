import IGBlueprint.Lib.N21_3Sph
import SmallGammaGeodesics.CC.Pullback

set_option autoImplicit false
noncomputable section

open Set Filter Topology TopologicalSpace Metric Function

open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (zeroGFFTestCov)

/-! # Node 21.3: the comparison map of two exterior charts and harmonic averaging

For base time `s ≤ t`, hulls `K_s ⊆ K_t` containing `0`, and normalized exterior maps
`reciprocalDisk K_s s f_s`, `reciprocalDisk K_t t f_t`, let `g_r = localCoord (invert ∘ f_r)`
(`recipChart`). Then `g_r` is injective and holomorphic on `𝔻` (`injOn_recipChart`,
`differentiableOn_recipChart`). The comparison map `Φ = g_t⁻¹ ∘ g_s` is a conformal bijection of
`U = {w ∈ 𝔻 | g_s w ∈ g_t(𝔻)}` onto `𝔻` with `Φ(0) = 0` and `g_t ∘ Φ = g_s` (`cmpMap_*`), and
the exterior chart of `f_s` maps `U \ {0}` onto the plane part of the later domain
(`image_chart_cmpDom`). With `zeroGFFTestCov_ext_sub` and the chain rule this gives the harmonic
averaging identity of IG.tex (`zeroGFFTestCov_harmonic_avg`):

  `Var_{W_s}(p) − Var_{W_t}(p) = (∫ a)² (t − s)`

for the push `p` by the chart of `f_s` of a radial test `a ≥ 0` in an annulus inside `U`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-- The normalized reciprocal chart `g = localCoord (invert ∘ f)`. -/
def recipChart (f : SphereMap) : ℂ → ℂ := localCoord (invert ∘ f)

theorem unboundedComp_anti {K K' : Set ℂ} (h : K ⊆ K') : unboundedComp K' ⊆ unboundedComp K :=
  connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono h))

theorem mem_planePart {V : Region} {hV : IsOpen V} {z : ℂ} : z ∈ (planePart V hV : Set ℂ) ↔ pt z ∈ V :=
  Iff.rfl

theorem chart_ne_zero {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f)
    (h0 : (0 : ℂ) ∈ K) {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) : chart f w ≠ 0 := by
  intro h
  have hm : pt (chart f w) ∈ unboundedComp K := (isConformalBijection_chart hf).2.mapsTo hw
  rw [h] at hm
  exact connectedComponentIn_subset _ _ hm ⟨0, h0, rfl⟩

theorem recipChart_eq {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f) {w : ℂ}
    (hw : w ∈ (puncDisc : Set ℂ)) : recipChart f w = (chart f w)⁻¹ := chartRecip_eq hf hw

theorem recipChart_zero {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f) :
    recipChart f 0 = 0 := chartRecip_zero hf

theorem recipChart_ne_zero {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f)
    (h0 : (0 : ℂ) ∈ K) {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) : recipChart f w ≠ 0 := by
  rw [recipChart_eq hf hw]; exact inv_ne_zero (chart_ne_zero hf h0 hw)

theorem isOpen_puncDisc : IsOpen (puncDisc : Set ℂ) := puncDisc.isOpen

theorem mem_puncDisc {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (h : w ≠ 0) :
    w ∈ (puncDisc : Set ℂ) := ⟨hw, h⟩

theorem differentiableOn_recipChart {K : Set ℂ} {t : ℝ} {f : SphereMap}
    (hf : reciprocalDisk K t f) (h0 : (0 : ℂ) ∈ K) :
    DifferentiableOn ℂ (recipChart f) (ball 0 1) := by
  intro w hw
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hw0 : w = 0
  · subst hw0; exact differentiableAt_chartRecip_zero hf
  have hwP := mem_puncDisc hw hw0
  have he : recipChart f =ᶠ[𝓝 w] fun v => (chart f v)⁻¹ :=
    eventuallyEq_of_mem (isOpen_puncDisc.mem_nhds hwP) fun v hv => recipChart_eq hf hv
  have hd : DifferentiableAt ℂ (chart f) w :=
    ((isConformalBijection_chart hf).1 w hwP).differentiableAt (isOpen_puncDisc.mem_nhds hwP)
  exact (hd.inv (chart_ne_zero hf h0 hwP)).congr_of_eventuallyEq he

theorem injOn_recipChart {K : Set ℂ} {t : ℝ} {f : SphereMap} (hf : reciprocalDisk K t f)
    (h0 : (0 : ℂ) ∈ K) : InjOn (recipChart f) (ball 0 1) := by
  have key : ∀ w ∈ ball (0 : ℂ) 1, ∀ w' ∈ ball (0 : ℂ) 1, w ≠ 0 →
      recipChart f w = recipChart f w' → w = w' := by
    intro w hw w' hw' hw0 h
    have hwP := mem_puncDisc hw hw0
    by_cases hw'0 : w' = 0
    · rw [hw'0, recipChart_zero hf] at h
      exact absurd h (recipChart_ne_zero hf h0 hwP)
    have hw'P := mem_puncDisc hw' hw'0
    rw [recipChart_eq hf hwP, recipChart_eq hf hw'P, inv_inj] at h
    exact (isConformalBijection_chart hf).2.injOn hwP hw'P h
  intro w hw w' hw' h
  by_cases hw0 : w = 0
  · by_cases hw'0 : w' = 0
    · rw [hw0, hw'0]
    · exact (key w' hw' w hw hw'0 h.symm).symm
  · exact key w hw w' hw' hw0 h

/-- The domain of the comparison map. -/
def cmpDom (fs ft : SphereMap) : Set ℂ :=
  {w ∈ ball (0 : ℂ) 1 | recipChart fs w ∈ recipChart ft '' ball 0 1}

/-- The comparison map `g_t⁻¹ ∘ g_s`. -/
def cmpMap (fs ft : SphereMap) : ℂ → ℂ := invFunOn (recipChart ft) (ball 0 1) ∘ recipChart fs

section Cmp

variable {Ks Kt : Set ℂ} {s t : ℝ} {fs ft : SphereMap} (hs : reciprocalDisk Ks s fs)
  (ht : reciprocalDisk Kt t ft) (hK : Ks ⊆ Kt) (h0 : (0 : ℂ) ∈ Ks)
include hs ht hK h0

theorem isOpen_cmpDom : IsOpen (cmpDom fs ft) :=
  ((differentiableOn_recipChart hs h0).continuousOn.isOpen_inter_preimage isOpen_ball
    (SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball
      (differentiableOn_recipChart ht (hK h0)) (injOn_recipChart ht (hK h0))))

theorem zero_mem_cmpDom : (0 : ℂ) ∈ cmpDom fs ft :=
  ⟨mem_ball_self one_pos, 0, mem_ball_self one_pos, by rw [recipChart_zero hs, recipChart_zero ht]⟩

theorem recipChart_cmpMap {w : ℂ} (hw : w ∈ cmpDom fs ft) :
    recipChart ft (cmpMap fs ft w) = recipChart fs w :=
  invFunOn_eq hw.2

theorem cmpMap_mem {w : ℂ} (hw : w ∈ cmpDom fs ft) : cmpMap fs ft w ∈ ball (0 : ℂ) 1 :=
  invFunOn_mem hw.2

theorem cmpMap_zero : cmpMap fs ft 0 = 0 := by
  have hm := cmpMap_mem hs ht hK h0 (zero_mem_cmpDom hs ht hK h0)
  have he := recipChart_cmpMap hs ht hK h0 (zero_mem_cmpDom hs ht hK h0)
  exact injOn_recipChart ht (hK h0) hm (mem_ball_self one_pos)
    (he.trans (by rw [recipChart_zero hs, recipChart_zero ht]))

/-- The later chart point is a point of the earlier plane domain. -/
theorem exists_chart_eq {v : ℂ} (hv : v ∈ (puncDisc : Set ℂ)) :
    ∃ w ∈ (puncDisc : Set ℂ), chart fs w = chart ft v := by
  have hm : pt (chart ft v) ∈ unboundedComp Kt := (isConformalBijection_chart ht).2.mapsTo hv
  exact (isConformalBijection_chart hs).2.surjOn (show pt (chart ft v) ∈ unboundedComp Ks from
    unboundedComp_anti hK hm)

theorem isConformalBijection_cmpMap :
    IsConformalBijection (cmpMap fs ft) (cmpDom fs ft) (ball 0 1) := by
  have hdt := differentiableOn_recipChart ht (hK h0)
  have hit := injOn_recipChart ht (hK h0)
  have hψ : ∀ z ∈ ball (0 : ℂ) 1, invFunOn (recipChart ft) (ball 0 1) (recipChart ft z) = z :=
    fun z hz => hit.leftInvOn_invFunOn hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball hdt hit hψ).comp
      ((differentiableOn_recipChart hs h0).mono fun w hw => hw.1) fun w hw => hw.2
  · exact fun w hw => cmpMap_mem hs ht hK h0 hw
  · intro w hw w' hw' h
    have := congrArg (recipChart ft) h
    rw [recipChart_cmpMap hs ht hK h0 hw, recipChart_cmpMap hs ht hK h0 hw'] at this
    exact injOn_recipChart hs h0 hw.1 hw'.1 this
  · intro v hv
    by_cases hv0 : v = 0
    · exact ⟨0, zero_mem_cmpDom hs ht hK h0, by rw [cmpMap_zero hs ht hK h0, hv0]⟩
    have hvP := mem_puncDisc hv hv0
    obtain ⟨w, hwP, hw⟩ := exists_chart_eq hs ht hK h0 hvP
    have hg : recipChart fs w = recipChart ft v := by
      rw [recipChart_eq hs hwP, recipChart_eq ht hvP, hw]
    refine ⟨w, ⟨hwP.1, v, hv, hg.symm⟩, ?_⟩
    show invFunOn (recipChart ft) (ball 0 1) (recipChart fs w) = v
    rw [hg]; exact hψ v hv

theorem image_chart_cmpDom :
    chart fs '' (cmpDom fs ft \ {0}) = planePart (unboundedComp Kt) ht.1.1.2.1.1 := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
    have hwP := mem_puncDisc hw.1 hw0
    obtain ⟨v, hv, hgv⟩ := hw.2
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [recipChart_zero ht] at hgv
      exact recipChart_ne_zero hs h0 hwP hgv.symm
    have hvP := mem_puncDisc hv hv0
    rw [recipChart_eq hs hwP, recipChart_eq ht hvP, inv_inj] at hgv
    rw [← hgv]
    exact (isConformalBijection_chart ht).2.mapsTo hvP
  · intro hz
    obtain ⟨v, hvP, rfl⟩ := (isConformalBijection_chart ht).2.surjOn hz
    obtain ⟨w, hwP, hw⟩ := exists_chart_eq hs ht hK h0 hvP
    have hg : recipChart fs w = recipChart ft v := by
      rw [recipChart_eq hs hwP, recipChart_eq ht hvP, hw]
    exact ⟨w, ⟨⟨hwP.1, v, hvP.1, hg.symm⟩, hwP.2⟩, hw⟩

theorem log_norm_deriv_cmpMap : Real.log ‖deriv (cmpMap fs ft) 0‖ = t - s := by
  have hU := isOpen_cmpDom hs ht hK h0
  have h0U := zero_mem_cmpDom hs ht hK h0
  have hΦd : DifferentiableAt ℂ (cmpMap fs ft) 0 :=
    ((isConformalBijection_cmpMap hs ht hK h0).1 0 h0U).differentiableAt (hU.mem_nhds h0U)
  have hg₂ : DifferentiableAt ℂ (recipChart ft) 0 :=
    (differentiableOn_recipChart ht (hK h0) 0 (mem_ball_self one_pos)).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  exact log_norm_deriv_eq_sub hΦd (cmpMap_zero hs ht hK h0) hg₂
    (eventuallyEq_of_mem (hU.mem_nhds h0U) fun w hw => recipChart_cmpMap hs ht hK h0 hw)
    hs.2.2 ht.2.2

/-- **Harmonic averaging in the exterior chart.** For a radial test `a ≥ 0` in an annulus
`δ₀ ≤ |w| ≤ δ` with `B̄(0, δ) ⊆ U`, its push `p` by the chart of `f_s` satisfies
`Var_{W_s}(p) − Var_{W_t}(p) = (∫ a)² (t − s)`. -/
theorem zeroGFFTestCov_harmonic_avg {δ₀ δ : ℝ} (hδ₀ : 0 < δ₀) (hδ : 0 ≤ δ)
    (hB : closedBall 0 δ ⊆ cmpDom fs ft) {a : ℂ → ℝ}
    (hac : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (ha0 : ∀ x, 0 ≤ a x)
    (hsupp : ∀ x, δ < ‖x‖ → a x = 0) (hin : ∀ x, ‖x‖ < δ₀ → a x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y) :
    ∃ p : ℂ → ℝ,
      zeroGFFTestCov (planePart (unboundedComp Ks) hs.1.1.2.1.1) p p -
        zeroGFFTestCov (planePart (unboundedComp Kt) ht.1.1.2.1.1) p p =
        (∫ x, a x) ^ 2 * (t - s) ∧
      ∃ aP : LQGMetric.TestOn puncDisc, ⇑aP = a ∧
        p = ⇑(SupercriticalConformalCovariance.confPushTest (isConformalBijection_chart hs) aP) := by
  obtain ⟨p, hp, hrest⟩ := zeroGFFTestCov_ext_sub (isConformalBijection_chart hs)
    (isOpen_cmpDom hs ht hK h0) (fun w hw => hw.1) (image_chart_cmpDom hs ht hK h0)
    (isConformalBijection_cmpMap hs ht hK h0) (cmpMap_zero hs ht hK h0) hδ₀ hδ hB hac ha0
    hsupp hin hrad
  rw [log_norm_deriv_cmpMap hs ht hK h0] at hp
  exact ⟨p, hp, hrest⟩

end Cmp

end IGBlueprint.Lib.N21_3
