import IGBlueprint.Lib.N21_3CmpRad
import IGBlueprint.Lib.N21_3HadInt
import IGBlueprint.Lib.N21_3Cross

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory Function
open scoped NNReal Real

open QuantumZipper (zeroGFFTestCov)

/-! # Node 21.3: the integrated Hadamard formula for a generated plane ray

For a plane ray generated on `[s, s + t]` (`geometricTo`), let `U_t` be the comparison domain
of the charts at `s` and `s + t` (the radial domain of the inward driver,
`cmpDom_eq_radialDomain`) and `g_u` the radial maps of the inward driver. For a radial test
`a ≥ 0` in `B̄(0, δ) ⊆ U_t` and any test `f` with support in `U_t`
(`zeroGFFTestCov_cmp_sub`):

  `G_𝔻(f, a) − G_{U_t}(f, a) = (∫ a) ∫₀ᵗ ∫ f(w) Re radQ(g_u(w) cis(−W_u)) dw du`,

IG.tex 9195-9200 (`dG_{fp} = −P_t(f) dt`, integrated) in the disc chart at `s`. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint IGBlueprint.Lib

/-- The hypotheses of the flow on `[s, s + t]` from `geometricTo`. -/
theorem flow_of_geometricTo {a : PlaneRay} {T' s : ℝ} {t : ℝ≥0} (hg : a.geometricTo T')
    (hst : s + t ≤ T') :
    a.atTip s ∧ (∀ u : ℝ≥0, u ≤ t → a.atTip (s + u) ∧ a.step s u) ∧
      ContinuousOn (fun r : ℝ => (a.inward s).W r.toNNReal) (Icc 0 (t : ℝ)) := by
  obtain ⟨-, hU, -, hall⟩ := hg
  have hs : s ≤ T' := by linarith [t.coe_nonneg]
  refine ⟨(hall s hs).2.1, fun u hu => ?_, ?_⟩
  · have hu' : s + u ≤ T' := by
      have : (u : ℝ) ≤ t := hu
      linarith
    exact ⟨(hall (s + u) hu').2.1, (hall s hs).2.2.2 u hu'⟩
  · have hmaps : MapsTo (fun r : ℝ => s + ((r.toNNReal : ℝ≥0) : ℝ)) (Icc 0 (t : ℝ)) (Iic T') := by
      intro r hr
      show s + ((r.toNNReal : ℝ≥0) : ℝ) ≤ T'
      rw [Real.coe_toNNReal _ hr.1]
      linarith [hr.2]
    have hc : ContinuousOn (fun r : ℝ => a.U (s + ((r.toNNReal : ℝ≥0) : ℝ))) (Icc 0 (t : ℝ)) :=
      hU.comp (by fun_prop) hmaps
    simp only [PlaneRay.inward]
    exact continuousOn_const.sub (hc.sub continuousOn_const)

/-- **The integrated Hadamard formula in the chart at `s`.** -/
theorem zeroGFFTestCov_cmp_sub {a : PlaneRay} {s : ℝ} {t : ℝ≥0} (hs : a.atTip s)
    (hgen : ∀ u : ℝ≥0, u ≤ t → a.atTip (s + u) ∧ a.step s u)
    (hW : ContinuousOn (fun r : ℝ => (a.inward s).W r.toNNReal) (Icc 0 (t : ℝ)))
    {δ : ℝ} (hδ : 0 ≤ δ) (hB : closedBall 0 δ ⊆ cmpDom (a.inv s) (a.inv (s + t)))
    {f p : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ cmpDom (a.inv s) (a.inv (s + t)))
    (hpc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p) (hp0 : ∀ x, 0 ≤ p x)
    (hsupp : ∀ x, δ < ‖x‖ → p x = 0) (hrad : ∀ (c : Circle) (y : ℂ), p (c * y) = p y) :
    zeroGFFTestCov (ball 0 1) f p - zeroGFFTestCov (cmpDom (a.inv s) (a.inv (s + t))) f p =
      (∫ x, p x) * ∫ u in (0 : ℝ)..t, ∫ w, f w *
        hadK (a.inward s).W u (radialMap (a.inward s).W u.toNNReal w) := by
  obtain ⟨ht, hstep⟩ := hgen t le_rfl
  have hK : a.trace s ⊆ a.trace (s + t) := trace_mono a (by linarith [t.coe_nonneg])
  have h0 := zero_mem_trace a s
  have hΦ := isConformalBijection_cmpMap hs.1 ht.1 hK h0
  have hΦ0 := cmpMap_zero hs.1 ht.1 hK h0
  have hUo := isOpen_cmpDom hs.1 ht.1 hK h0
  rw [zeroGFFTestCov_cross_disc_sub hUo (fun w hw => hw.1) hΦ hΦ0 hδ hB hf hfc hfs hpc hp0 hsupp
    hrad]
  congr 1
  have hdom := cmpDom_eq_radialDomain hs hstep
  have hfs' : tsupport f ⊆ radialDomain (a.inward s).W t := hdom ▸ hfs
  have hg : ContinuousOn (radialMap (a.inward s).W t) (radialDomain (a.inward s).W t) := by
    rw [← hdom]
    refine hΦ.1.continuousOn.congr fun w hw => ?_
    rw [hdom] at hw
    exact (cmpMap_eq_radialMap ht hstep hw).symm
  rw [← integral_log_norm_radialMap hW (hdom ▸ hUo) hg hf.continuous hfc hfs']
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ tsupport f
  · simp only
    rw [cmpMap_eq_radialMap ht hstep (hfs' hw)]
  · simp only [image_eq_zero_of_notMem_tsupport hw, zero_mul]

end IGBlueprint.Lib.N21_3
