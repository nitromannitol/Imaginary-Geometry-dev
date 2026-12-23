import IGBlueprint.Lib.N11_4FrWRoom
import IGBlueprint.Lib.N14_1FinTrcRomTrl
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 11.4, the room lemma: from a path in the chart to `Tube.room`

`room_of_path`: a simple path in the half-plane from `0` to `∞` with buffers in the patches, and the readings, give
`Tube.room` (the clock of `Curve.ofFun` is taken care of here).
`far_ball`: a small ball round a point far from `0` stays far from `0`.
`ray_path`: a ray from a point of the half-plane to `∞` as a path on `[0, 1]`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.R11w.Rom

open IGBlueprint.Lib
open IGBlueprint.Lib.N11_4FrW (div_mem)

theorem room_of_path {T : Tube} {d : ChordData} {r : Side → ℝ} {δ b : ℝ} (hb : 0 < b)
    (hmarks : ∀ s x, 0 ≤ x → (x < δ * b → d.w.cum s x = 0) ∧ (b < δ * x → d.w.cum s x = r s))
    {F : ℝ → Sph} {al : ℕ → ℝ} (hFc : ContinuousOn F unitInterval) (hFi : InjOn F unitInterval) (hF0 : F 0 = pt 0)
    (hF1 : F 1 = pole) (hFh : ∀ u ∈ Ioo (0:ℝ) 1, F u ∈ half) (hal : T.division al)
    (hp : ∀ i < T.n, ∀ u ∈ Icc (al i) (al (i + 1)), MapsTo (d.f ∘ dilation b) (sBall (F u) δ ∩ closure half) (T.patch i)) :
    T.room d r δ := by
  set c := Curve.ofFun F with hc
  have htrace : c.trace = F '' unitInterval := N30_2Trace.trace_ofFun hFc
  have hFmem : ∀ u ∈ unitInterval, F u ∈ closure half := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | h0
    · rw [hF0]; exact N17_2Chart.pt_zero_mem
    rcases hu.2.eq_or_lt with rfl | h1
    · rw [hF1]; exact N17_2Chart.pole_mem
    · exact subset_closure (hFh u ⟨h0, h1⟩)
  have hstart : c.start = pt 0 := (N4_3Rep.start_ofFun hFc).trans hF0
  have hfinish : c.finish = pole := by
    change (Curve.ofRaw _).finish = _
    rw [N4_3Rep.finish_ofRaw]
    exact (N1_2.ofFun_spec hFc 1).trans hF1
  obtain ⟨φ, hφ, hrun⟩ := N29_7Fin.run_ofFun hFc hFi
  have hφI : ∀ u ∈ unitInterval, φ u ∈ unitInterval := by
    intro u hu
    constructor
    · rw [← hφ.zero]
      exact hφ.mono.monotoneOn unitInterval.zero_mem hu hu.1
    · rw [← hφ.one]
      exact hφ.mono.monotoneOn hu unitInterval.one_mem hu.2
  have hmid : Middle c := by
    refine ⟨⟨hstart, hfinish, ?_⟩, ?_, ?_⟩
    · rw [htrace]
      exact image_subset_iff.2 hFmem
    · intro u hu v hv e
      rw [hrun u hu, hrun v hv] at e
      exact hφ.mono.injOn hu hv (hFi (hφI u hu) (hφI v hv) e)
    · rintro _ ⟨u, hu, rfl⟩
      have hu' := Ioo_subset_Icc_self hu
      rw [hrun u hu']
      refine hFh _ ⟨?_, ?_⟩
      · rw [← hφ.zero]
        exact hφ.mono unitInterval.zero_mem hu' hu.1
      · rw [← hφ.one]
        exact hφ.mono hu' unitInterval.one_mem hu.2
  have hsurj : ∀ v ∈ unitInterval, ∃ u ∈ unitInterval, φ u = v := fun v hv => by
    have h1 := intermediate_value_Icc (zero_le_one (α := ℝ)) hφ.cont
    rw [hφ.zero, hφ.one] at h1
    exact h1 hv
  choose! χ hχm hχe using hsurj
  have hχmono : ∀ u ∈ unitInterval, ∀ v ∈ unitInterval, u ≤ v → χ u ≤ χ v := by
    intro u hu v hv huv
    by_contra hn
    have := hφ.mono (hχm v hv) (hχm u hu) (not_le.1 hn)
    rw [hχe u hu, hχe v hv] at this
    exact absurd huv (not_le.2 this)
  have hdm := div_mem hal
  refine ⟨b, hb, hmarks, c, fun i => χ (al i), hmid, ⟨?_, ?_, fun i hi => ?_⟩, ?_⟩
  · refine hφ.mono.injOn (hχm _ (hdm 0 (Nat.zero_le _))) unitInterval.zero_mem ?_
    rw [hχe _ (hdm 0 (Nat.zero_le _)), hal.1, hφ.zero]
  · refine hφ.mono.injOn (hχm _ (hdm _ le_rfl)) unitInterval.one_mem ?_
    rw [hχe _ (hdm _ le_rfl), hal.2.1, hφ.one]
  · exact hχmono _ (hdm i hi.le) _ (hdm _ hi) (hal.2.2 i hi)
  intro i hi z hz
  have hi0 := hdm i hi.le
  have hi1 := hdm (i + 1) hi
  rw [N15_1.trace_part c (hχm _ hi0).1 (hχmono _ hi0 _ hi1 (hal.2.2 i hi)) (hχm _ hi1).2] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  have hvI : v ∈ unitInterval := ⟨(hχm _ hi0).1.trans hv.1, hv.2.trans (hχm _ hi1).2⟩
  rw [hrun v hvI]
  refine hp i hi (φ v) ⟨?_, ?_⟩
  · rw [← hχe _ hi0]
    exact hφ.mono.monotoneOn (hχm _ hi0) hvI hv.1
  · rw [← hχe _ hi1]
    exact hφ.mono.monotoneOn hvI (hχm _ hi1) hv.2

/-- Far from `0`, with `∞`. -/
def Far (R : ℝ) (p : Sph) : Prop := ∀ z : ℂ, p = pt z → R ≤ ‖z‖

theorem far_ball {R : ℝ} (hR : 0 < R) : ∃ δ > 0, ∀ p, Far (2 * R) p → ∀ q ∈ sBall p δ, Far R q := by
  have hU : IsOpen (pt '' closedBall (0:ℂ) R)ᶜ :=
    ((isCompact_closedBall (0:ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hK : IsClosed (pt '' ball (0:ℂ) (2 * R))ᶜ := (OnePoint.isOpen_image_coe.2 isOpen_ball).isClosed_compl
  obtain ⟨δ, hδ, h⟩ := N14_1FinTrcRom.exists_marg hK hU (compl_subset_compl.2 (image_mono
    (closedBall_subset_ball (by linarith))))
  refine ⟨δ, hδ, fun p hp q hq z hz => ?_⟩
  have h1 := h p (by
    rintro ⟨w, hw, rfl⟩
    have := hp w rfl
    rw [mem_ball_zero_iff] at hw; linarith) hq
  by_contra hn
  exact h1 ⟨z, mem_closedBall_zero_iff.2 (not_le.1 hn).le, hz.symm⟩

/-- The ray `c / (1 - u)`. -/
def rayF (c : ℂ) (u : ℝ) : Sph := invert (pt (((1 - u : ℝ) : ℂ) * c⁻¹))

theorem rayF_lt (c : ℂ) {u : ℝ} (hu : u < 1) (hc : c ≠ 0) : rayF c u = pt ((((1 - u)⁻¹ : ℝ) : ℂ) * c) := by
  have h1 : ((1 - u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  show (if _ = _ then _ else _) = _
  rw [ite_eq_right (mul_ne_zero h1 (inv_ne_zero hc))]
  congr 1
  rw [mul_inv, inv_inv, Complex.ofReal_inv]

theorem rayF_one (c : ℂ) : rayF c 1 = pole := by
  show (if _ = _ then _ else _) = _
  rw [ite_eq_left (by simp)]

theorem rayF_cont (c : ℂ) : Continuous (rayF c) := by
  exact SphereTopology.continuous_invert.comp (OnePoint.continuous_coe.comp (by fun_prop))

end IGBlueprint.R11w.Rom
