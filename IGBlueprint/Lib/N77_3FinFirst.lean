import IGBlueprint.Lib.N77_3FinFirstRev
import IGBlueprint.Lib.N77_3FinDefs

/-!
# Node 77.3: the first clause

**`first`**: for `0 < q < 4` and `l, r > -2`, the chord of the word `(l; r)` is within each positive distance of each
simple path from `0` to `∞` in the closed half-plane with positive probability.

For paths in the open half-plane this is `Sup.supp_adj`; the map `z ↦ z + i s |z|` moves a path that touches the real
line into the open half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real ENNReal

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (closed_cases map_facts simple_map)
open IGBlueprint.Lib.N17_2Chart (mem_half)
open QuantumZipper (H)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

namespace Sup

/-- The push into the half-plane. -/
def psh (s : ℝ) (z : ℂ) : ℂ := z + ((s * ‖z‖ : ℝ) : ℂ) * Complex.I

variable {s : ℝ}

theorem psh_re (z : ℂ) : (psh s z).re = z.re := by simp [psh]
theorem psh_im (z : ℂ) : (psh s z).im = z.im + s * ‖z‖ := by simp [psh]

theorem psh_norm (hs : 0 ≤ s) {z : ℂ} (hz : 0 ≤ z.im) : ‖z‖ ≤ ‖psh s z‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [Complex.normSq_apply, Complex.normSq_apply, psh_re, psh_im]
  have : 0 ≤ s * ‖z‖ := by positivity
  nlinarith

theorem psh_inj (hs : 0 ≤ s) {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (h : psh s z = psh s w) : z = w := by
  have h1 : z.re = w.re := by rw [← psh_re (s := s) z, h, psh_re]
  have h2 : z.im + s * ‖z‖ = w.im + s * ‖w‖ := by rw [← psh_im (s := s) z, h, psh_im]
  have mono : ∀ {x y : ℂ}, x.re = y.re → 0 ≤ x.im → x.im < y.im → x.im + s * ‖x‖ < y.im + s * ‖y‖ := by
    intro x y e hx hxy
    have : ‖x‖ ≤ ‖y‖ := by
      rw [Complex.norm_def, Complex.norm_def]
      refine Real.sqrt_le_sqrt ?_
      rw [Complex.normSq_apply, Complex.normSq_apply, e]
      nlinarith
    have := mul_le_mul_of_nonneg_left this hs
    linarith
  refine Complex.ext h1 ?_
  rcases lt_trichotomy z.im w.im with h3 | h3 | h3
  · exact absurd h2 (mono h1 hz h3).ne
  · exact h3
  · exact absurd h2 (mono h1.symm hw h3).ne'

/-- The push on the sphere. -/
def Psh (s : ℝ) : SphereMap := atInfinity (psh s)

theorem Psh_pt (z : ℂ) : Psh s (pt z) = pt (psh s z) := rfl
theorem Psh_pole : Psh s pole = pole := rfl

theorem Psh_cont (hs : 0 ≤ s) : ContinuousOn (Psh s) (closure half) := by
  intro q hq
  by_cases h : q = pole
  · subst h
    have h1 : Tendsto (Psh s) (𝓝[closure half] pole) (𝓝 pole) := by
      refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 ?_
      rintro K ⟨-, hK⟩
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      filter_upwards [nhdsWithin_le_nhds ((far_open R).mem_nhds (pole_far R)), self_mem_nhdsWithin] with p hp hpc
      by_cases hpp : p = pole
      · right; rw [hpp]; rfl
      · left
        obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hpp
        refine ⟨psh s z, fun h2 => ?_, rfl⟩
        have h3 := mem_closedBall_zero_iff.1 (hR h2)
        have h4 := pt_far.1 hp
        linarith [psh_norm hs (im_nonneg hpc)]
    exact h1
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
    refine ContinuousAt.continuousWithinAt (OnePoint.continuousAt_coe.2 ?_)
    show ContinuousAt (fun w : ℂ => pt (psh s w)) z
    refine (OnePoint.continuous_coe.comp ?_).continuousAt
    unfold psh
    fun_prop

theorem Psh_inj (hs : 0 ≤ s) : InjOn (Psh s) (closure half) := by
  intro p hp q hq h
  by_cases h1 : p = pole
  · by_cases h2 : q = pole
    · rw [h1, h2]
    · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h2
      rw [h1] at h
      exact absurd h.symm (OnePoint.coe_ne_infty _)
  · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
    by_cases h2 : q = pole
    · rw [h2] at h
      exact absurd h (OnePoint.coe_ne_infty _)
    · obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h2
      exact congrArg pt (psh_inj hs (im_nonneg hp) (im_nonneg hq) (OnePoint.coe_injective h))

theorem Psh_half (hs : 0 < s) {p : Sph} (hp : p ∈ closure half) (h0 : p ≠ pt 0) (h1 : p ≠ pole) : Psh s p ∈ half := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
  have hz : z ≠ 0 := fun e => h0 (congrArg pt e)
  refine mem_half.2 ?_
  rw [psh_im]
  have := im_nonneg hp
  have : 0 < s * ‖z‖ := mul_pos hs (norm_pos_iff.2 hz)
  linarith

/-- The push is small. -/
theorem Psh_near (hs : 0 ≤ s) (hs1 : s ≤ 1) {p : Sph} (hp : p ∈ closure half) : sdist p (Psh s p) ≤ Real.pi * s := by
  by_cases h1 : p = pole
  · subst h1
    show 2 * Real.arcsin 0 ≤ _
    rw [Real.arcsin_zero, mul_zero]
    have := Real.pi_pos; positivity
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h1
  show 2 * Real.arcsin (‖z - psh s z‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖psh s z‖ ^ 2))) ≤ _
  have e1 : ‖z - psh s z‖ = s * ‖z‖ := by
    unfold psh
    rw [sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have g1 : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have g2 : 1 ≤ √(1 + ‖psh s z‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖psh s z‖])
  have g3 : 0 < √(1 + ‖z‖ ^ 2) := by positivity
  have h2 : ‖z - psh s z‖ / (√(1 + ‖z‖ ^ 2) * √(1 + ‖psh s z‖ ^ 2)) ≤ s := by
    rw [e1, div_le_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hs
    calc ‖z‖ ≤ √(1 + ‖z‖ ^ 2) * 1 := by rw [mul_one]; exact g1
      _ ≤ _ := mul_le_mul_of_nonneg_left g2 g3.le
  have h3 := Real.monotone_arcsin h2
  have h4 : Real.arcsin s ≤ Real.pi / 2 * s := by
    have h5 := Real.mul_le_sin (Real.arcsin_nonneg.2 hs) (Real.arcsin_le_pi_div_two s)
    rw [Real.sin_arcsin (by linarith) hs1] at h5
    have := Real.pi_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h5
    linarith
  linarith

/-- **A path in the closed half-plane is close to a path in the open half-plane.** -/
theorem push {A : Curve} (hA : A.Simple) (hc : IsChord half (pt 0) pole A) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, Middle a ∧ A.fd a < ε := by
  obtain ⟨c0, c1, ct⟩ := hc
  set s := min 1 (ε / (2 * Real.pi)) with hs
  have hpi := Real.pi_pos
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hsε : Real.pi * s < ε := by
    have h1 : s ≤ ε / (2 * Real.pi) := min_le_right _ _
    have h2 : Real.pi * s ≤ Real.pi * (ε / (2 * Real.pi)) := mul_le_mul_of_nonneg_left h1 hpi.le
    have h3 : Real.pi * (ε / (2 * Real.pi)) = ε / 2 := by field_simp
    linarith
  have hf := Psh_cont hs0.le
  obtain ⟨m0, m1, mt⟩ := map_facts ct hf
  have ms := simple_map hA ct hf (Psh_inj hs0.le)
  have e0 : Psh s (pt 0) = pt 0 := by rw [Psh_pt]; simp [psh]
  have hsub : ∀ p ∈ (A.map (Psh s)).trace, p = pt 0 ∨ p = pole ∨ p ∈ half := by
    rw [mt]
    rintro _ ⟨q, hq, rfl⟩
    by_cases h0 : q = pt 0
    · left; rw [h0, e0]
    by_cases h1 : q = pole
    · right; left; rw [h1]; rfl
    · exact .inr (.inr (Psh_half hs0 (ct hq) h0 h1))
  have s0 : (A.map (Psh s)).start = pt 0 := by rw [m0, c0, e0]
  have s1 : (A.map (Psh s)).finish = pole := by rw [m1, c1]; rfl
  refine ⟨A.map (Psh s), ⟨⟨s0, s1, fun p hp => ?_⟩, ms, ?_⟩, ?_⟩
  · rcases hsub p hp with h | h | h
    · rw [h]; exact N17_2Chart.pt_zero_mem
    · rw [h]; exact N17_2Chart.pole_mem
    · exact subset_closure h
  · rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
    rcases hsub _ ⟨t, htI, rfl⟩ with h | h | h
    · exact absurd (ms htI ⟨le_rfl, zero_le_one⟩ (h.trans s0.symm)) ht.1.ne'
    · exact absurd (ms htI ⟨zero_le_one, le_rfl⟩ (h.trans s1.symm)) ht.2.ne
    · exact h
  · have h1 : A.fd (A.map (Psh s)) ≤ Real.pi * s := by
      have h2 : A.fd (A.map (Psh s)) = (Curve.ofRaw A.rep).fd (A.map (Psh s)) := by rw [N17_2Chart.ofRaw_rep]
      rw [h2, N17_2Chart.map_eq isClosed_closure.isCompact ct hf, Lib.fd_ofRaw]
      refine Lib.matchCost_le _ _ (OrderIso.refl _) _ fun u => ?_
      exact Psh_near hs0.le (min_le_left _ _) (ct (N17_2Chart.rep_mem_trace A u))
    exact h1.trans_lt hsε

end Sup

/-- **The first clause of 77.3.** -/
theorem first {q l r : ℝ} (hq : q ∈ Ioo (0 : ℝ) 4) (hl : -2 < l) (hr : -2 < r) : First q l r := by
  intro A hA hc ε hε
  obtain ⟨a, ha, h1⟩ := Sup.push hA hc (half_pos hε)
  have hm : MeasurableSet {B : Curve | A.fd B < ε} :=
    (isOpen_lt (continuous_const.dist continuous_id) continuous_const).measurableSet
  refine ⟨_, hm, subset_rfl, pos_iff_ne_zero.2 fun h0 => ?_⟩
  refine Sup.supp_adj ⟨hq.1, hq.2⟩ hl hr a ha _ (half_pos hε) (measure_mono_null (fun B hB => ?_) h0)
  have h2 : a.fd B < ε / 2 := hB
  show A.fd B < ε
  have := Lib.fd_triangle A a B
  linarith

end IGBlueprint.Lib.N77_3Fin
