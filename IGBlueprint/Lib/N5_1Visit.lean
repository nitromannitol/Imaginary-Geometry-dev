import IGBlueprint.Lib.N5_1End
import IGBlueprint.Lib.N2_7Life
import IGBlueprint.Lib.N2_7Run
import IGBlueprint.Lib.N2_8
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N8_1_Screen

/-!
# A ready chord visits no real point past the threshold

Let `w` be a ready word and `x` a real point, on the side `s`, such that the marks of `w` on
that side up to `x` weigh `-2` or less. Then the chord does not visit `x` before its lifetime
(`no_visit_below_threshold`, contrapositive form; `ae_no_visit_below_threshold` along a run).

Proof on the right side. Suppose `η t = x` with `t` before the lifetime, and let `p` be the
largest mark in `(0, x]`; if there is none, the marks up to `x` are those at `0`, and the word
is ready. The point `x` is not exposed at `t`, so neither is `p`; let `σ ≤ t` be the swallowing
time of `p`. The force point of `p` meets the driver at `σ`, hence so do all the force points of
the marks up to `x`. A mark `y > x` does not: else `y` is swallowed at `σ`, the trace at `σ` is a
real point `≥ y`, and the trace can no longer visit `x`. So the colliding weights at `σ` are
exactly those up to `x`, and the continuation threshold was not met.
The left side is the mirror image.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_1Visit

open IGBlueprint InteractingSLE IGBlueprint.Lib.N2_6 IGBlueprint.Lib.N2_7
  IGBlueprint.Lib.N2_7Contact

/-- A real point exposed before the lifetime is not on the trace at that time. -/
theorem trace_ne_of_exposed (a : Drive) {η : ℝ≥0 → ℂ} (hγ : IsGeneratingTrace a.W a.life η)
    (hW : Continuous a.W) (hW0 : a.W 0 = 0) {x : ℝ} {u : ℝ≥0} (hu : (u : ℝ≥0∞) < a.life)
    (hx : a.exposed x u) : η u ≠ (x : ℂ) := by
  intro he
  obtain ⟨fsol, hsol⟩ := hx
  have htip := IsGeneratingTrace.tendsto_fwdMapInv_tip hγ hW.continuousOn hW0 hu
  rw [he] at htip
  have hU : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  have hU0 : a.realDriver 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hW0]
  exact Supp8.GB6.not_isForwardSol_of_tip (U := a.realDriver) hU hU0 u.2 htip hsol

/-- The right side along one path, when some mark lies in `(0, x]`. -/
theorem sum_right_gt (a : Drive) {η : ℝ≥0 → ℂ} (hγ : IsGeneratingTrace a.W a.life η)
    (hW : Continuous a.W) {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ}
    {ρR : Fin nR → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
    (hfp : Sec2.IsForcePath xL xR ρL ρR a.W vL vR a.life) (hxm : Monotone xR)
    (hVc : ∀ i, Continuous (vR i)) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {x : ℝ} (hx : 0 < x)
    (he : η t = x) (hm : ∃ i, 0 < xR i ∧ xR i ≤ x) :
    -2 < ∑ i ∈ Finset.univ.filter (fun i => xR i ≤ x), ρR i := by
  have hW0 : a.W 0 = 0 := hfp.w_zero
  obtain ⟨i₀, hi₀, hi₀x⟩ := hm
  obtain ⟨m, hmS, hmax⟩ := (Finset.univ.filter (fun i => xR i ≤ x)).exists_max_image id
    ⟨i₀, by simp [hi₀x]⟩
  have hmx : xR m ≤ x := (Finset.mem_filter.1 hmS).2
  have hp0 : 0 < xR m := hi₀.trans_le (hxm (hmax i₀ (by simp [hi₀x])))
  have hxex : ¬ a.exposed x t := fun h => trace_ne_of_exposed a hγ hW hW0 ht h he
  have hpex : ¬ a.exposed (xR m) t := fun h =>
    hxex (N2_7Run.exposed_of_le a hW hW0 hp0 hmx h)
  obtain ⟨σ, hσ⟩ := N2_6.exists_swallows_of_not_exposed a hW (by rw [hW0]; exact hp0) hpex ht.le
  have hσt : σ ≤ t := le_of_not_gt fun h => hpex (hσ.2.2.2 t h)
  have hσl : (σ : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hσt) ht
  have hlt : ∀ v : ℝ≥0, v < σ → (v : ℝ≥0∞) < a.life := fun v hv =>
    lt_trans (ENNReal.coe_lt_coe.2 hv) hσl
  have hle : ∀ j, ∀ v : ℝ≥0, v < σ → a.W v ≤ vR j v := fun j v hv => hfp.w_le_vR (hlt v hv) j
  have heq : ∀ j, ∀ v : ℝ≥0, v < σ →
      vR j v = xR j + ∫ s in (0 : ℝ)..v, 2 / gapF (vR j) a.W s :=
    fun j v hv => hfp.vR_eq (hlt v hv) j
  have hint : ∀ j, ∀ v : ℝ≥0, v < σ →
      IntervalIntegrable (fun s => 2 / gapF (vR j) a.W s) volume 0 v :=
    fun j v hv => hfp.intervalIntegrable_forceR (hlt v hv) j
  have hm0 := (N2_7Life.contact_of_swallows_lt a hW hW0 (hVc m) hp0 (hfp.vR_zero m) (hle m)
    (heq m) (hint m) hσ).1
  have hset : Finset.univ.filter (fun j => vR j σ = a.W σ)
      = Finset.univ.filter (fun j => xR j ≤ x) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      by_contra hjx
      rw [not_le] at hjx
      have hj0 : 0 < xR j := hx.trans hjx
      have hjex : ¬ a.exposed (xR j) σ := fun h =>
        (N2_7Run.gap_pos_of_exposed a hW hW0 (hVc j) hj0 (hfp.vR_zero j) (hle j) (heq j)
          (hint j) h).ne' hj
      have hsw : a.swallows (xR j) σ := ⟨hσ.1, hσ.2.1, hjex, fun v hv =>
        N2_7Run.exposed_of_le a hW hW0 hp0 (hmx.trans hjx.le) (hσ.2.2.2 v hv)⟩
      obtain ⟨c, hc, hηc⟩ := N2_8.visit_of_swallow hγ hW hW0 hj0 hsw.2.1
        (N2_8.realSwallowAt_of_swallows hsw)
      have hxc : x < c := hjx.trans_le hc
      refine N8_1StageAlign.trace_ne_of_real_swallowed_lt hW hW0 hγ ht hηc
        (Or.inr ⟨hx, hxc⟩) (fun v hv => ?_) he
      rcases hv.lt_or_eq with hv | hv
      · exact trace_ne_of_exposed a hγ hW hW0 (hlt v hv)
          (N2_7Run.exposed_of_le a hW hW0 hp0 hmx (hσ.2.2.2 v hv))
      · rw [hv, hηc]
        exact_mod_cast hxc.ne'
    · intro hj
      have hjm : j ≤ m := hmax j (by simp [hj])
      exact le_antisymm ((hfp.monotone_vR hσl hjm).trans hm0.le) (hfp.w_le_vR hσl j)
  rw [← hset]
  exact not_le.1 fun h => hfp.not_threshold σ hσl (Or.inr h)

/-- **A ready chord visits no real point past the threshold**: if it visits `x`, on the side
`s`, before its lifetime, then the marks on that side up to `x` weigh more than `-2`. -/
theorem no_visit_below_threshold {q : ℝ} {w : Word} (hw : w.ready) {a : Stage} {b : ℝ≥0 → ℝ}
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W (fun i t => a.toDrive.left w i t)
      (fun i t => a.toDrive.right w i t) b a.life)
    (hfr : a.toDrive.frozen w) (hγ : IsGeneratingTrace a.W a.life a.η) (s : Side) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) {x : ℝ} (hx : 0 < s.sign * x) (he : a.η t = x) :
    -2 < w.cum s |x| := by
  have hW : Continuous a.W := hfr.1
  cases s
  · have hx' : x < 0 := by
      simp only [Side.sign] at hx
      linarith
    rw [N5_1End.cum_left_eq w hw.1 hx']
    by_cases hm : ∃ i, 0 < (-w.xL) i ∧ (-w.xL) i ≤ -x
    · have he' : LP.reflectC (a.η t) = ((-x : ℝ) : ℂ) := by
        rw [he]
        simp [LP.reflectC]
      exact sum_right_gt ⟨fun t => -a.W t, a.V, a.life⟩ (LP.isGeneratingTrace_reflect hγ) hW.neg
        hp.isForcePath.reflect (fun i j hij => neg_le_neg (hw.1.1 hij))
        (fun i => (hfr.2.1 .left i.val).neg) ht (neg_pos.2 hx') he' hm
    · have hset : Finset.univ.filter (fun j => (-w.xL) j ≤ -x)
          = Finset.univ.filter (fun j => w.xL j = 0) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply]
        constructor
        · intro hj
          refine le_antisymm (hw.1.2.1 j) (not_lt.1 fun h => hm ⟨j, ?_, hj⟩)
          simpa using h
        · intro hj
          rw [hj]
          linarith
      rw [hset]
      exact not_le.1 fun h => hw.2 (Or.inl h)
  · have hx' : 0 < x := by simpa [Side.sign] using hx
    rw [abs_of_pos hx', N5_1End.cum_right_eq w hw.1 x]
    by_cases hm : ∃ i, 0 < w.xR i ∧ w.xR i ≤ x
    · exact sum_right_gt a.toDrive hγ hW hp.isForcePath hw.1.2.2.1
        (fun i => hfr.2.1 .right i.val) ht hx' he hm
    · have hset : Finset.univ.filter (fun j => w.xR j ≤ x)
          = Finset.univ.filter (fun j => w.xR j = 0) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hj
          exact le_antisymm (not_lt.1 fun h => hm ⟨j, h, hj⟩) (hw.1.2.2.2 j)
        · intro hj
          rw [hj]
          exact hx'.le
      rw [hset]
      exact not_le.1 fun h => hw.2 (Or.inr h)

/-- The same along a run: almost surely, for every side, time before the lifetime and point. -/
theorem ae_no_visit_below_threshold {q : ℝ} {w : Word} (hw : w.ready) {Ω : Type}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → Stage} (hR : Runs q w P X) :
    ∀ᵐ ω ∂P, ∀ (s : Side) (t : ℝ≥0) (x : ℝ), (t : ℝ≥0∞) < (X ω).life → 0 < s.sign * x →
      (X ω).η t = x → -2 < w.cum s |x| := by
  obtain ⟨-, ⟨F, B, -, hE⟩, hae⟩ := hR
  filter_upwards [hae, hE.2.2.2.2] with ω h hp
  intro s t x ht hx he
  exact no_visit_below_threshold hw hp h.1 h.2.1 s ht hx he

end IGBlueprint.Lib.N5_1Visit
