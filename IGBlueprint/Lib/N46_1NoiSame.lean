import IGBlueprint.Lib.N46_1NoiDefs
import IGBlueprint.Lib.N40_2RepStaD
import IGBlueprint.Lib.N29_7FinRec
import IGBlueprint.Lib.N21_2Lift

/-!
# Node 46.1, `arc_noise`: the multiple of the period does not change with the capacity time

`same_multiple`: a good disk sample `b` at the time `0` whose class is the field in the chart. If a lift of the ray is aligned with a
representative of the field, then **at every later time** the field of this representative in the chart is the noise of `b` plus the mean of this lift,
with no multiple of the period left. The multiple is fixed at the time `0`, and one absolute disk field carries it to all later times.
`ae_same`: almost surely this holds at all natural times, for all lifts and all representatives, with the noise in a given full set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_1Noise

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Rep LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N29_1 (cutExteriorField ExteriorRecord)
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem)

variable {p : Seed} {K : ℝ} {e : PlaneRay} {E : Set DiskField}

/-- The mean of a lift as a disk field. -/
def liftMean (p : Seed) (e : PlaneRay) (s : ℝ) : DiskField := regular dWin ((e.lifted p.ρ s).harmonic p.q p.C)

theorem lifted_addIndex (hp : p.good) (e : PlaneRay) (i m : ℤ) (s : ℝ) (z : ℂ) :
    ((e.addIndex (i + m)).lifted p.ρ s).harmonic p.q p.C z = ((e.addIndex i).lifted p.ρ s).harmonic p.q p.C z + m * p.r := by
  have h := N21_2.reciprocal_harmonic_turn p hp (-(e.addIndex i).U s) (-(e.addIndex i).V s) (-m) z
  have e1 : (e.addIndex (i + m)).lifted p.ρ s =
      CircleWord.reciprocal (-(e.addIndex i).U s + 2 * π * ((-m : ℤ) : ℝ)) (-(e.addIndex i).V s + 2 * π * ((-m : ℤ) : ℝ)) p.ρ := by
    show CircleWord.reciprocal (-(e.U s + ((i + m : ℤ) : ℝ) * fullTurn)) (-(e.U s + ((i + m : ℤ) : ℝ) * fullTurn + e.X s)) p.ρ =
      CircleWord.reciprocal (-(e.U s + (i : ℝ) * fullTurn) + _) (-(e.U s + (i : ℝ) * fullTurn + e.X s) + _) p.ρ
    congr 1 <;> · unfold fullTurn; push_cast; ring
  rw [e1, h]
  show _ = ((CircleWord.reciprocal (-(e.addIndex i).U s) (-(e.addIndex i).V s) p.ρ).harmonic p.q p.C z) + _
  push_cast; ring

theorem liftMean_addIndex (hp : p.good) (e : PlaneRay) (i m : ℤ) (s : ℝ) :
    liftMean p (e.addIndex (i + m)) s = shift (liftMean p (e.addIndex i) s) (m * p.r) := by
  refine N25_2Pin.fld_ext fun φ => ?_
  have hl (j : ℤ) : LocallyIntegrableOn (((e.addIndex j).lifted p.ρ s).harmonic p.q p.C) (points dWin) :=
    (contOn_harmonic _ p.q p.C).locallyIntegrableOn dWin.isOpen.measurableSet
  rw [N25_2Pin.shift_apply]
  unfold liftMean
  rw [N25_2.regular_apply (hl _), N25_2.regular_apply (hl _)]
  have i1 := N27_1Fin.integrable_harm (contOn_harmonic ((e.addIndex i).lifted p.ρ s) p.q p.C) φ φ.tsupport_subset
  have i2 := N27_1Fin.integrable_harm (A := points dWin) (g := fun _ => (m : ℝ) * p.r) continuousOn_const φ φ.tsupport_subset
  have e2 : ∀ z, ((e.addIndex (i + m)).lifted p.ρ s).harmonic p.q p.C z * φ z =
      ((e.addIndex i).lifted p.ρ s).harmonic p.q p.C z * φ z + (m * p.r) * φ z := fun z => by
    rw [lifted_addIndex hp]; ring
  simp only [e2]
  rw [integral_add i1 i2, integral_const_mul]
  rfl

/-- **The multiple of the period is the same at all times.** -/
theorem same_multiple (hp : p.good) (he : e.generated) (hd : e.inward 0 ∈ N21_3.Cset)
    (hEg : ∀ (p : Seed), p.good → ∀ (U X : ℝ), X ∈ Icc 0 fullTurn → ∀ K : DiskField,
        K - regular dWin ((CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C) ∈ E →
        ∀ o : Opening, o.a = CircleWord.reciprocal (-U) (-(U+X)) p.ρ → o.valid → o.unforced →
        o.reads p.q (pullAdd (hCap (2*o.R)) o.f (o.correction p.q p.b) (restrictField punctured K)))
    {H : PlaneField} {b : DiskField} {m₀ : ℤ} (hb : cutExteriorField p e 0 H = shift (restrictField punctured b) (m₀ * p.r))
    (h0 : noise p 0 (e.inward 0, b) ∈ E) (i l : ℤ) (ha : (e.addIndex i).aligned p (shift H (l * p.r))) (v : ℝ≥0) :
    cutExteriorField p (e.addIndex i) v (shift H (l * p.r)) =
      restrictField punctured (noise p v (e.inward 0, b) + liftMean p (e.addIndex i) v) := by
  have hf := (N24_5Ray.atTip_of_generated he 0).1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, e.U 0 = -e.w 0 + k * fullTurn := by
    obtain ⟨n, hn⟩ := N22_1Fin.exists_turn (e.U 0)
    exact ⟨n, by unfold PlaneRay.w; linarith⟩
  have hb' : cutExteriorField p e 0 (shift H ((-m₀ : ℤ) * p.r)) = restrictField punctured b := by
    rw [cut_shift he, hb, N25_2Pin.shift_shift]
    have : (m₀ : ℝ) * p.r + ((-m₀ : ℤ) : ℝ) * p.r = 0 := by push_cast; ring
    rw [this, N25_2Pin.shift_zero]
  -- the index at the time zero
  have h1 : (e.addIndex (-k)).aligned p (shift H ((-m₀ : ℤ) * p.r)) :=
    aligned_of_noise hp he (s := 0) (v := 0) (by simp) hk hb' hd h0 hEg
  have h2 : i = -k + (m₀ + l) := by
    refine N29_1.aligned_index_add hf (N21_2.seed_r_pos hp) h1 ?_
    rw [N25_2Pin.shift_shift]
    have : ((-m₀ : ℤ) : ℝ) * p.r + ((m₀ + l : ℤ) : ℝ) * p.r = l * p.r := by push_cast; ring
    rw [this]; exact ha
  -- the later time
  have h3 := cut_rechart he p 0 v (shift H ((-m₀ : ℤ) * p.r)) hb' (d := e.inward 0) fun _ => rfl
  rw [zero_add] at h3
  have hc : wdV p.ρ v (e.inward 0) = (e.addIndex (-k)).lifted p.ρ v := by
    have e1 : (e.inward 0).W v = -(e.addIndex (-k)).U v := by
      show e.w 0 - (e.U (0 + v) - e.U 0) = -(e.U v + ((-k : ℤ) : ℝ) * fullTurn)
      rw [zero_add]; push_cast; linarith
    have e2 : (e.inward 0).V 0 v = -(e.addIndex (-k)).V v := by
      have h4 : (e.inward 0).V 0 v = (e.inward 0).W v - e.X (0 + v) := rfl
      rw [h4, e1, zero_add]
      show _ = -((e.addIndex (-k)).U v + e.X v)
      ring
    unfold wdV
    rw [radC_of_mem hd, e1, e2]; rfl
  have h5 : (e.inward 0).rechart p.a p.σ p.b v b = noise p v (e.inward 0, b) + liftMean p (e.addIndex (-k)) v := by
    unfold noise liftMean
    rw [radC_of_mem hd, hc, sub_add_cancel]
  rw [h5] at h3
  have h6 : cutExteriorField p (e.addIndex i) v (shift H (l * p.r)) = cutExteriorField p e v (shift H (l * p.r)) := rfl
  have h7 : shift H (l * p.r) = shift (shift H ((-m₀ : ℤ) * p.r)) ((m₀ + l : ℤ) * p.r) := by
    rw [N25_2Pin.shift_shift]; congr 1; push_cast; ring
  rw [h6, h7, cut_shift he, h3, h2, liftMean_addIndex hp, ← restrict_shift']
  congr 1
  refine N25_2Pin.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply]
  show _ = noise p v (e.inward 0, b) φ + shift _ _ φ
  rw [N25_2Pin.shift_apply]
  exact add_assoc _ _ _

/-- **At all natural times at once** the field in the chart is a noise in the full set `E` plus the mean of the aligned lift. -/
theorem ae_same (hp : p.sector K) (hE : MeasurableSet E) (hEa : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {g : Ω → DiskField}, IsZeroBoundaryGFF dWin g P → ∀ᵐ sample ∂P, g sample ∈ E) :
    ∀ᵐ x ∂entrance p, ∀ i l : ℤ, (x.1.addIndex i).aligned p (shift x.2.rep (l * p.r)) → ∀ s : ℕ, ∃ N ∈ E,
      cutExteriorField p (x.1.addIndex i) s (shift x.2.rep (l * p.r)) =
        restrictField punctured (N + liftMean p (x.1.addIndex i) s) := by
  have hg := hp.2.2.1
  have hr := N21_2.seed_r_pos hg
  have := N24_5.Closed.isProb_entrance hg
  have : StandardBorelSpace DiskField := LQGMetric.standardBorelSpace_distOn dWin
  obtain ⟨E₀, hE₀, hE₀a, hE₀g⟩ := N28_3.exists_uniform_absolute_bank_event
  obtain ⟨L, hG, hLm, hLp, hL⟩ := exists_restart hg 0
  have hπ : π ∈ strictAngles := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let S : Set (ExteriorRecord × DiskPair) := {x | noise p 0 x.2 ∈ E₀ ∧ ∀ s : ℕ, noise p s x.2 ∈ E}
  have hS : MeasurableSet S := by
    refine ((measurable_noise p 0).comp measurable_snd hE₀).inter ?_
    exact measurableSet_setOfPred.2 (Measurable.forall fun s : ℕ => measurableSet_setOfPred.1
      (((measurable_noise p s).comp measurable_snd) hE))
  have h1 := ae_exists_lift (measurable_redD p) (measurableSet_redD hr) hG hLm hLp hS (by
    filter_upwards [hL, ae_generated hg] with x h2 he
    obtain ⟨h3, h4⟩ := record_word hg he 0
    have h5 : shape (x.1.record p.ρ 0).2.2 = [(p.ρ, 1)] := by rw [h3]; rfl
    rw [h2]
    filter_upwards [ae_noise hp hπ h5 h4.1 hE₀ hE₀a 0,
      ae_all_iff.2 fun s : ℕ => ae_noise hp hπ h5 h4.1 hE hEa s] with y h6 h7
    exact ⟨h6, h7⟩)
  filter_upwards [h1, N29_7Fin.ae_ray_entrance hg (sector_q_lt hp), ae_generated hg] with x ⟨b, hb, h0, hs⟩ h5 he i l ha s
  obtain ⟨j, hj⟩ := N25_2Pin.reduce_eq_iff.1 hb
  have hd : x.1.inward 0 ∈ N21_3.Cset := by
    refine ⟨N21_2Fin.cont_inward he 0, fun i => ?_⟩
    have h7 : Continuous fun t : ℝ≥0 => x.1.X (0 + t) := h5.1.full.st.1.2.2.comp (continuous_const.add NNReal.continuous_coe)
    by_cases hi : i = 0
    · subst hi; exact (N21_2Fin.cont_inward he 0).sub h7
    · have : (x.1.inward 0).V i = fun _ => 0 := funext fun t => ite_eq_right hi
      rw [this]; exact continuous_const
  have h8 := same_multiple hg he hd hE₀g (H := x.2.rep) (b := b) (m₀ := j) hj h0 i l ha s
  exact ⟨_, hs s, by simpa using h8⟩

end IGBlueprint.Lib.N46_1Noise
