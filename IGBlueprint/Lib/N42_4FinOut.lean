import IGBlueprint.Lib.N42_4FinFib
import IGBlueprint.Lib.N42_4FinTps
import IGBlueprint.Lib.N34_5FinDskId

/-!
# Node 42.4: the lines exhaust the chords

`outStep`: the step `OutStep` from the statement of node 40.4.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (pk lineArc lineArc_mid Icc_cases)
open IGBlueprint.StrictPlan (run)
open IGBlueprint.PlaneDictionary (dense)
open IGBlueprint.StrictPlan (line beforeGap)
open IGBlueprint.Lib.N40_4Fin (walls Stm40_4)
open IGBlueprint.Lib.N40_1Fin (Al tip cs)
open IGBlueprint.Lib.N42_3Fin (ratT ratT_countable countable_lists)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable N14_1.sph_borelM

variable {D : PlaneDictionary} {p : Seed} {d : Walls} {l : Lens} {T : StrictPlan → ℕ → OwnTest} {μ : Measure PlaneField} {K : ℝ}

/-- **The chord is in the closure of the lines.** -/
theorem chord_lines (F : Fbr D p d l T μ) (hK : 4 < K) (hq : p.q = dual K) :
    ∀ᵐ h ∂μ, (gchord K (l.field p 0 h)).trace ⊆ closure (Rdy.onLines D p l h) := by
  have h3 : base3 ∈ C3 D := ⟨offers_three D, rfl⟩
  have h1 : ∀ᵐ h ∂μ, ∀ m ∈ {m : List (ℝ × ℝ≥0) | ∀ i ∈ m, i.1 ∈ rationalAngles ∧ i.2 ∈ ratT}, (∀ i ∈ m.head?, i.1 = 3) →
      Al p.q (gst p.q (l.field p 0 h)) (cs m) → tip ((gst p.q (l.field p 0 h)).run p.q (cs m)) ∈ closure (Rdy.onLines D p l h) := by
    refine (ae_ball_iff (countable_lists countable_rational ratT_countable)).2 fun m hm => ?_
    by_cases hh : ∀ i ∈ m.head?, i.1 = 3
    · exact (reach F m base3 h3 (fun i hi => (hm i hi).1) hh).mono fun h h2 _ => h2
    · exact ae_of_all _ fun _ h => absurd h hh
  have h2 := tips_dense hK
  rw [← hq, ← F.law.2] at h2
  filter_upwards [h1, ae_of_ae_map F.law.1 h2] with h a1 a2
  refine a2.trans (closure_minimal ?_ isClosed_closure)
  rintro z ⟨m, b1, b2, b3, rfl⟩
  exact a1 m b1 b2 b3

/-- Points of the lines near a point of the chord. -/
theorem near_line {h : PlaneField} (R : Rdy D p d l T h) {w : ℂ} (hw : w ∈ H) (hc : pt w ∈ closure (Rdy.onLines D p l h)) {ε : ℝ}
    (hε : 0 < ε) : ∃ u ∈ C3 D, ∃ s : ℚ, ‖l.liftMap w - (line u p h).pos s‖ < ε := by
  have isOpen_H : IsOpen H := N40_1Fin.isOpen_H
  have h1 : ContinuousAt l.liftMap w := (N34_5FinDsk.lift_conf R.val).1.continuousOn.continuousAt (isOpen_H.mem_nhds hw)
  have h2 : {w' | w' ∈ H ∧ ‖l.liftMap w' - l.liftMap w‖ < ε / 2} ∈ 𝓝 w := by
    refine inter_mem (isOpen_H.mem_nhds hw) ?_
    have := h1 (Metric.ball_mem_nhds _ (half_pos hε))
    filter_upwards [this] with w' hw'
    show ‖l.liftMap w' - l.liftMap w‖ < ε / 2
    rw [← dist_eq_norm]; exact hw'
  have h3 : pt '' {w' | w' ∈ H ∧ ‖l.liftMap w' - l.liftMap w‖ < ε / 2} ∈ 𝓝 (pt w) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds h2
  obtain ⟨_, ⟨w', ⟨h4, h5⟩, rfl⟩, -, u, hu, V, hV, h6⟩ := mem_closure_iff_nhds.1 hc _ h3
  have h7 := (N29_7Fin.lift_open R.val h4).2
  rw [h6] at h7
  have h8 : lineArc (line u p h).pos V = pk (l.liftMap w') := OnePoint.coe_injective h7
  have h9 : V ∈ Ioo (0 : ℝ) 1 := by
    rcases Icc_cases hV with rfl | rfl | h10
    · rw [N29_5Fin.lineArc_zero] at h8
      exact absurd (h8 ▸ N29_5Fin.pk_mem _) N29_5Fin.neg_one_notMem_Diam
    · rw [N29_5Fin.lineArc_one] at h8
      have h11 : (1 : ℂ) ∈ N29_5Fin.Diam := h8 ▸ N29_5Fin.pk_mem _
      have h12 : |(1 : ℂ).re| + |(1 : ℂ).im| < 1 := h11
      norm_num at h12
    · exact h10
  rw [lineArc_mid h9] at h8
  have h10 := N29_5Fin.pk_injective h8
  have hcont := (R.pk.btw u hu).hb.cont
  have h11 : {s : ℝ | ‖(line u p h).pos s - l.liftMap w'‖ < ε / 2} ∈ 𝓝 (N29_5Fin.lt V) := by
    have := hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds ((line u p h).pos (N29_5Fin.lt V)) (half_pos hε))
    filter_upwards [this] with s hs
    show ‖(line u p h).pos s - l.liftMap w'‖ < ε / 2
    rw [← h10, ← dist_eq_norm]; exact hs
  obtain ⟨_, ⟨s, rfl⟩, h12⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).inter_nhds_nonempty h11
  refine ⟨u, hu, s, ?_⟩
  have h12' : ‖(line u p h).pos s - l.liftMap w'‖ < ε / 2 := h12
  calc ‖l.liftMap w - (line u p h).pos s‖ = ‖-(l.liftMap w' - l.liftMap w) - ((line u p h).pos s - l.liftMap w')‖ := by congr 1; ring
    _ ≤ ‖l.liftMap w' - l.liftMap w‖ + ‖(line u p h).pos s - l.liftMap w'‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg]
    _ < ε := by linarith

/-- The points of the chord away from a countable set of points. -/
def farB (K : ℝ) : Set ((ℂ × ℂ) × HField × (ℕ × ℚ → ℂ)) :=
  {q | pt q.1.1 ∈ (gchord K q.2.1).trace ∧ ∃ n : ℕ, ∀ j, 1 / ((n : ℝ) + 1) ≤ ‖q.1.2 - q.2.2 j‖}

theorem meas_far (hK : 4 < K) : MeasurableSet (farB K) := by
  have h1 : Measurable fun q : (ℂ × ℂ) × HField × (ℕ × ℚ → ℂ) => (pt q.1.1, gchord K q.2.1) :=
    (OnePoint.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
      ((meas_gchord hK).comp (measurable_fst.comp measurable_snd))
  have h2 : MeasurableSet {q : (ℂ × ℂ) × HField × (ℕ × ℚ → ℂ) | ∃ n : ℕ, ∀ j, 1 / ((n : ℝ) + 1) ≤ ‖q.1.2 - q.2.2 j‖} := by
    have e : {q : (ℂ × ℂ) × HField × (ℕ × ℚ → ℂ) | ∃ n : ℕ, ∀ j, 1 / ((n : ℝ) + 1) ≤ ‖q.1.2 - q.2.2 j‖} =
        ⋃ n : ℕ, ⋂ j, {q | 1 / ((n : ℝ) + 1) ≤ ‖q.1.2 - q.2.2 j‖} := by ext q; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    rw [e]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun j => measurableSet_le measurable_const ?_
    have h3 : Measurable fun q : (ℂ × ℂ) × HField × (ℕ × ℚ → ℂ) => q.2.2 j :=
      (measurable_pi_apply (X := fun _ : ℕ × ℚ => ℂ) j).comp (measurable_snd.comp measurable_snd)
    exact ((measurable_snd.comp measurable_fst).sub h3).norm
  exact (h1 N43_4Fin.measurableSet_mem_trace).inter h2

/-- The condition of one lens is measurable. -/
theorem null_far (hK : 4 < K) (hv : l.valid) {J : Measure PlaneField} [IsFiniteMeasure J] {F : PlaneField → HField × (ℕ × ℚ → ℂ)}
    (hF : AEMeasurable F J) : NullMeasurableSet {y | ∀ w ∈ H, ((w, l.liftMap w), F y) ∉ farB K} J := by
  have hm : Measurable fun w : N29_8Plane.Hs => l.liftMap (w : ℂ) :=
    (continuousOn_iff_continuous_domRestrict.1 (N34_5FinDsk.lift_conf hv).1.continuousOn).measurable
  let R : Set ((HField × (ℕ × ℚ → ℂ)) × N29_8Plane.Hs) := {q | (((q.2 : ℂ), l.liftMap q.2), q.1) ∈ farB K}
  have hR : MeasurableSet R :=
    ((((measurable_subtype_coe.comp measurable_snd).prodMk (hm.comp measurable_snd)).prodMk measurable_fst)) (meas_far hK)
  have h1 := N27_1Fin.proj_null (N24_2Fin.stdAe_std (J.map F)) hR
  obtain ⟨M, hM, hME⟩ := h1
  have h2 : {y | ∀ w ∈ H, ((w, l.liftMap w), F y) ∉ farB K}ᶜ =ᵐ[J] F ⁻¹' M := by
    filter_upwards [ae_of_ae_map hF hME] with y hy
    refine Eq.trans (propext ?_) hy
    show ¬ (∀ w ∈ H, _) ↔ ∃ q, (F y, q) ∈ R
    push Not
    exact ⟨fun ⟨w, hw, h⟩ => ⟨⟨w, hw⟩, h⟩, fun ⟨w, h⟩ => ⟨w, w.2, h⟩⟩
  exact ((hF.nullMeasurable hM).congr h2.symm).of_compl

/-- **The lines exhaust the chords.** -/
theorem outStep (h404 : Stm40_4) : OutStep := by
  intro K p D hp hD
  have h403 := N40_3Fin.n40_3_rep
  have hv : ∀ u ∈ C3 D, u.valid := fun u hu => offers_valid hD hu.1
  obtain ⟨f, hf⟩ := (c3_countable D).exists_eq_range ⟨_, offers_three D, rfl⟩
  have hfm : ∀ n, f n ∈ C3 D := fun n => by rw [hf]; exact mem_range_self n
  let z : PlaneField → ℕ × ℚ → ℂ := fun y j => (line (f j.1) p y).pos j.2
  have hz : AEMeasurable z ((wpField p.r).map (sectorField p)) :=
    aemeasurable_pi_iff.2 fun j => aem_pos h403 hp (hv _ (hfm j.1)) (j.2 : ℝ)
  obtain ⟨J, hJ, hfib⟩ := fibres h404 hp hD
  have hzJ : ∀ᵐ d ∂(wpField p.r).map (walls p), ∀ᵐ y ∂J d, z y = hz.mk _ y :=
    ae_fib hp hJ (q := fun _ y => z y = hz.mk _ y) (ae_of_ae_map (aem_sector hp) hz.ae_eq_mk)
  have key := lens_back hp hJ hz (meas_far hp.1) (by
    filter_upwards [hfib, hzJ] with d a1 a2 l hl hls
    have := a1.1
    obtain ⟨hlaw, κ, hκ, h1⟩ := a1.2 l hl
    have hzd : AEMeasurable z (J d) := ⟨_, hz.measurable_mk, a2⟩
    refine given_all hκ (null_far hp.1 hl.1.1 (F := fun y => (l.field p 0 y, z y)) (hlaw.1.prodMk hzd)) ?_
    filter_upwards [h1] with y ⟨T, F⟩
    filter_upwards [F.rdy, chord_lines F hp.1 hp.2.1] with h R h2 w hw
    rintro ⟨h3, n, h4⟩
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨u, hu, s, h5⟩ := near_line R hw (h2 h3) hε
    rw [hf] at hu
    obtain ⟨m, rfl⟩ := hu
    exact absurd h5 (not_lt.2 (h4 (m, s))))
  filter_upwards [key] with x hx l hl hls w hw hc ε hε
  by_contra hno
  push Not at hno
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact hx l hl hls w hw ⟨hc, n, fun j => hn.le.trans (hno _ (hfm j.1).1 j.2)⟩

end IGBlueprint.Lib.N42_4Fin
