import IGBlueprint.Lib.N11_2FinBoxB
import IGBlueprint.Lib.N11_1RepTop
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N6_3FinBox
import IGBlueprint.Lib.N1_1Prefix

/-!
# Node 11.2: the readings of one gate

For curves in the closed half-plane which miss a disk around the gate, the reading of `part1` is the image under the map
`jkS`, and such a curve is recovered from its reading (`read_good`, `confined_good`). A confined curve whose record comes from a curve
that misses the disk is that curve (`eq_of_confined`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N11_2FinBox

open IGBlueprint IGBlueprint.Lib.N11_2FinDefs

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel
attribute [-instance] curveTopology

/-- The rule which never stops. -/
def S0 : PrefixStop := ⟨∅, id⟩

theorem S0_valid : S0.Valid := ⟨MeasurableSet.empty, measurable_id, fun _ hc => absurd hc (notMem_empty _)⟩

/-- The curves of the closed half-plane which miss the disk of radius `R` around `c`. -/
def Miss (c R : ℝ) : Set Curve :=
  {X | X.trace ⊆ closure half ∧ Disjoint X.trace (pt '' Metric.closedBall (c : ℂ) R)}

theorem isClosed_dk (c R : ℝ) : IsClosed (pt '' Metric.closedBall (c : ℂ) R) :=
  ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

theorem measurableSet_Miss (c R : ℝ) : MeasurableSet (Miss c R) :=
  (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.inter
    (N4_1.measurableSet_disjoint_trace (isClosed_dk c R).isCompact)

variable {c ρ R : ℝ}

theorem mem_K_of {q : Sph} (hq : q ∈ closure half) (h : q ∉ pt '' Metric.ball (c : ℂ) ρ) : q ∈ K c ρ := by
  rcases N5_2Fin.closure_half_cases hq with rfl | ⟨u, hu, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨u, ⟨hu, not_lt.1 fun h' => h ⟨u, ?_, rfl⟩⟩, rfl⟩
    rw [mem_ball_iff_norm]; exact h'

theorem trace_K (hR : ρ ≤ R) {X : Curve} (hX : X ∈ Miss c R) : X.trace ⊆ K c ρ := fun _ hq =>
  mem_K_of (hX.1 hq) fun h => Set.disjoint_left.1 hX.2 hq
    (image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR)) h)

theorem into_eq (hρ : 0 < ρ) (w : Word) : EqOn (part1 w c ρ).into (jkS c ρ) (K c ρ) := by
  intro q hq
  have h1 : jkS c ρ q ∈ closure half := by rw [← jkS_image (c := c) hρ]; exact ⟨q, hq, rfl⟩
  have h2 : ∃ x, x ∈ closure half ∧ core c ρ x = q := ⟨_, h1, core_jk hρ hq⟩
  obtain ⟨h3, h4⟩ := Classical.epsilon_spec h2
  exact core_inj hρ h3 h1 (h4.trans (core_jk hρ hq).symm)

theorem trace_jk (hρ : 0 < ρ) {X : Curve} (hX : X.trace ⊆ K c ρ) : (X.map (jkS c ρ)).trace ⊆ closure half := by
  rw [N17_2Chart.map_eq isCompact_K hX (jkS_cont hρ), N19_2.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  rw [← jkS_image (c := c) hρ]
  exact ⟨X.rep u, hX (N17_2Chart.rep_mem_trace X u), rfl⟩

theorem back (hρ : 0 < ρ) {X : Curve} (hX : X.trace ⊆ K c ρ) : (X.map (jkS c ρ)).map (core c ρ) = X := by
  have hm : MapsTo (jkS c ρ) (K c ρ) (closure half) := fun q hq => by
    rw [← jkS_image (c := c) hρ]; exact ⟨q, hq, rfl⟩
  rw [N17_2Chart.map_map isCompact_K isClosed_closure.isCompact hX (jkS_cont hρ) hm (core_cont hρ)]
  exact (N17_2Chart.map_congr (g := id) hX fun _ hq => core_jk hρ hq).trans (N1_1.map_id X)

theorem read_eq (w : Word) (X : Curve) : (part1 w c ρ).read S0 X = (X.through (part1 w c ρ).wall).map (part1 w c ρ).into := by
  unfold Partition.read
  exact ite_eq_right (notMem_empty _)

theorem wall_sub (hρ : 0 < ρ) (hR : ρ ≤ R) (w : Word) :
    (part1 w c ρ).wall ⊆ pt '' Metric.closedBall (c : ℂ) R := by
  rw [wall_eq hρ]
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, by rw [mem_closedBall_iff_norm, hz.2]; exact hR, rfl⟩

theorem through_none {X : Curve} {A : Set Sph} (h : Disjoint X.trace A) : X.through A = X := by
  have h1 : X.firstTime A = 1 := N2_9.firstTime_eq_one fun u hu =>
    Set.disjoint_left.1 h (N17_2Chart.rep_mem_trace X u) hu
  show X.part 0 (X.firstTime A) = X
  rw [h1, N1_1.part_zero_one]

theorem read_good (hρ : 0 < ρ) (hR : ρ ≤ R) (w : Word) {X : Curve} (hX : X ∈ Miss c R) :
    (part1 w c ρ).read S0 X = X.map (jkS c ρ) := by
  rw [read_eq, through_none (hX.2.mono_right (wall_sub hρ hR w)),
    N17_2Chart.map_congr (trace_K hR hX) (into_eq hρ w)]

theorem confined_good (hρ : 0 < ρ) (hR : ρ * Real.exp (4 * Real.pi) ≤ R) (w : Word) {X : Curve} (hX : X ∈ Miss c R) :
    (part1 w c ρ).confined S0 X := by
  have hR' : ρ ≤ R := le_trans (by nlinarith [Real.one_le_exp (show 0 ≤ 4 * Real.pi by positivity)]) hR
  have h : ((part1 w c ρ).read S0 X).map (part1 w c ρ).core = X := by
    rw [read_good hρ hR' w hX]; exact back hρ (trace_K hR' hX)
  show (((part1 w c ρ).read S0 X).map (part1 w c ρ).core).Prefix X ∧ _
  rw [h]
  exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one X⟩,
    hX.2.mono_right ((excluded_sub hρ w).trans (image_mono (Metric.closedBall_subset_closedBall hR)))⟩

/-- The part before the wall stays outside the half-disk. -/
theorem through_K (hρ : 0 < ρ) (hc : ρ < |c|) (w : Word) {X : Curve} (h0 : X.start = pt 0) (hX : X.trace ⊆ closure half) :
    (X.through (part1 w c ρ).wall).trace ⊆ K c ρ := by
  set W := (part1 w c ρ).wall with hW
  set τ := X.firstTime W with hτ
  have hτI : τ ∈ Icc (0 : ℝ) 1 := N15_3G1Cut.firstTime_mem X W
  have hcont : ContinuousOn X.run unitInterval := N5_2Fin.continuousOn_run X
  have h00 : pt 0 ∈ K c ρ := Or.inr ⟨0, ⟨le_rfl, by rw [zero_sub, norm_neg, Complex.norm_real]; exact hc.le⟩, rfl⟩
  show (X.part 0 τ).trace ⊆ _
  rw [N15_1.trace_part X le_rfl hτI.1 hτI.2]
  rcases hτI.1.eq_or_lt with h1 | h1
  · rw [← h1, Icc_self, image_singleton, singleton_subset_iff]
    rw [show X.run 0 = pt 0 from h0]; exact h00
  -- the open part
  have hsub : Ico 0 τ ⊆ unitInterval := fun v hv => ⟨hv.1, hv.2.le.trans hτI.2⟩
  have hO1 : IsOpen (pt '' Metric.ball (c : ℂ) ρ) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hO2 : IsOpen (pt '' Metric.closedBall (c : ℂ) ρ)ᶜ := (isClosed_dk c ρ).isOpen_compl
  have hP : X.run '' Ico 0 τ ⊆ (pt '' Metric.closedBall (c : ℂ) ρ)ᶜ := by
    refine (isPreconnected_Ico.image _ (hcont.mono hsub)).subset_left_of_subset_union hO2 hO1 ?_ ?_ ?_
    · rw [Set.disjoint_left]
      exact fun q h2 h3 => h2 (image_mono Metric.ball_subset_closedBall h3)
    · rintro _ ⟨v, hv, rfl⟩
      by_cases h2 : X.run v ∈ pt '' Metric.closedBall (c : ℂ) ρ
      · obtain ⟨u, hu, e⟩ := h2
        rw [mem_closedBall_iff_norm] at hu
        rcases hu.lt_or_eq with h3 | h3
        · exact Or.inr ⟨u, by rw [mem_ball_iff_norm]; exact h3, e⟩
        · exfalso
          have h4 : X.run v ∈ W := by
            rw [hW, wall_eq hρ]
            refine ⟨u, ⟨(N1_1.mem_closure_half (e ▸ hX ⟨v, hsub hv, rfl⟩) : (0 : ℝ) ≤ u.im), h3⟩, e⟩
          exact not_le.2 hv.2 (csInf_le (N2_9.bdd_first X W) (Or.inr ⟨hsub hv, h4⟩))
      · exact Or.inl h2
    · refine ⟨X.run 0, ⟨0, ⟨le_rfl, h1⟩, rfl⟩, ?_⟩
      rw [show X.run 0 = pt 0 from h0]
      rintro ⟨u, hu, e⟩
      have e' : u = 0 := OnePoint.coe_injective e
      rw [e', mem_closedBall_iff_norm, zero_sub, norm_neg, Complex.norm_real] at hu
      exact not_lt.2 hu hc
  have hK1 : X.run '' Ico 0 τ ⊆ K c ρ := by
    rintro _ ⟨v, hv, rfl⟩
    exact mem_K_of (hX ⟨v, hsub hv, rfl⟩) fun h2 => hP ⟨v, hv, rfl⟩ (image_mono Metric.ball_subset_closedBall h2)
  have hIcc : Icc 0 τ ⊆ unitInterval := fun v hv => ⟨hv.1, hv.2.trans hτI.2⟩
  have h2 : X.run '' Icc 0 τ ⊆ closure (X.run '' Ico 0 τ) := by
    have := ContinuousOn.image_closure (s := Ico 0 τ) (f := X.run) (by rw [closure_Ico h1.ne]; exact hcont.mono hIcc)
    rw [closure_Ico h1.ne] at this
    exact this
  exact h2.trans (closure_minimal hK1 isCompact_K.isClosed)

/-- **A confined curve is recovered from a record that misses the disk.** -/
theorem eq_of_confined (hρ : 0 < ρ) (hc : ρ < |c|) (hR : ρ ≤ R) (w : Word) {X : Curve} (h0 : X.start = pt 0)
    (hX : X.trace ⊆ closure half) (h : ((part1 w c ρ).read S0 X).map (core c ρ) ∈ Miss c R) :
    ((part1 w c ρ).read S0 X).map (core c ρ) = X := by
  set W := (part1 w c ρ).wall with hW
  have h1 := through_K hρ hc w h0 hX
  rw [read_eq, N17_2Chart.map_congr h1 (into_eq hρ w), back hρ h1] at h ⊢
  refine through_none (Set.disjoint_left.2 fun q hq hqW => ?_)
  obtain ⟨t, ht, rfl⟩ := hq
  have hWc : IsClosed W := by
    rw [hW, wall_eq hρ]
    have h2 : {z : ℂ | 0 ≤ z.im ∧ ‖z - c‖ = ρ} = {z : ℂ | 0 ≤ z.im} ∩ Metric.sphere (c : ℂ) ρ := by
      ext z; rw [mem_inter_iff, mem_sphere_iff_norm]; rfl
    rw [h2]
    exact (((isCompact_sphere (c : ℂ) ρ).inter_left
      (isClosed_le continuous_const Complex.continuous_im)).image OnePoint.continuous_coe).isClosed
  obtain ⟨u, hu, hu'⟩ := N2_9.exists_first hWc X ⟨⟨t, ht⟩, by rw [← N1_2.run_eq_rep]; exact hqW⟩
  have hτI := N15_3G1Cut.firstTime_mem X W
  refine Set.disjoint_left.1 h.2 ?_ (wall_sub hρ hR w hu')
  show X.rep u ∈ (X.part 0 (X.firstTime W)).trace
  rw [N15_1.trace_part X le_rfl hτI.1 hτI.2]
  exact ⟨u, ⟨u.2.1, hu.le⟩, N1_2.run_eq_rep X u⟩

end IGBlueprint.Lib.N11_2FinBox
