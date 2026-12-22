import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N4_6ChartMeas
import SupercriticalConformalCovariance.GM24.Bridge

/-! Jointly measurable disk charts, and their inverses, for a measurable family of simply connected
domains with a common interior point, node 27.3. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Function TopologicalSpace
open scoped ComplexOrder

namespace IGBlueprint.Lib.N27_3

open InteractingSLE SupercriticalConformalCovariance

/-- The inverse of a measurable family of disk charts is measurable at every disk point. -/
theorem jointCodes_measurable_inverse {X : Type} [MeasurableSpace X] {U : X → Set ℂ}
    {Φ : X → ℂ → ℂ} (ho : ∀ x, IsOpen (U x))
    (hm : ∀ K : Set ℂ, IsCompact K → MeasurableSet {x | K ⊆ U x})
    (hΦ : ∀ x, IsConformalBijection (Φ x) (U x) (ball 0 1))
    (hΦm : ∀ z, Measurable fun x => Φ x z) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Measurable fun x => invFunOn (Φ x) (U x) w := by
  refine measurable_of_isOpen fun O hO => ?_
  have e : (fun x => invFunOn (Φ x) (U x) w) ⁻¹' O =
      ⋃ (m : ℕ) (q : ℚ) (_ : (0 : ℝ) < q) (_ : closedBall (denseSeq ℂ m) q ⊆ O),
        ({x | closedBall (denseSeq ℂ m) q ⊆ U x} ∩ ⋂ n : ℕ,
          ⋃ (d : ℕ) (_ : denseSeq ℂ d ∈ ball (denseSeq ℂ m) q),
            {x | ‖Φ x (denseSeq ℂ d) - w‖ < 1 / ((n : ℝ) + 1)}) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_iInter, mem_ofPred_eq, exists_prop]
    have hc : ContinuousOn (Φ x) (U x) := (hΦ x).1.continuousOn
    constructor
    · intro hz
      have hex : ∃ z ∈ U x, Φ x z = w := (hΦ x).2.surjOn hw
      set z := invFunOn (Φ x) (U x) w with hzd
      have hzU : z ∈ U x := invFunOn_mem hex
      have hzw : Φ x z = w := invFunOn_eq hex
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (hO.inter (ho x)) z ⟨hz, hzU⟩
      obtain ⟨q, hq0, hq⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
      obtain ⟨m, hmz⟩ := Metric.denseRange_iff.1 (denseRange_denseSeq ℂ) z ((q : ℝ) / 2)
        (by positivity)
      have hball : closedBall (denseSeq ℂ m) q ⊆ ball z ε := by
        intro y hy
        have h1 : dist y (denseSeq ℂ m) ≤ q := hy
        have h2 := dist_triangle y (denseSeq ℂ m) z
        rw [dist_comm (denseSeq ℂ m) z] at h2
        rw [mem_ball]
        linarith
      refine ⟨m, q, hq0, fun y hy => (hsub (hball hy)).1, fun y hy => (hsub (hball hy)).2,
        fun n => ?_⟩
      have hat : ContinuousAt (Φ x) z := hc.continuousAt ((ho x).mem_nhds hzU)
      obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hat (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨d, hd⟩ := (denseRange_denseSeq ℂ).exists_mem_open
        (s := ball z (min δ ((q : ℝ) / 2))) isOpen_ball
        ⟨z, mem_ball_self (lt_min hδ (by positivity))⟩
      rw [mem_ball] at hd
      refine ⟨d, ?_, ?_⟩
      · have h1 := dist_triangle (denseSeq ℂ d) z (denseSeq ℂ m)
        have h2 := lt_of_lt_of_le hd (min_le_right _ _)
        rw [mem_ball]
        linarith
      · have h1 := hδc (lt_of_lt_of_le hd (min_le_left _ _))
        rwa [hzw, dist_eq_norm] at h1
    · rintro ⟨m, q, hq0, hqO, hqU, hd⟩
      have hK : IsCompact (Φ x '' closedBall (denseSeq ℂ m) q) :=
        (isCompact_closedBall _ _).image_of_continuousOn (hc.mono hqU)
      have hwK : w ∈ Φ x '' closedBall (denseSeq ℂ m) q := by
        rw [← hK.isClosed.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        obtain ⟨d, hdm, hdw⟩ := hd n
        refine ⟨Φ x (denseSeq ℂ d), mem_image_of_mem _ (ball_subset_closedBall hdm), ?_⟩
        rw [dist_comm, dist_eq_norm]
        exact hdw.trans hn
      obtain ⟨z, hz, hzw⟩ := hwK
      have hinv : invFunOn (Φ x) (U x) (Φ x z) = z :=
        (hΦ x).2.injOn.leftInvOn_invFunOn (hqU hz)
      rw [← hzw, hinv]
      exact hqO hz
  rw [e]
  refine MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => (hm _ (isCompact_closedBall _ _)).inter
      (MeasurableSet.iInter fun n => MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ => ?_)
  exact measurableSet_lt ((hΦm _).sub_const w).norm measurable_const

theorem jointCodes : ChartCodes := by
  intro X _ U a hU hm
  obtain ⟨Φ, hΦ, h0, hΦm⟩ := exists_measurable_normalizedChart (U := U) (a := a)
    (fun x => (hU x).1) (fun x => (hU x).2.1) (fun x => (hU x).2.2.1) (fun x => (hU x).2.2.2.1)
    (fun x => (hU x).2.2.2.2) (fun c r => hm _ (isCompact_closedBall c r))
  have hI : ∀ x, IsConformalBijection (invFunOn (Φ x) (U x)) (ball 0 1) (U x) := fun x =>
    GM24.isConformalBijection_invFunOn (U := ⟨U x, (hU x).1⟩) (V := ⟨ball 0 1, isOpen_ball⟩)
      (hΦ x).1
  set F : X → ℂ → ℂ := fun x => (ball (0 : ℂ) 1).indicator (invFunOn (Φ x) (U x)) with hF
  have hFe : ∀ x, EqOn (F x) (invFunOn (Φ x) (U x)) (ball 0 1) := fun x w hw =>
    indicator_of_mem hw _
  have hFm : ∀ w, Measurable fun x => F x w := by
    intro w
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · have e : (fun x => F x w) = fun x => invFunOn (Φ x) (U x) w := funext fun x => hFe x hw
      rw [e]
      exact jointCodes_measurable_inverse (fun x => (hU x).1) hm (fun x => (hΦ x).1) hΦm hw
    · have e : (fun x => F x w) = fun _ => (0 : ℂ) := funext fun x => indicator_of_notMem hw _
      rw [e]
      exact measurable_const
  have hFj : Measurable fun p : X × ℂ => F p.1 p.2 :=
    N4_6ChartMeas.measurable_eval (U := fun _ : X => ball (0 : ℂ) 1) (fun _ => isOpen_ball)
      (fun _ _ => MeasurableSet.const _) hFm
      (fun x => ((hI x).1.continuousOn).congr (hFe x))
      (fun x z hz => indicator_of_notMem hz _)
  have hGj : Measurable fun p : X × ℂ => Φ p.1 p.2 :=
    N4_6ChartMeas.measurable_eval (fun x => (hU x).1)
      (fun c r => hm _ (isCompact_closedBall c r)) hΦm (fun x => (hΦ x).1.1.continuousOn) h0
  refine ⟨F, Φ, hFj, hGj, fun x => ⟨(hI x).1.congr (hFe x), (hI x).2.congr (hFe x).symm,
    ⟨fun w hw => ?_, fun z hz => ?_⟩, ?_⟩⟩
  · rw [hFe x hw]
    exact invFunOn_eq ((hΦ x).1.2.surjOn hw)
  · have hz' : Φ x z ∈ ball (0 : ℂ) 1 := (hΦ x).1.2.mapsTo hz
    rw [hFe x hz']
    exact (hΦ x).1.2.injOn.leftInvOn_invFunOn hz
  · have h1 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    rw [hFe x h1, ← (hΦ x).2.1]
    exact (hΦ x).1.2.injOn.leftInvOn_invFunOn (hU x).2.2.2.2

end IGBlueprint.Lib.N27_3
