import IGBlueprint.S27OrderData
import IGBlueprint.S04Local
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N4_2Reflect
import IGBlueprint.Lib.N4_5X
import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.N4_6Unzip
import IGBlueprint.Lib.N4_6Lifted
import IGBlueprint.Lib.N4_6FutureMap
import IGBlueprint.Lib.N4_6PathTip
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.N15_4ChartReflection
import IGBlueprint.Lib.N17_2Moves
import IGBlueprint.Lib.N27_2Lift
import IGBlueprint.Lib.N27_2Bank
import IGBlueprint.Lib.N62_4ImReflection
import IGBlueprint.Lib.N62_4ActiveComponent
import IGBlueprint.Lib.N27_4RefCaps
import IGBlueprint.Lib.N27_4Secant
import IGBlueprint.Lib.N27_4RefPair
import IGBlueprint.Lib.N29_4HullEquality
import IGBlueprint.Lib.N27_4LocalRecMeas
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N27_4_HistRead
import IGBlueprint.Lib.N27_4CapFacts
import IGBlueprint.Lib.N27_4CapAngle
import IGBlueprint.Lib.N27_4LandingAngle
import IGBlueprint.Lib.N1_2Clock
import IGBlueprint.Lib.N1_2Axis
import IGBlueprint.Lib.N15_6R
import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N27_4_NestSpec
import InteractingSLE.Foundations.Loewner.HullKernel
import IGBlueprint.S05
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_1PairedSealedGeometry
import IGBlueprint.Lib.N4_1LaunchFilledCap
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N29_3R
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N5_3MarkedPasted
import IGBlueprint.Lib.N4_5ZN
import IGBlueprint.Lib.N4_5W
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N26_2Hvalue
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N62_4WindowReflection
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import InteractingSLE.Spec.Sobolev.ThinRange
import InteractingSLE.Spec.Sec7.SideHeightGeom

/-!
# Node 27.4: geometry of the recorded cap

* `localRec_times_of_Bobs`: contact, isolation, containment and exit properties of the recorded
  times on `localRec_Bobs`.
* `exists_pairLift_matching_arg`: the pair lift of a conformal map on the half disk whose diagonal
  is a given argument lift.
* `reword_word_one_shifted_eq_origin`, `word_one_cum_abs`: the one-mark word at a landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### 2. Exact contact/exit/containment consequences of `w ∈ localRec_Bobs Ψ e j` -/

theorem tendsto_add_one_div {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) (c : ℝ) :
    Tendsto (fun n => c + 1 / ((u n : ℝ) + 1)) atTop (𝓝 c) := by
  have h := (tendsto_const_nhds (x := c)).add
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hu)
  rw [add_zero] at h
  exact h

theorem continuousOn_dist_const {X : Type*} [TopologicalSpace X] {p : X → ℂ} {s : Set X}
    (h : ContinuousOn p s) (c : ℂ) : ContinuousOn (fun u => dist (p u) c) s :=
  continuous_dist.comp_continuousOn (h.prodMk continuousOn_const)

set_option maxHeartbeats 1000000 in
theorem localRec_times_of_Bobs {k δ_col : ℝ} {e : Side} {g : GatePair}
    {p : CorridorNestSpec g δ_col} {Ψ : Fld p.obsWin → Curve × Curve}
    {j : LocalRecSpec p} {w : Fld p.obsWin}
    (hw : w ∈ localRec_Bobs Ψ e j)
    (hc1_s : (Ψ w).1.Simple) (hc2_s : (Ψ w).2.Simple)
    (hc1_fin : ∀ t ∈ Ico (0 : ℝ) 1, (Ψ w).1.run t ≠ pole)
    (hc2_fin : ∀ t ∈ Ico (0 : ℝ) 1, (Ψ w).2.run t ≠ pole) :
    let a := boundaryPassage k g.α (Ψ w).1
    let b := boundaryPassage k g.β (Ψ w).2
    let t_r := localRec_tRec Ψ j w
    let s_r := localRec_sRec Ψ j w
    let u_e := localRec_uEx Ψ j w
    let t_f := localRec_tFin Ψ j w
    (j.q_inc : ℝ) < t_r ∧ t_r < 1 ∧ 0 < s_r ∧ s_r < u_e ∧ u_e < 1 ∧ t_r < t_f ∧ t_f < 1 ∧
    a.pos s_r = b.pos t_r ∧
    (∀ t ∈ Ico (j.q_inc : ℝ) t_r, (Ψ w).2.run t ∉ (Ψ w).1.trace) ∧
    (∀ s ∈ Ico s_r u_e, dist (a.pos s) j.D.center ≤ (j.D.rad : ℝ)) ∧
    (j.D.rad : ℝ) ≤ dist (a.pos u_e) j.D.center ∧
    (∀ s ∈ Icc 0 u_e, (j.D.δ : ℝ) ≤ dist (a.pos s) (rotPole j.D (pythUnit j.u))) ∧
    (∀ t ∈ Icc 0 t_r, (j.D.δ : ℝ) ≤ dist (b.pos t) (rotPole j.D (pythUnit j.u))) ∧
    MapsTo (localRec_F Ψ j w) (halfDisk 4) (Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)) := by
  intro a b t_r s_r u_e t_f
  obtain ⟨ht_lo, ht_hi, hs_lo, hs_hi, hsu, hu_hi, htf_lo, htf_hi, hz0_ball, hpole1, hpole2, hpre, hF4, _, _⟩ := hw
  have hcont1 : ContinuousOn a.pos (Ico 0 1) := continuousOn_boundaryPassage_pos hc1_fin
  have hcont2 : ContinuousOn b.pos (Ico 0 1) := continuousOn_boundaryPassage_pos hc2_fin
  -- Step 1: `b.run t_r ∈ a.trace` and `∀ t ∈ [j.q_inc, t_r), b.run t ∉ a.trace`!
  have htr_mem : (Ψ w).2.run t_r ∈ (Ψ w).1.trace := by
    have hinf_lt : ∀ m : ℕ, ∃ q_m : ℚ, (j.q_inc : ℝ) ≤ (q_m : ℝ) ∧ (q_m : ℝ) < min 1 (t_r + 1 / ((m : ℝ) + 1)) ∧
        localRec_distA Ψ w q_m < 1 / ((m : ℝ) + 1) := fun m => by
      have hlt : t_r < min 1 (t_r + 1 / ((m : ℝ) + 1)) := lt_min ht_hi (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
      obtain ⟨b', hb', hblt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
      rcases hb' with rfl | ⟨q_b, _, rfl, _, hall⟩
      · exact (lt_irrefl 1 (hblt.trans_le (min_le_left _ _))).elim
      · obtain ⟨q_m, hqm1, hqm2, hqm3⟩ := hall m
        exact ⟨q_m, hqm1, hqm2.trans_lt hblt, hqm3⟩
    choose q_m hqm_lo hqm_hi hqm_d using hinf_lt
    have hqm_ge : ∀ m, t_r ≤ (q_m m : ℝ) ∨ (q_m m : ℝ) < t_r := fun m => le_or_gt _ _
    -- For each `m`, pick `r_m ∈ ℚ ∩ [0, 1]` with `sdist (c₂ (q_m m)) (c₁ (r_m)) < 1/(m+1)`!
    have hex_r : ∀ m : ℕ, ∃ r_m : ℚ, (0 : ℝ) ≤ (r_m : ℝ) ∧ (r_m : ℝ) ≤ 1 ∧
        IGBlueprint.sdist ((Ψ w).2.run (q_m m)) ((Ψ w).1.run r_m) < 1 / ((m : ℝ) + 1) := fun m => by
      exact exists_of_localRec_distA_lt Ψ (hqm_d m)
    choose r_m hrm0 hrm1 hrm_d using hex_r
    obtain ⟨t₀, ht₀_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun m => ⟨hqm_lo m, (hqm_hi m).le.trans (min_le_left _ _)⟩)
    obtain ⟨s₀, hs₀_in, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq (fun m => ⟨hrm0 (φ m), hrm1 (φ m)⟩)
    have ht₀_eq : t₀ = t_r := by
      refine le_antisymm ?_ ?_
      · have hlim_r : Tendsto (fun n => t_r + 1 / ((φ (ψ n) : ℝ) + 1)) atTop (𝓝 t_r) :=
          tendsto_add_one_div (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop) t_r
        exact le_of_tendsto_of_tendsto' (hφ_lim.comp hψ_mono.tendsto_atTop) hlim_r fun n =>
          ((hqm_hi (φ (ψ n))).trans_le (min_le_right _ _)).le
      · -- Also `t_r ≤ t₀`: for every `ε > 0`, if `t₀ < t_r`, pick rational `q_b ∈ (t₀, t_r)`; then `q_m (φ (ψ n)) ≤ q_b` eventually, giving `t_r ≤ q_b`, contradiction!
        by_contra hlt; push_neg at hlt
        obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show max (j.q_inc : ℝ) t₀ < t_r from max_lt ht_lo hlt)
        have hev : ∀ᶠ n in atTop, (q_m (φ (ψ n)) : ℝ) ≤ (q_b : ℝ) :=
          (hφ_lim.comp hψ_mono.tendsto_atTop).eventually (Iio_mem_nhds ((le_max_right _ _).trans_lt hqb1)) |>.mono fun _ h => h.le
        have hmem_S : (q_b : ℝ) ∈ insert (1 : ℝ) {b' : ℝ | ∃ q' : ℚ, (j.q_inc : ℝ) < (q' : ℝ) ∧ (q' : ℝ) = b' ∧ b' < 1 ∧
            ∀ m : ℕ, ∃ q : ℚ, (j.q_inc : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b' ∧ localRec_distA Ψ w q < 1 / ((m : ℝ) + 1)} := by
          right; refine ⟨q_b, (le_max_left _ _).trans_lt hqb1, rfl, hqb2.trans ht_hi, fun m => ?_⟩
          obtain ⟨n, hn1, hn2⟩ := (hev.and (Filter.eventually_ge_atTop m)).exists
          have hidx : m ≤ φ (ψ n) := hn2.trans (hψ_mono.id_le n |>.trans (hφ_mono.id_le (ψ n)))
          exact ⟨q_m (φ (ψ n)), hqm_lo _, hn1, (hqm_d _).trans_le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hidx 1))⟩
        have hle : t_r ≤ (q_b : ℝ) := csInf_le ⟨(j.q_inc : ℝ), fun c hc => by
          rcases hc with rfl | ⟨q', hq', rfl, _, _⟩; exact j.hq_inc.2.le; exact hq'.le⟩ hmem_S
        linarith
    have hlim1 := N17_2Moves.tendsto_sdist
      ((N17_2Window.continuous_run (Ψ w).2).continuousAt.tendsto.comp (hφ_lim.comp hψ_mono.tendsto_atTop))
      ((N17_2Window.continuous_run (Ψ w).1).continuousAt.tendsto.comp hψ_lim)
    have hlim2 : Tendsto (fun n => IGBlueprint.sdist ((Ψ w).2.run (q_m (φ (ψ n)))) ((Ψ w).1.run (r_m (φ (ψ n))))) atTop (𝓝 0) :=
      squeeze_zero (fun _ => IGBlueprint.Lib.N1_2.sdist_nonneg _ _)
        (fun n => (hrm_d (φ (ψ n))).le.trans (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right ((hψ_mono.id_le n).trans (hφ_mono.id_le (ψ n))) 1)))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have heq := IGBlueprint.Lib.N1_2.eq_of_sdist_eq_zero (tendsto_nhds_unique hlim1 hlim2)
    rw [ht₀_eq] at heq
    exact ⟨s₀, hs₀_in, heq.symm⟩
  -- Step 2: `∀ t ∈ Ico j.q_inc t_r, (Ψ w).2.run t ∉ (Ψ w).1.trace`!
  have htr_first : ∀ t ∈ Ico (j.q_inc : ℝ) t_r, (Ψ w).2.run t ∉ (Ψ w).1.trace := fun t ht ⟨s, hs, hseq⟩ => by
    obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show max (j.q_inc : ℝ) t < t_r from max_lt ht_lo ht.2)
    have hmem_S : (q_b : ℝ) ∈ insert (1 : ℝ) {b' : ℝ | ∃ q' : ℚ, (j.q_inc : ℝ) < (q' : ℝ) ∧ (q' : ℝ) = b' ∧ b' < 1 ∧
        ∀ m : ℕ, ∃ q : ℚ, (j.q_inc : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b' ∧ localRec_distA Ψ w q < 1 / ((m : ℝ) + 1)} := by
      right; refine ⟨q_b, (le_max_left _ _).trans_lt hqb1, rfl, hqb2.trans ht_hi, fun m => ?_⟩
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.1
        (eventually_localRec_distA_lt Ψ hs hseq.symm (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (j.q_inc : ℝ) (t - δ) < min (q_b : ℝ) (t + δ) from
        lt_min (max_lt ((le_max_left _ _).trans_lt hqb1)
            (by linarith [(le_max_right (j.q_inc : ℝ) t).trans_lt hqb1]))
          (max_lt (by linarith [ht.1]) (by linarith)))
      refine ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _), hδ_sub ?_⟩
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right (j.q_inc : ℝ) (t - δ)).trans_lt hq1],
        by linarith [hq2.trans_le (min_le_right (q_b : ℝ) (t + δ))]⟩
    have hle : t_r ≤ (q_b : ℝ) := csInf_le ⟨(j.q_inc : ℝ), fun c hc => by
      rcases hc with rfl | ⟨q', hq', rfl, _, _⟩; exact j.hq_inc.2.le; exact hq'.le⟩ hmem_S
    linarith
  -- Step 3: `a.pos s_r = b.pos t_r` (by compactness of `[0, 1]` and injectivity of `(Ψ w).1.run`!)
  have hs_eq : (Ψ w).1.run s_r = (Ψ w).2.run t_r := by
    obtain ⟨s₀, hs₀_in, hs₀_eq⟩ := htr_mem
    have hlt_s : ∀ m : ℕ, ∃ q_m : ℚ, (0 : ℝ) ≤ (q_m : ℝ) ∧ (q_m : ℝ) < min 1 (s_r + 1 / ((m : ℝ) + 1)) ∧
        IGBlueprint.sdist ((Ψ w).1.run q_m) ((Ψ w).2.run t_r) < 1 / ((m : ℝ) + 1) := fun m => by
      have hlt : s_r < min 1 (s_r + 1 / ((m : ℝ) + 1)) := lt_min hs_hi (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
      obtain ⟨b', hb', hblt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
      rcases hb' with rfl | ⟨q_b, _, rfl, _, hall⟩
      · exact (lt_irrefl 1 (hblt.trans_le (min_le_left _ _))).elim
      · obtain ⟨q_m, hqm1, hqm2, hqm3⟩ := hall m
        exact ⟨q_m, hqm1, hqm2.trans_lt hblt, hqm3⟩
    choose q_m hqm0 hqm1 hqm_d using hlt_s
    obtain ⟨s₁, hs₁_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun m => ⟨hqm0 m, (hqm1 m).le.trans (min_le_left _ _)⟩)
    have hlim1 : Tendsto (fun m => IGBlueprint.sdist ((Ψ w).1.run (q_m (φ m))) ((Ψ w).2.run t_r)) atTop
        (𝓝 (IGBlueprint.sdist ((Ψ w).1.run s₁) ((Ψ w).2.run t_r))) :=
      N17_2Moves.tendsto_sdist (((N17_2Window.continuous_run (Ψ w).1).tendsto s₁).comp hφ_lim)
        tendsto_const_nhds
    have hlim2 : Tendsto (fun m => IGBlueprint.sdist ((Ψ w).1.run (q_m (φ m))) ((Ψ w).2.run t_r)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => IGBlueprint.Lib.N1_2.sdist_nonneg _ _)
        (fun m => (hqm_d (φ m)).le.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le m) 1)))
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hs1_eq : (Ψ w).1.run s₁ = (Ψ w).2.run t_r := IGBlueprint.Lib.N1_2.eq_of_sdist_eq_zero (tendsto_nhds_unique hlim1 hlim2)
    have hs1_le : s₁ ≤ s_r := by
      have hlim_r : Tendsto (fun m => s_r + 1 / ((φ m : ℝ) + 1)) atTop (𝓝 s_r) :=
        tendsto_add_one_div hφ_mono.tendsto_atTop s_r
      exact le_of_tendsto_of_tendsto' hφ_lim hlim_r fun m => ((hqm1 (φ m)).trans_le (min_le_right _ _)).le
    have hsr_le : s_r ≤ s₁ := by
      by_contra hlt; push_neg at hlt
      obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show max 0 s₁ < s_r from max_lt hs_lo hlt)
      have hmem_S : (q_b : ℝ) ∈ insert (1 : ℝ) {b' : ℝ | ∃ q' : ℚ, (0 : ℝ) < (q' : ℝ) ∧ (q' : ℝ) = b' ∧ b' < 1 ∧
          ∀ m : ℕ, ∃ q : ℚ, (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ b' ∧
            IGBlueprint.sdist ((Ψ w).1.run q) ((Ψ w).2.run t_r) < 1 / ((m : ℝ) + 1)} := by
        right; refine ⟨q_b, (le_max_left _ _).trans_lt hqb1, rfl, hqb2.trans hs_hi, fun m => ?_⟩
        have hcs : Continuous (fun u : ℝ => IGBlueprint.sdist ((Ψ w).1.run u) ((Ψ w).2.run t_r)) :=
          continuous_iff_continuousAt.2 fun u =>
            N17_2Moves.tendsto_sdist ((N17_2Window.continuous_run (Ψ w).1).tendsto u) tendsto_const_nhds
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1 (hcs.continuousAt (x := s₁)) (1 / ((m : ℝ) + 1)) (by positivity)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (s₁ - δ / 2) < min (q_b : ℝ) (s₁ + δ / 2) from
          lt_min (max_lt ((le_max_left _ _).trans_lt hqb1) (by linarith [(le_max_right (0 : ℝ) s₁).trans_lt hqb1]))
                 (max_lt (by linarith [hs₁_in.1]) (by linarith)))
        refine ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _), ?_⟩
        have := hδ_sub (x := (q : ℝ)) (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right (0 : ℝ) (s₁ - δ / 2)], by linarith [min_le_right (q_b : ℝ) (s₁ + δ / 2)]⟩)
        rwa [hs1_eq, IGBlueprint.Lib.N1_2.sdist_self, Real.dist_eq, sub_zero, abs_of_nonneg (IGBlueprint.Lib.N1_2.sdist_nonneg _ _)] at this
      have hle : s_r ≤ (q_b : ℝ) := csInf_le ⟨0, fun c hc => by rcases hc with rfl | ⟨q', hq', rfl, _, _⟩; exact zero_le_one; exact hq'.le⟩ hmem_S
      linarith
    rwa [le_antisymm hs1_le hsr_le] at hs1_eq
  -- Step 4: `u_e` exit bounds, pole avoidance on `Icc 0 u_e` and `Icc 0 t_r`, and `localRec_F '' halfDisk 4`!
  have hu_le : ∀ s ∈ Ico s_r u_e, dist (a.pos s) j.D.center ≤ (j.D.rad : ℝ) := fun s hs => by
    by_contra hgt; push_neg at hgt
    obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show s < u_e from hs.2)
    have hcont_d : ContinuousOn (fun u => dist (a.pos u) j.D.center) (Ico 0 1) :=
      continuousOn_dist_const hcont1 _
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.continuousAt_iff.1
      (hcont_d.continuousAt (Ico_mem_nhds (hs_lo.trans_le hs.1) (hs.2.trans hu_hi))) (dist (a.pos s) j.D.center - j.D.rad) (sub_pos.2 hgt)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max s (s - δ / 2) < min (q_b : ℝ) (s + δ / 2) from
      lt_min (max_lt hqb1 (by linarith)) (max_lt (by linarith) (by linarith)))
    have hqd : (j.D.rad : ℝ) ≤ dist (a.pos q) j.D.center := by
      have hd := hδ_sub (x := (q : ℝ)) (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [le_max_right s (s - δ / 2)], by linarith [min_le_right (q_b : ℝ) (s + δ / 2)]⟩)
      rw [Real.dist_eq, abs_lt] at hd; linarith
    have hmem_S : (q_b : ℝ) ∈ insert (1 : ℝ) {b' : ℝ | ∃ q' : ℚ, s_r < (q' : ℝ) ∧ (q' : ℝ) = b' ∧ b' < 1 ∧
        ∃ q : ℚ, s_r ≤ (q : ℝ) ∧ (q : ℝ) ≤ b' ∧ (j.D.rad : ℝ) ≤ dist (value ((Ψ w).1.run q)) j.D.center} :=
      Or.inr ⟨q_b, hs.1.trans_lt hqb1, rfl, hqb2.trans hu_hi, q, hs.1.trans ((le_max_left _ _).trans hq1.le), hq2.le.trans (min_le_left _ _), hqd⟩
    have hle : u_e ≤ (q_b : ℝ) := csInf_le ⟨s_r, fun c hc => by rcases hc with rfl | ⟨q', hq', rfl, _, _⟩; exact hs_hi.le; exact hq'.le⟩ hmem_S
    linarith
  have hu_ge : (j.D.rad : ℝ) ≤ dist (a.pos u_e) j.D.center := by
    have hex_q : ∀ m : ℕ, ∃ q_m : ℚ, s_r ≤ (q_m : ℝ) ∧ (q_m : ℝ) < min 1 (u_e + 1 / ((m : ℝ) + 1)) ∧
        (j.D.rad : ℝ) ≤ dist (a.pos q_m) j.D.center := fun m => by
      have hlt : u_e < min 1 (u_e + 1 / ((m : ℝ) + 1)) := lt_min hu_hi (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity])
      obtain ⟨b', hb', hblt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hlt
      rcases hb' with rfl | ⟨q_b, _, rfl, _, q_m, hqm1, hqm2, hqmd⟩
      · exact (lt_irrefl 1 (hblt.trans_le (min_le_left _ _))).elim
      · exact ⟨q_m, hqm1, hqm2.trans_lt hblt, hqmd⟩
    choose q_m hqm_lo hqm_hi hqm_d using hex_q
    obtain ⟨u₁, hu₁_in, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun m => ⟨hqm_lo m, (hqm_hi m).le.trans (min_le_left _ _)⟩)
    have hu1_eq : u₁ = u_e := by
      refine le_antisymm ?_ ?_
      · have hlim_r : Tendsto (fun m => u_e + 1 / ((φ m : ℝ) + 1)) atTop (𝓝 u_e) :=
          tendsto_add_one_div hφ_mono.tendsto_atTop u_e
        exact le_of_tendsto_of_tendsto' hφ_lim hlim_r fun m => ((hqm_hi (φ m)).trans_le (min_le_right _ _)).le
      · by_contra hlt; push_neg at hlt
        obtain ⟨q_b, hqb1, hqb2⟩ := exists_rat_btwn (show max s_r u₁ < u_e from max_lt hsu hlt)
        have hev : ∀ᶠ m in atTop, (q_m (φ m) : ℝ) ≤ (q_b : ℝ) :=
          hφ_lim.eventually (Iio_mem_nhds ((le_max_right _ _).trans_lt hqb1)) |>.mono fun _ h => h.le
        obtain ⟨m, hm⟩ := hev.exists
        have hmem_S : (q_b : ℝ) ∈ insert (1 : ℝ) {b' : ℝ | ∃ q' : ℚ, s_r < (q' : ℝ) ∧ (q' : ℝ) = b' ∧ b' < 1 ∧
            ∃ q : ℚ, s_r ≤ (q : ℝ) ∧ (q : ℝ) ≤ b' ∧ (j.D.rad : ℝ) ≤ dist (value ((Ψ w).1.run q)) j.D.center} :=
          Or.inr ⟨q_b, (le_max_left _ _).trans_lt hqb1, rfl, hqb2.trans hu_hi, q_m (φ m), hqm_lo _, hm, hqm_d _⟩
        have hle : u_e ≤ (q_b : ℝ) := csInf_le ⟨s_r, fun c hc => by rcases hc with rfl | ⟨q', hq', rfl, _, _⟩; exact hs_hi.le; exact hq'.le⟩ hmem_S
        linarith
    have hlim_d := ((continuousOn_dist_const hcont1 j.D.center).continuousAt
      (Ico_mem_nhds (hs_lo.trans hsu) hu_hi)).tendsto.comp (hu1_eq ▸ hφ_lim)
    exact ge_of_tendsto hlim_d (Eventually.of_forall fun m => hqm_d (φ m))
  have hp1_cl : ∀ s ∈ Icc 0 u_e, (j.D.δ : ℝ) ≤ dist (a.pos s) (rotPole j.D (pythUnit j.u)) := fun s hs => by
    have hcont_d : ContinuousOn (fun r => dist (a.pos r) (rotPole j.D (pythUnit j.u))) (Icc 0 u_e) :=
      continuousOn_dist_const (hcont1.mono (Icc_subset_Ico_right hu_hi)) _
    have hle : s ∈ closure {r : ℝ | ∃ q : ℚ, (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ u_e ∧ (q : ℝ) = r} := by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (s - ε / 2) < min u_e (s + ε / 2) from
        lt_min (max_lt (hs_lo.trans hsu) (by linarith [hs.2])) (max_lt (by linarith [hs.1]) (by linarith)))
      refine ⟨(q : ℝ), ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _), rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [min_le_right u_e (s + ε / 2)], by linarith [le_max_right (0 : ℝ) (s - ε / 2)]⟩
    obtain ⟨u_n, hu_n_mem, hu_n_lim⟩ := mem_closure_iff_seq_limit.1 hle
    have hlim := (hcont_d s hs).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_n_lim
      (Eventually.of_forall fun n => by obtain ⟨q, hq1, hq2, hqe⟩ := hu_n_mem n; exact hqe ▸ ⟨hq1, hq2⟩))
    exact ge_of_tendsto hlim (Eventually.of_forall fun n => by
      obtain ⟨q, hq1, hq2, hqe⟩ := hu_n_mem n; show (j.D.δ : ℝ) ≤ dist (a.pos (u_n n)) _; rw [← hqe]; exact (hpole1 q hq1 hq2).le)
  have hp2_cl : ∀ t ∈ Icc 0 t_r, (j.D.δ : ℝ) ≤ dist (b.pos t) (rotPole j.D (pythUnit j.u)) := fun t ht => by
    have hcont_d : ContinuousOn (fun r => dist (b.pos r) (rotPole j.D (pythUnit j.u))) (Icc 0 t_r) :=
      continuousOn_dist_const (hcont2.mono (Icc_subset_Ico_right ht_hi)) _
    have hle : t ∈ closure {r : ℝ | ∃ q : ℚ, (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ t_r ∧ (q : ℝ) = r} := by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (t - ε / 2) < min t_r (t + ε / 2) from
        lt_min (max_lt (j.hq_inc.1.trans ht_lo) (by linarith [ht.2])) (max_lt (by linarith [ht.1]) (by linarith)))
      refine ⟨(q : ℝ), ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _), rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [min_le_right t_r (t + ε / 2)], by linarith [le_max_right (0 : ℝ) (t - ε / 2)]⟩
    obtain ⟨u_n, hu_n_mem, hu_n_lim⟩ := mem_closure_iff_seq_limit.1 hle
    have hlim := (hcont_d t ht).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_n_lim
      (Eventually.of_forall fun n => by obtain ⟨q, hq1, hq2, hqe⟩ := hu_n_mem n; exact hqe ▸ ⟨hq1, hq2⟩))
    exact ge_of_tendsto hlim (Eventually.of_forall fun n => by
      obtain ⟨q, hq1, hq2, hqe⟩ := hu_n_mem n; show (j.D.δ : ℝ) ≤ dist (b.pos (u_n n)) _; rw [← hqe]; exact (hpole2 q hq1 hq2).le)
  have hF4_cl : MapsTo (localRec_F Ψ j w) (halfDisk 4) (Metric.closedBall j.D.center ((j.D.rad : ℝ) * 7 / 8)) := fun z hz => by
    have hF_c := (localRec_F_conformal_of_preconnected Ψ j hpre).2.2.2.2.1.continuousOn
    have hhd_op : IsOpen (halfDisk 4) := (N26_2.isOpen_halfDisk 4)
    have hz_cl : z ∈ closure {z' | ∃ idx : ℕ, denseHPt idx ∈ halfDisk 4 ∧ denseHPt idx = z'} := by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.1 hhd_op z hz
      obtain ⟨idx, hidx⟩ := dense_range_denseHPt z hz.1 (min ε η) (lt_min hε hη)
      have hd : dist (denseHPt idx) z < min ε η := by rwa [dist_eq_norm]
      exact ⟨denseHPt idx, ⟨idx, hη_sub (hd.trans_le (min_le_right _ _)), rfl⟩, by rw [dist_comm]; exact hd.trans_le (min_le_left _ _)⟩
    obtain ⟨z_n, hzn_mem, hzn_lim⟩ := mem_closure_iff_seq_limit.1 hz_cl
    have hlim := ((continuousOn_dist_const hF_c j.D.center).continuousAt (N1_1.isOpen_H.mem_nhds hz.1)).tendsto.comp hzn_lim
    exact Metric.mem_closedBall.2 (le_of_tendsto hlim (Eventually.of_forall fun n => by
      obtain ⟨idx, hidx_hd, hidx_eq⟩ := hzn_mem n; show dist (localRec_F Ψ j w (z_n n)) _ ≤ _; rw [← hidx_eq]; exact (hF4 idx hidx_hd).le))
  exact ⟨ht_lo, ht_hi, hs_lo, hsu, hu_hi, htf_lo, htf_hi, congrArg value hs_eq, htr_first, hu_le, hu_ge, hp1_cl, hp2_cl, hF4_cl⟩

/-! ### 3. Schwarz transition launch, `RecordCap.valid`, and exact observable agreement at a landing end -/

/-- An injective holomorphic function on a convex domain, continuous up to the boundary, has a pair
lift whose diagonal limits are a given lift of the derivative. -/
theorem exists_pairLift_diag {U : Set ℂ} (ho : IsOpen U) (hv : Convex ℝ U) {c : ℂ} (hcU : c ∈ U)
    {f : ℂ → ℂ} {α : ℂ → ℝ} (hc : ContinuousOn f (closure U)) (hi : InjOn f (closure U))
    (hd : DifferentiableOn ℂ f U) (hl : Lift U f α) :
    ∃ L : ℂ → ℂ → ℝ, PairLift (closure U) f L ∧ ∀ z ∈ U, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z)) := by
  let S : Set (ℂ × ℂ) := {p | p.1 ∈ closure U ∧ p.2 ∈ closure U ∧ (p.1 = p.2 → p.1 ∈ U)}
  have hcS : (c, c) ∈ S := ⟨subset_closure hcU, subset_closure hcU, fun _ => hcU⟩
  have hstar : StarConvex ℝ (c, c) S := by
    have key : ∀ z ∈ closure U, ∀ s t : ℝ, 0 < s → 0 ≤ t → s + t = 1 → s • c + t • z ∈ U :=
      fun z hz s t hs ht hst => interior_subset
        (hv.combo_interior_closure_mem_interior (ho.interior_eq.symm ▸ hcU) hz hs ht hst)
    rintro ⟨z, w⟩ hp s t hs ht hst
    rcases hs.eq_or_lt with h0 | h0
    · have ht1 : t = 1 := by linarith
      rw [← h0, ht1, zero_smul, one_smul, zero_add]
      exact hp
    · exact ⟨subset_closure (key z hp.1 s t h0 ht hst), subset_closure (key w hp.2.1 s t h0 ht hst),
        fun _ => key z hp.1 s t h0 ht hst⟩
  have cs : ContinuousOn (fun p : ℂ × ℂ => N4_2.dd f p.1 p.2) S := by
    intro p hp
    by_cases he : p.1 = p.2
    · have hm : p ∈ U ×ˢ U := ⟨hp.2.2 he, he ▸ hp.2.2 he⟩
      exact ((N4_2.continuousOn_dd ho hd).continuousAt ((ho.prod ho).mem_nhds hm)).continuousWithinAt
    · have c1 : ContinuousOn (fun z : ℂ × ℂ => f z.1) S := hc.comp continuousOn_fst fun _ h => h.1
      have c2 : ContinuousOn (fun z : ℂ × ℂ => f z.2) S := hc.comp continuousOn_snd fun _ h => h.2.1
      have cc := ((c1 p hp).sub (c2 p hp)).div
        (continuousWithinAt_fst.sub continuousWithinAt_snd) (sub_ne_zero.mpr he)
      refine cc.congr_of_eventuallyEq_of_mem ?_ hp
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)] with z hz
      exact if_neg hz
  have ns : ∀ p ∈ S, N4_2.dd f p.1 p.2 ≠ 0 := by
    intro p hp
    by_cases he : p.1 = p.2
    · rw [← he, N27_4LandingAngle.dd_self]
      exact (hl.2 p.1 (hp.2.2 he)).1
    · rw [N27_4LandingAngle.dd_of_ne he]
      exact div_ne_zero (sub_ne_zero.mpr (hi.ne hp.1 hp.2.1 he)) (sub_ne_zero.mpr he)
  have hθ : ArgOf (α c) ((fun p : ℂ × ℂ => N4_2.dd f p.1 p.2) (c, c)) := by
    show ArgOf (α c) (N4_2.dd f c c)
    rw [N27_4LandingAngle.dd_self]
    exact hl.2 c hcU
  obtain ⟨ℓ, h1, h2, h3⟩ := N27_4LandingAngle.exists_lift hstar hcS cs ns hθ
  have hdiag : EqOn (fun z => ℓ (z, z)) α U := by
    refine N5_3LiftBase.arg_lifts_eqOn hv.isPreconnected (f := deriv f) (a := fun z => ℓ (z, z)) ?_
      hl.1 (fun z hz => ?_) hl.2 hcU h3
    · exact h1.comp (continuousOn_id.prodMk continuousOn_id) fun z hz =>
        ⟨subset_closure hz, subset_closure hz, fun _ => hz⟩
    · have h4 : ArgOf (ℓ (z, z)) (N4_2.dd f z z) :=
        h2 (z, z) ⟨subset_closure hz, subset_closure hz, fun _ => hz⟩
      rwa [N27_4LandingAngle.dd_self] at h4
  have hdsymm : ∀ z w, N4_2.dd f w z = N4_2.dd f z w := fun z w => by
    by_cases h : z = w
    · rw [h]
    · rw [N27_4LandingAngle.dd_of_ne' h, N27_4LandingAngle.dd_of_ne (Ne.symm h)]
  have hsymm : EqOn ℓ (fun p => ℓ (p.2, p.1)) S := by
    have hsw : ∀ p ∈ S, (p.2, p.1) ∈ S := fun p hp => ⟨hp.2.1, hp.1, fun h => h.symm ▸ hp.2.2 h.symm⟩
    refine N5_3LiftBase.arg_lifts_eqOn (hstar.isPathConnected hcS).isConnected.isPreconnected
      (f := fun p : ℂ × ℂ => N4_2.dd f p.1 p.2) h1
      (h1.comp (continuousOn_snd.prodMk continuousOn_fst) hsw) h2 (fun p hp => ?_) hcS rfl
    have h4 : ArgOf (ℓ (p.2, p.1)) (N4_2.dd f p.2 p.1) := h2 _ (hsw p hp)
    rwa [hdsymm p.1 p.2] at h4
  refine ⟨fun z w => ℓ (z, w), ⟨h1.mono fun p hp => ⟨hp.1, hp.2.1, fun h => absurd h hp.2.2⟩,
    fun z hz w hw hzw => ⟨?_, hsymm (x := (z, w)) ⟨hz, hw, fun h => absurd h hzw⟩⟩⟩, fun z hz => ?_⟩
  · have h4 : ArgOf (ℓ (z, w)) (N4_2.dd f z w) := h2 (z, w) ⟨hz, hw, fun h => absurd h hzw⟩
    rwa [N27_4LandingAngle.dd_of_ne' hzw] at h4
  · have hm : (z, z) ∈ U ×ˢ U := ⟨hz, hz⟩
    have hUS : U ×ˢ U ⊆ S := fun p hp => ⟨subset_closure hp.1, subset_closure hp.2, fun _ => hp.1⟩
    have h4 : ContinuousAt ℓ (z, z) := (h1.mono hUS).continuousAt ((ho.prod ho).mem_nhds hm)
    have h5 : Tendsto (fun w => ℓ (z, w)) (𝓝 z) (𝓝 (ℓ (z, z))) :=
      Tendsto.comp (f := fun w : ℂ => (z, w)) (g := ℓ) h4
        (Continuous.tendsto (Continuous.prodMk continuous_const continuous_id) z)
    rw [show ℓ (z, z) = α z from hdiag hz] at h5
    exact h5.mono_left nhdsWithin_le_nhds

/-- The pair lift on the closed half disk of radius `2` with prescribed diagonal limits. -/
theorem exists_pairLift_matching_arg {f : ℂ → ℂ} {α : ℂ → ℝ}
    (hc : ContinuousOn f (closure (halfDisk 2))) (hi : InjOn f (closure (halfDisk 2)))
    (hd : DifferentiableOn ℂ f (halfDisk 2)) (hl : Lift (halfDisk 2) f α) :
    ∃ L : ℂ → ℂ → ℝ, PairLift (closure (halfDisk 2)) f L ∧
      ∀ z ∈ halfDisk 2, Tendsto (L z) (𝓝[≠] z) (𝓝 (α z)) :=
  exists_pairLift_diag (N26_2.isOpen_halfDisk 2)
    ((convex_halfSpace_im_gt 0).inter (convex_ball 0 2))
    (N26_2.mem_halfDisk.2 ⟨by simp, by simp [Metric.mem_ball]⟩ : Complex.I ∈ halfDisk 2) hc hi hd hl

/-- At any `NewRecord a s t` before lifetime on `w_x = Word.one s x₀ m` with `s.sign * x₀ ≤ s.sign * (a.η t).re`,
the single force point at `x₀` has collided with `a.W t`, so `a.reword (Word.one s x₀ m) t = Word.one s 0 m`! -/
theorem reword_word_one_shifted_eq_origin {k m x₀ : ℝ} {s : Side} {a : Stage} {B : ℝ≥0 → ℝ}
    (hg : a.generated)
    (hp : IsIntegratedSLEPath k (Word.one s x₀ m).xL (Word.one s x₀ m).xR
      (Word.one s x₀ m).ρL (Word.one s x₀ m).ρR a.W
      (fun i => a.toDrive.left (Word.one s x₀ m) i)
      (fun i => a.toDrive.right (Word.one s x₀ m) i) B a.life)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) (hrec : NewRecord a s t)
    (hbeyond : s.sign * x₀ ≤ s.sign * (a.η t).re) :
    a.reword (Word.one s x₀ m) t = Word.one s 0 m := by
  cases s with
  | left =>
    have hre : (a.η t).re ≤ x₀ := by
      have h : (-1 : ℝ) * x₀ ≤ (-1 : ℝ) * (a.η t).re := hbeyond
      linarith
    have hcoll : a.toDrive.left (Word.one .left x₀ m) (⟨0, Nat.zero_lt_one⟩ : Fin 1) t = a.W t :=
      (N4_6TipClass.left_collision_iff hg hp ht hrec (⟨0, Nat.zero_lt_one⟩ : Fin 1)).2 hre
    have h0 : a.toDrive.left (Word.one .left x₀ m) (⟨0, Nat.zero_lt_one⟩ : Fin 1) t - a.W t = 0 :=
      sub_eq_zero.2 hcoll
    show (⟨[(a.toDrive.left (Word.one .left x₀ m) (⟨0, Nat.zero_lt_one⟩ : Fin 1) t - a.W t, m)], []⟩ : Word) =
      ⟨[(0, m)], []⟩
    rw [h0]
  | right =>
    have hre : x₀ ≤ (a.η t).re := by
      have h : (1 : ℝ) * x₀ ≤ (1 : ℝ) * (a.η t).re := hbeyond
      linarith
    have hcoll : a.toDrive.right (Word.one .right x₀ m) (⟨0, Nat.zero_lt_one⟩ : Fin 1) t = a.W t :=
      (N4_6TipClass.right_collision_iff hg hp ht hrec (⟨0, Nat.zero_lt_one⟩ : Fin 1)).2 hre
    have h0 : a.toDrive.right (Word.one .right x₀ m) (⟨0, Nat.zero_lt_one⟩ : Fin 1) t - a.W t = 0 :=
      sub_eq_zero.2 hcoll
    show (⟨[], [(a.toDrive.right (Word.one .right x₀ m) (⟨0, Nat.zero_lt_one⟩ : Fin 1) t - a.W t, m)]⟩ : Word) =
      ⟨[], [(0, m)]⟩
    rw [h0]

/-- The marks of a word with one point: the origin and that point. -/
theorem word_one_mem_marks {s : Side} {x m y : ℝ} :
    y ∈ (Word.one s x m).marks ↔ y = 0 ∨ y = x := by
  cases s <;> simp [Word.one, Side.select, Word.marks, InteractingSLE.forceJumpSet, Word.xL, Word.xR,
    eq_comm (a := y) (b := x)]

theorem word_one_cum_abs {s : Side} {m r : ℝ} (h : 1 ≤ |r|) :
    (Word.one s s.sign m).cum s |r| = m := by
  cases s
  · show (∑ i : Fin 1, if |([((-1 : ℝ), m)].get i).1| ≤ |r| then ([((-1 : ℝ), m)].get i).2 else 0) = m
    simp [h]
  · show (∑ i : Fin 1, if |([((1 : ℝ), m)].get i).1| ≤ |r| then ([((1 : ℝ), m)].get i).2 else 0) = m
    simp [h]

end IGBlueprint.Lib.N27_4
