import IGBlueprint.Lib.N35_1Defs
import IGBlueprint.S22
import IGBlueprint.Lib.N22_1AdmissibleBall

/-! Node 35.1: the growth ray of one view is consistent and admissible, and its stopped rays
form one path in the disk which comes close to the circle. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_1

theorem points_dWin_ball : points dWin = ball (0 : ℂ) 1 := by
  show interior (ball (0 : ℂ) 1) = ball (0 : ℂ) 1
  exact isOpen_ball.interior_eq

theorem properData_disk (c : ℝ) : properData dWin (fun _ => c) := by
  have hpt := points_dWin_ball
  have h0 : (0 : ℂ) ∈ points dWin := by rw [hpt]; exact mem_ball_self one_pos
  have hdisj : Disjoint (points dWin) (ball (3 : ℂ) 1) := by
    rw [hpt]
    refine ball_disjoint_ball ?_
    rw [dist_zero_left]
    norm_num
  refine ⟨⟨⟨0, h0⟩, N22_1.zbAdmissible_of_disjoint_ball one_pos hdisj⟩, ?_, h0, ?_,
    fun x _ => InnerProductSpace.harmonicAt_const c⟩
  · rw [hpt]
    exact (convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.2 one_pos)
  · intro h
    have h3 : (3 : ℂ) ∈ points dWin := by rw [h]; exact mem_univ _
    rw [hpt, mem_ball, dist_zero_right] at h3
    norm_num at h3

theorem good_inversion : (ordinaryInversion 2).good := by
  constructor <;> norm_num [ordinaryInversion, dual]

theorem exhausts_disk : Exhausts dWin (exhauster dWin) :=
  Classical.epsilon_spec
    ((n22_1 (ordinaryInversion 2) dWin (fun _ => 0) good_inversion (properData_disk 0)).2.1)

/-- The growth ray of a view is consistent, and each stopped ray is admissible up to its exit. -/
theorem growth_regular {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {c : ℝ}
    {X : Ω → Ray} {H : Ω → DiskField}
    (hlaw : HasLawOn P (fun x => (X x, H x))
      (maximal (ordinaryInversion 2) dWin (fun _ => c))) :
    ∀ᵐ x ∂P, Ray.consistent (exhauster dWin) (X x) ∧
      ∀ n, (X x n).admissibleTo ((X x n).exitTime (exhauster dWin n)) := by
  have hn := n22_1 (ordinaryInversion 2) dWin (fun _ => c) good_inversion (properData_disk c)
  have hex := exhausts_disk
  have hmax : Maximal (ordinaryInversion 2) dWin (fun _ => c) (exhauster dWin)
      (maximal (ordinaryInversion 2) dWin (fun _ => c)) :=
    Classical.epsilon_spec (hn.2.2.1 _ hex).exists
  obtain ⟨-, hcons, hlevel⟩ := hmax
  have hstop : ∀ n, ∀ᵐ y ∂maximal (ordinaryInversion 2) dWin (fun _ => c),
      (y.1 n).admissibleTo ((y.1 n).exitTime (exhauster dWin n)) := by
    intro n
    have hpres : ExitPrescription (ordinaryInversion 2) (fun _ => c) (exhauster dWin n)
        (exitJoint (ordinaryInversion 2) (fun _ => c) (exhauster dWin n) dWin) :=
      Classical.epsilon_spec (hn.1 _ (hex.1 n).1).1.exists
    have h := hpres.2.1
    rw [← (hlevel n).2] at h
    exact (ae_of_ae_map (hlevel n).1 h).mono fun y hy => hy.2.1
  have hall : ∀ᵐ y ∂maximal (ordinaryInversion 2) dWin (fun _ => c),
      Ray.consistent (exhauster dWin) y.1 ∧
        ∀ n, (y.1 n).admissibleTo ((y.1 n).exitTime (exhauster dWin n)) :=
    hcons.and (ae_all_iff.2 hstop)
  rw [← hlaw.2] at hall
  exact ae_of_ae_map hlaw.1 hall

section Path

variable {X : Ray}

private theorem zero_mem_exhauster (n : ℕ) : (0 : ℂ) ∈ points (exhauster dWin n) :=
  (exhausts_disk.1 n).1.1

private theorem exhauster_mono {n m : ℕ} (h : n ≤ m) :
    points (exhauster dWin n) ⊆ points (exhauster dWin m) := by
  have hstep : ∀ i, points (exhauster dWin i) ⊆ points (exhauster dWin (i+1)) := fun i =>
    subset_closure.trans (exhausts_disk.1 i).2.2
  exact monotone_nat_of_le_succ (f := fun i => points (exhauster dWin i)) hstep h

variable (hc : Ray.consistent (exhauster dWin) X)
  (ha : ∀ n, (X n).admissibleTo ((X n).exitTime (exhauster dWin n)))

include ha in
private theorem eventually_inside (n m : ℕ) :
    ∃ b : ℝ, ∀ s ≤ b, (X m).η s ∈ points (exhauster dWin n) := by
  have h : Tendsto (X m).η atBot (𝓝 0) := (ha m).1.1
  have hn : points (exhauster dWin n) ∈ 𝓝 (0 : ℂ) :=
    (exhauster dWin n).isOpen.mem_nhds (zero_mem_exhauster n)
  exact eventually_atBot.1 (h hn)

include hc ha in
/-- A stopped ray is the next one, stopped at the exit of the smaller window. -/
theorem endTime_step (n : ℕ) :
    Ray.endTime dWin X n ≤ Ray.endTime dWin X (n+1) ∧
      ∀ s ≤ Ray.endTime dWin X n, (X n).η s = (X (n+1)).η s := by
  set τ := (X n).exitTime (exhauster dWin n) with hτ
  set τ' := (X (n+1)).exitTime (exhauster dWin (n+1)) with hτ'
  set σ := (X (n+1)).exitTime (exhauster dWin n) with hσ
  have heq : ∀ s, (X n).η s = (X (n+1)).η (min σ s) := by
    intro s
    rw [← (hc n).2]
    rfl
  have hout : (X n).η τ ∉ points (exhauster dWin n) := (hc n).1.1
  have hin : ∀ s < τ, (X n).η s ∈ points (exhauster dWin n) := (hc n).1.2.1
  have hout' : (X (n+1)).η τ' ∉ points (exhauster dWin n) := fun h =>
    (hc (n+1)).1.1 (exhauster_mono (Nat.le_succ n) h)
  obtain ⟨b, hb⟩ := eventually_inside ha n (n+1)
  set E := {s : ℝ | (X (n+1)).η s ∉ points (exhauster dWin n)} with hE
  have hbdd : BddBelow E := ⟨b, fun s hs => (lt_of_not_ge fun h => hs (hb s h)).le⟩
  have hτ'E : τ' ∈ E := hout'
  have hσle : σ ≤ τ' := csInf_le hbdd hτ'E
  have hclosed : IsClosed (Iic τ' ∩ (X (n+1)).η ⁻¹' (points (exhauster dWin n))ᶜ) :=
    ((ha (n+1)).1.2.2.1).preimage_isClosed_of_isClosed isClosed_Iic
      (exhauster dWin n).isOpen.isClosed_compl
  have hσmem : σ ∈ E := by
    have h1 : sInf (Iic τ' ∩ E) ∈ Iic τ' ∩ E :=
      hclosed.csInf_mem ⟨τ', self_mem_Iic, hτ'E⟩ (hbdd.mono inter_subset_right)
    have h2 : σ ≤ sInf (Iic τ' ∩ E) := csInf_le hbdd h1.2
    have h3 : sInf (Iic τ' ∩ E) ≤ σ := by
      refine le_csInf ⟨τ', hτ'E⟩ fun s hs => ?_
      rcases le_total s τ' with h | h
      · exact csInf_le (hbdd.mono inter_subset_right) ⟨h, hs⟩
      · exact h1.1.trans h
    rw [le_antisymm h2 h3]
    exact h1.2
  have hτσ : τ = σ := by
    rcases lt_trichotomy τ σ with h | h | h
    · have hτE : τ ∈ E := by
        have hv := heq τ
        rw [min_eq_right h.le] at hv
        show (X (n+1)).η τ ∉ points (exhauster dWin n)
        rw [← hv]
        exact hout
      exact absurd (csInf_le hbdd hτE) (not_le.2 h)
    · exact h
    · have hv := heq σ
      rw [min_self] at hv
      exact absurd (hv ▸ hin σ h) hσmem
  refine ⟨?_, fun s hs => ?_⟩
  · show τ ≤ τ'
    rw [hτσ]
    exact hσle
  · have hs' : s ≤ σ := hτσ ▸ (show s ≤ τ from hs)
    rw [heq s, min_eq_right hs']

include hc ha in
theorem endTime_mono {n m : ℕ} (h : n ≤ m) :
    Ray.endTime dWin X n ≤ Ray.endTime dWin X m ∧
      ∀ s ≤ Ray.endTime dWin X n, (X n).η s = (X m).η s := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ _ => rfl⟩
  | @step m _ ih =>
    have hs := endTime_step hc ha m
    exact ⟨ih.1.trans hs.1, fun s h => (ih.2 s h).trans (hs.2 s (h.trans ih.1))⟩

include hc ha in
/-- Up to the exit of level `n` the path of the ray is the path of its `n`-th stopped ray. -/
theorem atPoint_disk {n : ℕ} {s : ℝ} (hs : s ≤ Ray.endTime dWin X n) :
    Ray.atPoint dWin 0 X s = (X n).η s := by
  have h0 : around dWin 0 = dWin := by
    unfold around
    split_ifs with h
    · exact h.symm
    · refine TopologicalSpace.Opens.ext ?_
      show interior {w : ℂ | w + 0 ∈ points dWin} = points dWin
      simp only [add_zero, setOf_mem_eq]
      exact (show IsOpen (points dWin) from dWin.isOpen).interior_eq
  set m := sInf {m | s ≤ Ray.endTime dWin X m} with hm
  have hmn : m ≤ n := Nat.sInf_le hs
  have hsm : s ≤ Ray.endTime dWin X m := Nat.sInf_mem (s := {m | s ≤ Ray.endTime dWin X m}) ⟨n, hs⟩
  have h1 : Ray.atPoint dWin 0 X s = (X m).η s := by
    unfold Ray.atPoint Ray.atClock
    rw [h0, add_zero, ← hm]
    show (X m).η (min s s) = (X m).η s
    rw [min_self]
  rw [h1]
  exact (endTime_mono hc ha hmn).2 s hsm

include hc ha in
/-- Before the exit of a level the path stays in a smaller disk. -/
theorem atPoint_bound (n : ℕ) : ∃ b : ℝ, b < 1 ∧
    ∀ s ≤ Ray.endTime dWin X n, ‖Ray.atPoint dWin 0 X s‖ ≤ b := by
  have hK := (exhausts_disk.1 n).1.2.2
  have hcont : ContinuousOn (X n).η (Iic (Ray.endTime dWin X n)) := (ha n).1.2.2.1
  have hmem : ∀ s ≤ Ray.endTime dWin X n, (X n).η s ∈ closure (points (exhauster dWin n)) := by
    intro s hs
    rcases lt_or_eq_of_le hs with h | h
    · exact subset_closure ((hc n).1.2.1 s h)
    · have hw : ContinuousWithinAt (X n).η (Iio s) s :=
        (hcont s hs).mono fun u hu => (le_of_lt hu).trans hs
      have h1 : (X n).η s ∈ closure ((X n).η '' Iio s) :=
        hw.mem_closure_image (by rw [closure_Iio]; exact self_mem_Iic)
      refine closure_mono ?_ h1
      rintro _ ⟨u, hu, rfl⟩
      exact (hc n).1.2.1 u (lt_of_lt_of_le hu h.le)
  obtain ⟨z, hz, hzmax⟩ := hK.1.exists_isMaxOn
    ⟨0, subset_closure (zero_mem_exhauster n)⟩ continuous_norm.continuousOn
  refine ⟨‖z‖, ?_, fun s hs => ?_⟩
  · have h := hK.2 hz
    rwa [points_dWin_ball, mem_ball, dist_zero_right] at h
  · rw [atPoint_disk hc ha hs]
    exact hzmax (hmem s hs)

include hc ha in
/-- The path comes closer to the circle than any radius, and stays there for some time. -/
theorem atPoint_near {b : ℝ} (hb : b < 1) : ∃ n u₀, u₀ < Ray.endTime dWin X n ∧
    ∀ u, u₀ < u → u ≤ Ray.endTime dWin X n → b < ‖Ray.atPoint dWin 0 X u‖ := by
  have hsub : closedBall (0 : ℂ) (max b 0) ⊆ ⋃ n, points (exhauster dWin n) := by
    rw [exhausts_disk.2, points_dWin_ball]
    exact closedBall_subset_ball (max_lt hb one_pos)
  obtain ⟨n, hn⟩ := (isCompact_closedBall (0 : ℂ) (max b 0)).elim_directed_cover
    (fun n => points (exhauster dWin n)) (fun n => (exhauster dWin n).isOpen) hsub
    (Monotone.directed_le fun _ _ h => exhauster_mono h)
  have hfar : b < ‖(X n).η (Ray.endTime dWin X n)‖ := by
    have hout : (X n).η (Ray.endTime dWin X n) ∉ points (exhauster dWin n) := (hc n).1.1
    have h : ¬ ‖(X n).η (Ray.endTime dWin X n)‖ ≤ max b 0 := fun h =>
      hout (hn (by rwa [mem_closedBall, dist_zero_right]))
    exact (le_max_left _ _).trans_lt (not_le.1 h)
  have hcont : ContinuousWithinAt (fun u => ‖(X n).η u‖) (Iic (Ray.endTime dWin X n))
      (Ray.endTime dWin X n) := ((ha n).1.2.2.1 _ self_mem_Iic).norm
  have hev : ∀ᶠ u in 𝓝[≤] (Ray.endTime dWin X n), b < ‖(X n).η u‖ :=
    hcont.eventually (lt_mem_nhds hfar)
  obtain ⟨u₀, hu₀, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 hev
  refine ⟨n, u₀, hu₀, fun u h1 h2 => ?_⟩
  rw [atPoint_disk hc ha h2]
  exact h ⟨h1, h2⟩

end Path

end IGBlueprint.Lib.N35_1
