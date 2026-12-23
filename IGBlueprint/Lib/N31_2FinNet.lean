import IGBlueprint.Lib.N31_2FinDefs
import IGBlueprint.Lib.N31_1FinN4BHub
import IGBlueprint.Lib.N31_1FinAsm
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N14_1RecordLimit
import IGBlueprint.S27Arrival
import IGBlueprint.S27Common
import IGBlueprint.S28Returns

/-!
# Node 31.2, step 1: finite nets of merging paths

* `joined_of_branchDistance`: two paths from distinct seeds, which merge and have a joining diameter smaller than `ε`, are
  joined in the disc of radius `ε` around the first seed.
* `joined_self`: a path is joined to itself in every neighbourhood of its seed.
* `nets_of_joiningNets`: deterministic. The nets of 31.1 for the square of half side `s` and the bound `s/2` give `Nets`.
* `netStep`: the step `NetStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin (Joined Tame mesh mem_seeds countable_mesh ae_tame mesh_mono)

variable {x y : ℝ → ℂ} {z w : ℂ}

/-- The past of a path which starts at `z` is bounded. -/
theorem bounded_past (hx : Ridge x z) (s : ℝ) : Bornology.IsBounded (x '' Iic s) := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hx.bot.eventually_mem (ball_mem_nhds z one_pos))
  refine ((isBounded_ball (x := z) (r := 1)).union
    ((isCompact_Icc (a := a) (b := s)).image hx.cont).isBounded).subset ?_
  rintro _ ⟨r, hr, rfl⟩
  rcases le_total r a with h | h
  · exact Or.inl (ha r h)
  · exact Or.inr ⟨r, ⟨h, hr⟩, rfl⟩

/-- The trace of the path up to the time `s`. -/
theorem crv_part_eq (hx : Ridge x z) (s : ℝ) :
    ((crv x z).part 0 (ck hx s)).trace = pt '' insert z (x '' Iic s) := by
  rw [N15_1.trace_part _ le_rfl (ck_mem hx s).1.le (ck_mem hx s).2.le]
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq.1.eq_or_lt with rfl | h0
    · exact ⟨z, mem_insert _ _, (run_zero hx).symm⟩
    · obtain ⟨u, rfl⟩ := exists_ck hx ⟨h0, hq.2.trans_lt (ck_mem hx s).2⟩
      exact ⟨x u, mem_insert_of_mem _ ⟨u, (ck_strictMono hx).le_iff_le.1 hq.2, rfl⟩, (run_ck hx u).symm⟩
  · rintro ⟨_, rfl | ⟨u, hu, rfl⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, (ck_mem hx s).1.le⟩, run_zero hx⟩
    · exact ⟨ck hx u, ⟨(ck_mem hx u).1.le, (ck_strictMono hx).monotone hu⟩, run_ck hx u⟩

/-- A small joining diameter: the paths are joined near the first seed. -/
theorem joined_of_branchDistance (hx : Ridge x z) (hy : Ridge y w) (hzw : z ≠ w) (hxw : ∀ s, x s ≠ w)
    (hyz : ∀ t, y t ≠ z) (hm : Mrg x y) {ε : ℝ} (h : branchDistance (crv x z) (crv y w) < ε) :
    Joined x y (ball z ε) := by
  have hinj : Function.Injective pt := OnePoint.coe_injective
  obtain ⟨s, t, hst, hl⟩ := exists_least hx hy hzw hxw hyz hm
  have hne : ¬ (crv x z).start = (crv y w).start := fun he =>
    hzw (hinj ((run_zero hx).symm.trans (he.trans (run_zero hy))))
  have key : ((crv x z).joinPath (crv y w)).finiteTrace =
      insert z (x '' Iic s) ∪ insert w (y '' Iic t) := by
    unfold Curve.joinPath Curve.finiteTrace
    rw [ite_eq_right hne, (isLeast_merger hx hy hst hl).2]
    show pt ⁻¹' (((crv x z).part 0 (ck hx s)).join ((crv y w).part 0 (ck hy t)).rev).trace = _
    rw [N7_3Fin.trace_join, N14_1.trace_rev_eq, crv_part_eq, crv_part_eq, ← image_union, preimage_image_eq _ hinj]
    rw [N31_6.start_rev, N31_6.finish_part, N31_6.finish_part, run_ck, run_ck, hst.pos]
  have hb : Bornology.IsBounded (insert z (x '' Iic s) ∪ insert w (y '' Iic t)) :=
    ((bounded_past hx s).insert z).union ((bounded_past hy t).insert w)
  unfold branchDistance at h
  rw [key] at h
  have hz : z ∈ insert z (x '' Iic s) ∪ insert w (y '' Iic t) := Or.inl (mem_insert _ _)
  exact ⟨s, t, hst,
    fun r hr => (dist_le_diam_of_mem hb (Or.inl (mem_insert_of_mem _ ⟨r, hr, rfl⟩)) hz).trans_lt h,
    fun r hr => (dist_le_diam_of_mem hb (Or.inr (mem_insert_of_mem _ ⟨r, hr, rfl⟩)) hz).trans_lt h⟩

/-- Equal seeds. -/
theorem joined_self (hx : Ridge x z) {S : Set ℂ} (hS : S ∈ 𝓝 z) : Joined x x S := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (hx.bot.eventually_mem hS)
  exact ⟨a, a, Mat.refl x a, ha, ha⟩

theorem cis_zero' : cis 0 = 1 := by unfold cis; simp

theorem ball_sub_square (o : ℂ) (s : ℝ) : ball o s ⊆ compactSquare o s 0 := fun p hp => by
  have h : ‖p - o‖ < s := by rw [← dist_eq_norm]; exact hp
  show |((p - o) * cis 0).re| ≤ s ∧ |((p - o) * cis 0).im| ≤ s
  rw [cis_zero', mul_one]
  exact ⟨(Complex.abs_re_le_norm _).trans h.le, (Complex.abs_im_le_norm _).trans h.le⟩

theorem square_sub_ball (o : ℂ) {s : ℝ} (hs : 0 < s) : compactSquare o s 0 ⊆ ball o (2 * s) := fun p hp => by
  change |((p - o) * cis 0).re| ≤ s ∧ |((p - o) * cis 0).im| ≤ s at hp
  rw [cis_zero', mul_one] at hp
  rw [mem_ball, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith [sq_le_sq' (abs_le.1 hp.1).1 (abs_le.1 hp.1).2, sq_le_sq' (abs_le.1 hp.2).1 (abs_le.1 hp.2).2]

/-- **From the joining diameters to the joined paths.** -/
theorem nets_of_joiningNets {L : ℂ → ℝ → ℂ} (hT : Tame L) (hm : ∀ z ∈ dy, ∀ w ∈ dy, Mrg (L z) (L w)) {z : ℕ → ℂ}
    {γ : ℕ → Ray} (hz : range z = dy) (hγ : ∀ i, planeBranch (z i) (γ i) = crv (L (z i)) (z i))
    (h : joiningNets z γ) : Nets L := by
  intro o s hs
  obtain ⟨J, hJI, hJ, hnet⟩ := h o s 0 hs (s / 2) (by positivity)
  have hzd : ∀ i, z i ∈ dy := fun i => hz ▸ mem_range_self i
  refine ⟨z '' J, hJ.image z, ?_, ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨hzd j, square_sub_ball o hs (hJI hj)⟩
  · rintro w ⟨hw, hwo⟩
    obtain ⟨i, rfl⟩ : w ∈ range z := hz ▸ hw
    obtain ⟨j, hj, hd⟩ := hnet i (ball_sub_square o s hwo)
    refine ⟨z j, mem_image_of_mem z hj, ?_⟩
    have hsub : ball (z i) (s / 2) ⊆ ball o (2 * s) := ball_subset_ball' (by
      have : dist (z i) o < s := hwo
      linarith)
    obtain ⟨m, hm1⟩ := mem_seeds.1 (hzd i)
    obtain ⟨n, hn1⟩ := mem_seeds.1 (hzd j)
    by_cases hij : z i = z j
    · rw [← hij]
      exact joined_self (hT.ridge m _ hm1) (mem_of_superset (ball_mem_nhds _ (by positivity)) hsub)
    · have hm' := mesh_mono (le_max_left m n) hm1
      have hn' := mesh_mono (le_max_right m n) hn1
      have hd' : branchDistance (planeBranch (z i) (γ i)) (planeBranch (z j) (γ j)) < s / 2 := hd
      rw [hγ i, hγ j] at hd'
      exact (joined_of_branchDistance (hT.ridge _ _ hm') (hT.ridge _ _ hn') hij (hT.avoid _ _ hm' _ hn' hij)
        (hT.avoid _ _ hn' _ hm' (Ne.symm hij)) (hm _ (hzd i) _ (hzd j)) hd').widen hsub

theorem dy_countable : dy.Countable := by
  have : dy = ⋃ l, mesh l := by ext p; rw [mem_iUnion]; exact mem_seeds
  rw [this]; exact countable_iUnion countable_mesh

theorem dy_nonempty : dy.Nonempty := ⟨0, trivial, 0, 0, 0, by simp⟩

/-- **Step 1: finite nets.** -/
theorem netStep : NetStep := by
  intro h31 k hk F hF
  have hG := (graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk).1
  obtain ⟨z, hz⟩ := dy_countable.exists_eq_range dy_nonempty
  choose S hSm hS hS' using fun i => exists_ray_sample hk hF 0 (z i)
  have hfam : SameField (.plane (sd k).r) k (plaw (sd k)) z (fun _ => 0) id (fun h i => S i h) :=
    ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, fun i => hS i⟩
  have h1 := h31 (plaw (sd k)) (.plane (sd k).r) k 0 z id (fun h i => S i h) hfam hz.symm rfl
  have h2 : ∀ᵐ g ∂plaw (sd k), ∀ a ∈ dy, ∀ b ∈ dy, Mrg (ln F 0 a g) (ln F 0 b g) :=
    (ae_ball_iff dy_countable).2 fun a _ => (ae_ball_iff dy_countable).2 fun b _ =>
      ae_mrg IGBlueprint.n27_1 IGBlueprint.n27_5 IGBlueprint.n28_2 hk hG hF 0 a b
  filter_upwards [h1, h2, ae_tame hk hF 0, ae_all_iff.2 hS', ae_all_iff.2 fun i => ae_ray hk hF 0 (z i)]
    with g a1 a2 a3 a4 a5
  refine nets_of_joiningNets (L := fun w => ln F 0 w g) a3 a2 hz.symm (fun i => ?_) a1
  obtain ⟨j, hj⟩ := a4 i
  show Ray.limitPath ⊤ (z i) (S i g) = _
  rw [hj]
  exact (a5 i).limitPath j (z i)

end IGBlueprint.Lib.N31_2Fin
