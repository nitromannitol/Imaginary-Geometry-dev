import IGBlueprint.Lib.N69_2FinBnkGo
import IGBlueprint.Lib.N69_3FinJhe
import IGBlueprint.Lib.N15_4FinHold

/-!
# Node 69.2, `StartStep`: the first strand of the walk of a copy

`low_smp`: for a carrier `C` the walk of a copy begins with a piece of a sample in `C`, with the field of the copy, if its word at the source is ready.
`zero_wts`: for the first copy and the left walk the two weights at the source are `πχ/λ - 2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (ev Tested LaunchE exists_tested ae_launchE null_launchE)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N47_2Fin (side_valid side_sub permits_mono)
open IGBlueprint.Lib.N42_1Fin (turnW Path)

variable {k K : ℝ} {b : Steps} {s : Side} {ω : HField} {C : Set Sample} {a : Arrival} {i : ℕ}

theorem ini_turn' : (Outward.initial k b ω).state.turn k s.θ = turnW k (b.word k 0 0) s.θ := by
  rw [N42_1Fin.turn_eq]; show turnW k _ (s.θ - 0) = _; rw [sub_zero]; rfl

/-- **The beginning of the walk of fixed data.** -/
theorem own_head (hk : flowing k) (hP : Path k b [ev s] ω) {E : Set (Word × (Stage × HField))} (hT : ∀ v X g, (v, (X, g)) ∈ E → Tested k C v X g)
    (hL : LaunchE k E [ev s] (Outward.atStage k b [ev s] ω 0)) (hr : (turnW k (b.word k 0 0) s.θ).ready) :
    ∃ c : Curve, (turnW k (b.word k 0 0) s.θ, (c, shift ω (s.θ * chi k))) ∈ C ∧ c.trace ⊆ closure half ∧ c.start = pt 0 ∧
      ∃ p ∈ Ioc (0:ℝ) 1, ∃ q ∈ Ioc (0:ℝ) 1, (N47_2Fin.Wal.wk k b s ω).part 0 p = c.part 0 q := by
  have hr' : ((Outward.initial k b ω).state.turn k s.θ).ready := by rw [ini_turn']; exact hr
  obtain ⟨S, ⟨p, hp, q, hq, e⟩, h | h⟩ := N69_3Fin.first_head (u := [ev s]) (i := ev s) hk (fun i hi j hj => by
    rw [List.mem_singleton.1 hi, List.mem_singleton.1 hj, sub_self, abs_zero]; exact Real.pi_pos.le) hP rfl
    (fun _ => ENNReal.zero_lt_top) (fun _ => ENNReal.zero_lt_top)
  · have h1 := hT _ _ _ (hL (ev s) rfl ⟨rfl, hr'⟩)
    have h2 := h1.self
    have e1 : (Outward.atStage k b [ev s] ω 0).state.turn k (ev s).θ = turnW k (b.word k 0 0) s.θ := ini_turn'
    have e2 : (Outward.atStage k b [ev s] ω 0).state.h = ω := ini_h b ω
    have e3 : (Outward.atStage k b [ev s] ω 0).state.strand k (ev s).θ = (Outward.initial k b ω).state.strand k (ev s).θ := rfl
    rw [e1, e2, e3, ← h.2] at h2
    refine ⟨S, h2, ?_, ?_, p, hp, q, hq, e⟩
    · rw [h.2]; exact N4_1.trace_path_subset h1.reg.gen
    · rw [h.2]; exact (N4_3Start.path_start h1.reg.gen).trans N7_3Fin.realPt_zero
  · exact absurd hr' h.1

/-- **The walks of the copies begin with samples.** -/
theorem low_smp {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hC : Carrier (dual K) C) :
    ∀ᵐ g ∂w.field K, (low K w u g).regularHit → ∀ i ≤ (low K w u g).index.natAbs, ∀ s : Side,
      (turnW (dual K) ((stp (low K w u g) i).word (dual K) 0 0) s.θ).ready →
        ∃ c : Curve, (turnW (dual K) ((stp (low K w u g) i).word (dual K) 0 0) s.θ, (c, shift (ofV (low K w u g) i) (s.θ * chi (dual K)))) ∈ C ∧
          c.trace ⊆ closure half ∧ c.start = pt 0 ∧ ∃ p ∈ Ioc (0:ℝ) 1, ∃ q ∈ Ioc (0:ℝ) 1, (wlkV K (low K w u g) i s).part 0 p = c.part 0 q := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hk := N47_2Fin.dual_flowing hK.1
  obtain ⟨E, hE, hf, hT⟩ := exists_tested hk hC
  have key : ∀ (i : ℕ) (s : Side), ∀ᵐ g ∂w.field K, g ∈ Reg K w u → LaunchE (dual K) E [ev s]
      (Outward.atStage (dual K) (stp (low K w u g) (cpyN (low K w u g) i)) [ev s] (ofV (low K w u g) (cpyN (low K w u g) i)) 0) := fun i s => by
    obtain ⟨h1, h2, κ, h⟩ := low_rdm (w := w) hK hu i
    refine (ae_restrict_iff'₀ h1).1 ?_
    have hG : ∀ᵐ g ∂(w.field K).restrict (Reg K w u), (stp (low K w u g) (cpyN (low K w u g) i)).permits (dual K) [ev s] := h2.mono fun g h =>
      permits_mono (stp_permits hK rfl (by show Side.right.θ + π - π = _; ring) h.slit (min_le_right _ _) (gap_ne h.slit.mid) (low_window hK hw g)) (side_sub s)
    exact h.transfer (G := fun b => b.permits (dual K) [ev s]) (q := fun b ω => LaunchE (dual K) E [ev s] (Outward.atStage (dual K) b [ev s] ω 0)) hG
      (fun b hb hp => (ae_launchE hk hb (side_valid s) hp hE hf).mono fun g a => a 0) (null_launchE hE (h.run hk (side_valid s) hG 0).1)
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i), low_path hK hw hu] with g h h' hr i hi s hrd
  have h1 := h i s hr
  rw [show cpyN (low K w u g) i = i from min_eq_left hi] at h1
  exact own_head hk (h' hr i hi s) hT h1 hrd

/-! ### The weights at the source of the first copy -/

theorem turn_wt (w : Word) (θ : ℝ) (s : Side) : (turnW k w θ).cum s 0 = s.sign * (θ * chi k / lam k) + w.cum s 0 := by
  cases s
  · show (∑ i : Fin (w.left.length + 1), if |(((0, -(θ * chi k/lam k)) :: w.left).get i).1| ≤ 0 then
        (((0, -(θ * chi k/lam k)) :: w.left).get i).2 else 0) = _ + ∑ i : Fin w.left.length, _
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero, abs_zero, le_refl, ite_true, Side.sign]
    congr 1; ring
  · show (∑ i : Fin (w.right.length + 1), if |(((0, (θ * chi k/lam k)) :: w.right).get i).1| ≤ 0 then
        (((0, (θ * chi k/lam k)) :: w.right).get i).2 else 0) = _ + ∑ i : Fin w.right.length, _
    rw [Fin.sum_univ_succ]
    simp only [List.get_cons_zero, abs_zero, le_refl, ite_true, Side.sign]
    congr 1; ring

/-- Next to the source of the first copy. -/
theorem zero_near (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) : ∃ δ > 0, ∀ y : ℝ, y ≠ 0 → |y| < δ →
    FarAt a 0 y ∧ 0 < y * (imR a 0 y - a.seam) := by
  have hm : a.port .left < a.seam ∧ a.seam < a.port .right := hz.mid
  have hg := gap_ne (i := 0) hz.mid
  have hs : srcV a 0 = a.seam := ite_eq_left rfl
  have h0 : imR a 0 0 = a.seam := by
    unfold imR; rw [hs]; split_ifs <;> simp
  have hc : ContinuousAt (imR a 0) 0 := im_cont (Or.inr (by rwa [add_zero]))
  have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), imR a 0 y ∈ Ioo (a.port .left) (a.port .right) := hc.eventually (isOpen_Ioo.mem_nhds (h0.symm ▸ hm))
  have h2 : ∀ᶠ y in 𝓝 (0 : ℝ), y ≠ -gapV a 0 := isOpen_ne.mem_nhds (neg_ne_zero.2 hg).symm
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨δ, hδ, fun y hy hyd => ?_⟩
  obtain ⟨h3, h4⟩ := h (by rwa [Real.dist_eq, sub_zero])
  have hf : fin a 0 y := Or.inr h4
  have h5 := (im_eq hg hm (Nat.zero_le _) hf h3).resolve_right fun e => hy e.2
  rw [hs] at h5
  exact ⟨⟨hf, h3, fun h => absurd h (lt_irrefl 0), fun e => by rw [e, sub_self, mul_zero] at h5; exact lt_irrefl _ h5⟩, h5⟩

/-- The value of the data of the first copy on the two banks. -/
theorem zero_val (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hθ : a.θ = Side.right.θ) {y : ℝ} (hF : FarAt a 0 y) :
    (stp a 0).value y = (if imR a 0 y < a.seam then lam a.k - period a.k else -lam a.k) + π / 2 * chi a.k := by
  have hv : (stp a 0).value y = a.slitData.value (imR a 0 y) - turnN a 0 y * period a.k - a.θ * chi a.k := stp_val (gap_ne hz.mid) hF.fin
  have hin : a.slitData.value (imR a 0 y) = arriveHeight a.k a.index (if imR a 0 y < a.seam then .left else .right) :=
    ite_eq_right (not_or.2 ⟨not_lt.2 hF.slit.1.le, not_lt.2 hF.slit.2.le⟩)
  obtain ⟨-, -, -, -, h5, -⟩ := far_loc hz (Nat.zero_le _) hF
  have htv : (turnV a 0 : ℝ) = a.index := by unfold turnV; split_ifs <;> simp
  rw [hv, h5, hθ, hin, htv]
  unfold arriveHeight
  rw [show Side.right.θ = -(π / 2) by simp only [Side.θ, Side.sign]; ring]
  split_ifs
  · show lam a.k - period a.k + _ - _ - _ = _; ring
  · show -lam a.k + _ - _ - _ = _; ring

/-- **The weights at the source of the first copy, for the left walk.** -/
theorem zero_wts (hk : flowing a.k) (hz : N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (hθ : a.θ = Side.right.θ) (hb : (stp a 0).valid) (s : Side) :
    (turnW a.k ((stp a 0).word a.k 0 0) Side.left.θ).cum s 0 = π * chi a.k / lam a.k - 2 := by
  have hl : lam a.k ≠ 0 := (N62_7Fin.lam_pos hk).ne'
  have hθl : Side.left.θ = π / 2 := by simp only [Side.θ, Side.sign]; ring
  obtain ⟨δ, hδ, h⟩ := zero_near hz
  have hP : period a.k = 2 * π * chi a.k := by unfold period; ring
  rw [turn_wt, hθl]
  cases s
  · have h1 : ((stp a 0).word a.k 0 0).cum .left 0 = 3 * π / 2 * chi a.k / lam a.k - 2 := by
      refine N15_4Fin.cum_left_of hk.1 hb le_rfl ?_
      rw [neg_zero]
      filter_upwards [Ioo_mem_nhdsLT (show -δ < 0 by linarith)] with y hy
      obtain ⟨h2, h3⟩ := h y hy.2.ne (by rw [abs_of_neg hy.2]; linarith [hy.1])
      have h4 : imR a 0 y < a.seam := by by_contra hc; nlinarith [hy.2, not_lt.1 hc]
      rw [zero_val hz hθ h2, ite_eq_left h4, hP]; field_simp; ring
    rw [h1]; simp only [Side.sign]; field_simp; ring
  · have h1 : ((stp a 0).word a.k 0 0).cum .right 0 = π / 2 * chi a.k / lam a.k - 2 := by
      refine N15_4Fin.cum_right_of hk.1 hb le_rfl ?_
      filter_upwards [Ioo_mem_nhdsGT hδ] with y hy
      obtain ⟨h2, h3⟩ := h y hy.1.ne' (by rw [abs_of_pos hy.1]; exact hy.2)
      have h4 : ¬ imR a 0 y < a.seam := fun hc => by nlinarith [hy.1]
      rw [zero_val hz hθ h2, ite_eq_right h4]; field_simp; ring
    rw [h1]; simp only [Side.sign]; field_simp; ring

end IGBlueprint.Lib.N69_2Fin
