import IGBlueprint.Lib.N29_7Ground
import IGBlueprint.Lib.N29_1LineArgSide
import IGBlueprint.Lib.N29_1LineArgCompare
import IGBlueprint.Lib.N29_1Secants
import IGBlueprint.Lib.N29_5Crosscuts

/-!
# Node 29.7 (Stage 2a): Auxiliary Topological & Argument Helpers for `N29_7Calibration`

Provides every deterministic topological, packed-line, bank-monotonicity, homotopy, and
boundary-argument helper used in `N29_7Calibration.lean`, with zero `sorry`s and zero
duplication of `N29_5`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Set Filter Topology Metric Real Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7

open IGBlueprint IGBlueprint.Lib N29_1 N29_5

/-! ### Part 1: Packed-line, `ProperLine`, and `Curve.run` helpers -/

theorem packedRun_sig (f : ℝ → ℂ) (s : ℝ) :
    packedRun f (N24_5Ray.sig s) = packedC (f s) := by
  have h0 : 0 < N24_5Ray.sig s := N24_5Ray.sig_pos s
  have h1 : N24_5Ray.sig s < 1 := N24_5Ray.sig_lt_one s
  rw [packedRun_Ioo f ⟨h0, h1⟩]
  congr 2
  have hlog : Real.log (N24_5Ray.sig s / (1 - N24_5Ray.sig s)) = s := by
    unfold N24_5Ray.sig
    have hpos : 0 < Real.exp s := Real.exp_pos s
    have hdiv : Real.exp s / (1 + Real.exp s) / (1 - Real.exp s / (1 + Real.exp s)) = Real.exp s := by
      have hden : 1 + Real.exp s ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [hdiv, Real.log_exp]
  rw [hlog]

theorem curve_run_continuousOn (c : Curve) : ContinuousOn c.run (Icc 0 1) := by
  have hc : Continuous (fun t : unitInterval => c.rep t) := c.rep.continuous
  intro t ht
  rw [ContinuousWithinAt]
  have h1 : Tendsto (fun u : ℝ => c.rep (Set.projIcc 0 1 zero_le_one u)) (𝓝[Icc 0 1] t)
      (𝓝 (c.rep ⟨t, ht⟩)) :=
    (hc.continuousAt.tendsto.comp (continuous_projIcc.continuousAt.tendsto)).mono_left nhdsWithin_le_nhds
  refine h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
  have hpx : Set.projIcc 0 1 zero_le_one x = ⟨x, hx⟩ := Set.projIcc_of_mem zero_le_one hx
  rw [hpx]
  unfold Curve.run
  rw [dif_pos hx]

theorem openTrace_between_subset_packed_range {a : Passage} (ha : ProperLine a.pos)
    {x y : Sph} (hp : a.packedLine.precedes x y) (hxy : x ≠ y) :
    (a.packedLine.between x y).openTrace ⊆ packed '' range a.pos := by
  intro z hz
  have htx : x ∈ a.packedLine.trace := hp.1
  have hty : y ∈ a.packedLine.trace := hp.2.1
  rw [packedLine_trace ha] at htx hty
  obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := htx
  obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hty
  have hst : s < t := lt_of_le_of_ne ((packedLine_precedes_iff ha hs ht).1 hp) (fun h => hxy (by rw [h]))
  rw [packedLine_between_openTrace ha hs ht hst] at hz
  obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hz
  have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_lt hu.1, hu.2.trans_lt ht.2⟩
  rw [packedRun_Ioo a.pos hu01]
  exact ⟨a.pos (Real.log (u / (1 - u))), ⟨_, rfl⟩, rfl⟩

theorem packedLine_openTrace_subset_openDiamond {a : Passage} (ha : ProperLine a.pos)
    {x y : Sph} (hp : a.packedLine.precedes x y) (hxy : x ≠ y) :
    (a.packedLine.between x y).openTrace ⊆ pt '' openDiamond := by
  intro z hz
  obtain ⟨w, _, rfl⟩ := openTrace_between_subset_packed_range ha hp hxy hz
  exact ⟨packedC w, packedC_mem_openDiamond w, rfl⟩

private theorem firstTime_run_of_simple_local {c : Curve} (hc : c.Simple) {t : ℝ}
    (ht : t ∈ unitInterval) : c.firstTime {c.run t} = t := by
  have hS : insert (1 : ℝ) {s ∈ unitInterval | c.run s ∈ ({c.run t} : Set Sph)} = insert 1 {t} := by
    ext s; simp only [mem_insert_iff, mem_ofPred_eq, mem_singleton_iff]
    exact or_congr_right ⟨fun ⟨hs, he⟩ => hc hs ht he, fun h => h ▸ ⟨ht, rfl⟩⟩
  unfold Curve.firstTime
  rw [hS, csInf_pair, min_eq_right ht.2]

theorem start_between_of_simple {c : Curve} (hc : c.Simple) {x y : Sph}
    (hp : c.precedes x y) : (c.between x y).start = x := by
  have h1 : (c.between x y).run 0 = c.run (c.firstTime {x}) := by
    unfold Curve.between Curve.part
    have h0 : c.firstTime {x} ∈ unitInterval := N4_5B.firstTime_mem c {x}
    have h1' : c.firstTime {y} ∈ unitInterval := N4_5B.firstTime_mem c {y}
    have hcont : ContinuousOn (fun s : ℝ => c.run (c.firstTime {x} + (c.firstTime {y} - c.firstTime {x}) * s)) unitInterval :=
      (curve_run_continuousOn c).comp (by fun_prop) fun s hs =>
        ⟨by nlinarith [h0.1, hp.2.2, hs.1], by nlinarith [h1'.2, hp.2.2, hs.2]⟩
    have hraw := N1_1.ofFun_eq_rawOf hcont
    rw [hraw, ← N4_3Rep.Phi_zero (N1_1.rawOf hcont)]
    by_cases hlt : c.firstTime {x} < c.firstTime {y}
    · have hinj : Function.Injective (N1_1.rawOf hcont) := fun u₁ u₂ he => by
        have hlin := hc (by constructor <;> nlinarith [h0.1, h1'.2, hp.2.2, u₁.2.1, u₁.2.2])
          (by constructor <;> nlinarith [h0.1, h1'.2, hp.2.2, u₂.2.1, u₂.2.2]) he
        exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hlt.ne') (by linarith))
      rw [N4_5B.run_Phi hinj]; simp [N1_1.rawOf]
    · have heq : c.firstTime {x} = c.firstTime {y} := le_antisymm hp.2.2 (not_lt.1 hlt)
      simp [N4_3Rep.Phi_zero, N1_1.rawOf, heq]
  have htx := hp.1
  obtain ⟨t, ht, hteq⟩ := htx
  have hft : c.firstTime {x} = t := by
    rw [← hteq]; exact firstTime_run_of_simple_local hc ht
  show (c.between x y).run 0 = x
  rw [h1, hft, hteq]

theorem finish_between_of_simple {c : Curve} (hc : c.Simple) {x y : Sph}
    (hp : c.precedes x y) : (c.between x y).finish = y := by
  have h0 : c.firstTime {x} ∈ unitInterval := N4_5B.firstTime_mem c {x}
  have h1' : c.firstTime {y} ∈ unitInterval := N4_5B.firstTime_mem c {y}
  have hcont : ContinuousOn (fun s : ℝ => c.run (c.firstTime {x} + (c.firstTime {y} - c.firstTime {x}) * s)) unitInterval :=
    (curve_run_continuousOn c).comp (by fun_prop) fun s hs =>
      ⟨by nlinarith [h0.1, hp.2.2, hs.1], by nlinarith [h1'.2, hp.2.2, hs.2]⟩
  have hraw := N1_1.ofFun_eq_rawOf hcont
  have h1 : (c.between x y).run 1 = c.run (c.firstTime {y}) := by
    unfold Curve.between Curve.part
    rw [hraw]
    by_cases hlt : c.firstTime {x} < c.firstTime {y}
    · have hinj : Function.Injective (N1_1.rawOf hcont) := fun u₁ u₂ he => by
        have hlin := hc (by constructor <;> nlinarith [h0.1, h1'.2, hp.2.2, u₁.2.1, u₁.2.2])
          (by constructor <;> nlinarith [h0.1, h1'.2, hp.2.2, u₂.2.1, u₂.2.2]) he
        exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hlt.ne') (by linarith))
      rw [← N4_3Rep.Phi_one (N4_5B.clock_pos hinj), N4_5B.run_Phi hinj]
      simp [N1_1.rawOf]
    · have heq : c.firstTime {x} = c.firstTime {y} := le_antisymm hp.2.2 (not_lt.1 hlt)
      simp [N1_1.rawOf, heq]
  obtain ⟨t, ht, hteq⟩ := hp.2.1
  have hft : c.firstTime {y} = t := by
    rw [← hteq]; exact firstTime_run_of_simple_local hc ht
  show (c.between x y).run 1 = y
  rw [h1, hft, hteq]

theorem precedes_of_between_simple {c : Curve} (hc : c.Simple) {x y u v : Sph}
    (hp : c.precedes x y) (huv : (c.between x y).precedes u v) : c.precedes u v := by
  have h0 : c.firstTime {x} ∈ unitInterval := N4_5B.firstTime_mem c {x}
  have h1' : c.firstTime {y} ∈ unitInterval := N4_5B.firstTime_mem c {y}
  have hcont : ContinuousOn (fun s : ℝ => c.run (c.firstTime {x} + (c.firstTime {y} - c.firstTime {x}) * s)) unitInterval :=
    (curve_run_continuousOn c).comp (by fun_prop) fun s hs =>
      ⟨by nlinarith [h0.1, hp.2.2, hs.1], by nlinarith [h1'.2, hp.2.2, hs.2]⟩
  have hraw : c.between x y = Curve.ofRaw (N1_1.rawOf hcont) := N1_1.ofFun_eq_rawOf hcont
  by_cases hlt : c.firstTime {x} < c.firstTime {y}
  · have hinj : Function.Injective (N1_1.rawOf hcont) := fun a b he => by
      have hlin := hc (by constructor <;> nlinarith [h0.1, h1'.2, hp.2.2, a.2.1, a.2.2])
        (by constructor <;> nlinarith [h0.1, h1'.2, hp.2.2, b.2.1, b.2.2]) he
      exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.2 hlt.ne') (by linarith))
    have hsimp_b : (c.between x y).Simple := by rw [hraw]; exact N4_5B.simple_ofRaw hinj
    obtain ⟨s₁, hs₁, hsu⟩ := huv.1
    obtain ⟨s₂, hs₂, hsv⟩ := huv.2.1
    have hs12 : s₁ ≤ s₂ := by
      have hle := huv.2.2
      rw [← hsu, firstTime_run_of_simple_local hsimp_b hs₁,
        ← hsv, firstTime_run_of_simple_local hsimp_b hs₂] at hle
      exact hle
    obtain ⟨a₁, ha₁⟩ := N4_3Rep.Phi_surj (N1_1.rawOf hcont) (N4_5B.clock_pos hinj) ⟨s₁, hs₁⟩
    obtain ⟨a₂, ha₂⟩ := N4_3Rep.Phi_surj (N1_1.rawOf hcont) (N4_5B.clock_pos hinj) ⟨s₂, hs₂⟩
    have ha12 : (a₁ : ℝ) ≤ (a₂ : ℝ) := by
      by_contra hgt; push_neg at hgt
      have hle := N4_3Rep.Phi_mono (N1_1.rawOf hcont) (show a₂ ≤ a₁ from hgt.le)
      have h1 : (N4_3Rep.Phi (N1_1.rawOf hcont) a₁ : ℝ) = s₁ := congrArg Subtype.val ha₁
      have h2 : (N4_3Rep.Phi (N1_1.rawOf hcont) a₂ : ℝ) = s₂ := congrArg Subtype.val ha₂
      have heq_s : s₁ = s₂ := le_antisymm hs12 (by linarith [show (N4_3Rep.Phi (N1_1.rawOf hcont) a₂ : ℝ) ≤ N4_3Rep.Phi (N1_1.rawOf hcont) a₁ from hle])
      have hrun1 : (c.between x y).run s₁ = (N1_1.rawOf hcont) a₁ := by
        rw [← h1, hraw, N4_5B.run_Phi hinj]
      have hrun2 : (c.between x y).run s₂ = (N1_1.rawOf hcont) a₂ := by
        rw [← h2, hraw, N4_5B.run_Phi hinj]
      have haeq := hinj (hrun1.symm.trans (by rw [heq_s]; exact hrun2))
      exact hgt.ne (congrArg Subtype.val haeq).symm
    let t₁ : ℝ := c.firstTime {x} + (c.firstTime {y} - c.firstTime {x}) * a₁
    let t₂ : ℝ := c.firstTime {x} + (c.firstTime {y} - c.firstTime {x}) * a₂
    have ht₁ : t₁ ∈ unitInterval := ⟨by nlinarith [h0.1, hp.2.2, a₁.2.1], by nlinarith [h1'.2, hp.2.2, a₁.2.2]⟩
    have ht₂ : t₂ ∈ unitInterval := ⟨by nlinarith [h0.1, hp.2.2, a₂.2.1], by nlinarith [h1'.2, hp.2.2, a₂.2.2]⟩
    have hu_eq : c.run t₁ = u := by
      have h1 : (N4_3Rep.Phi (N1_1.rawOf hcont) a₁ : ℝ) = s₁ := congrArg Subtype.val ha₁
      rw [← hsu, ← h1, hraw, N4_5B.run_Phi hinj]; rfl
    have hv_eq : c.run t₂ = v := by
      have h2 : (N4_3Rep.Phi (N1_1.rawOf hcont) a₂ : ℝ) = s₂ := congrArg Subtype.val ha₂
      rw [← hsv, ← h2, hraw, N4_5B.run_Phi hinj]; rfl
    refine ⟨⟨t₁, ht₁, hu_eq⟩, ⟨t₂, ht₂, hv_eq⟩, ?_⟩
    rw [← hu_eq, firstTime_run_of_simple_local hc ht₁, ← hv_eq, firstTime_run_of_simple_local hc ht₂]
    nlinarith [hlt, ha12]
  · have heq : c.firstTime {x} = c.firstTime {y} := le_antisymm hp.2.2 (not_lt.1 hlt)
    have hconst : ∀ s ∈ unitInterval, (c.between x y).run s = x := fun s hs => by
      have h1 : (c.between x y).run s = c.run (c.firstTime {x}) := by
        rw [hraw]; simp [N1_1.rawOf, heq]
      obtain ⟨t, ht, hteq⟩ := hp.1
      rw [h1, ← hteq, firstTime_run_of_simple_local hc ht, hteq]
    obtain ⟨s₁, hs₁, hsu⟩ := huv.1
    obtain ⟨s₂, hs₂, hsv⟩ := huv.2.1
    have hu : u = x := hsu.symm.trans (hconst s₁ hs₁)
    have hv : v = x := hsv.symm.trans (hconst s₂ hs₂)
    rw [hu, hv]; exact ⟨hp.1, hp.1, le_rfl⟩

theorem precedes_of_mem_between_simple {c : Curve} (hc : c.Simple) {x y z : Sph}
    (hp : c.precedes x y) (hz : z ∈ (c.between x y).trace) : c.precedes x z := by
  have hx0 : (c.between x y).start = x := start_between_of_simple hc hp
  have hpxz : (c.between x y).precedes x z := by
    refine ⟨⟨0, left_mem_Icc.2 zero_le_one, hx0⟩, hz, ?_⟩
    have hlb : 0 ≤ (c.between x y).firstTime {z} := (N4_5B.firstTime_mem _ _).1
    have hft0 : (c.between x y).firstTime {x} = 0 := by
      refine le_antisymm ?_ (N4_5B.firstTime_mem _ _).1
      exact csInf_le ⟨0, fun t ht => by rcases ht with rfl | ht; exact zero_le_one; exact ht.1.1⟩
        (mem_insert_of_mem _ ⟨left_mem_Icc.2 zero_le_one, hx0⟩)
    linarith
  exact precedes_of_between_simple hc hp hpxz

theorem exists_re_lower_Ici {f : ℝ → ℂ} (hf : ProperLine f) (s₀ : ℝ) :
    ∃ B : ℝ, ∀ s ≥ s₀, B ≤ (f s).re := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hf.hi.eventually (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨m, -, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (le_max_left s₀ M))
    (Complex.continuous_re.comp hf.cont).continuousOn
  refine ⟨min (f m).re 0, fun s hs => ?_⟩
  by_cases hle : s ≤ max s₀ M
  · exact (min_le_left _ _).trans (hm ⟨hs, hle⟩)
  · exact (min_le_right _ _).trans (hM s ((le_max_right s₀ M).trans (le_of_not_ge hle))).le

theorem isClosed_image_Iic {f : ℝ → ℂ} (hf : ProperLine f) (s : ℝ) :
    IsClosed (f '' Iic s) := by
  rw [← isSeqClosed_iff_isClosed]
  intro xn z hxn hlim
  choose tn htn htn_eq using hxn
  obtain ⟨R, hR⟩ := (hlim.isBoundedUnder_le_norm).exists_pos
  -- Wait: simpler — `xn` converges so `‖xn n‖` is bounded by some `B`!
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds z one_pos))
  let B : ℝ := max (‖z‖ + 1) (Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩ fun k => ‖xn k‖)
  have hB : ∀ n, ‖xn n‖ ≤ B := fun n => by
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' (f := fun k => ‖xn k‖) (Finset.mem_range.2 hn)).trans (le_max_right _ _)
    · have h1 : ‖xn n - z‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hN n (by omega)
      have h2 : ‖xn n‖ ≤ ‖z‖ + 1 := by
        calc ‖xn n‖ = ‖(xn n - z) + z‖ := by ring_nf
          _ ≤ ‖xn n - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ 1 + ‖z‖ := by linarith
          _ = ‖z‖ + 1 := add_comm _ _
      exact h2.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_lt_atBot (-B - 1)))
  have htn_ge : ∀ n, M ≤ tn n := fun n => by
    by_contra hlt; push_neg at hlt
    have h1 := hM (tn n) hlt.le
    have h2 : ‖f (tn n)‖ ≤ B := htn_eq n ▸ hB n
    linarith [Complex.abs_re_le_norm (f (tn n)), neg_abs_le (f (tn n)).re]
  obtain ⟨t, ht, φ, hφ, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun n => ⟨htn_ge n, htn n⟩)
  have hf_lim : Tendsto (fun k => f (tn (φ k))) atTop (𝓝 (f t)) := hf.cont.continuousAt.tendsto.comp hφ_lim
  have hx_lim : Tendsto (fun k => xn (φ k)) atTop (𝓝 z) := hlim.comp hφ.tendsto_atTop
  have heq : (fun k => f (tn (φ k))) = fun k => xn (φ k) := funext fun k => htn_eq (φ k)
  rw [heq] at hf_lim
  exact ⟨t, ht.2, tendsto_nhds_unique hf_lim hx_lim⟩

theorem properLine_homeo_inv_continuous {f : ℝ → ℂ} (hf : ProperLine f) {S : Set ℝ} {g : ℝ → ℝ}
    {x : ℝ} (hcont : ContinuousWithinAt (fun y => f (g y)) S x)
    (hx : x ∈ S) : ContinuousWithinAt g S x := by
  rw [ContinuousWithinAt]
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push_neg at hnot
  obtain ⟨ε, hεpos, hfreq⟩ := hnot
  -- Construct a sequence `yn ∈ S` with `yn → x` and `|g (yn) - g x| ≥ ε`!
  have hseq : ∀ n : ℕ, ∃ y ∈ S, |y - x| < 1 / ((n : ℝ) + 1) ∧ ε ≤ |g y - g x| := fun n => by
    have hnhd : Metric.ball x (1 / ((n : ℝ) + 1)) ∩ S ∈ 𝓝[S] x :=
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds x (by positivity))) self_mem_nhdsWithin
    obtain ⟨y, ⟨hyB, hyS⟩, hyε⟩ := (hfreq.and_eventually (Filter.eventually_of_mem hnhd id)).exists
    exact ⟨y, hyS, by simpa [Metric.mem_ball, Real.dist_eq] using hyB, by simpa [Real.dist_eq] using hyε⟩
  choose yn hynS hynx hynε using hseq
  have hyn_lim : Tendsto yn atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    rw [Real.dist_eq]; exact (hynx n).trans_le (h1.trans hN.le)
  have hf_lim : Tendsto (fun n => f (g (yn n))) atTop (𝓝 (f (g x))) :=
    hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyn_lim
      (Filter.Eventually.of_forall hynS))
  -- Boundedness of `f (g (yn n))` forces `g (yn n)` into a compact interval `[M₁, M₂]`!
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hf_lim.eventually (Metric.ball_mem_nhds (f (g x)) one_pos))
  let B : ℝ := ‖f (g x)‖ + 1
  obtain ⟨M₁, hM₁⟩ := eventually_atBot.1 (hf.lo.eventually (eventually_lt_atBot (-B - 1)))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.1 (hf.hi.eventually (eventually_gt_atTop (B + 1)))
  have hbox : ∀ n : ℕ, g (yn (n + N)) ∈ Icc M₁ M₂ := fun n => by
    have h1 : ‖f (g (yn (n + N))) - f (g x)‖ < 1 := by
      simpa [Metric.mem_ball, Complex.dist_eq] using hN (n + N) (Nat.le_add_left N n)
    have h2 : ‖f (g (yn (n + N)))‖ ≤ B := by
      calc ‖f (g (yn (n + N)))‖ = ‖(f (g (yn (n + N))) - f (g x)) + f (g x)‖ := by ring_nf
        _ ≤ ‖f (g (yn (n + N))) - f (g x)‖ + ‖f (g x)‖ := norm_add_le _ _
        _ ≤ 1 + ‖f (g x)‖ := by linarith
        _ = B := add_comm _ _
    constructor
    · by_contra hlt; push_neg at hlt
      have := hM₁ _ hlt.le
      linarith [Complex.abs_re_le_norm (f (g (yn (n + N)))), neg_abs_le (f (g (yn (n + N)))).re]
    · by_contra hgt; push_neg at hgt
      have := hM₂ _ hgt.le
      linarith [Complex.abs_re_le_norm (f (g (yn (n + N)))), le_abs_self (f (g (yn (n + N)))).re]
  obtain ⟨t, _, φ, hφ, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hbox
  have h1 := hf.cont.continuousAt.tendsto.comp hφ_lim
  have h2 := hf_lim.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have ht_eq : t = g x := hf.inj (tendsto_nhds_unique h1 h2)
  subst ht_eq
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hφ_lim.eventually (Metric.ball_mem_nhds (g x) hεpos))
  have hk_dist : |g (yn (φ k + N)) - g x| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hk
  linarith [hynε (φ k + N)]

/-! ### Part 2: Positive dilation of `closure half` and bank monotonicity -/

theorem dilation_pos_closure_half {c : ℝ} (hc : 0 < c) :
    BijOn (dilation c) (closure half) (closure half) ∧ ContinuousOn (dilation c) (closure half) := by
  have hcont : Continuous (dilation c) := by
    unfold dilation atInfinity
    -- `OnePoint.map (fun z => c * z)` is continuous because `z ↦ c * z` is a homeomorphism of `ℂ`!
    let h : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (c : ℂ) (Complex.ofReal_ne_zero.2 hc.ne')
    have heq : dilation c = (OnePoint.continuousMap_of_isProperMap h.isProperMap) := by
      funext x; induction x using OnePoint.rec with
      | infty => rfl
      | coe z => rfl
    rw [heq]; exact (OnePoint.continuousMap_of_isProperMap h.isProperMap).continuous
  have hinv_cont : Continuous (dilation c⁻¹) := by
    let h : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ((c⁻¹ : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 (inv_pos.2 hc).ne')
    have heq : dilation c⁻¹ = (OnePoint.continuousMap_of_isProperMap h.isProperMap) := by
      funext x; induction x using OnePoint.rec with
      | infty => rfl
      | coe z => rfl
    rw [heq]; exact (OnePoint.continuousMap_of_isProperMap h.isProperMap).continuous
  have hlr : ∀ x, dilation c (dilation c⁻¹ x) = x := fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt ((c : ℂ) * ((c⁻¹ : ℝ) * z)) = pt z
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
  have hrl : ∀ x, dilation c⁻¹ (dilation c x) = x := fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) * z)) = pt z
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
  have hmaps_H : MapsTo (dilation c) half half := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(c : ℂ) * z, by show 0 < ((c : ℂ) * z).im; simp [mul_pos hc hz], rfl⟩
  have hmaps_Hinv : MapsTo (dilation c⁻¹) half half := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨((c⁻¹ : ℝ) : ℂ) * z, by show 0 < (((c⁻¹ : ℝ) : ℂ) * z).im; simp [mul_pos (inv_pos.2 hc) hz], rfl⟩
  have hmaps_cl : MapsTo (dilation c) (closure half) (closure half) := fun x hx =>
    (image_closure_subset_closure_image hcont) ⟨x, hx, rfl⟩ |>
      closure_mono hmaps_H.image_subset
  have hmaps_cl_inv : MapsTo (dilation c⁻¹) (closure half) (closure half) := fun x hx =>
    (image_closure_subset_closure_image hinv_cont) ⟨x, hx, rfl⟩ |>
      closure_mono hmaps_Hinv.image_subset
  refine ⟨⟨hmaps_cl, fun x₁ _ x₂ _ heq => by rw [← hrl x₁, ← hrl x₂, heq],
    fun y hy => ⟨dilation c⁻¹ y, hmaps_cl_inv hy, hlr y⟩⟩, hcont.continuousOn⟩

/-- On `Ioi 0`, the right-bank time `sA` (`l.liftMap x = a.pos (sA x)`) is strictly increasing,
and on `Iio 0`, the left-bank time `tC` (`l.liftMap x = c.pos (tC x)`) is strictly decreasing. -/
theorem strictMonoOn_bank_right {a c : Passage} (ha : ProperLine a.pos) {l : Lens}
    (hl : l.incident a c) {sA : ℝ → ℝ} (hsA_eq : ∀ x > 0, l.liftMap (x : ℂ) = a.pos (sA x))
    (hsA_cont : ContinuousOn sA (Ioi 0)) :
    StrictMonoOn sA (Ioi 0) := by
  have hbij := hl.1.2.2.2.1
  have hcont := hl.1.2.2.1
  have hsA_inj : InjOn sA (Ioi 0) := by
    intro x₁ hx₁ x₂ hx₂ heq
    have h1 := hsA_eq x₁ hx₁; have h2 := hsA_eq x₂ hx₂
    rw [heq, ← h2] at h1
    have hpt1 : pt (x₁ : ℂ) ∈ closure half :=
      (image_closure_subset_closure_image OnePoint.continuous_coe)
        ⟨(x₁ : ℂ), by rw [Metric.mem_closure_iff]; intro ε hε
          exact ⟨(x₁ : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩
    have hpt2 : pt (x₂ : ℂ) ∈ closure half :=
      (image_closure_subset_closure_image OnePoint.continuous_coe)
        ⟨(x₂ : ℂ), by rw [Metric.mem_closure_iff]; intro ε hε
          exact ⟨(x₂ : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩
    -- `l.chart (pt x₁) = packed (l.liftMap x₁) = packed (l.liftMap x₂) = l.chart (pt x₂)`!
    have hch1 : l.chart (pt (x₁ : ℂ)) = packed (a.pos (sA x₁)) := by
      have hm : l.chart (pt (x₁ : ℂ)) ∈ bank l.chart .right := ⟨pt (x₁ : ℂ), ⟨x₁, by simpa [Side.ray, Side.sign] using hx₁, rfl⟩, rfl⟩
      rw [← hl.2.2.2.2.1] at hm
      have hne : l.entry ≠ l.exit := fun h => OnePoint.coe_ne_infty (0 : ℂ) (hbij.injOn
        (by exact (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
          rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩)
        (by rw [mem_closure_iff_nhds]; intro U hU; obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
            obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
            refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
            intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
            linarith [le_max_left R 1]) h)
      obtain ⟨w, _, hweq⟩ := openTrace_between_subset_packed_range ha hl.2.2.1 hne hm
      have hu : l.liftMap (x₁ : ℂ) = w := by show unpack (l.chart (pt (x₁ : ℂ))) = w; rw [← hweq, unpack_packed]
      rw [← hweq, ← hu, hsA_eq x₁ hx₁]
    have hch2 : l.chart (pt (x₂ : ℂ)) = packed (a.pos (sA x₂)) := by
      have hm : l.chart (pt (x₂ : ℂ)) ∈ bank l.chart .right := ⟨pt (x₂ : ℂ), ⟨x₂, by simpa [Side.ray, Side.sign] using hx₂, rfl⟩, rfl⟩
      rw [← hl.2.2.2.2.1] at hm
      have hne : l.entry ≠ l.exit := fun h => OnePoint.coe_ne_infty (0 : ℂ) (hbij.injOn
        (by exact (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
          rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩)
        (by rw [mem_closure_iff_nhds]; intro U hU; obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
            obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
            refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
            intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
            linarith [le_max_left R 1]) h)
      obtain ⟨w, _, hweq⟩ := openTrace_between_subset_packed_range ha hl.2.2.1 hne hm
      have hu : l.liftMap (x₂ : ℂ) = w := by show unpack (l.chart (pt (x₂ : ℂ))) = w; rw [← hweq, unpack_packed]
      rw [← hweq, ← hu, hsA_eq x₂ hx₂]
    have hch_eq : l.chart (pt (x₁ : ℂ)) = l.chart (pt (x₂ : ℂ)) := by rw [hch1, hch2, heq]
    exact Complex.ofReal_injective (OnePoint.coe_injective (hbij.injOn hpt1 hpt2 hch_eq))
  -- Continuous injective on `Ioi 0` is either `StrictMonoOn` or `StrictAntiOn`!
  -- Rule out `StrictAntiOn` by comparing `x → 0⁺` (`l.chart (pt x) → l.entry`) and `x → +∞` (`l.chart (pt x) → l.exit`)
  -- with `l.entry` strictly preceding `l.exit` along `a.packedLine`!
  have htx : l.entry ∈ a.packedLine.trace := hl.2.2.1.1
  have hty : l.exit ∈ a.packedLine.trace := hl.2.2.1.2.1
  rw [packedLine_trace ha] at htx hty
  obtain ⟨_, ⟨u₀, hu₀, h0eq⟩, h0pt⟩ := htx
  obtain ⟨_, ⟨u₁, hu₁, h1eq⟩, h1pt⟩ := hty
  have hne_end : l.entry ≠ l.exit := fun h => OnePoint.coe_ne_infty (0 : ℂ) (hbij.injOn
    ((image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
      rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
        by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩)
    (by rw [mem_closure_iff_nhds]; intro U hU; obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
        refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
        intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
        linarith [le_max_left R 1]) h)
  have hu01 : u₀ < u₁ := lt_of_le_of_ne ((packedLine_precedes_iff ha hu₀ hu₁).1 (h0pt ▸ h1pt ▸ h0eq ▸ h1eq ▸ hl.2.2.1))
    (fun h => hne_end (by rw [← h0pt, ← h1pt, ← h0eq, ← h1eq, h]))
  -- Every `x > 0` has `N24_5Ray.sig (sA x) ∈ Ioo u₀ u₁`, and as `x → 0⁺`, `packedRun a.pos (sig (sA x)) → packedRun a.pos u₀`,
  -- so `sig (sA x) → u₀`, while as `x → +∞`, `sig (sA x) → u₁` (`> u₀`)!
  have hsig_lim0 : Tendsto (fun x : ℝ => N24_5Ray.sig (sA x)) (𝓝[>] 0) (𝓝 u₀) := by
    have hch_lim : Tendsto (fun x : ℝ => l.chart (pt (x : ℂ))) (𝓝[>] 0) (𝓝 l.entry) :=
      (hcont (pt 0) ((image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
        rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
          by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (OnePoint.continuous_coe.continuousAt.tendsto.comp (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
          (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) =>
            (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨(x : ℂ), by
              rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
                by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩))
    have hrun_homeo : ∀ f : ℝ → ℝ, (∀ᶠ x in 𝓝[>] 0, f x ∈ Icc (0 : ℝ) 1) →
        Tendsto (fun x => pt (packedRun a.pos (f x))) (𝓝[>] 0) (𝓝 (pt (packedRun a.pos u₀))) →
        Tendsto f (𝓝[>] 0) (𝓝 u₀) := fun f hf hlim => by
      -- Compactness of `Icc 0 1` + injectivity of `pt ∘ packedRun a.pos` on `Icc 0 1`!
      by_contra hnot; rw [Metric.tendsto_nhds] at hnot; push_neg at hnot
      obtain ⟨ε, hε, hfr⟩ := hnot
      have hseq : ∀ n : ℕ, ∃ x : ℝ, 0 < x ∧ x < 1 / ((n : ℝ) + 1) ∧ f x ∈ Icc (0 : ℝ) 1 ∧ ε ≤ |f x - u₀| := fun n => by
        have h1 : Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∈ 𝓝[>] 0 :=
          inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by positivity)))
        obtain ⟨x, hx1, hxf, hxε⟩ := ((Filter.eventually_of_mem h1 id).and (hf.and_frequently hfr)).exists
        exact ⟨x, hx1.1, hx1.2, hxf, by simpa [Real.dist_eq] using hxε⟩
      choose xn hxn0 hxnb hxnI hxnε using hseq
      obtain ⟨u', hu', φ, hφ, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun n => hxnI n)
      have hxn_lim : Tendsto (fun k => xn (φ k)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (squeeze_zero (fun k => (hxn0 _).le) (fun k => (hxnb _).le)
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))
          (Filter.Eventually.of_forall fun k => hxn0 _)
      have h1 := hlim.comp hxn_lim
      have h2 : Tendsto (fun k => pt (packedRun a.pos (f (xn (φ k))))) atTop (𝓝 (pt (packedRun a.pos u'))) :=
        (OnePoint.continuous_coe.continuousAt.tendsto.comp
          ((packedRun_continuousOn ha u' hu').tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
              (Filter.Eventually.of_forall fun k => hxnI (φ k)))))
      have hu'_eq : u' = u₀ := packedRun_injOn ha.inj hu' hu₀ (OnePoint.coe_injective (tendsto_nhds_unique h2 h1))
      subst hu'_eq
      obtain ⟨k, hk⟩ := eventually_atTop.1 (hφ_lim.eventually (Metric.ball_mem_nhds u' hε))
      have : |f (xn (φ k)) - u'| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hk
      linarith [hxnε (φ k)]
    apply hrun_homeo (fun x => N24_5Ray.sig (sA x))
      (Filter.Eventually.of_forall fun x => N24_5Ray.sig_mem (sA x))
    rw [h0eq, h0pt]
    refine hch_lim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) => ?_)
    rw [packedRun_sig, ← packed_eq_pt_packedC, ← hsA_eq x hx]
    have hm : l.chart (pt (x : ℂ)) ∈ bank l.chart .right := ⟨pt (x : ℂ), ⟨x, by simpa [Side.ray, Side.sign] using hx, rfl⟩, rfl⟩
    rw [← hl.2.2.2.2.1] at hm
    obtain ⟨w, _, hweq⟩ := openTrace_between_subset_packed_range ha hl.2.2.1 hne_end hm
    have hu : l.liftMap (x : ℂ) = w := by show unpack (l.chart (pt (x : ℂ))) = w; rw [← hweq, unpack_packed]
    rw [hu, hweq]
  have hsig_limInf : Tendsto (fun x : ℝ => N24_5Ray.sig (sA x)) atTop (𝓝 u₁) := by
    have hch_lim : Tendsto (fun x : ℝ => l.chart (pt (x : ℂ))) atTop (𝓝 l.exit) := by
      have hpole_cl : pole ∈ closure half := by
        rw [mem_closure_iff_nhds]; intro U hU; obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
        refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
        intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
        linarith [le_max_left R 1]
      have hpt_lim : Tendsto (fun x : ℝ => pt (x : ℂ)) atTop (𝓝 pole) := by
        rw [OnePoint.tendsto_nhds_infty_iff_tendsto_cocompact]
        rw [← Filter.tendsto_norm_atTop_iff_cobounded]
        exact tendsto_atTop_mono (fun x => by simp [le_abs_self]) tendsto_id
      exact (hcont pole hpole_cl).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_lim
          (Filter.eventually_atTop.2 ⟨1, fun x _ => (image_closure_subset_closure_image OnePoint.continuous_coe)
            ⟨(x : ℂ), by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I,
              by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩⟩))
    by_contra hnot; rw [Metric.tendsto_nhds] at hnot; push_neg at hnot
    obtain ⟨ε, hε, hfr⟩ := hnot
    have hseq : ∀ n : ℕ, ∃ x : ℝ, (n : ℝ) + 1 < x ∧ ε ≤ |N24_5Ray.sig (sA x) - u₁| := fun n => by
      obtain ⟨x, hx1, hxε⟩ := ((eventually_gt_atTop ((n : ℝ) + 1)).and_frequently hfr).exists
      exact ⟨x, hx1, by simpa [Real.dist_eq] using hxε⟩
    choose xn hxnb hxnε using hseq
    obtain ⟨u', hu', φ, hφ, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun n => N24_5Ray.sig_mem (sA (xn n)))
    have hxn_top : Tendsto (fun k => xn (φ k)) atTop atTop :=
      tendsto_atTop_mono (fun k => (hxnb (φ k)).le)
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k => l.chart (pt (xn (φ k) : ℂ))) atTop (𝓝 l.exit) := hch_lim.comp hxn_top
    have h2 : Tendsto (fun k => pt (packedRun a.pos (N24_5Ray.sig (sA (xn (φ k)))))) atTop (𝓝 (pt (packedRun a.pos u'))) :=
      OnePoint.continuous_coe.continuousAt.tendsto.comp
        ((packedRun_continuousOn ha u' hu').tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
            (Filter.Eventually.of_forall fun k => N24_5Ray.sig_mem _)))
    have heq_seq : ∀ k, l.chart (pt (xn (φ k) : ℂ)) = pt (packedRun a.pos (N24_5Ray.sig (sA (xn (φ k))))) := fun k => by
      have hxpos : 0 < xn (φ k) := lt_trans (by positivity) (hxnb (φ k))
      rw [packedRun_sig, ← packed_eq_pt_packedC, ← hsA_eq _ hxpos]
      have hm : l.chart (pt (xn (φ k) : ℂ)) ∈ bank l.chart .right := ⟨_, ⟨_, by simpa [Side.ray, Side.sign] using hxpos, rfl⟩, rfl⟩
      rw [← hl.2.2.2.2.1] at hm
      obtain ⟨w, _, hweq⟩ := openTrace_between_subset_packed_range ha hl.2.2.1 hne_end hm
      have hu : l.liftMap (xn (φ k) : ℂ) = w := by show unpack (l.chart (pt _)) = w; rw [← hweq, unpack_packed]
      rw [hu, hweq]
    simp_rw [heq_seq] at h1
    rw [← h1pt, ← h1eq] at h1
    have hu'_eq : u' = u₁ := packedRun_injOn ha.inj hu' hu₁ (OnePoint.coe_injective (tendsto_nhds_unique h2 h1))
    subst hu'_eq
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hφ_lim.eventually (Metric.ball_mem_nhds u' hε))
    have : |N24_5Ray.sig (sA (xn (φ k))) - u'| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hk
    linarith [hxnε (φ k)]
  -- Pick `0 < x₁ < x₂` with `sig (sA x₁) < sig (sA x₂)` (hence `sA x₁ < sA x₂`), and use `strictMonoOn_of_injOn_Icc'`!
  obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := (self_mem_nhdsWithin.and (hsig_lim0 (Iio_mem_nhds (show u₀ < (u₀ + u₁) / 2 by linarith)))).exists
  obtain ⟨x₂, hx₂_gt, hx₂_hi⟩ := ((eventually_gt_atTop x₁).and (hsig_limInf (Ioi_mem_nhds (show (u₀ + u₁) / 2 < u₁ by linarith)))).exists
  have hs12 : sA x₁ < sA x₂ := N24_5Ray.sig_strictMono.lt_iff_lt.1 (hx₁_lt.trans hx₂_hi)
  intro a' ha' b' hb' hab'
  let lo : ℝ := min a' x₁
  let hi : ℝ := max b' x₂
  have hlo : 0 < lo := lt_min ha' hx₁_pos
  have hsub : Icc lo hi ⊆ Ioi 0 := fun x hx => hlo.trans_le hx.1
  rcases (hsA_cont.mono hsub).strictMonoOn_of_injOn_Icc' (le_trans (min_le_right a' x₁) (hx₂_gt.le.trans (le_max_right b' x₂)))
      (hsA_inj.mono hsub) with hm | hanti
  · exact hm ⟨min_le_left _ _, hab'.le.trans (le_max_left _ _)⟩ ⟨(min_le_left _ _).trans hab'.le, le_max_left _ _⟩ hab'
  · exfalso
    have := hanti ⟨min_le_right _ _, hx₂_gt.le.trans (le_max_right _ _)⟩
      ⟨(min_le_right _ _).trans hx₂_gt.le, le_max_right _ _⟩ hx₂_gt
    linarith

theorem strictAntiOn_bank_left {a c : Passage} (hc : ProperLine c.pos) {l : Lens}
    (hl : l.incident a c) {tC : ℝ → ℝ} (htC_eq : ∀ x < 0, l.liftMap (x : ℂ) = c.pos (tC x))
    (htC_cont : ContinuousOn tC (Iio 0)) :
    StrictAntiOn tC (Iio 0) := by
  -- Exact mirror of `strictMonoOn_bank_right` via `x ↦ -x` on `Ioi 0`:
  -- `g(x) := tC (-x)` is continuous and injective on `Ioi 0`, with `sig (g x) → u₀` as `x → 0⁺` and `→ u₁ > u₀` as `x → +∞`,
  -- so `g` is `StrictMonoOn` on `Ioi 0`, hence `tC` is `StrictAntiOn` on `Iio 0`!
  have hbij := hl.1.2.2.2.1
  have hcont := hl.1.2.2.1
  have hne_end : l.entry ≠ l.exit := fun h => OnePoint.coe_ne_infty (0 : ℂ) (hbij.injOn
    ((image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
      rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
        by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩)
    (by rw [mem_closure_iff_nhds]; intro U hU; obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
        refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
        intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
        linarith [le_max_left R 1]) h)
  have htC_ch : ∀ x < 0, l.chart (pt (x : ℂ)) = packed (c.pos (tC x)) := fun x hx => by
    have hm : l.chart (pt (x : ℂ)) ∈ bank l.chart .left := ⟨pt (x : ℂ), ⟨x, by simp [Side.ray, Side.sign]; linarith, rfl⟩, rfl⟩
    rw [← hl.2.2.2.2.2] at hm
    obtain ⟨w, _, hweq⟩ := openTrace_between_subset_packed_range hc hl.2.2.2.1 hne_end hm
    have hu : l.liftMap (x : ℂ) = w := by show unpack (l.chart (pt (x : ℂ))) = w; rw [← hweq, unpack_packed]
    rw [← hweq, ← hu, htC_eq x hx]
  have htC_inj : InjOn tC (Iio 0) := fun x₁ hx₁ x₂ hx₂ heq => by
    have hpt1 : pt (x₁ : ℂ) ∈ closure half := (image_closure_subset_closure_image OnePoint.continuous_coe)
      ⟨(x₁ : ℂ), by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(x₁ : ℂ) + (ε / 2 : ℝ) * Complex.I,
        by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩
    have hpt2 : pt (x₂ : ℂ) ∈ closure half := (image_closure_subset_closure_image OnePoint.continuous_coe)
      ⟨(x₂ : ℂ), by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(x₂ : ℂ) + (ε / 2 : ℝ) * Complex.I,
        by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩
    exact Complex.ofReal_injective (OnePoint.coe_injective (hbij.injOn hpt1 hpt2 (by rw [htC_ch x₁ hx₁, htC_ch x₂ hx₂, heq])))
  have htx : l.entry ∈ c.packedLine.trace := hl.2.2.2.1.1
  have hty : l.exit ∈ c.packedLine.trace := hl.2.2.2.1.2.1
  rw [packedLine_trace hc] at htx hty
  obtain ⟨_, ⟨u₀, hu₀, h0eq⟩, h0pt⟩ := htx
  obtain ⟨_, ⟨u₁, hu₁, h1eq⟩, h1pt⟩ := hty
  have hu01 : u₀ < u₁ := lt_of_le_of_ne ((packedLine_precedes_iff hc hu₀ hu₁).1 (h0pt ▸ h1pt ▸ h0eq ▸ h1eq ▸ hl.2.2.2.1))
    (fun h => hne_end (by rw [← h0pt, ← h1pt, ← h0eq, ← h1eq, h]))
  have hsig_lim0 : Tendsto (fun x : ℝ => N24_5Ray.sig (tC (-x))) (𝓝[>] 0) (𝓝 u₀) := by
    have hch_lim : Tendsto (fun x : ℝ => l.chart (pt ((-x : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 l.entry) :=
      (hcont (pt 0) ((image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
        rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
          by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using OnePoint.continuous_coe.continuousAt.tendsto.comp
            (Complex.continuous_ofReal.continuousAt.tendsto.comp (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto |>.mono_left nhdsWithin_le_nhds))
          (Filter.eventually_of_mem self_mem_nhdsWithin fun x _ =>
            (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨((-x : ℝ) : ℂ), by
              rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨((-x : ℝ) : ℂ) + (ε / 2 : ℝ) * Complex.I,
                by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩))
    by_contra hnot; rw [Metric.tendsto_nhds] at hnot; push_neg at hnot
    obtain ⟨ε, hε, hfr⟩ := hnot
    have hseq : ∀ n : ℕ, ∃ x : ℝ, 0 < x ∧ x < 1 / ((n : ℝ) + 1) ∧ ε ≤ |N24_5Ray.sig (tC (-x)) - u₀| := fun n => by
      have h1 : Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∈ 𝓝[>] 0 :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by positivity)))
      obtain ⟨x, hx1, hxε⟩ := ((Filter.eventually_of_mem h1 id).and_frequently hfr).exists
      exact ⟨x, hx1.1, hx1.2, by simpa [Real.dist_eq] using hxε⟩
    choose xn hxn0 hxnb hxnε using hseq
    obtain ⟨u', hu', φ, hφ, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun n => N24_5Ray.sig_mem (tC (-xn n)))
    have hxn_lim : Tendsto (fun k => xn (φ k)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (squeeze_zero (fun k => (hxn0 _).le) (fun k => (hxnb _).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))
        (Filter.Eventually.of_forall fun k => hxn0 _)
    have h1 := hch_lim.comp hxn_lim
    have h2 : Tendsto (fun k => pt (packedRun c.pos (N24_5Ray.sig (tC (-xn (φ k)))))) atTop (𝓝 (pt (packedRun c.pos u'))) :=
      OnePoint.continuous_coe.continuousAt.tendsto.comp
        ((packedRun_continuousOn hc u' hu').tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
            (Filter.Eventually.of_forall fun k => N24_5Ray.sig_mem _)))
    have heq_seq : ∀ k, l.chart (pt ((-xn (φ k) : ℝ) : ℂ)) = pt (packedRun c.pos (N24_5Ray.sig (tC (-xn (φ k))))) := fun k => by
      rw [packedRun_sig, ← packed_eq_pt_packedC, htC_ch _ (neg_lt_zero.2 (hxn0 _))]
    simp_rw [heq_seq] at h1
    rw [← h0pt, ← h0eq] at h1
    have hu'_eq : u' = u₀ := packedRun_injOn hc.inj hu' hu₀ (OnePoint.coe_injective (tendsto_nhds_unique h2 h1))
    subst hu'_eq
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hφ_lim.eventually (Metric.ball_mem_nhds u' hε))
    have : |N24_5Ray.sig (tC (-xn (φ k))) - u'| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hk
    linarith [hxnε (φ k)]
  have hsig_limInf : Tendsto (fun x : ℝ => N24_5Ray.sig (tC (-x))) atTop (𝓝 u₁) := by
    have hpole_cl : pole ∈ closure half := by
      rw [mem_closure_iff_nhds]; intro U hU; obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
      intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
      linarith [le_max_left R 1]
    have hch_lim : Tendsto (fun x : ℝ => l.chart (pt ((-x : ℝ) : ℂ))) atTop (𝓝 l.exit) := by
      have hpt_lim : Tendsto (fun x : ℝ => pt ((-x : ℝ) : ℂ)) atTop (𝓝 pole) := by
        rw [OnePoint.tendsto_nhds_infty_iff_tendsto_cocompact, ← Filter.tendsto_norm_atTop_iff_cobounded]
        exact tendsto_atTop_mono (fun x => by simp [le_abs_self]) tendsto_id
      exact (hcont pole hpole_cl).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_lim
          (Filter.eventually_atTop.2 ⟨1, fun x _ => (image_closure_subset_closure_image OnePoint.continuous_coe)
            ⟨((-x : ℝ) : ℂ), by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨((-x : ℝ) : ℂ) + (ε / 2 : ℝ) * Complex.I,
              by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩⟩))
    by_contra hnot; rw [Metric.tendsto_nhds] at hnot; push_neg at hnot
    obtain ⟨ε, hε, hfr⟩ := hnot
    have hseq : ∀ n : ℕ, ∃ x : ℝ, (n : ℝ) + 1 < x ∧ ε ≤ |N24_5Ray.sig (tC (-x)) - u₁| := fun n => by
      obtain ⟨x, hx1, hxε⟩ := ((eventually_gt_atTop ((n : ℝ) + 1)).and_frequently hfr).exists
      exact ⟨x, hx1, by simpa [Real.dist_eq] using hxε⟩
    choose xn hxnb hxnε using hseq
    obtain ⟨u', hu', φ, hφ, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun n => N24_5Ray.sig_mem (tC (-xn n)))
    have hxn_top : Tendsto (fun k => xn (φ k)) atTop atTop :=
      tendsto_atTop_mono (fun k => (hxnb (φ k)).le)
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
    have h1 := hch_lim.comp hxn_top
    have h2 : Tendsto (fun k => pt (packedRun c.pos (N24_5Ray.sig (tC (-xn (φ k)))))) atTop (𝓝 (pt (packedRun c.pos u'))) :=
      OnePoint.continuous_coe.continuousAt.tendsto.comp
        ((packedRun_continuousOn hc u' hu').tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
            (Filter.Eventually.of_forall fun k => N24_5Ray.sig_mem _)))
    have heq_seq : ∀ k, l.chart (pt ((-xn (φ k) : ℝ) : ℂ)) = pt (packedRun c.pos (N24_5Ray.sig (tC (-xn (φ k))))) := fun k => by
      rw [packedRun_sig, ← packed_eq_pt_packedC, htC_ch _ (neg_lt_zero.2 (lt_trans (by positivity) (hxnb (φ k))))]
    simp_rw [heq_seq] at h1
    rw [← h1pt, ← h1eq] at h1
    have hu'_eq : u' = u₁ := packedRun_injOn hc.inj hu' hu₁ (OnePoint.coe_injective (tendsto_nhds_unique h2 h1))
    subst hu'_eq
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hφ_lim.eventually (Metric.ball_mem_nhds u' hε))
    have : |N24_5Ray.sig (tC (-xn (φ k))) - u'| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hk
    linarith [hxnε (φ k)]
  obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := (self_mem_nhdsWithin.and (hsig_lim0 (Iio_mem_nhds (show u₀ < (u₀ + u₁) / 2 by linarith)))).exists
  obtain ⟨x₂, hx₂_gt, hx₂_hi⟩ := ((eventually_gt_atTop x₁).and (hsig_limInf (Ioi_mem_nhds (show (u₀ + u₁) / 2 < u₁ by linarith)))).exists
  have hs12 : tC (-x₁) < tC (-x₂) := N24_5Ray.sig_strictMono.lt_iff_lt.1 (hx₁_lt.trans hx₂_hi)
  intro a' ha' b' hb' hab'
  let lo : ℝ := min a' (-x₂)
  let hi : ℝ := max b' (-x₁)
  have hhi : hi < 0 := max_lt hb' (neg_lt_zero.2 hx₁_pos)
  have hsub : Icc lo hi ⊆ Iio 0 := fun x hx => hx.2.trans_lt hhi
  rcases (htC_cont.mono hsub).strictMonoOn_of_injOn_Icc' (le_trans (min_le_right a' (-x₂)) ((neg_lt_neg hx₂_gt).le.trans (le_max_right b' (-x₁))))
      (htC_inj.mono hsub) with hm | hanti
  · exfalso
    have := hm ⟨min_le_right _ _, (neg_lt_neg hx₂_gt).le.trans (le_max_right _ _)⟩
      ⟨(min_le_right _ _).trans (neg_lt_neg hx₂_gt).le, le_max_right _ _⟩ (neg_lt_neg hx₂_gt)
    linarith
  · exact hanti ⟨min_le_left _ _, hab'.le.trans (le_max_left _ _)⟩ ⟨(min_le_left _ _).trans hab'.le, le_max_left _ _⟩ hab'

/-! ### Part 3: Endpoint limits (`tendsto_re_liftMap_atBot`, `exists_left_contact`, `exists_right_contact`) -/

theorem tendsto_re_liftMap_atBot_of_entry_neg_one {a c : Passage} {l : Lens}
    (ha : ProperLine a.pos) (hc : ProperLine c.pos) (hl : l.incident a c)
    (hL : ∀ z ∈ closure H \ {0}, l.chart (pt z) = packed (l.liftMap z))
    (hent : l.entry = pt (-1)) :
    Tendsto (fun z : ℂ => (l.liftMap z).re) (𝓝[closure H \ {0}] 0) atBot := by
  have hcont := hl.1.2.2.1
  have h0_cl : pt (0 : ℂ) ∈ closure half :=
    (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
      rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
        by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩
  have hch : Tendsto (fun z : ℂ => l.chart (pt z)) (𝓝[closure H \ {0}] 0) (𝓝 (pt (-1))) := by
    rw [← hent]
    exact (hcont (pt 0) h0_cl).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        OnePoint.continuous_coe.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz =>
          (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨z, hz.1, rfl⟩))
  have hval : Tendsto (fun z : ℂ => (value (l.chart (pt z))).re) (𝓝[closure H \ {0}] 0) (𝓝 (-1 : ℝ)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp (N29_1.tendsto_value_pt (-1))).comp hch
  have hsq : Tendsto (fun z : ℂ => squeeze (l.liftMap z).re) (𝓝[closure H \ {0}] 0) (𝓝 (-1 : ℝ)) :=
    hval.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => by
      rw [hL z hz]; exact (packedC_re (l.liftMap z)).symm)
  rw [tendsto_atBot]
  intro B
  have hlt : squeeze B > -1 := (squeeze_mem_Ioo B).1
  filter_upwards [hsq (Iio_mem_nhds hlt)] with z hz
  exact (strictMono_squeeze.lt_iff_lt.1 hz).le

theorem tendsto_liftMap_at_zero_of_entry_eq {a c : Passage} {l : Lens}
    (hl : l.incident a c) (hL : ∀ z ∈ closure H \ {0}, l.chart (pt z) = packed (l.liftMap z))
    {w_in : ℂ} (hent : l.entry = packed w_in) :
    Tendsto l.liftMap (𝓝[closure H \ {0}] 0) (𝓝 w_in) := by
  have h0_cl : pt (0 : ℂ) ∈ closure half :=
    (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
      rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
        by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩
  have hch : Tendsto (fun z : ℂ => l.chart (pt z)) (𝓝[closure H \ {0}] 0) (𝓝 (pt (packedC w_in))) := by
    rw [← packed_eq_pt_packedC, ← hent]
    exact (hl.1.2.2.1 (pt 0) h0_cl).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (OnePoint.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz =>
          (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨z, hz.1, rfl⟩))
  have hval : Tendsto (fun z : ℂ => value (l.chart (pt z))) (𝓝[closure H \ {0}] 0) (𝓝 (packedC w_in)) :=
    (N29_1.tendsto_value_pt (packedC w_in)).comp hch
  have hunp : Tendsto (fun z : ℂ => unpackC (value (l.chart (pt z)))) (𝓝[closure H \ {0}] 0) (𝓝 (unpackC (packedC w_in))) :=
    (continuousOn_unpackC (packedC w_in) (packedC_mem_openDiamond w_in)).continuousAt
      (isOpen_openDiamond.mem_nhds (packedC_mem_openDiamond w_in)) |>.tendsto.comp hval
  rw [unpackC_packedC] at hunp
  refine hunp.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => ?_)
  rw [hL z hz]; exact unpackC_packedC (l.liftMap z)

theorem exists_left_contact_of_entry_ne_neg_one {a c : Passage}
    (ha : ProperLine a.pos) (hc : ProperLine c.pos) {l : Lens} (hl : l.incident a c)
    (hL : ∀ z ∈ closure H \ {0}, l.chart (pt z) = packed (l.liftMap z))
    (hne : l.entry ≠ pt (-1))
    {sA tC : ℝ → ℝ} (hsA_eq : ∀ x > 0, l.liftMap (x : ℂ) = a.pos (sA x))
    (htC_eq : ∀ x < 0, l.liftMap (x : ℂ) = c.pos (tC x)) :
    ∃ s₀ t₀ : ℝ, l.entry = packed (a.pos s₀) ∧ l.entry = packed (c.pos t₀) ∧
      Tendsto sA (𝓝[>] 0) (𝓝 s₀) ∧ Tendsto tC (𝓝[<] 0) (𝓝 t₀) := by
  have htx : l.entry ∈ a.packedLine.trace := hl.2.2.1.1
  have htc : l.entry ∈ c.packedLine.trace := hl.2.2.2.1.1
  rw [packedLine_trace ha] at htx
  rw [packedLine_trace hc] at htc
  obtain ⟨_, ⟨u₀, hu₀, h0eq⟩, h0pt⟩ := htx
  obtain ⟨_, ⟨v₀, hv₀, hv0eq⟩, hv0pt⟩ := htc
  have hu₀_ne0 : u₀ ≠ 0 := fun h => hne (by rw [← h0pt, ← h0eq, h, packedRun_zero])
  have hu₀_ne1 : u₀ ≠ 1 := by
    intro h
    have hty : l.exit ∈ a.packedLine.trace := hl.2.2.1.2.1
    rw [packedLine_trace ha] at hty
    obtain ⟨_, ⟨u₁, hu₁, h1eq⟩, h1pt⟩ := hty
    have hle : u₀ ≤ u₁ := (packedLine_precedes_iff ha hu₀ hu₁).1 (h0pt ▸ h1pt ▸ h0eq ▸ h1eq ▸ hl.2.2.1)
    have hu1_eq : u₁ = 1 := le_antisymm hu₁.2 (h ▸ hle)
    have hsame : l.entry = l.exit := by rw [← h0pt, ← h1pt, ← h0eq, ← h1eq, h, hu1_eq]
    have h0_cl : pt (0 : ℂ) ∈ closure half :=
      (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
        rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
          by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩
    have hpole_cl : pole ∈ closure half := by
      rw [mem_closure_iff_nhds]; intro U hU; obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
      intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
      linarith [le_max_left R 1]
    exact OnePoint.coe_ne_infty (0 : ℂ) (hl.1.2.2.2.1.injOn h0_cl hpole_cl hsame)
  have hu₀_Ioo : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hu₀.1 hu₀_ne0.symm, lt_of_le_of_ne hu₀.2 hu₀_ne1⟩
  have hv₀_ne0 : v₀ ≠ 0 := fun h => hne (by rw [← hv0pt, ← hv0eq, h, packedRun_zero])
  have hv₀_ne1 : v₀ ≠ 1 := fun h => by
    have : l.entry = pt 1 := by rw [← hv0pt, ← hv0eq, h, packedRun_one]
    rw [← h0pt, ← h0eq, packedRun_Ioo a.pos hu₀_Ioo] at this
    exact one_notMem_openDiamond (OnePoint.coe_injective this ▸ packedC_mem_openDiamond _)
  have hv₀_Ioo : v₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hv₀.1 hv₀_ne0.symm, lt_of_le_of_ne hv₀.2 hv₀_ne1⟩
  let s₀ : ℝ := Real.log (u₀ / (1 - u₀))
  let t₀ : ℝ := Real.log (v₀ / (1 - v₀))
  have hs₀_eq : l.entry = packed (a.pos s₀) := by rw [← h0pt, ← h0eq, packedRun_Ioo a.pos hu₀_Ioo]; rfl
  have ht₀_eq : l.entry = packed (c.pos t₀) := by rw [← hv0pt, ← hv0eq, packedRun_Ioo c.pos hv₀_Ioo]; rfl
  have hlim_a : Tendsto (fun x : ℝ => a.pos (sA x)) (𝓝[>] 0) (𝓝 (a.pos s₀)) := by
    have h1 := tendsto_liftMap_at_zero_of_entry_eq hl hL hs₀_eq
    have h2 : Tendsto (fun x : ℝ => l.liftMap (x : ℂ)) (𝓝[>] 0) (𝓝 (a.pos s₀)) :=
      h1.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) =>
          ⟨by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I,
            by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
           Complex.ofReal_ne_zero.2 hx.ne'⟩))
    exact h2.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => hsA_eq x hx)
  have hlim_c : Tendsto (fun x : ℝ => c.pos (tC x)) (𝓝[<] 0) (𝓝 (c.pos t₀)) := by
    have h1 := tendsto_liftMap_at_zero_of_entry_eq hl hL ht₀_eq
    have h2 : Tendsto (fun x : ℝ => l.liftMap (x : ℂ)) (𝓝[<] 0) (𝓝 (c.pos t₀)) :=
      h1.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : x < 0) =>
          ⟨by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I,
            by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
           Complex.ofReal_ne_zero.2 hx.ne⟩))
    exact h2.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => htC_eq x hx)
  -- Pull back limits through `ProperLine` homeomorphism (`properLine_homeo_inv_continuous`)!
  let sA' : ℝ → ℝ := fun x => if x = 0 then s₀ else sA x
  have hsA'_cont : ContinuousWithinAt (fun x => a.pos (sA' x)) (Ici 0) 0 := by
    rw [ContinuousWithinAt, show sA' 0 = s₀ by simp [sA']]
    have h0 : Tendsto (fun x => a.pos (sA' x)) (𝓝[{0}] 0) (𝓝 (a.pos s₀)) := by
      simp [sA']
    have hpos : Tendsto (fun x => a.pos (sA' x)) (𝓝[>] 0) (𝓝 (a.pos s₀)) :=
      hlim_a.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) => by simp [sA', hx.ne'])
    exact (h0.sup hpos).mono_left (by rw [← nhdsWithin_union]; exact nhdsWithin_mono _ fun x hx =>
      (eq_or_lt_of_le hx).imp Eq.symm id)
  have hsA_lim : Tendsto sA (𝓝[>] 0) (𝓝 s₀) := by
    have h := (properLine_homeo_inv_continuous ha hsA'_cont (left_mem_Ici)).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
    rw [show sA' 0 = s₀ by simp [sA']] at h
    exact h.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) => by simp [sA', hx.ne'])
  let tC' : ℝ → ℝ := fun x => if x = 0 then t₀ else tC x
  have htC'_cont : ContinuousWithinAt (fun x => c.pos (tC' x)) (Iic 0) 0 := by
    rw [ContinuousWithinAt, show tC' 0 = t₀ by simp [tC']]
    have h0 : Tendsto (fun x => c.pos (tC' x)) (𝓝[{0}] 0) (𝓝 (c.pos t₀)) := by simp [tC']
    have hneg : Tendsto (fun x => c.pos (tC' x)) (𝓝[<] 0) (𝓝 (c.pos t₀)) :=
      hlim_c.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : x < 0) => by simp [tC', hx.ne])
    exact (h0.sup hneg).mono_left (by rw [← nhdsWithin_union]; exact nhdsWithin_mono _ fun x hx =>
      (eq_or_lt_of_le hx).imp id id)
  have htC_lim : Tendsto tC (𝓝[<] 0) (𝓝 t₀) := by
    have h := (properLine_homeo_inv_continuous hc htC'_cont (right_mem_Iic)).tendsto.mono_left
      (nhdsWithin_mono _ Iio_subset_Iic_self)
    rw [show tC' 0 = t₀ by simp [tC']] at h
    exact h.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x (hx : x < 0) => by simp [tC', hx.ne])
  exact ⟨s₀, t₀, hs₀_eq, ht₀_eq, hsA_lim, htC_lim⟩

theorem exists_right_contact_of_exit_ne_one {a c : Passage}
    (ha : ProperLine a.pos) (hc : ProperLine c.pos) {l : Lens} (hl : l.incident a c)
    (hne : l.exit ≠ pt 1) {s₀ t₀ : ℝ}
    (hwin_a : l.entry = packed (a.pos s₀)) (hwin_c : l.entry = packed (c.pos t₀)) :
    ∃ s₁ t₁ : ℝ, s₀ < s₁ ∧ t₀ < t₁ ∧
      l.exit = packed (a.pos s₁) ∧ l.exit = packed (c.pos t₁) ∧
      Bornology.IsBounded (points l.dom) ∧ a.pos s₁ ∈ closure (points l.dom) := by
  have htx : l.exit ∈ a.packedLine.trace := hl.2.2.1.2.1
  have htc : l.exit ∈ c.packedLine.trace := hl.2.2.2.1.2.1
  rw [packedLine_trace ha] at htx
  rw [packedLine_trace hc] at htc
  obtain ⟨_, ⟨u₁, hu₁, h1eq⟩, h1pt⟩ := htx
  obtain ⟨_, ⟨v₁, hv₁, hv1eq⟩, hv1pt⟩ := htc
  have hu₁_ne1 : u₁ ≠ 1 := fun h => hne (by rw [← h1pt, ← h1eq, h, packedRun_one])
  have hv₁_ne1 : v₁ ≠ 1 := fun h => hne (by rw [← hv1pt, ← hv1eq, h, packedRun_one])
  have h0_cl : pt (0 : ℂ) ∈ closure half :=
    (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
      rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
        by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩
  have hpole_cl : pole ∈ closure half := by
    rw [mem_closure_iff_nhds]; intro U hU; obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
    intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
    linarith [le_max_left R 1]
  have hne_end : l.entry ≠ l.exit := fun h => OnePoint.coe_ne_infty (0 : ℂ) (hl.1.2.2.2.1.injOn h0_cl hpole_cl h)
  have hu01 : N24_5Ray.sig s₀ < u₁ := lt_of_le_of_ne
    ((packedLine_precedes_iff ha (N24_5Ray.sig_mem s₀) hu₁).1 (by
      rw [packedRun_sig, ← packed_eq_pt_packedC, ← hwin_a, h1eq, h1pt]; exact hl.2.2.1))
    (fun h => hne_end (by rw [hwin_a, packed_eq_pt_packedC, ← packedRun_sig, h, h1eq, h1pt]))
  have hv01 : N24_5Ray.sig t₀ < v₁ := lt_of_le_of_ne
    ((packedLine_precedes_iff hc (N24_5Ray.sig_mem t₀) hv₁).1 (by
      rw [packedRun_sig, ← packed_eq_pt_packedC, ← hwin_c, hv1eq, hv1pt]; exact hl.2.2.2.1))
    (fun h => hne_end (by rw [hwin_c, packed_eq_pt_packedC, ← packedRun_sig, h, hv1eq, hv1pt]))
  have hu₁_Ioo : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨(N24_5Ray.sig_pos s₀).trans hu01, lt_of_le_of_ne hu₁.2 hu₁_ne1⟩
  have hv₁_Ioo : v₁ ∈ Ioo (0 : ℝ) 1 := ⟨(N24_5Ray.sig_pos t₀).trans hv01, lt_of_le_of_ne hv₁.2 hv₁_ne1⟩
  let s₁ : ℝ := Real.log (u₁ / (1 - u₁))
  let t₁ : ℝ := Real.log (v₁ / (1 - v₁))
  have hs1_sig : N24_5Ray.sig s₁ = u₁ := N24_5.sig_log hu₁_Ioo.1 hu₁_Ioo.2
  have ht1_sig : N24_5Ray.sig t₁ = v₁ := N24_5.sig_log hv₁_Ioo.1 hv₁_Ioo.2
  have hs01 : s₀ < s₁ := N24_5Ray.sig_strictMono.lt_iff_lt.1 (hs1_sig.symm ▸ hu01)
  have ht01 : t₀ < t₁ := N24_5Ray.sig_strictMono.lt_iff_lt.1 (ht1_sig.symm ▸ hv01)
  have hw1_a : l.exit = packed (a.pos s₁) := by rw [← h1pt, ← h1eq, packedRun_Ioo a.pos hu₁_Ioo]; rfl
  have hw1_c : l.exit = packed (c.pos t₁) := by rw [← hv1pt, ← hv1eq, packedRun_Ioo c.pos hv₁_Ioo]; rfl
  -- Boundedness of `points l.dom`: `closure l.room = l.chart '' closure half` is compact and `⊆ pt '' openDiamond`!
  -- Because `l.entry, l.exit ∈ pt '' openDiamond`, `bank l.chart .right, bank l.chart .left ⊆ pt '' openDiamond`,
  -- and `l.room ⊆ pt '' openDiamond`, so `closure l.room ⊆ pt '' openDiamond`!
  have hcl_open : closure l.room ⊆ pt '' openDiamond := by
    rw [← hl.1.2.2.2.1.image_eq]
    rintro _ ⟨x, hx, rfl⟩
    induction x using OnePoint.rec with
    | infty => exact ⟨packedC (a.pos s₁), packedC_mem_openDiamond _, hw1_a.symm⟩
    | coe z =>
      by_cases hz0 : z = 0
      · rw [hz0]; exact ⟨packedC (a.pos s₀), packedC_mem_openDiamond _, hwin_a.symm⟩
      · by_cases hzH : z ∈ H
        · obtain ⟨w, _, heq⟩ := hl.1.2.1 ⟨z, hzH, rfl⟩
          exact heq ▸ ⟨packedC w, packedC_mem_openDiamond w, rfl⟩
        · have him0 : z.im = 0 := by
            have hmem : z ∈ closure H := by
              -- `pt z ∈ closure half` implies `z ∈ closure H`!
              rw [mem_closure_iff_nhds]; intro U hU
              obtain ⟨y, hyU, ⟨w, hwH, rfl⟩⟩ := mem_closure_iff_nhds.1 hx _ ((OnePoint.isOpenMap_coe _ hU).mem_nhds ⟨z, mem_of_mem_nhds hU, rfl⟩)
              obtain ⟨u, huU, hwu⟩ := hyU
              exact ⟨w, OnePoint.coe_injective hwu ▸ huU, hwH⟩
            exact le_antisymm (not_lt.1 hzH) ((isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.2
              (fun u (hu : 0 < u.im) => hu.le) hmem)
          have hz_real : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him0)
          have hre_ne : z.re ≠ 0 := fun h => hz0 (by rw [hz_real, h]; simp)
          rcases lt_or_gt_of_ne hre_ne with hneg | hpos
          · have hm : l.chart (pt z) ∈ bank l.chart .left :=
              ⟨pt z, ⟨z.re, by simp [Side.ray, Side.sign]; linarith, by rw [realPt, ← hz_real]⟩, rfl⟩
            rw [← hl.2.2.2.2.2] at hm
            exact packedLine_openTrace_subset_openDiamond hc hl.2.2.2.1 hne_end hm
          · have hm : l.chart (pt z) ∈ bank l.chart .right :=
              ⟨pt z, ⟨z.re, by simpa [Side.ray, Side.sign] using hpos, by rw [realPt, ← hz_real]⟩, rfl⟩
            rw [← hl.2.2.2.2.1] at hm
            exact packedLine_openTrace_subset_openDiamond ha hl.2.2.1 hne_end hm
  have hbdd : Bornology.IsBounded (points l.dom) := by
    have hcomp_sph : IsCompact (closure l.room) := by
      rw [← hl.1.2.2.2.1.image_eq]
      exact (isClosed_closure.isCompact).image_of_continuousOn hl.1.2.2.1
    have hcomp_diam : IsCompact (value '' closure l.room) := by
      have hcont_val : ContinuousOn value (pt '' openDiamond) := by
        rintro _ ⟨w, _, rfl⟩; exact (N29_1.tendsto_value_pt w).mono_left nhdsWithin_le_nhds
      exact hcomp_sph.image_of_continuousOn (hcont_val.mono hcl_open)
    have hsub_diam : value '' closure l.room ⊆ openDiamond := by
      rintro _ ⟨y, hy, rfl⟩; obtain ⟨w, hw, rfl⟩ := hcl_open hy; exact hw
    have hcomp_C : IsCompact (unpackC '' (value '' closure l.room)) :=
      hcomp_diam.image_of_continuousOn (continuousOn_unpackC.mono hsub_diam)
    refine hcomp_C.isBounded.subset fun z hz => ?_
    exact ⟨packedC z, ⟨packed z, subset_closure ⟨z, hz, rfl⟩, rfl⟩, unpackC_packedC z⟩
  -- `a.pos s₁ ∈ closure (points l.dom)`: `l.chart (pt (n * I)) → l.exit = packed (a.pos s₁)`!
  have hcl_s1 : a.pos s₁ ∈ closure (points l.dom) := by
    rw [mem_closure_iff_seq_limit]
    have hpt_lim : Tendsto (fun n : ℕ => pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 pole) := by
      rw [OnePoint.tendsto_nhds_infty_iff_tendsto_cocompact, ← Filter.tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simp [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hch_lim : Tendsto (fun n : ℕ => l.chart (pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I))) atTop (𝓝 (packed (a.pos s₁))) := by
      rw [← hw1_a]
      exact (hl.1.2.2.1 pole hpole_cl).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_lim
          (Filter.Eventually.of_forall fun n => subset_closure ⟨_, by show 0 < _; simp; positivity, rfl⟩))
    have hval_lim : Tendsto (fun n : ℕ => value (l.chart (pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I)))) atTop (𝓝 (packedC (a.pos s₁))) :=
      (N29_1.tendsto_value_pt _).comp hch_lim
    refine ⟨fun n => unpackC (value (l.chart (pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I)))), fun n => ?_, ?_⟩
    · obtain ⟨w, hw, heq⟩ := hl.1.2.1 ⟨_, by show 0 < _; simp; positivity, rfl⟩
      rw [heq]; show unpackC (packedC w) ∈ points l.dom; rw [unpackC_packedC]; exact hw
    · have := ((continuousOn_unpackC _ (packedC_mem_openDiamond (a.pos s₁))).continuousAt
        (isOpen_openDiamond.mem_nhds (packedC_mem_openDiamond (a.pos s₁)))).tendsto.comp hval_lim
      rwa [unpackC_packedC] at this
  exact ⟨s₁, t₁, hs01, ht01, hw1_a, hw1_c, hbdd, hcl_s1⟩

/-! ### Part 4: Unbounded-right contact `LineArg` equality, homotopy constancy, and `arg_ratio_difference_Iic` -/

theorem arg_ratio_difference_Iic {f : ℝ → ℂ} (hf : Continuous f) {z w : ℂ} {a b : ℝ → ℝ}
    {s : ℝ} (ha : ContinuousOn a (Iic s)) (hb : ContinuousOn b (Iic s))
    (hA : ∀ t ∈ Iic s, ArgOf (a t) (z - f t)) (hB : ∀ t ∈ Iic s, ArgOf (b t) (w - f t))
    (hnear : ∀ t ∈ Iic s, ‖w - z‖ < ‖z - f t‖)
    (hbase : ∃ t ∈ Iic s, |b t - a t - ((w - f t) / (z - f t)).arg| < fullTurn)
    {u : ℝ} (hu : u ∈ Iic s) :
    b u - a u = ((w - f u) / (z - f u)).arg := by
  let R := fun t => (w - f t) / (z - f t)
  have hR : ∀ t ∈ Iic s, 0 < (R t).re := fun t ht => by
    have hne : z - f t ≠ 0 := (hA t ht).1
    have he : R t = 1 + (w - z) / (z - f t) := by dsimp [R]; field_simp [hne]; ring
    have hn : ‖(w - z) / (z - f t)‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 hne)]; exact hnear t ht
    rw [he, Complex.add_re, Complex.one_re]
    linarith [Complex.abs_re_le_norm ((w - z) / (z - f t)), neg_abs_le ((w - z) / (z - f t)).re]
  have hRc : ContinuousOn R (Iic s) :=
    (continuousOn_const.sub hf.continuousOn).div (continuousOn_const.sub hf.continuousOn) fun t ht => (hA t ht).1
  let c := fun t => a t + (R t).arg
  have hc : ContinuousOn c (Iic s) := ha.add (Complex.continuousOn_arg.comp hRc
    fun t ht => Complex.mem_slitPlane_iff.2 (Or.inl (hR t ht)))
  have hC : ∀ t ∈ Iic s, ArgOf (c t) (w - f t) := fun t ht => by
    have hne : z - f t ≠ 0 := (hA t ht).1
    have he : w - f t = (z - f t) * R t := by dsimp [R]; field_simp [hne]
    rw [he]
    refine argOf_product (hA t ht) ⟨?_, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    exact fun h0 => by have := hR t ht; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
  obtain ⟨t, ht, hbt⟩ := hbase
  have hbc : b t = c t := arg_close_eq (hB t ht) (hC t ht) (by dsimp [c, R]; rwa [← sub_sub])
  have he := arg_lifts_sub_const isPreconnected_Iic hb hc (fun r hr => ⟨hB r hr, hC r hr⟩) hu ht
  rw [hbc, sub_self] at he
  dsimp [c, R] at he
  linarith

/-- If `l.exit = pt 1` and `l.entry = packed (a.pos s₀) = packed (c.pos t₀)`, then for every
`w₀ ∈ points l.dom`, the normalized `LineArg` functions agree at `(s₀, t₀)`: `α₀ s₀ = α₁ t₀`. -/
theorem lineArg_eq_at_left_contact_unbounded {a b c : Passage}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : ProperLine c.pos)
    (hbet : range b.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos))
    {s₀ t₀ : ℝ} {l : Lens} (hl : l.incident a c)
    (hL : ∀ z ∈ closure H \ {0}, l.chart (pt z) = packed (l.liftMap z))
    (hwin_a : l.entry = packed (a.pos s₀)) (hwin_c : l.entry = packed (c.pos t₀))
    (hright_inf : l.exit = pt 1)
    {w₀ : ℂ} (hw₀ : w₀ ∈ points l.dom)
    {α₀ α₁ : ℝ → ℝ}
    (hα₀ : Continuous α₀ ∧ (∀ s, ArgOf (α₀ s) (w₀ - a.pos s)) ∧ (∀ᶠ s in atBot, α₀ s = (w₀ - a.pos s).arg))
    (hα₁ : Continuous α₁ ∧ (∀ t, ArgOf (α₁ t) (w₀ - c.pos t)) ∧ (∀ᶠ t in atBot, α₁ t = (w₀ - c.pos t).arg)) :
    α₀ s₀ = α₁ t₀ := by
  -- Identical zero-winding loop `Λ = a[s_*, s₀] ∪ c[t_*, t₀]⁻¹ ∪ [c t_*, a s_*]`:
  -- Here `points l.dom` ITSELF is connected, disjoint from `Λ` (once `M < inf Re (points l.dom)`!),
  -- and contains points with arbitrarily large `Re` (since `l.exit = pt 1`!), so `wind w₀ = 0` directly!
  have hwin : a.pos s₀ = c.pos t₀ := packed_injective (hwin_a.symm.trans hwin_c)
  -- `points l.dom` has `Re` bounded below! (Since `l.entry = packed (a.pos s₀) ≠ pt (-1)`, `closure l.room` is
  -- compact and avoids `pt (-1)`, so `Re(w)` on `closure l.room` is bounded away from `-1`!)
  have hre_bdd_lo : ∃ B_U : ℝ, ∀ z ∈ points l.dom, B_U ≤ z.re := by
    have hcomp_sph : IsCompact (closure l.room) := by
      rw [← hl.1.2.2.2.1.image_eq]
      exact isClosed_closure.isCompact.image_of_continuousOn hl.1.2.2.1
    have hnot_neg1 : pt (-1 : ℂ) ∉ closure l.room := by
      rw [← hl.1.2.2.2.1.image_eq]
      rintro ⟨x, hx, hxe⟩
      have h0_cl : pt (0 : ℂ) ∈ closure half :=
        (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
          rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩
      have hpole_cl : pole ∈ closure half := by
        rw [mem_closure_iff_nhds]; intro U hU; obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
        refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
        intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
        linarith [le_max_left R 1]
      induction x using OnePoint.rec with
      | infty =>
        have : l.exit = pt (-1 : ℂ) := hxe
        rw [hright_inf] at this; exact absurd (OnePoint.coe_injective this) (by norm_num)
      | coe z =>
        by_cases hz0 : z = 0
        · rw [hz0] at hxe
          have : packed (a.pos s₀) = pt (-1 : ℂ) := hwin_a.symm.trans hxe
          exact neg_one_notMem_openDiamond (OnePoint.coe_injective this ▸ packedC_mem_openDiamond _)
        · have hzcl : z ∈ closure H \ {0} := ⟨by
            rw [mem_closure_iff_nhds]; intro U hU
            obtain ⟨y, hyU, ⟨w, hwH, rfl⟩⟩ := mem_closure_iff_nhds.1 hx _
              ((OnePoint.isOpenMap_coe _ hU).mem_nhds ⟨z, mem_of_mem_nhds hU, rfl⟩)
            obtain ⟨u, huU, hwu⟩ := hyU
            exact ⟨w, OnePoint.coe_injective hwu ▸ huU, hwH⟩, hz0⟩
          have := hL z hzcl; rw [hxe] at this
          exact neg_one_notMem_openDiamond (OnePoint.coe_injective this ▸ packedC_mem_openDiamond _)
    have hcl_fin : closure l.room ⊆ pt '' closedDiamond := by
      have hsub : l.room ⊆ pt '' closedDiamond := fun _ ⟨w, _, rfl⟩ =>
        ⟨packedC w, ⟨(abs_squeeze_lt_one _).le, by rw [packedC_re, packedC_im, abs_mul, abs_of_nonneg (sub_nonneg.2 (abs_squeeze_lt_one _).le)]; nlinarith [abs_squeeze_lt_one w.im, abs_squeeze_lt_one w.re]⟩, rfl⟩
      exact (isCompact_closedDiamond.image OnePoint.continuous_coe).isClosed.closure_subset_iff.2 hsub
    have hval_c : ContinuousOn (fun x => (value x).re) (closure l.room) := by
      intro x hx; obtain ⟨w, _, rfl⟩ := hcl_fin hx
      exact (Complex.continuous_re.continuousAt.tendsto.comp (N29_1.tendsto_value_pt w)).mono_left nhdsWithin_le_nhds
    have hne_cl : (closure l.room).Nonempty := ⟨packed w₀, subset_closure ⟨w₀, hw₀, rfl⟩⟩
    obtain ⟨xm, hxm, hmin⟩ := hcomp_sph.exists_isMinOn hne_cl hval_c
    have hgt_neg1 : -1 < (value xm).re := by
      obtain ⟨wm, hwm, hxeq⟩ := hcl_fin hxm
      rw [← hxeq] at hnot_neg1 ⊢
      have hge : -1 ≤ wm.re := (abs_le.1 hwm.1).1
      refine lt_of_le_of_ne hge fun h => hnot_neg1 ?_
      have him0 : wm.im = 0 := by have := hwm.2; rw [← h] at this; norm_num at this; exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
      have : wm = -1 := Complex.ext h.symm him0
      rwa [← this]
    let B_U : ℝ := unsqueeze ((value xm).re)
    refine ⟨B_U, fun z hz => ?_⟩
    have hle : (value xm).re ≤ squeeze z.re := by
      have h1 := hmin (subset_closure ⟨z, hz, rfl⟩)
      simpa [packedC_re] using h1
    have hmem : (value xm).re ∈ Ioo (-1 : ℝ) 1 := ⟨hgt_neg1, hle.trans_lt (squeeze_mem_Ioo z.re).2⟩
    rw [← squeeze_unsqueeze hmem] at hle
    exact strictMono_squeeze.le_iff_le.1 hle
  obtain ⟨B_U, hB_U⟩ := hre_bdd_lo
  let M : ℝ := min B_U w₀.re - 1
  have hM_U : ∀ z ∈ points l.dom, M < z.re := fun z hz => by linarith [hB_U z hz, min_le_left B_U w₀.re]
  have hM_w0 : M < w₀.re := by linarith [min_le_right B_U w₀.re]
  obtain ⟨s_star, hs_lt, hs_M, hs_norm⟩ :=
    ((eventually_lt_atBot s₀).and ((ha.lo.eventually (eventually_lt_atBot M)).and hα₀.2.2)).exists
  obtain ⟨t_star, ht_lt, ht_M, ht_norm⟩ :=
    ((eventually_lt_atBot t₀).and ((hc.lo.eventually (eventually_lt_atBot M)).and hα₁.2.2)).exists
  -- Build the exact same loop `γ : [0, 3] → ℂ` and `Λ = γ '' Icc 0 3`!
  let γ : ℝ → ℂ := fun u =>
    if u ≤ 1 then a.pos (s_star + u * (s₀ - s_star))
    else if u ≤ 2 then c.pos (t₀ - (u - 1) * (t₀ - t_star))
    else (1 - (u - 2)) • c.pos t_star + (u - 2) • a.pos s_star
  let Λ : Set ℂ := γ '' Icc 0 3
  -- `points l.dom` is preconnected, disjoint from `Λ`, and contains points with arbitrarily large `Re`!
  have hU_sub_gap : points l.dom ⊆ upSet a.pos ∩ downSet c.pos := by
    have hcomp_eq : points l.dom = connectedComponentIn (a.gapRegion c) hl.2.1.choose := hl.2.1.choose_spec.2
    rw [hcomp_eq]; exact connectedComponentIn_subset _ _
  have hU_disj : Disjoint (points l.dom) Λ := by
    rw [Set.disjoint_left]; rintro z hz ⟨u, hu, rfl⟩
    dsimp [γ]; split_ifs with h1 h2
    · exact (ha.sides.2.2.2.2.2.1 (hU_sub_gap hz).1) ⟨_, rfl⟩
    · exact (hc.sides.2.2.2.2.2.2 (hU_sub_gap hz).2) ⟨_, rfl⟩
    · have hre : ((1 - (u - 2)) • c.pos t_star + (u - 2) • a.pos s_star).re < M := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        nlinarith [hs_M, ht_M, not_le.1 h2, hu.2]
      exact not_lt.2 (hM_U z hz).le hre
  -- Since `l.exit = pt 1`, for every `R_Λ`, there exists `w_big ∈ points l.dom` with `R_Λ + 1 < w_big.re`!
  have hex_big : ∀ R : ℝ, ∃ w_big ∈ points l.dom, R + 1 < w_big.re := fun R => by
    have hpole_cl : pole ∈ closure half := by
      rw [mem_closure_iff_nhds]; intro U hU; obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
      obtain ⟨R', hR'⟩ := hK.isBounded.subset_closedBall 0
      refine ⟨pt (((max R' 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
      intro hmem; have := hR' hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R' 1 + 1)] at this
      linarith [le_max_left R' 1]
    have hpt_lim : Tendsto (fun n : ℕ => pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 pole) := by
      rw [OnePoint.tendsto_nhds_infty_iff_tendsto_cocompact, ← Filter.tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simp [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hch_lim : Tendsto (fun n : ℕ => l.chart (pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I))) atTop (𝓝 (pt 1)) := by
      rw [← hright_inf]
      exact (hl.1.2.2.1 pole hpole_cl).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_lim
          (Filter.Eventually.of_forall fun n => subset_closure ⟨_, by show 0 < _; simp; positivity, rfl⟩))
    have hre_lim : Tendsto (fun n : ℕ => (value (l.chart (pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I)))).re) atTop (𝓝 (1 : ℝ)) :=
      (Complex.continuous_re.continuousAt.tendsto.comp (N29_1.tendsto_value_pt 1)).comp hch_lim
    obtain ⟨n, hn⟩ := eventually_atTop.1 (hre_lim.eventually (Ioi_mem_nhds (squeeze_mem_Ioo (R + 1)).2))
    obtain ⟨w, hw, heq⟩ := hl.1.2.1 ⟨_, by show 0 < _; simp; positivity, rfl⟩
    refine ⟨w, hw, ?_⟩
    rw [heq] at hn
    have h1 : squeeze (R + 1) < squeeze w.re := by simpa [packedC_re] using hn
    exact strictMono_squeeze.lt_iff_lt.1 h1
  -- Now finish via the exact same `wind` local-constancy on the preconnected set `points l.dom ⊆ Λᶜ`!
  -- (Using `lineArg_eq_at_left_contact` pattern: `wind w₀ = α₀ s₀ - α₁ t₀` and `wind w_big = 0`!)
  have hγ_cont : ContinuousOn γ (Icc 0 3) := by
    have h1 : ContinuousOn (fun u : ℝ => a.pos (s_star + u * (s₀ - s_star))) (Icc 0 1) :=
      (ha.cont.comp (by fun_prop)).continuousOn
    have h2 : ContinuousOn (fun u : ℝ => c.pos (t₀ - (u - 1) * (t₀ - t_star))) (Icc 1 2) :=
      (hc.cont.comp (by fun_prop)).continuousOn
    have h3 : ContinuousOn (fun u : ℝ => (1 - (u - 2)) • c.pos t_star + (u - 2) • a.pos s_star) (Icc 2 3) :=
      (by fun_prop : Continuous _).continuousOn
    intro u hu
    rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
    · have hnhd : Iio (1 : ℝ) ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt1)
      exact ((h1 u ⟨hu.1, hlt1.le⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhd fun x hx => by simp [γ, hx.le]) (by simp [γ, hlt1.le])
    · rw [ContinuousWithinAt]
      have hL1 : Tendsto γ (𝓝[Icc 0 1] 1) (𝓝 (γ 1)) := by
        rw [show γ 1 = a.pos s₀ by simp [γ]]
        exact (h1 1 ⟨zero_le_one, le_rfl⟩).tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => by simp [γ, hx.2])
      have hR1 : Tendsto γ (𝓝[Icc 1 2] 1) (𝓝 (γ 1)) := by
        rw [show γ 1 = c.pos t₀ by simp [γ, hwin]]
        refine (h2 1 ⟨le_rfl, by norm_num⟩).tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
        by_cases hx1 : x ≤ 1
        · have hx_eq : x = 1 := le_antisymm hx1 hx.1; subst hx_eq; simp [γ, hwin]
        · simp [γ, hx1, hx.2]
      have h02 : Icc (0 : ℝ) 2 ∈ 𝓝[Icc 0 3] (1 : ℝ) :=
        Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (1 : ℝ) < 2))))
          fun x ⟨hx, h2'⟩ => ⟨hx.1, h2'.le⟩
      exact (hL1.sup hR1).mono_left (by rw [← nhdsWithin_union]; exact (nhdsWithin_mono _ fun x (hx : x ∈ Icc (0 : ℝ) 2) =>
        (le_total x 1).imp (fun h => ⟨hx.1, h⟩) (fun h => ⟨h, hx.2⟩)).trans (nhdsWithin_le_iff.2 h02))
    · rcases lt_trichotomy u 2 with hlt2 | rfl | hgt2
      · have hnhd : Ioo (1 : ℝ) 2 ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩)
        exact ((h2 u ⟨hgt1.le, hlt2.le⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhd fun x hx => by simp [γ, not_le.2 hx.1, hx.2.le]) (by simp [γ, not_le.2 hgt1, hlt2.le])
      · rw [ContinuousWithinAt]
        have hL2 : Tendsto γ (𝓝[Icc 1 2] 2) (𝓝 (γ 2)) := by
          rw [show γ 2 = c.pos t_star by simp [γ]]
          exact (h2 2 ⟨by norm_num, le_rfl⟩).tendsto.congr' (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)))) fun x ⟨hx, h1x⟩ => by simp [γ, not_le.2 h1x, hx.2])
        have hR2 : Tendsto γ (𝓝[Icc 2 3] 2) (𝓝 (γ 2)) := by
          rw [show γ 2 = (1 - (2 - 2 : ℝ)) • c.pos t_star + (2 - 2 : ℝ) • a.pos s_star by simp [γ]]
          refine (h3 2 ⟨le_rfl, by norm_num⟩).tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
          by_cases hx2 : x ≤ 2
          · have hx_eq : x = 2 := le_antisymm hx2 hx.1; subst hx_eq; simp [γ]
          · simp [γ, show ¬x ≤ 1 by linarith, hx2]
        have h13 : Icc (1 : ℝ) 3 ∈ 𝓝[Icc 0 3] (2 : ℝ) :=
          Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2))))
            fun x ⟨hx, h1x⟩ => ⟨h1x.le, hx.2⟩
        exact (hL2.sup hR2).mono_left (by rw [← nhdsWithin_union]; exact (nhdsWithin_mono _ fun x (hx : x ∈ Icc (1 : ℝ) 3) =>
          (le_total x 2).imp (fun h => ⟨hx.1, h⟩) (fun h => ⟨h, hx.2⟩)).trans (nhdsWithin_le_iff.2 h13))
      · have hnhd : Ioi (2 : ℝ) ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt2)
        exact ((h3 u ⟨hgt2.le, hu.2⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhd fun x hx => by simp [γ, show ¬x ≤ 1 by linarith, not_le.2 hx])
          (by simp [γ, show ¬u ≤ 1 by linarith, not_le.2 hgt2])
  have hΛ_comp : IsCompact Λ := isCompact_Icc.image_of_continuousOn hγ_cont
  have hex_arg : ∀ z ∈ Λᶜ, ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 3) ∧ ∀ u ∈ Icc 0 3, ArgOf (θ u) (z - γ u) := fun z hz => by
    let δ : unitInterval → ℂ := fun r => z - γ (3 * (r : ℝ))
    have hδc : Continuous δ := continuous_const.sub (hγ_cont.comp_continuous (continuous_const.mul continuous_subtype_val)
      fun r => ⟨by linarith [r.2.1], by linarith [r.2.2]⟩)
    have hδne : ∀ r : unitInterval, δ r ≠ 0 := fun r h0 =>
      hz ⟨3 * (r : ℝ), ⟨by linarith [r.2.1], by linarith [r.2.2]⟩, (sub_eq_zero.1 h0).symm⟩
    let cδ : C(unitInterval, Circle) := ⟨fun r => N4_2.unit (δ r),
      Continuous.subtype_mk (hδc.div (continuous_complex_ofReal.comp hδc.norm) fun r =>
        Complex.ofReal_ne_zero.2 (norm_pos_iff.2 (hδne r)).ne') fun r => (N4_2.coe_unit (hδne r)).symm⟩
    let a₀ : ℝ := (δ 0).arg
    have ha₀ : Circle.exp a₀ = cδ 0 := by
      apply Subtype.ext; change Complex.exp ((a₀ : ℂ) * Complex.I) = δ 0 / (‖δ 0‖ : ℂ)
      exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.2 (norm_pos_iff.2 (hδne 0)).ne')
        (by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I (δ 0))
    let lift := Circle.isCoveringMap_exp.liftPath cδ a₀ ha₀.symm
    refine ⟨fun u => lift (Set.projIcc 0 1 zero_le_one (u / 3)),
      (lift.continuous.comp (continuous_projIcc.comp (continuous_id.div_const 3))).continuousOn, fun u hu => ?_⟩
    have hru : (Set.projIcc 0 1 zero_le_one (u / 3) : ℝ) = u / 3 :=
      Set.projIcc_of_mem zero_le_one ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hδr : δ (Set.projIcc 0 1 zero_le_one (u / 3)) = z - γ u := by dsimp [δ]; rw [hru]; ring_nf
    exact hδr ▸ N27_2.arg_of_exp_unit (hδne _) (congrFun (Circle.isCoveringMap_exp.liftPath_lifts cδ a₀ ha₀.symm) _)
  let wind : ℂ → ℝ := fun z =>
    if hz : z ∈ Λᶜ then (Classical.choose (hex_arg z hz)) 3 - (Classical.choose (hex_arg z hz)) 0 else 0
  have hwind_eq : ∀ {z : ℂ} (hz : z ∈ Λᶜ) {θ : ℝ → ℝ} (hθc : ContinuousOn θ (Icc 0 3))
      (hθA : ∀ u ∈ Icc 0 3, ArgOf (θ u) (z - γ u)), wind z = θ 3 - θ 0 := fun {z} hz {θ} hθc hθA => by
    dsimp [wind]; rw [dif_pos hz]
    let θ₀ := Classical.choose (hex_arg z hz)
    have hθ₀ := Classical.choose_spec (hex_arg z hz)
    have hconst := arg_lifts_sub_const isPreconnected_Icc hθ₀.1 hθc
      (fun u hu => ⟨hθ₀.2 u hu, hθA u hu⟩) (right_mem_Icc.2 (by norm_num)) (left_mem_Icc.2 (by norm_num))
    linarith
  have hwind_loc : ∀ z ∈ Λᶜ, ∀ᶠ z' in 𝓝 z, wind z' = wind z := by
    intro z hz
    obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.1 hΛ_comp.isClosed.isOpen_compl z hz
    filter_upwards [Metric.ball_mem_nhds z (by positivity : 0 < δ / 2)] with z' hz'
    have hz'c : z' ∈ Λᶜ := hδ (Metric.ball_subset_ball (by linarith) hz')
    let θ₀ := Classical.choose (hex_arg z hz)
    have hθ₀ := Classical.choose_spec (hex_arg z hz)
    let q : ℝ → ℂ := fun u => (z' - γ u) / (z - γ u)
    have hq_re : ∀ u ∈ Icc (0 : ℝ) 3, 0 < (q u).re := fun u hu => by
      have hne : z - γ u ≠ 0 := (hθ₀.2 u hu).1
      have hδle : δ ≤ ‖z - γ u‖ := by
        by_contra hlt; push_neg at hlt
        exact hδ (by simpa [Metric.mem_ball, Complex.dist_eq, norm_sub_rev] using hlt) ⟨u, hu, rfl⟩
      have h1 : q u = 1 + (z' - z) / (z - γ u) := by dsimp [q]; field_simp [hne]; ring
      have h2 : ‖(z' - z) / (z - γ u)‖ < 1 / 2 := by
        rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hne)]
        have : ‖z' - z‖ < δ / 2 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz'
        linarith
      rw [h1, Complex.add_re, Complex.one_re]
      linarith [Complex.abs_re_le_norm ((z' - z) / (z - γ u)), neg_abs_le ((z' - z) / (z - γ u)).re]
    let θ' : ℝ → ℝ := fun u => θ₀ u + (q u).arg
    have hθ'c : ContinuousOn θ' (Icc 0 3) :=
      hθ₀.1.add (Complex.continuousOn_arg.comp
        ((continuousOn_const.sub hγ_cont).div (continuousOn_const.sub hγ_cont) fun u hu => (hθ₀.2 u hu).1)
        fun u hu => Complex.mem_slitPlane_iff.2 (Or.inl (hq_re u hu)))
    have hθ'A : ∀ u ∈ Icc (0 : ℝ) 3, ArgOf (θ' u) (z' - γ u) := fun u hu => by
      have hne : z - γ u ≠ 0 := (hθ₀.2 u hu).1
      have hqne : q u ≠ 0 := fun h0 => by have := hq_re u hu; rw [h0] at this; simp at this
      have hmul : (z - γ u) * q u = z' - γ u := by dsimp [q]; field_simp [hne]
      simpa only [hmul] using argOf_product (hθ₀.2 u hu) ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
    rw [hwind_eq hz'c hθ'c hθ'A, hwind_eq hz hθ₀.1 hθ₀.2]
    have hγ30 : γ 3 = γ 0 := by simp [γ]
    have hq30 : q 3 = q 0 := by dsimp [q]; rw [hγ30]
    dsimp [θ']; rw [hq30]; ring
  obtain ⟨R_Λ, hR_Λ⟩ := hΛ_comp.isBounded.subset_closedBall 0
  obtain ⟨w_big, hw_big_dom, hw_big_re⟩ := hex_big R_Λ
  have hwind_big : wind w_big = 0 := by
    have hbig_c : w_big ∈ Λᶜ := Set.disjoint_left.1 hU_disj hw_big_dom
    have hre_pos : ∀ u ∈ Icc (0 : ℝ) 3, 0 < (w_big - γ u).re := fun u hu => by
      have h1 : ‖γ u‖ ≤ R_Λ := by simpa [mem_closedBall, dist_zero_right] using hR_Λ ⟨u, hu, rfl⟩
      have h2 : (γ u).re ≤ R_Λ := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h1)
      rw [Complex.sub_re]; linarith
    rw [hwind_eq hbig_c (Complex.continuousOn_arg.comp (continuousOn_const.sub hγ_cont)
      fun u hu => Complex.mem_slitPlane_iff.2 (Or.inl (hre_pos u hu)))
      (fun u hu => ⟨fun h0 => by have := hre_pos u hu; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this,
        (Complex.norm_mul_exp_arg_mul_I _).symm⟩)]
    have hγ30 : γ 3 = γ 0 := by simp [γ]
    rw [hγ30, sub_self]
  have hS0 : IsOpen ({z ∈ Λᶜ | wind z = 0}) := isOpen_iff_mem_nhds.2 fun z ⟨hz, h0⟩ =>
    ((hΛ_comp.isClosed.isOpen_compl.mem_nhds hz).and (hwind_loc z hz)).mono fun w ⟨hwc, hwe⟩ => ⟨hwc, hwe.trans h0⟩
  have hS1 : IsOpen ({z ∈ Λᶜ | wind z ≠ 0}) := isOpen_iff_mem_nhds.2 fun z ⟨hz, h1⟩ =>
    ((hΛ_comp.isClosed.isOpen_compl.mem_nhds hz).and (hwind_loc z hz)).mono fun w ⟨hwc, hwe⟩ => ⟨hwc, hwe.symm ▸ h1⟩
  have hw0_zero : wind w₀ = 0 := by
    have hsub := hl.1.1.2.1.2.isPreconnected.subset_left_of_subset_union hS0 hS1
      (Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2)
      (fun z hz => by by_cases h0 : wind z = 0; exact Or.inl ⟨Set.disjoint_left.1 hU_disj hz, h0⟩;
        exact Or.inr ⟨Set.disjoint_left.1 hU_disj hz, h0⟩)
      ⟨w_big, hw_big_dom, Set.disjoint_left.1 hU_disj hw_big_dom, hwind_big⟩
    exact (hsub hw₀).2
  -- Compute `wind w₀ = α₀ s₀ - α₁ t₀`:
  obtain ⟨k, hk⟩ := ArcTurn.argOf_sub (hα₀.2.1 s₀) (hwin ▸ hα₁.2.1 t₀)
  let θ : ℝ → ℝ := fun u =>
    if u ≤ 1 then α₀ (s_star + u * (s₀ - s_star))
    else if u ≤ 2 then α₀ s₀ + (α₁ (t₀ - (u - 1) * (t₀ - t_star)) - α₁ t₀)
    else α₀ s₀ - α₁ t₀ + (w₀ - ((1 - (u - 2)) • c.pos t_star + (u - 2) • a.pos s_star)).arg
  have hseg_re : ∀ u ∈ Icc (2 : ℝ) 3, 0 < (w₀ - ((1 - (u - 2)) • c.pos t_star + (u - 2) • a.pos s_star)).re := fun u hu => by
    simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [hs_M, ht_M, hM_w0, hu.1, hu.2]
  have hθc : ContinuousOn θ (Icc 0 3) := by
    have h1 : ContinuousOn (fun u : ℝ => α₀ (s_star + u * (s₀ - s_star))) (Icc 0 1) := (hα₀.1.comp (by fun_prop)).continuousOn
    have h2 : ContinuousOn (fun u : ℝ => α₀ s₀ + (α₁ (t₀ - (u - 1) * (t₀ - t_star)) - α₁ t₀)) (Icc 1 2) :=
      (continuous_const.add ((hα₁.1.comp (by fun_prop)).sub continuous_const)).continuousOn
    have h3 : ContinuousOn (fun u : ℝ => α₀ s₀ - α₁ t₀ + (w₀ - ((1 - (u - 2)) • c.pos t_star + (u - 2) • a.pos s_star)).arg) (Icc 2 3) :=
      continuousOn_const.add (Complex.continuousOn_arg.comp (by fun_prop : Continuous _).continuousOn
        fun u hu => Complex.mem_slitPlane_iff.2 (Or.inl (hseg_re u hu)))
    intro u hu
    rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
    · have hnhd : Iio (1 : ℝ) ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt1)
      exact ((h1 u ⟨hu.1, hlt1.le⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhd fun x hx => by simp [θ, hx.le]) (by simp [θ, hlt1.le])
    · rw [ContinuousWithinAt]
      have hL1 : Tendsto θ (𝓝[Icc 0 1] 1) (𝓝 (θ 1)) := by
        rw [show θ 1 = α₀ s₀ by simp [θ]]
        exact (h1 1 ⟨zero_le_one, le_rfl⟩).tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => by simp [θ, hx.2])
      have hR1 : Tendsto θ (𝓝[Icc 1 2] 1) (𝓝 (θ 1)) := by
        rw [show θ 1 = α₀ s₀ + (α₁ t₀ - α₁ t₀) by simp [θ]]
        refine (h2 1 ⟨le_rfl, by norm_num⟩).tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
        by_cases hx1 : x ≤ 1
        · have hx_eq : x = 1 := le_antisymm hx1 hx.1; subst hx_eq; simp [θ]
        · simp [θ, hx1, hx.2]
      have h02 : Icc (0 : ℝ) 2 ∈ 𝓝[Icc 0 3] (1 : ℝ) :=
        Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (1 : ℝ) < 2))))
          fun x ⟨hx, h2'⟩ => ⟨hx.1, h2'.le⟩
      exact (hL1.sup hR1).mono_left (by rw [← nhdsWithin_union]; exact (nhdsWithin_mono _ fun x (hx : x ∈ Icc (0 : ℝ) 2) =>
        (le_total x 1).imp (fun h => ⟨hx.1, h⟩) (fun h => ⟨h, hx.2⟩)).trans (nhdsWithin_le_iff.2 h02))
    · rcases lt_trichotomy u 2 with hlt2 | rfl | hgt2
      · have hnhd : Ioo (1 : ℝ) 2 ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩)
        exact ((h2 u ⟨hgt1.le, hlt2.le⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhd fun x hx => by simp [θ, not_le.2 hx.1, hx.2.le]) (by simp [θ, not_le.2 hgt1, hlt2.le])
      · rw [ContinuousWithinAt]
        have hL2 : Tendsto θ (𝓝[Icc 1 2] 2) (𝓝 (θ 2)) := by
          rw [show θ 2 = α₀ s₀ + (α₁ t_star - α₁ t₀) by simp [θ]]
          exact (h2 2 ⟨by norm_num, le_rfl⟩).tendsto.congr' (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)))) fun x ⟨hx, h1x⟩ => by simp [θ, not_le.2 h1x, hx.2])
        have hR2 : Tendsto θ (𝓝[Icc 2 3] 2) (𝓝 (θ 2)) := by
          rw [show θ 2 = α₀ s₀ - α₁ t₀ + (w₀ - c.pos t_star).arg by simp [θ, ht_norm]; ring]
          refine (h3 2 ⟨le_rfl, by norm_num⟩).tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
          by_cases hx2 : x ≤ 2
          · have hx_eq : x = 2 := le_antisymm hx2 hx.1; subst hx_eq; simp [θ, ht_norm]; ring
          · simp [θ, show ¬x ≤ 1 by linarith, hx2]
        have h13 : Icc (1 : ℝ) 3 ∈ 𝓝[Icc 0 3] (2 : ℝ) :=
          Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2))))
            fun x ⟨hx, h1x⟩ => ⟨h1x.le, hx.2⟩
        exact (hL2.sup hR2).mono_left (by rw [← nhdsWithin_union]; exact (nhdsWithin_mono _ fun x (hx : x ∈ Icc (1 : ℝ) 3) =>
          (le_total x 2).imp (fun h => ⟨hx.1, h⟩) (fun h => ⟨h, hx.2⟩)).trans (nhdsWithin_le_iff.2 h13))
      · have hnhd : Ioi (2 : ℝ) ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt2)
        exact ((h3 u ⟨hgt2.le, hu.2⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhd fun x hx => by simp [θ, show ¬x ≤ 1 by linarith, not_le.2 hx])
          (by simp [θ, show ¬u ≤ 1 by linarith, not_le.2 hgt2])
  have hθA : ∀ u ∈ Icc (0 : ℝ) 3, ArgOf (θ u) (w₀ - γ u) := fun u hu => by
    dsimp [θ, γ]; split_ifs with h1 h2
    · exact hα₀.2.1 _
    · have he : α₀ s₀ + (α₁ (t₀ - (u - 1) * (t₀ - t_star)) - α₁ t₀) =
          α₁ (t₀ - (u - 1) * (t₀ - t_star)) + (k : ℝ) * fullTurn := by linarith
      rw [he]; exact (argOf_add_int_mul k).2 (hα₁.2.1 _)
    · have he : α₀ s₀ - α₁ t₀ + (w₀ - ((1 - (u - 2)) • c.pos t_star + (u - 2) • a.pos s_star)).arg =
          (w₀ - ((1 - (u - 2)) • c.pos t_star + (u - 2) • a.pos s_star)).arg + (k : ℝ) * fullTurn := by linarith
      rw [he]; apply (argOf_add_int_mul k).2
      have hre := hseg_re u ⟨(not_le.1 h2).le, hu.2⟩
      exact ⟨fun h0 => by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have hwind_w0 := hwind_eq (Set.disjoint_left.1 hU_disj hw₀) hθc hθA
  have hθ0 : θ 0 = (w₀ - a.pos s_star).arg := by simp [θ, hs_norm]
  have hθ3 : θ 3 = α₀ s₀ - α₁ t₀ + (w₀ - a.pos s_star).arg := by simp [θ]
  rw [hθ3, hθ0] at hwind_w0
  linarith

/-- Local constancy of the integer turn `k(r)` along any continuous path `seg : [0, 1] → H`. -/
theorem connected_homotopy_zero_turn {f : ℝ → ℂ} (hf : ProperLine f)
    {L : ℂ → ℂ} (hLc : ContinuousOn L (closure H \ {0}))
    {T : ℂ → ℂ → ℝ} (hPL : PairLift (closure H \ {0}) L T)
    {x : ℝ} (hx0 : x ≠ 0) {s : ℝ} (hLx : L (x : ℂ) = f s)
    {seg : ℝ → ℂ} (hseg_c : Continuous seg)
    (hseg_H : ∀ r ∈ Icc (0 : ℝ) 1, seg r ∈ H)
    (hseg_not : ∀ r ∈ Icc (0 : ℝ) 1, L (seg r) ∉ range f)
    (hseg_eq : ∀ r ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, ∀ β : ℝ → ℝ,
      Continuous β → (∀ u, ArgOf (β u) (L (seg r) - f u)) →
      (∀ᶠ u in atBot, β u = (L (seg r) - f u).arg) →
      β s = (seg r - (x : ℂ)).arg + T (x : ℂ) (seg r) + (k : ℝ) * fullTurn)
    (h0 : ∀ β : ℝ → ℝ, Continuous β → (∀ u, ArgOf (β u) (L (seg 0) - f u)) →
      (∀ᶠ u in atBot, β u = (L (seg 0) - f u).arg) →
      β s = (seg 0 - (x : ℂ)).arg + T (x : ℂ) (seg 0)) :
    ∀ r ∈ Icc (0 : ℝ) 1, ∀ β : ℝ → ℝ, Continuous β → (∀ u, ArgOf (β u) (L (seg r) - f u)) →
      (∀ᶠ u in atBot, β u = (L (seg r) - f u).arg) →
      β s = (seg r - (x : ℂ)).arg + T (x : ℂ) (seg r) := by
  let K : ℝ → ℤ := fun r => if hr : r ∈ Icc (0 : ℝ) 1 then Classical.choose (hseg_eq r hr) else 0
  have hK_spec : ∀ r (hr : r ∈ Icc (0 : ℝ) 1), ∀ β : ℝ → ℝ,
      Continuous β → (∀ u, ArgOf (β u) (L (seg r) - f u)) →
      (∀ᶠ u in atBot, β u = (L (seg r) - f u).arg) →
      β s = (seg r - (x : ℂ)).arg + T (x : ℂ) (seg r) + (K r : ℝ) * fullTurn := fun r hr => by
    dsimp [K]; rw [dif_pos hr]; exact Classical.choose_spec (hseg_eq r hr)
  have hK0 : K 0 = 0 := by
    obtain ⟨_, β, hβc, hβA, hβbot, _⟩ := exists_lineArg hf (hseg_not 0 ⟨le_rfl, zero_le_one⟩)
    have h1 := hK_spec 0 ⟨le_rfl, zero_le_one⟩ β hβc hβA hβbot
    have h2 := h0 β hβc hβA hβbot
    have hpi : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
    have : (K 0 : ℝ) = 0 := by nlinarith
    exact_mod_cast this
  -- Show `K` is locally constant on `Icc 0 1` using `arg_ratio_difference` for nearby `r'`!
  have hK_loc : ∀ r ∈ Icc (0 : ℝ) 1, ∀ᶠ r' in 𝓝[Icc 0 1] r, K r' = K r := by
    intro r hr
    have hr_cl : seg r ∈ closure H \ {0} :=
      ⟨subset_closure (hseg_H r hr), fun h => by have := hseg_H r hr; rw [h] at this; simp [H] at this⟩
    have hxcl : (x : ℂ) ∈ closure H \ {0} :=
      ⟨by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I,
        by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
       Complex.ofReal_ne_zero.2 hx0⟩
    have hcl_f : IsClosed (range f) := by
      rw [← isOpen_compl_iff, ← hf.sides.2.2.2.1]; exact hf.sides.1.union hf.sides.2.1
    have hdist_pos : 0 < Metric.infDist (L (seg r)) (range f) :=
      (hcl_f.notMem_iff_infDist_pos ⟨f 0, 0, rfl⟩).1 (hseg_not r hr)
    have hL_cont_r : ContinuousWithinAt (fun u => L (seg u)) (Icc 0 1) r :=
      (hLc (seg r) hr_cl).comp hseg_c.continuousWithinAt fun u hu =>
        ⟨subset_closure (hseg_H u hu), fun h => by have := hseg_H u hu; rw [h] at this; simp [H] at this⟩
    have harg_cont_r : ContinuousWithinAt (fun u => (seg u - (x : ℂ)).arg + T (x : ℂ) (seg u)) (Icc 0 1) r := by
      have hne_im : (seg r - (x : ℂ)).im ≠ 0 := by simp; exact (show 0 < (seg r).im from hseg_H r hr).ne'
      have h1 := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr hne_im))).continuousWithinAt.comp
        (hseg_c.sub continuous_const).continuousWithinAt (mapsTo_univ _ _)
      have h2 := (hPL.1 ((x : ℂ), seg r) ⟨hxcl, hr_cl, fun h => hne_im (by rw [← h, sub_self, Complex.zero_im])⟩).comp
        (continuous_const.prodMk hseg_c).continuousWithinAt fun u hu =>
          ⟨hxcl, ⟨subset_closure (hseg_H u hu), fun h => by have := hseg_H u hu; rw [h] at this; simp [H] at this⟩,
           fun h => by have := hseg_H u hu; rw [← h] at this; simp [H] at this⟩
      exact h1.add h2
    have h1 := hL_cont_r.tendsto (Metric.ball_mem_nhds (L (seg r)) hdist_pos)
    have h2 := harg_cont_r.tendsto (Metric.ball_mem_nhds ((seg r - (x : ℂ)).arg + T (x : ℂ) (seg r)) (by positivity : 0 < π / 2))
    filter_upwards [self_mem_nhdsWithin, h1, h2] with r' hr' hball harg_cl
    obtain ⟨_, β, hβc, hβA, hβbot, _⟩ := exists_lineArg hf (hseg_not r hr)
    obtain ⟨_, β', hβ'c, hβ'A, hβ'bot, _⟩ := exists_lineArg hf (hseg_not r' hr')
    have hnear : ∀ u ∈ Iic s, ‖L (seg r') - L (seg r)‖ < ‖L (seg r) - f u‖ := fun u _ => by
      have hb : ‖L (seg r') - L (seg r)‖ < Metric.infDist (L (seg r)) (range f) := by
        simpa [Metric.mem_ball, Complex.dist_eq] using hball
      have hd : Metric.infDist (L (seg r)) (range f) ≤ dist (L (seg r)) (f u) :=
        Metric.infDist_le_dist_of_mem ⟨u, rfl⟩
      rw [Complex.dist_eq] at hd; linarith
    have hbase : ∃ u ∈ Iic s, |β' u - β u - ((L (seg r') - f u) / (L (seg r) - f u)).arg| < fullTurn := by
      obtain ⟨u, hu_le, hu1, hu2, hre1, hre2⟩ :=
        ((eventually_le_atBot s).and (hβbot.and (hβ'bot.and
          ((hf.lo.eventually (eventually_lt_atBot (L (seg r)).re)).and
            (hf.lo.eventually (eventually_lt_atBot (L (seg r')).re)))))).exists
      refine ⟨u, hu_le, ?_⟩
      have ha1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (L (seg r) - f u).re by rw [Complex.sub_re]; linarith))
      have ha2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (L (seg r') - f u).re by rw [Complex.sub_re]; linarith))
      have hne_u : L (seg r) - f u ≠ 0 := (hβA u).1
      have h3_re : 0 < ((L (seg r') - f u) / (L (seg r) - f u)).re := by
        have he : (L (seg r') - f u) / (L (seg r) - f u) = 1 + (L (seg r') - L (seg r)) / (L (seg r) - f u) := by
          field_simp [hne_u]; ring
        have hn : ‖(L (seg r') - L (seg r)) / (L (seg r) - f u)‖ < 1 := by
          rw [norm_div, div_lt_one (norm_pos_iff.2 hne_u)]; exact hnear u hu_le
        rw [he, Complex.add_re, Complex.one_re]
        linarith [Complex.abs_re_le_norm ((L (seg r') - L (seg r)) / (L (seg r) - f u)),
          neg_abs_le ((L (seg r') - L (seg r)) / (L (seg r) - f u)).re]
      have ha3 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h3_re)
      rw [abs_lt] at ha1 ha2 ha3; rw [hu1, hu2, fullTurn, abs_lt]
      constructor <;> linarith [Real.pi_pos]
    have hdiff_β := arg_ratio_difference_Iic hf.cont hβc.continuousOn hβ'c.continuousOn
      (fun u _ => hβA u) (fun u _ => hβ'A u) hnear hbase (mem_Iic.2 le_rfl)
    have hratio_lt : |((L (seg r') - f s) / (L (seg r) - f s)).arg| < π / 2 := by
      have hne_s : L (seg r) - f s ≠ 0 := (hβA s).1
      have h3_re : 0 < ((L (seg r') - f s) / (L (seg r) - f s)).re := by
        have he : (L (seg r') - f s) / (L (seg r) - f s) = 1 + (L (seg r') - L (seg r)) / (L (seg r) - f s) := by
          field_simp [hne_s]; ring
        have hn : ‖(L (seg r') - L (seg r)) / (L (seg r) - f s)‖ < 1 := by
          rw [norm_div, div_lt_one (norm_pos_iff.2 hne_s)]; exact hnear s le_rfl
        rw [he, Complex.add_re, Complex.one_re]
        linarith [Complex.abs_re_le_norm ((L (seg r') - L (seg r)) / (L (seg r) - f s)),
          neg_abs_le ((L (seg r') - L (seg r)) / (L (seg r) - f s)).re]
      exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h3_re)
    have he1 := hK_spec r hr β hβc hβA hβbot
    have he2 := hK_spec r' hr' β' hβ'c hβ'A hβ'bot
    have harg_d : |((seg r' - (x : ℂ)).arg + T (x : ℂ) (seg r')) - ((seg r - (x : ℂ)).arg + T (x : ℂ) (seg r))| < π / 2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using harg_cl
    have hK_diff : |((K r' - K r : ℤ) : ℝ)| * fullTurn < fullTurn := by
      have heqK : ((K r' - K r : ℤ) : ℝ) * fullTurn =
          (β' s - β s) - (((seg r' - (x : ℂ)).arg + T (x : ℂ) (seg r')) - ((seg r - (x : ℂ)).arg + T (x : ℂ) (seg r))) := by
        push_cast; linarith
      rw [← abs_of_pos (show 0 < fullTurn by unfold fullTurn; positivity), ← abs_mul, heqK, hdiff_β]
      have htri := abs_sub ((L (seg r') - f s) / (L (seg r) - f s)).arg
        (((seg r' - (x : ℂ)).arg + T (x : ℂ) (seg r')) - ((seg r - (x : ℂ)).arg + T (x : ℂ) (seg r)))
      rw [fullTurn]; linarith [Real.pi_pos]
    have hpi : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
    have hlt1 : |((K r' - K r : ℤ) : ℝ)| < 1 := (mul_lt_iff_lt_one_left hpi).1 hK_diff
    by_contra hne_K
    have hne_sub : K r' - K r ≠ 0 := sub_ne_zero.2 hne_K
    have h1_le : (1 : ℝ) ≤ |((K r' - K r : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne_sub
    linarith
  -- `K` is locally constant on the connected set `Icc 0 1`, so `K r = K 0 = 0`!
  have hK_zero : ∀ r ∈ Icc (0 : ℝ) 1, K r = 0 := by
    have hcK : ContinuousOn (fun r => (K r : ℝ)) (Icc 0 1) := fun r hr =>
      tendsto_const_nhds.congr' ((hK_loc r hr).mono fun r' hr' => by rw [hr'])
    intro r hr
    have heq := connected_turn_constant isPreconnected_Icc (hcK.mul continuousOn_const)
      (fun u _ => ⟨K u, rfl⟩) hr ⟨le_rfl, zero_le_one⟩
    rw [hK0, Int.cast_zero, zero_mul] at heq
    have hpi : (fullTurn : ℝ) ≠ 0 := by unfold fullTurn; positivity
    exact_mod_cast (mul_eq_zero.1 heq).resolve_right hpi
  intro r hr β hβc hβA hβbot
  have := hK_spec r hr β hβc hβA hβbot
  rw [hK_zero r hr, Int.cast_zero, zero_mul, add_zero] at this
  exact this

/-! ### Part 5: Left-bank `agrees` and `traversal` properties for `upright_of_calibrated` -/

theorem agrees_left_of_homotopy {a c : Passage} (hc : ProperLine c.pos)
    {l j : Lens} (hl : l.incident a c) (hj_dom : j.dom = l.dom) (hj_chart : j.chart = l.chart)
    (hPL_j : PairLift (closure H \ {0}) j.liftMap j.turn)
    (hcArg : c.arg = logSecants univ c.pos)
    (hlog_c : liftedSecants univ c.pos (logSecants univ c.pos) ∧
      ∀ t : ℝ, ∀ᶠ s in atBot, logSecants univ c.pos s t = (c.pos t - c.pos s).arg)
    (hL : ContinuousOn l.liftMap (closure H \ {0}) ∧ InjOn l.liftMap (closure H \ {0}) ∧
      ∀ z ∈ closure H \ {0}, l.chart (pt z) = packed (l.liftMap z))
    {tC : ℝ → ℝ} (htC_eq : ∀ x < 0, l.liftMap (x : ℂ) = c.pos (tC x))
    {α₁ : ℝ → ℝ} (hα₁c : Continuous α₁) (hα₁A : ∀ t, ArgOf (α₁ t) (l.liftMap Complex.I - c.pos t))
    (hα₁bot : ∀ᶠ t in atBot, α₁ t = (l.liftMap Complex.I - c.pos t).arg)
    (hα₁_j : ∀ x < 0, α₁ (tC x) = (Complex.I - (x : ℂ)).arg + j.turn (x : ℂ) Complex.I)
    {s t x y : ℝ} (hs_eq : s = tC x) (ht_eq : t = tC y) (hst : s < t)
    (hxneg : x < 0) (hyneg : y < 0) (hyx : y < x)
    (hlx : j.liftMap (x : ℂ) = c.pos s) (hly : j.liftMap (y : ℂ) = c.pos t)
    (hlim_z : Tendsto (fun ε : ℝ => (y : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 (y : ℂ)))
    (hlim_arg : Tendsto (fun ε : ℝ => (((y : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ)).arg) (𝓝[>] 0) (𝓝 π)) :
    c.arg s t = j.turn (x : ℂ) (y : ℂ) + Side.left.select π 0 := by
  have hj_lift : j.liftMap = l.liftMap := by unfold Lens.liftMap; rw [hj_chart]
  have h_z_id : ∀ z ∈ H, ∀ β : ℝ → ℝ,
      Continuous β → (∀ u, ArgOf (β u) (l.liftMap z - c.pos u)) →
      (∀ᶠ u in atBot, β u = (l.liftMap z - c.pos u).arg) →
      β s = (z - (x : ℂ)).arg + j.turn (x : ℂ) z := by
    intro z hz β hβc hβA hβbot
    let seg : ℝ → ℂ := fun r => ((1 - r : ℝ) : ℂ) * Complex.I + (r : ℂ) * z
    have hseg_c : Continuous seg := by dsimp [seg]; fun_prop
    have hseg_H : ∀ r ∈ Icc (0 : ℝ) 1, seg r ∈ H := fun r hr => by
      show 0 < (seg r).im; dsimp [seg]; simp; nlinarith [hr.1, hr.2, show 0 < z.im from hz]
    have hseg_dn : ∀ r ∈ Icc (0 : ℝ) 1, l.liftMap (seg r) ∈ downSet c.pos := fun r hr => by
      obtain ⟨w, hw, heq⟩ := hl.1.2.1 ⟨seg r, hseg_H r hr, rfl⟩
      have hw' : l.liftMap (seg r) ∈ points l.dom :=
        (packed_injective ((hL.2.2 (seg r) ⟨subset_closure (hseg_H r hr), fun h => by have := hseg_H r hr; rw [h] at this; simp [H] at this⟩).symm.trans heq)) ▸ hw
      exact (connectedComponentIn_subset (a.gapRegion c) hl.2.1.choose (hl.2.1.choose_spec.2 ▸ hw')).2
    have hseg_not : ∀ r ∈ Icc (0 : ℝ) 1, l.liftMap (seg r) ∉ range c.pos := fun r hr =>
      hc.sides.2.2.2.2.2.2 (hseg_dn r hr)
    have hseg_eq : ∀ r ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, ∀ β' : ℝ → ℝ,
        Continuous β' → (∀ u, ArgOf (β' u) (l.liftMap (seg r) - c.pos u)) →
        (∀ᶠ u in atBot, β' u = (l.liftMap (seg r) - c.pos u).arg) →
        β' s = (seg r - (x : ℂ)).arg + j.turn (x : ℂ) (seg r) + (k : ℝ) * fullTurn := fun r hr => by
      obtain ⟨β₀, hβ₀c, hβ₀A, hβ₀bot, _⟩ := (lineArg_sides hc).2 _ (hseg_dn r hr)
      have hne : seg r - (x : ℂ) ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [show 0 < (seg r).im from hseg_H r hr]
      have hxcl : (x : ℂ) ∈ closure H \ {0} :=
        ⟨by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I,
          by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
         Complex.ofReal_ne_zero.2 hxneg.ne⟩
      have hmul : (seg r - (x : ℂ)) * ((l.liftMap (seg r) - c.pos s) / (seg r - (x : ℂ))) = l.liftMap (seg r) - c.pos s := by field_simp [hne]
      have hA2 : ArgOf ((seg r - (x : ℂ)).arg + j.turn (x : ℂ) (seg r)) (l.liftMap (seg r) - c.pos s) := by
        rw [← hmul, ← hlx, hj_lift]
        exact argOf_product ⟨hne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
          (hj_lift ▸ hPL_j.2 (x : ℂ) hxcl (seg r) ⟨subset_closure (hseg_H r hr), fun h => by have := hseg_H r hr; rw [h] at this; simp [H] at this⟩
            (fun h => hne (sub_eq_zero.2 h.symm))).1
      obtain ⟨k, hk⟩ := ArcTurn.argOf_sub (hβ₀A s) hA2
      refine ⟨k, fun β' hβ'c hβ'A hβ'bot => ?_⟩
      obtain ⟨u₀, hu₀⟩ := (hβ'bot.and hβ₀bot).exists
      have hEq := arg_lifts_sub_const isPreconnected_univ hβ'c.continuousOn hβ₀c.continuousOn
        (fun u _ => ⟨hβ'A u, hβ₀A u⟩) (mem_univ s) (mem_univ u₀)
      rw [hu₀.1, hu₀.2, sub_self] at hEq; linarith
    have hk0 := connected_homotopy_zero_turn hc hL.1 (hj_lift ▸ hPL_j) hxneg.ne (hj_lift ▸ hlx)
      hseg_c hseg_H hseg_not hseg_eq (by
        intro β' hβ'c hβ'A hβ'bot
        have hseg0 : seg 0 = Complex.I := by simp [seg]
        rw [hseg0] at hβ'A hβ'bot ⊢
        obtain ⟨u₀, hu₀⟩ := (hβ'bot.and hα₁bot).exists
        have hEq := arg_lifts_sub_const isPreconnected_univ hβ'c.continuousOn hα₁c.continuousOn
          (fun u _ => ⟨hβ'A u, hα₁A u⟩) (mem_univ s) (mem_univ u₀)
        rw [hu₀.1, hu₀.2, sub_self] at hEq
        have := hα₁_j x hxneg; rw [← hs_eq] at this; linarith)
    have hseg1 : seg 1 = z := by simp [seg]
    simpa only [hseg1] using hk0 1 ⟨zero_le_one, le_rfl⟩ β hβc hβA hβbot
  have hdist_pos : 0 < Metric.infDist (c.pos t) (c.pos '' Iic s) :=
    ((isClosed_image_Iic hc s).notMem_iff_infDist_pos ⟨c.pos s, s, le_rfl, rfl⟩).1
      (fun ⟨u, hus, heq⟩ => absurd (hc.inj heq) (by linarith))
  have hycl : (y : ℂ) ∈ closure H \ {0} :=
    ⟨by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(y : ℂ) + (ε / 2 : ℝ) * Complex.I,
      by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
     Complex.ofReal_ne_zero.2 hyneg.ne⟩
  have hxcl : (x : ℂ) ∈ closure H \ {0} :=
    ⟨by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I,
      by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
     Complex.ofReal_ne_zero.2 hxneg.ne⟩
  have hlim_l : Tendsto (fun ε : ℝ => l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (c.pos t)) := by
    rw [← hly, hj_lift]
    exact (hL.1 (y : ℂ) hycl).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_z
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
        ⟨subset_closure (by show 0 < _; simp; exact hε), fun h => by have := congrArg Complex.im h; simp at this; linarith⟩))
  have hlim_turn : Tendsto (fun ε : ℝ => j.turn (x : ℂ) ((y : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (j.turn (x : ℂ) (y : ℂ))) :=
    (hPL_j.1 ((x : ℂ), (y : ℂ)) ⟨hxcl, hycl, Complex.ofReal_injective.ne hyx.ne'⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.prodMk hlim_z)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
          ⟨hxcl, ⟨subset_closure (by show 0 < _; simp; exact hε), fun h => by have := congrArg Complex.im h; simp at this; linarith⟩,
           fun h => by have := congrArg Complex.im h; simp at this; linarith⟩))
  have hlim_ratio : Tendsto (fun ε : ℝ => ((l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - c.pos s) / (c.pos t - c.pos s)).arg)
      (𝓝[>] 0) (𝓝 0) := by
    have hne : c.pos t - c.pos s ≠ 0 := sub_ne_zero.2 (hc.inj.ne hst.ne')
    have h1 : Tendsto (fun ε : ℝ => (l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - c.pos s) / (c.pos t - c.pos s)) (𝓝[>] 0) (𝓝 1) := by
      have := (hlim_l.sub tendsto_const_nhds).div_const (c.pos t - c.pos s); rwa [div_self hne] at this
    simpa only [Complex.arg_one] using (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl zero_lt_one))).tendsto.comp h1
  have hev_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (((y : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ)).arg + j.turn (x : ℂ) ((y : ℂ) + (ε : ℂ) * Complex.I) - c.arg s t =
      ((l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - c.pos s) / (c.pos t - c.pos s)).arg := by
    filter_upwards [self_mem_nhdsWithin, hlim_l (Metric.ball_mem_nhds (c.pos t) hdist_pos)] with ε hε hball
    have hzH : (y : ℂ) + (ε : ℂ) * Complex.I ∈ H := by show 0 < _; simp; exact hε
    have hz_dn : l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) ∈ downSet c.pos := by
      obtain ⟨w, hw, heq⟩ := hl.1.2.1 ⟨_, hzH, rfl⟩
      have hw' : l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) ∈ points l.dom :=
        (packed_injective ((hL.2.2 _ ⟨subset_closure hzH, fun h => by have := congrArg Complex.im h; simp at this; linarith⟩).symm.trans heq)) ▸ hw
      exact (connectedComponentIn_subset (a.gapRegion c) hl.2.1.choose (hl.2.1.choose_spec.2 ▸ hw')).2
    obtain ⟨β, hβc, hβA, hβbot, _⟩ := (lineArg_sides hc).2 _ hz_dn
    rw [← h_z_id _ hzH β hβc hβA hβbot]
    have hnear : ∀ u ∈ Iic s, ‖l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - c.pos t‖ < ‖c.pos t - c.pos u‖ := fun u hu => by
      have h1 : ‖l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - c.pos t‖ < Metric.infDist (c.pos t) (c.pos '' Iic s) := by
        simpa [Metric.mem_ball, Complex.dist_eq] using hball
      have h2 := Metric.infDist_le_dist_of_mem ⟨u, hu, rfl⟩; rw [Complex.dist_eq] at h2; linarith
    have hc_cont_s : ContinuousOn (fun u => c.arg u t) (Iic s) := by
      rw [hcArg]; exact hlog_c.1.1.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu => ⟨mem_univ _, mem_univ _, lt_of_le_of_lt hu hst⟩
    have hbase : ∃ u ∈ Iic s, |β u - c.arg u t - ((l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - c.pos u) / (c.pos t - c.pos u)).arg| < fullTurn := by
      have h_atbot_c : ∀ᶠ u in atBot, c.arg u t = (c.pos t - c.pos u).arg := by rw [hcArg]; exact hlog_c.2 t
      obtain ⟨u, hu_le, hu_β, hu_c, hu_re1, hu_re2⟩ :=
        ((eventually_le_atBot s).and (hβbot.and (h_atbot_c.and
          ((hc.lo.eventually (eventually_lt_atBot (c.pos t).re)).and
            (hc.lo.eventually (eventually_lt_atBot (l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I)).re)))))).exists
      refine ⟨u, hu_le, ?_⟩
      have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (c.pos t - c.pos u).re by rw [Complex.sub_re]; linarith))
      have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - c.pos u).re by rw [Complex.sub_re]; linarith))
      have hne_u : c.pos t - c.pos u ≠ 0 := sub_ne_zero.2 (hc.inj.ne (lt_of_le_of_lt hu_le hst).ne')
      have h3_re : 0 < ((l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - c.pos u) / (c.pos t - c.pos u)).re := by
        have heq : (l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - c.pos u) / (c.pos t - c.pos u) =
            1 + (l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - c.pos t) / (c.pos t - c.pos u) := by field_simp [hne_u]; ring
        have hn : ‖(l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - c.pos t) / (c.pos t - c.pos u)‖ < 1 := by
          rw [norm_div, div_lt_one (norm_pos_iff.2 hne_u)]; exact hnear u hu_le
        rw [heq, Complex.add_re, Complex.one_re]
        linarith [Complex.abs_re_le_norm ((l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - c.pos t) / (c.pos t - c.pos u)),
          neg_abs_le ((l.liftMap ((y : ℂ) + (ε : ℂ) * Complex.I) - c.pos t) / (c.pos t - c.pos u)).re]
      have h3 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h3_re)
      rw [abs_lt] at h1 h2 h3; rw [hu_β, hu_c, fullTurn, abs_lt]
      constructor <;> linarith [Real.pi_pos]
    exact arg_ratio_difference_Iic hc.cont hβc.continuousOn hc_cont_s
      (fun u _ => hβA u) (fun u hu => by rw [hcArg]; exact hlog_c.1.2 (u, t) ⟨mem_univ _, mem_univ _, lt_of_le_of_lt hu hst⟩)
      hnear hbase (mem_Iic.2 le_rfl)
  have hlim_lhs := ((hlim_arg.add hlim_turn).sub tendsto_const_nhds).congr' hev_eq
  have heq_lim := tendsto_nhds_unique hlim_lhs hlim_ratio
  simp only [Side.select, ↓reduceIte]
  linarith

/-- Properties of `q := l.traversal b.packedLine` when `l.incident a c` and `l.crosses b.packedLine`. -/
theorem traversal_properties {a b c : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos)
    (hc : ProperLine c.pos) {l : Lens} (hl : l.incident a c) (hcr : l.crosses b.packedLine)
    (hL : ContinuousOn l.liftMap (closure H \ {0}) ∧ InjOn l.liftMap (closure H \ {0}) ∧
      ∀ z ∈ closure H \ {0}, l.chart (pt z) = packed (l.liftMap z)) :
    let q := l.traversal b.packedLine
    let r := boundaryPassage 0 0 q
    q.Simple ∧ q.start = pt 0 ∧ q.finish = pole ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, q.run u ∈ pt '' (closure H \ {0})) ∧
    ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioo 0 1) ∧ StrictMonoOn τ (Ioo 0 1) ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, b.pos (τ u) = l.liftMap (r.pos u)) ∧
      ∃ v₀ ∈ Ioo (0 : ℝ) 1, r.pos v₀ ∈ H := by
  intro q r
  have hbij := hl.1.2.2.2.1
  have hcont := hl.1.2.2.1
  have h0_cl : pt (0 : ℂ) ∈ closure half :=
    (image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
      rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
        by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩
  have hpole_cl : pole ∈ closure half := by
    rw [mem_closure_iff_nhds]; intro U hU; obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
    intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
    linarith [le_max_left R 1]
  have hne_end : l.entry ≠ l.exit := fun h => OnePoint.coe_ne_infty (0 : ℂ) (hbij.injOn h0_cl hpole_cl h)
  -- `InverseOn l.chart (closure half)` is a homeomorphism from `closure l.room` onto `closure half`!
  let invC : Sph → Sph := InverseOn l.chart (closure half)
  have hinv_spec : ∀ y ∈ closure l.room, invC y ∈ closure half ∧ l.chart (invC y) = y := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := hbij.surjOn hy
    exact Classical.epsilon_spec ⟨x, hx, hxy⟩
  have hinv_left : ∀ x ∈ closure half, invC (l.chart x) = x := fun x hx => by
    have h1 := hinv_spec (l.chart x) (hbij.mapsTo hx)
    exact hbij.injOn h1.1 hx h1.2
  have hinv_cont : ContinuousOn invC (closure l.room) := by
    -- Continuous bijection from compact Hausdorff `closure half` onto Hausdorff `closure l.room` has continuous inverse!
    let e : closure half ≃ₜ closure l.room :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
        (fun x : closure half => (⟨l.chart x, hbij.mapsTo x.2⟩ : closure l.room))
        ⟨fun x₁ x₂ h => Subtype.ext (hbij.injOn x₁.2 x₂.2 (congrArg Subtype.val h)),
         fun y => by obtain ⟨x, hx, hxy⟩ := hbij.surjOn y.2; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)
        (hcont.comp_continuous continuous_subtype_val (fun x => x.2) |>.subtype_mk _)
    have heq : ∀ y (hy : y ∈ closure l.room), invC y = (e.symm ⟨y, hy⟩ : Sph) := fun y hy => by
      have h1 := hinv_spec y hy
      have h2 : l.chart (e.symm ⟨y, hy⟩ : Sph) = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
      exact hbij.injOn h1.1 (e.symm ⟨y, hy⟩).2 (h1.2.trans h2.symm)
    intro y hy
    have hcont_symm : ContinuousWithinAt (fun w : Sph => if hw : w ∈ closure l.room then (e.symm ⟨w, hw⟩ : Sph) else pole)
        (closure l.room) y := by
      have h1 : Continuous (fun w : closure l.room => (e.symm w : Sph)) := continuous_subtype_val.comp e.symm.continuous
      rw [ContinuousWithinAt, tendsto_nhdsWithin_iff_subtype hy]
      simpa only [dif_pos hy] using (h1.continuousAt (x := ⟨y, hy⟩)).tendsto.congr (fun w => (dif_pos w.2).symm)
    exact hcont_symm.congr (fun w hw => (heq w hw).symm.trans (dif_pos hw).symm)
      ((heq y hy).symm.trans (dif_pos hy).symm)
  -- Let `c_b := b.packedLine.between l.entry l.exit`: it is simple, runs from `l.entry` to `l.exit`,
  -- and its trace is `⊆ closure l.room` (by `hcr.2.1`)!
  let c_b := b.packedLine.between l.entry l.exit
  have hcb_tr : c_b.trace ⊆ closure l.room := by rw [hcr.2.1]; exact inter_subset_right
  have hcb_simp : c_b.Simple := by
    have htx := hcr.1.1; have hty := hcr.1.2.1
    rw [packedLine_trace hb] at htx hty
    obtain ⟨_, ⟨s, hs, hseq⟩, hspt⟩ := htx
    obtain ⟨_, ⟨t, ht, hteq⟩, htpt⟩ := hty
    have hst : s < t := lt_of_le_of_ne ((packedLine_precedes_iff hb hs ht).1 (hspt ▸ htpt ▸ hseq ▸ hteq ▸ hcr.1))
      (fun h => hne_end (by rw [← hspt, ← htpt, ← hseq, ← hteq, h]))
    have h1 := packedLine_firstTime hb hs; have h2 := packedLine_firstTime hb ht
    have hlt : b.packedLine.firstTime {l.entry} < b.packedLine.firstTime {l.exit} := by
      rw [← hspt, ← htpt, ← hseq, ← hteq, h1, h2]
      refine lt_of_le_of_ne (N4_3Rep.Phi_mono (packedRaw hb) (show (⟨s, hs⟩ : unitInterval) ≤ ⟨t, ht⟩ from hst.le)) fun he => ?_
      have hrun := congrArg b.packedLine.run (congrArg Subtype.val he)
      rw [packedLine_eq_ofRaw hb, N4_5B.run_Phi (packedRaw_inj hb), N4_5B.run_Phi (packedRaw_inj hb)] at hrun
      exact hst.ne (packedRun_injOn hb.inj hs ht (OnePoint.coe_injective hrun))
    exact N15_1Gaps.simple_part (packedLine_simple hb) (by rw [← hspt, ← hseq, h1]; exact (N4_3Rep.Phi _ _).2.1)
      hlt (by rw [← htpt, ← hteq, h2]; exact (N4_3Rep.Phi _ _).2.2)
  have hcb_start : c_b.start = l.entry := start_between_of_simple (packedLine_simple hb) hcr.1
  have hcb_finish : c_b.finish = l.exit := finish_between_of_simple (packedLine_simple hb) hcr.1
  -- Since `invC` is continuous and injective on `c_b.trace ⊆ closure l.room`, `q = c_b.map invC` is simple
  -- with `q.start = invC l.entry = pt 0`, `q.finish = invC l.exit = pole`, and `q.run = invC ∘ c_b.run ∘ φ`
  -- for a strictly increasing continuous reparametrization `φ : [0, 1] ≃o [0, 1]`!
  have hq_raw : ∃ p : RawCurve, q = Curve.ofRaw p ∧ ∀ u : unitInterval, p u = invC (c_b.run u) := by
    have hf : ContinuousOn (invC ∘ c_b.run) unitInterval :=
      hinv_cont.comp (curve_run_continuousOn c_b) (fun u hu => hcb_tr ⟨u, hu, rfl⟩)
    refine ⟨N1_1.rawOf hf, ?_, fun _ => rfl⟩
    unfold q Lens.traversal Curve.map
    exact N1_1.ofFun_eq_rawOf hf
  obtain ⟨p, hp_eq, hp_val⟩ := hq_raw
  have hp_inj : Function.Injective p := fun u₁ u₂ heq => by
    rw [hp_val u₁, hp_val u₂] at heq
    have h1 := hinv_spec (c_b.run u₁) (hcb_tr ⟨u₁, u₁.2, rfl⟩)
    have h2 := hinv_spec (c_b.run u₂) (hcb_tr ⟨u₂, u₂.2, rfl⟩)
    have hcb_eq : c_b.run u₁ = c_b.run u₂ := by rw [← h1.2, ← h2.2, heq]
    exact Subtype.ext (hcb_simp u₁.2 u₂.2 hcb_eq)
  have hq_simp : q.Simple := by rw [hp_eq]; exact N4_5B.simple_ofRaw hp_inj
  have hq0 : q.start = pt 0 := by
    show q.run 0 = pt 0
    rw [hp_eq, ← N4_3Rep.Phi_zero p, N4_5B.run_Phi hp_inj, hp_val 0]
    show invC c_b.start = pt 0
    rw [hcb_start]; exact hinv_left (pt 0) h0_cl
  have hq1 : q.finish = pole := by
    show q.run 1 = pole
    rw [hp_eq, ← N4_3Rep.Phi_one (N4_5B.clock_pos hp_inj), N4_5B.run_Phi hp_inj, hp_val 1]
    show invC c_b.finish = pole
    rw [hcb_finish]; exact hinv_left pole hpole_cl
  have hq_cl : ∀ u ∈ Ioo (0 : ℝ) 1, q.run u ∈ pt '' (closure H \ {0}) := fun u hu => by
    obtain ⟨v, hv⟩ := N4_3Rep.Phi_surj p (N4_5B.clock_pos hp_inj) ⟨u, Ioo_subset_Icc_self hu⟩
    have hrun_eq : q.run u = invC (c_b.run v) := by
      have : u = (N4_3Rep.Phi p v : ℝ) := (congrArg Subtype.val hv).symm
      rw [this, hp_eq, N4_5B.run_Phi hp_inj, hp_val v]
    have hmem_cl : q.run u ∈ closure half := hrun_eq ▸ (hinv_spec _ (hcb_tr ⟨v, v.2, rfl⟩)).1
    have hne0 : q.run u ≠ pt 0 := fun h => hu.1.ne' (hq_simp (Ioo_subset_Icc_self hu) (left_mem_Icc.2 zero_le_one) (h.trans hq0.symm))
    have hne1 : q.run u ≠ pole := fun h => hu.2.ne (hq_simp (Ioo_subset_Icc_self hu) (right_mem_Icc.2 zero_le_one) (h.trans hq1.symm))
    obtain ⟨z, hzeq⟩ := OnePoint.ne_infty_iff_exists.1 hne1
    refine ⟨z, ⟨?_, fun h0 => hne0 (hzeq ▸ congrArg pt h0)⟩, hzeq⟩
    rw [mem_closure_iff_nhds]; intro U hU
    obtain ⟨y, hyU, ⟨w, hwH, rfl⟩⟩ := mem_closure_iff_nhds.1 (hzeq ▸ hmem_cl) _
      ((OnePoint.isOpenMap_coe _ hU).mem_nhds ⟨z, mem_of_mem_nhds hU, rfl⟩)
    obtain ⟨u', hu'U, hwu'⟩ := hyU
    exact ⟨w, OnePoint.coe_injective hwu' ▸ hu'U, hwH⟩
  -- For each `u ∈ Ioo 0 1`, `l.chart (q.run u) ∈ c_b.openTrace ⊆ packed '' range b.pos`, giving `τ u`!
  have hex_τ : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ s : ℝ, b.pos s = l.liftMap (r.pos u) := fun u hu => by
    obtain ⟨v, hv⟩ := N4_3Rep.Phi_surj p (N4_5B.clock_pos hp_inj) ⟨u, Ioo_subset_Icc_self hu⟩
    have hv0 : 0 < (v : ℝ) := lt_of_le_of_ne v.2.1 fun h0 => by
      have hv_eq : v = 0 := Subtype.ext h0.symm
      rw [hv_eq, N4_3Rep.Phi_zero] at hv; exact hu.1.ne' (congrArg Subtype.val hv).symm
    have hv1 : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 fun h1 => by
      have hv_eq : v = 1 := Subtype.ext h1
      rw [hv_eq, N4_3Rep.Phi_one (N4_5B.clock_pos hp_inj)] at hv; exact hu.2.ne (congrArg Subtype.val hv).symm
    have hrun_eq : q.run u = invC (c_b.run v) := by
      have : u = (N4_3Rep.Phi p v : ℝ) := (congrArg Subtype.val hv).symm
      rw [this, hp_eq, N4_5B.run_Phi hp_inj, hp_val v]
    have hch : l.chart (q.run u) = c_b.run v := by rw [hrun_eq]; exact (hinv_spec _ (hcb_tr ⟨v, v.2, rfl⟩)).2
    obtain ⟨w, ⟨s, rfl⟩, hweq⟩ := openTrace_between_subset_packed_range hb hcr.1 hne_end ⟨v, ⟨hv0, hv1⟩, rfl⟩
    obtain ⟨z, hz, hzeq⟩ := hq_cl u hu
    have hr_eq : r.pos u = z := by show value (q.run u) = z; rw [← hzeq]; rfl
    refine ⟨s, ?_⟩
    rw [hr_eq]; apply packed_injective
    rw [← hL.2.2 z hz, hzeq, hch, ← hweq]
  let τ : ℝ → ℝ := fun u => if hu : u ∈ Ioo (0 : ℝ) 1 then Classical.choose (hex_τ u hu) else 0
  have hτ_val : ∀ u ∈ Ioo (0 : ℝ) 1, b.pos (τ u) = l.liftMap (r.pos u) := fun u hu => by
    dsimp [τ]; rw [dif_pos hu]; exact Classical.choose_spec (hex_τ u hu)
  have hτ_cont : ContinuousOn τ (Ioo 0 1) := fun u hu => by
    apply properLine_homeo_inv_continuous hb _ hu
    have h1 : ContinuousWithinAt (fun x => l.liftMap (r.pos x)) (Ioo 0 1) u := by
      obtain ⟨z, hz, hzeq⟩ := hq_cl u hu
      have hrc : ContinuousWithinAt r.pos (Ioo 0 1) u :=
        (hzeq ▸ N29_1.tendsto_value_pt z).comp ((curve_run_continuousOn q u (Ioo_subset_Icc_self hu)).mono Ioo_subset_Icc_self)
      have hrm : MapsTo r.pos (Ioo 0 1) (closure H \ {0}) := fun x hx => by
        obtain ⟨z', hz', hz'eq⟩ := hq_cl x hx; show value (q.run x) ∈ _; rw [← hz'eq]; exact hz'
      exact (hL.1 (r.pos u) (hrm hu)).comp hrc hrm
    exact h1.congr (fun x hx => hτ_val x hx) (hτ_val u hu)
  have hτ_mono : StrictMonoOn τ (Ioo 0 1) := by
    -- `τ` is continuous and injective on `Ioo 0 1`, and follows the forward order of `c_b = b.packedLine.between l.entry l.exit`!
    intro u₁ hu₁ u₂ hu₂ hlt
    obtain ⟨v₁, hv₁⟩ := N4_3Rep.Phi_surj p (N4_5B.clock_pos hp_inj) ⟨u₁, Ioo_subset_Icc_self hu₁⟩
    obtain ⟨v₂, hv₂⟩ := N4_3Rep.Phi_surj p (N4_5B.clock_pos hp_inj) ⟨u₂, Ioo_subset_Icc_self hu₂⟩
    have hv12 : (v₁ : ℝ) < (v₂ : ℝ) := by
      by_contra hge; push_neg at hge
      have := N4_3Rep.Phi_mono p (show v₂ ≤ v₁ from hge)
      have h1 : (N4_3Rep.Phi p v₁ : ℝ) = u₁ := congrArg Subtype.val hv₁
      have h2 : (N4_3Rep.Phi p v₂ : ℝ) = u₂ := congrArg Subtype.val hv₂
      linarith [show (N4_3Rep.Phi p v₂ : ℝ) ≤ N4_3Rep.Phi p v₁ from this]
    -- `c_b.run v₁ = packed (b.pos (τ u₁))` and `c_b.run v₂ = packed (b.pos (τ u₂))`, with `v₁ < v₂`!
    have hcb1 : c_b.run v₁ = packed (b.pos (τ u₁)) := by
      have hrun_eq : q.run u₁ = invC (c_b.run v₁) := by
        have : u₁ = (N4_3Rep.Phi p v₁ : ℝ) := (congrArg Subtype.val hv₁).symm
        rw [this, hp_eq, N4_5B.run_Phi hp_inj, hp_val v₁]
      obtain ⟨z₁, hz₁, hzeq₁⟩ := hq_cl u₁ hu₁
      have hr₁ : r.pos u₁ = z₁ := by show value (q.run u₁) = z₁; rw [← hzeq₁]; rfl
      rw [hτ_val u₁ hu₁, hr₁, ← hL.2.2 z₁ hz₁, hzeq₁, hrun_eq]
      exact (hinv_spec _ (hcb_tr ⟨v₁, v₁.2, rfl⟩)).2.symm
    have hcb2 : c_b.run v₂ = packed (b.pos (τ u₂)) := by
      have hrun_eq : q.run u₂ = invC (c_b.run v₂) := by
        have : u₂ = (N4_3Rep.Phi p v₂ : ℝ) := (congrArg Subtype.val hv₂).symm
        rw [this, hp_eq, N4_5B.run_Phi hp_inj, hp_val v₂]
      obtain ⟨z₂, hz₂, hzeq₂⟩ := hq_cl u₂ hu₂
      have hr₂ : r.pos u₂ = z₂ := by show value (q.run u₂) = z₂; rw [← hzeq₂]; rfl
      rw [hτ_val u₂ hu₂, hr₂, ← hL.2.2 z₂ hz₂, hzeq₂, hrun_eq]
      exact (hinv_spec _ (hcb_tr ⟨v₂, v₂.2, rfl⟩)).2.symm
    -- Since `c_b = b.packedLine.between l.entry l.exit` preserves `precedes` order, `v₁ < v₂` implies `sig (τ u₁) < sig (τ u₂)`!
    have hprec_cb : c_b.precedes (c_b.run v₁) (c_b.run v₂) :=
      ⟨⟨v₁, v₁.2, rfl⟩, ⟨v₂, v₂.2, rfl⟩, by
        rw [N15_1Gaps.firstTime_run hcb_simp v₁.2, N15_1Gaps.firstTime_run hcb_simp v₂.2]; exact hv12.le⟩
    have hprec_b : b.packedLine.precedes (packed (b.pos (τ u₁))) (packed (b.pos (τ u₂))) := by
      rw [← hcb1, ← hcb2]
      exact precedes_of_between_simple (packedLine_simple hb) hcr.1 hprec_cb
    have hle : N24_5Ray.sig (τ u₁) ≤ N24_5Ray.sig (τ u₂) :=
      (packedLine_precedes_iff hb (N24_5Ray.sig_mem _) (N24_5Ray.sig_mem _)).1 (by
        simpa only [packedRun_sig, ← packed_eq_pt_packedC] using hprec_b)
    refine lt_of_le_of_ne (N24_5Ray.sig_strictMono.le_iff_le.1 hle) fun h => ?_
    exact hv12.ne (hcb_simp v₁.2 v₂.2 (by rw [hcb1, hcb2, h]))
  -- Interior witness `v₀ ∈ Ioo 0 1` with `r.pos v₀ ∈ H` from `hcr.2.2`:
  obtain ⟨y, hy_open, hy_room⟩ := hcr.2.2
  obtain ⟨v, hv, hvy⟩ := hy_open
  let u₀ : ℝ := N4_3Rep.Phi p ⟨v, Ioo_subset_Icc_self hv⟩
  have hu₀_Ioo : u₀ ∈ Ioo (0 : ℝ) 1 := by
    have hne0 : u₀ ≠ 0 := fun h => hv.1.ne' (by
      have h1 : q.run u₀ = pt 0 := h ▸ hq0
      have h2 : q.run u₀ = invC (c_b.run v) := by dsimp [u₀]; rw [hp_eq, N4_5B.run_Phi hp_inj, hp_val]
      have h3 := congrArg l.chart (h2.symm.trans h1)
      rw [(hinv_spec _ (hcb_tr ⟨v, Ioo_subset_Icc_self hv, rfl⟩)).2] at h3
      exact (hcb_simp (Ioo_subset_Icc_self hv) (left_mem_Icc.2 zero_le_one) (h3.trans hcb_start.symm)).symm)
    have hne1 : u₀ ≠ 1 := fun h => hv.2.ne (by
      have h1 : q.run u₀ = pole := h ▸ hq1
      have h2 : q.run u₀ = invC (c_b.run v) := by dsimp [u₀]; rw [hp_eq, N4_5B.run_Phi hp_inj, hp_val]
      have h3 := congrArg l.chart (h2.symm.trans h1)
      rw [(hinv_spec _ (hcb_tr ⟨v, Ioo_subset_Icc_self hv, rfl⟩)).2] at h3
      exact hcb_simp (Ioo_subset_Icc_self hv) (right_mem_Icc.2 zero_le_one) (h3.trans hcb_finish.symm))
    exact ⟨lt_of_le_of_ne (N4_3Rep.Phi p _).2.1 hne0.symm, lt_of_le_of_ne (N4_3Rep.Phi p _).2.2 hne1⟩
  have hr₀_H : r.pos u₀ ∈ H := by
    have hrun_eq : q.run u₀ = invC y := by
      dsimp [u₀]; rw [hp_eq, N4_5B.run_Phi hp_inj, hp_val, hvy]
    obtain ⟨w, hw, rfl⟩ := hy_room
    obtain ⟨x, hxH, hx_eq⟩ := hl.1.1.1.2.2.1.surjOn ⟨w, hw, rfl⟩
    obtain ⟨z, hzH, rfl⟩ := hxH
    have hcz : l.chart (pt z) = packed w := by
      have h1 : unpack (l.chart (pt z)) = w := OnePoint.coe_injective hx_eq
      have h2 := hL.2.2 z ⟨subset_closure hzH, fun h => by rw [h] at hzH; simp [H] at hzH⟩
      rwa [show l.liftMap z = w from h1] at h2
    have hinv_eq : invC (packed w) = pt z := by rw [← hcz]; exact hinv_left (pt z) (subset_closure ⟨z, hzH, rfl⟩)
    show value (q.run u₀) ∈ H
    rw [hrun_eq, hinv_eq]; exact hzH
  exact ⟨hq_simp, hq0, hq1, hq_cl, τ, hτ_cont, hτ_mono, hτ_val, u₀, hu₀_Ioo, hr₀_H⟩

/-- Evaluates `b.arg (τ u₀) (τ v₀) - (r.arg u₀ v₀ + l.turn (r.pos u₀) (r.pos v₀)) = 0` at a small
`u₀ ∈ Ioo 0 v₀` by comparing against `l.calibrated` on the right bank as `u₀ → 0⁺`. -/
theorem upright_zero_at_interior {a b c : Passage}
    (ha : ProperLine a.pos) (hb : ProperLine b.pos) (hc : ProperLine c.pos)
    (haI : a.I = univ) (hbI : b.I = univ)
    (haArg : a.arg = logSecants univ a.pos) (hbArg : b.arg = logSecants univ b.pos)
    (hbet : range b.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos))
    {l : Lens} (hl : l.incident a c) (hcal : l.calibrated a c) (hcr : l.crosses b.packedLine)
    (hL : ContinuousOn l.liftMap (closure H \ {0}) ∧ InjOn l.liftMap (closure H \ {0}) ∧
      ∀ z ∈ closure H \ {0}, l.chart (pt z) = packed (l.liftMap z))
    {q := l.traversal b.packedLine} {r := boundaryPassage 0 0 q}
    (hq_simp : q.Simple) (hq0 : q.start = pt 0) (hq1 : q.finish = pole)
    (hq_cl : ∀ u ∈ Ioo (0 : ℝ) 1, q.run u ∈ pt '' (closure H \ {0}))
    (hr_spec : liftedSecants (Ico 0 1) r.pos r.arg ∧ ∀ t ∈ Ioo (0 : ℝ) 1, r.arg 0 t = (r.pos t - r.pos 0).arg)
    {τ : ℝ → ℝ} (hτ_cont : ContinuousOn τ (Ioo 0 1)) (hτ_mono : StrictMonoOn τ (Ioo 0 1))
    (hτ_val : ∀ u ∈ Ioo (0 : ℝ) 1, b.pos (τ u) = l.liftMap (r.pos u))
    {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) (hz₀_H : r.pos v₀ ∈ H) :
    ∃ u₀ ∈ Ioo (0 : ℝ) v₀,
      b.arg (τ u₀) (τ v₀) - (r.arg u₀ v₀ + l.turn (r.pos u₀) (r.pos v₀)) = 0 := by
  let z₀ := r.pos v₀
  let w₀ := l.liftMap z₀
  have hz₀_cl : z₀ ∈ closure H \ {0} := ⟨subset_closure hz₀_H, fun h => by rw [h] at hz₀_H; simp [H] at hz₀_H⟩
  have hw₀_dom : w₀ ∈ points l.dom := by
    obtain ⟨w, hw, heq⟩ := hl.1.2.1 ⟨z₀, hz₀_H, rfl⟩
    exact (packed_injective ((hL.2.2 z₀ hz₀_cl).symm.trans heq)) ▸ hw
  have hw₀_up : w₀ ∈ upSet a.pos :=
    (connectedComponentIn_subset (a.gapRegion c) hl.2.1.choose (hl.2.1.choose_spec.2 ▸ hw₀_dom)).1
  obtain ⟨α₀, hα₀c, hα₀A, hα₀bot, _⟩ := (lineArg_sides ha).1 w₀ hw₀_up
  -- From `hcal.1 : l.agrees a .right`, for ALL `x > 0`, `α₀ (sA x) = (z₀ - x).arg + l.turn x z₀`!
  -- (Prove cleanly by the same `y → +∞` or `z₀ → y` check: `α₀(sA x) - ((z₀ - x).arg + l.turn x z₀) = 2π k`,
  -- and letting `z₀ → y > x` along `H` gives `a.arg (sA x) (sA y) = l.turn x y + 2π k`, which forces `k = 0` by `hcal.1`!)
  have hPL := hl.1.2.2.2.2
  have hlog_a := logSecants_spec ha
  have hlog_b := logSecants_spec hb
  have hr0 : r.pos 0 = 0 := by show value q.start = 0; rw [hq0]; rfl
  have hr_lim0 : Tendsto r.pos (𝓝[>] 0) (𝓝 0) := by
    rw [← hr0]
    exact ((hq0 ▸ N29_1.tendsto_value_pt 0).comp
      ((curve_run_continuousOn q 0 (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self)).mono_left
        (nhdsWithin_mono _ Ioo_subset_Ioi_self |> fun _ => by
          -- `Ioo 0 1 ∈ 𝓝[>] 0`!
          have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one))
          exact nhdsWithin_le_iff.2 hI)
  -- As `u → 0⁺`, `r.pos u → 0`, so `r.arg u v₀ → r.arg 0 v₀ = (z₀ - 0).arg = z₀.arg`!
  have hr_arg_lim : Tendsto (fun u => r.arg u v₀) (𝓝[>] 0) (𝓝 z₀.arg) := by
    have h0v : ((0 : ℝ), v₀) ∈ secantDomain (Ico 0 1) := ⟨left_mem_Ico.2 zero_lt_one, Ioo_subset_Ico_self hv₀, hv₀.1⟩
    have h1 := (hr_spec.1.1 ((0 : ℝ), v₀) h0v).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk tendsto_const_nhds)
        (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hv₀.1)))
          fun u hu => ⟨⟨hu.1.le, hu.2.trans hv₀.2⟩, Ioo_subset_Ico_self hv₀, hu.2⟩))
    rw [hr_spec.2 v₀ hv₀, hr0, sub_zero] at h1
    exact h1
  -- Now compare `b.arg (τ u) (τ v₀)` with `r.arg u v₀ + l.turn (r.pos u) z₀` for small `u ∈ Ioo 0 v₀`:
  -- Case 1: `l.entry = pt (-1)` (unbounded left). Then `τ u → -∞` as `u → 0⁺`, so `b.arg (τ u) (τ v₀) = (w₀ - b.pos (τ u)).arg`
  -- AND for `x = ‖r.pos u‖ > 0` tiny, `α₀ (sA x) = (w₀ - a.pos (sA x)).arg = (z₀ - x).arg + l.turn x z₀`!
  -- Connecting `x` to `r.pos u` on the tiny semicircle `ζ(φ) = x * cis φ` (`φ ∈ [0, (r.pos u).arg]`) gives `diff = 0`!
  -- Case 2: `l.entry = packed w_in` (finite contact `w_in = a.pos s₀ = b.pos u_in = c.pos t₀`).
  -- Then `b.arg u_in (τ v₀) = α₀ s₀` by the exact same zero-winding loop `Λ_b = a[s_*, s₀] ∪ b[u_*, u_in]⁻¹ ∪ [b u_*, a s_*]`,
  -- and connecting `x` to `r.pos u` inside `ball w_in δ` gives `diff = 0`!
  have hbank_a_id : ∀ x > 0, ∃ s : ℝ, l.liftMap (x : ℂ) = a.pos s ∧ α₀ s = (z₀ - (x : ℂ)).arg + l.turn (x : ℂ) z₀ := by
    -- First obtain `sA x` on the right bank for every `x > 0`:
    have hne_end : l.entry ≠ l.exit := fun h => OnePoint.coe_ne_infty (0 : ℂ) (hl.1.2.2.2.1.injOn
      ((image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
        rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
          by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩)
      (by rw [mem_closure_iff_nhds]; intro U hU; obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
          obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
          refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
          intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
          linarith [le_max_left R 1]) h)
    have hbank_a : ∀ x > 0, ∃ s : ℝ, l.liftMap (x : ℂ) = a.pos s := fun x hx => by
      have hm : l.chart (pt (x : ℂ)) ∈ bank l.chart .right := ⟨pt (x : ℂ), ⟨x, by simpa [Side.ray, Side.sign] using hx, rfl⟩, rfl⟩
      rw [← hl.2.2.2.2.1] at hm
      obtain ⟨w, ⟨s, rfl⟩, hweq⟩ := openTrace_between_subset_packed_range ha hl.2.2.1 hne_end hm
      exact ⟨s, packed_injective ((hL.2.2 (x : ℂ) ⟨by rw [Metric.mem_closure_iff]; intro ε hε
        exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
          by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
        Complex.ofReal_ne_zero.2 hx.ne'⟩).symm.trans hweq.symm)⟩
    intro x hx
    obtain ⟨s, hs⟩ := hbank_a x hx
    refine ⟨s, hs, ?_⟩
    -- Pick `y = x + 1 > x`, obtain `t` with `l.liftMap y = a.pos t` (`s < t`), and apply `connected_homotopy_zero_turn`
    -- from `y + ε * I` (`ε → 0⁺`, where `hcal.1` gives `k = 0`!) to `z₀`!
    obtain ⟨t, ht⟩ := hbank_a (x + 1) (by linarith)
    let sA : ℝ → ℝ := fun u => if hu : 0 < u then Classical.choose (hbank_a u hu) else 0
    have hsA_eq : ∀ u > 0, l.liftMap (u : ℂ) = a.pos (sA u) := fun u hu => by dsimp [sA]; rw [dif_pos hu]; exact Classical.choose_spec (hbank_a u hu)
    have hsA_cont : ContinuousOn sA (Ioi 0) := fun u hu => properLine_homeo_inv_continuous ha
      (((hL.1 (u : ℂ) ⟨by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(u : ℂ) + (ε / 2 : ℝ) * Complex.I,
          by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
        Complex.ofReal_ne_zero.2 hu.ne'⟩).comp Complex.continuous_ofReal.continuousWithinAt
        fun u' hu' => ⟨by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(u' : ℂ) + (ε / 2 : ℝ) * Complex.I,
          by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
        Complex.ofReal_ne_zero.2 hu'.ne'⟩).congr (fun u' hu' => (hsA_eq u' hu').symm) (hsA_eq u hu).symm) hu
    have hst : s < t := by
      have hs' : s = sA x := ha.inj (hs.symm.trans (hsA_eq x hx))
      have ht' : t = sA (x + 1) := ha.inj (ht.symm.trans (hsA_eq (x + 1) (by linarith)))
      rw [hs', ht']; exact strictMonoOn_bank_right ha hl hsA_eq hsA_cont hx (by linarith) (by linarith)
    -- At `z_ε = (x + 1) + ε * I`, `β_ε s - ((z_ε - x).arg + l.turn x z_ε) = 2π k` for one constant `k` along `H`!
    have hdiff_z : ∀ z ∈ H, ∃ k : ℤ, ∀ β : ℝ → ℝ, Continuous β → (∀ u, ArgOf (β u) (l.liftMap z - a.pos u)) →
        (∀ᶠ u in atBot, β u = (l.liftMap z - a.pos u).arg) →
        β s = (z - (x : ℂ)).arg + l.turn (x : ℂ) z + (k : ℝ) * fullTurn := fun z hz => by
      have hz_cl : z ∈ closure H \ {0} := ⟨subset_closure hz, fun h => by rw [h] at hz; simp [H] at hz⟩
      have hz_up : l.liftMap z ∈ upSet a.pos := by
        obtain ⟨w, hw, heq⟩ := hl.1.2.1 ⟨z, hz, rfl⟩
        exact (connectedComponentIn_subset (a.gapRegion c) hl.2.1.choose
          (hl.2.1.choose_spec.2 ▸ ((packed_injective ((hL.2.2 z hz_cl).symm.trans heq)) ▸ hw))).1
      obtain ⟨β₀, hβ₀c, hβ₀A, hβ₀bot, _⟩ := (lineArg_sides ha).1 _ hz_up
      have hne : z - (x : ℂ) ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith [show 0 < z.im from hz]
      have hxcl : (x : ℂ) ∈ closure H \ {0} := ⟨by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I,
        by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
        Complex.ofReal_ne_zero.2 hx.ne'⟩
      have hmul : (z - (x : ℂ)) * ((l.liftMap z - a.pos s) / (z - (x : ℂ))) = l.liftMap z - a.pos s := by field_simp [hne]
      have hA2 : ArgOf ((z - (x : ℂ)).arg + l.turn (x : ℂ) z) (l.liftMap z - a.pos s) := by
        rw [← hmul, ← hs]
        exact argOf_product ⟨hne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
          (hPL.2 (x : ℂ) hxcl z hz_cl (fun h => hne (sub_eq_zero.2 h.symm))).1
      obtain ⟨k, hk⟩ := ArcTurn.argOf_sub (hβ₀A s) hA2
      refine ⟨k, fun β hβc hβA hβbot => ?_⟩
      obtain ⟨u₀, hu₀⟩ := (hβbot.and hβ₀bot).exists
      have hEq := arg_lifts_sub_const isPreconnected_univ hβc.continuousOn hβ₀c.continuousOn
        (fun u _ => ⟨hβA u, hβ₀A u⟩) (mem_univ s) (mem_univ u₀)
      rw [hu₀.1, hu₀.2, sub_self] at hEq; linarith
    -- For tiny `ε > 0`, `k(z_ε) = 0` by `hcal.1` (`a.arg s t = l.turn x (x + 1)`), hence `k(z₀) = 0` by `connected_homotopy_zero_turn`!
    have hdist_pos : 0 < Metric.infDist (a.pos t) (a.pos '' Iic s) :=
      ((isClosed_image_Iic ha s).notMem_iff_infDist_pos ⟨a.pos s, s, le_rfl, rfl⟩).1
        (fun ⟨u, hus, heq⟩ => absurd (ha.inj heq) (by linarith))
    have hycl : ((x + 1 : ℝ) : ℂ) ∈ closure H \ {0} :=
      ⟨by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨((x + 1 : ℝ) : ℂ) + (ε / 2 : ℝ) * Complex.I,
        by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
       Complex.ofReal_ne_zero.2 (by linarith)⟩
    have hxcl : (x : ℂ) ∈ closure H \ {0} :=
      ⟨by rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I,
        by show 0 < _; simp; positivity, by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
       Complex.ofReal_ne_zero.2 hx.ne'⟩
    have hlim_z : Tendsto (fun ε : ℝ => ((x + 1 : ℝ) : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 ((x + 1 : ℝ) : ℂ)) := by
      simpa using (tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds))
    have hlim_l : Tendsto (fun ε : ℝ => l.liftMap (((x + 1 : ℝ) : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (a.pos t)) := by
      rw [← ht]
      exact (hL.1 _ hycl).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_z
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
          ⟨subset_closure (by show 0 < _; simp; exact hε), fun h => by have := congrArg Complex.im h; simp at this; linarith⟩))
    have hlim_arg : Tendsto (fun ε : ℝ => ((((x + 1 : ℝ) : ℂ) + (ε : ℂ) * Complex.I) - (x : ℂ)).arg) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ((((x + 1 : ℝ) : ℂ) - (x : ℂ))).arg = 0 := by rw [← Complex.ofReal_sub]; exact Complex.arg_ofReal_of_nonneg (by linarith)
      rw [← h0]; exact (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (by simp)))).tendsto.comp (hlim_z.sub tendsto_const_nhds)
    have hlim_turn : Tendsto (fun ε : ℝ => l.turn (x : ℂ) (((x + 1 : ℝ) : ℂ) + (ε : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (l.turn (x : ℂ) ((x + 1 : ℝ) : ℂ))) :=
      (hPL.1 ((x : ℂ), ((x + 1 : ℝ) : ℂ)) ⟨hxcl, hycl, Complex.ofReal_injective.ne (by linarith)⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.prodMk hlim_z)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
            ⟨hxcl, ⟨subset_closure (by show 0 < _; simp; exact hε), fun h => by have := congrArg Complex.im h; simp at this; linarith⟩,
             fun h => by have := congrArg Complex.im h; simp at this; linarith⟩))
    have hcal_eq : a.arg s t = l.turn (x : ℂ) ((x + 1 : ℝ) : ℂ) := by
      have h1 := hcal.1 s (haI.symm ▸ mem_univ s) t (haI.symm ▸ mem_univ t) hst x (by simpa [Side.ray, Side.sign] using hx)
        (x + 1) (by simp [Side.ray, Side.sign]; linarith) hs ht
      simpa only [Side.select, reduceCtorEq, ↓reduceIte, add_zero] using h1
    obtain ⟨ε₀, hε₀_pos, hε₀_ball, hε₀_arg, hε₀_turn⟩ :=
      (self_mem_nhdsWithin.and ((hlim_l (Metric.ball_mem_nhds (a.pos t) hdist_pos)).and
        ((hlim_arg (Metric.ball_mem_nhds 0 (by positivity : 0 < π / 4))).and
          (hlim_turn (Metric.ball_mem_nhds (l.turn (x : ℂ) ((x + 1 : ℝ) : ℂ)) (by positivity : 0 < π / 4)))))).exists
    let z₁ : ℂ := ((x + 1 : ℝ) : ℂ) + (ε₀ : ℂ) * Complex.I
    have hz₁_H : z₁ ∈ H := by show 0 < _; simp; exact hε₀_pos
    have hz₁_zero : ∀ β : ℝ → ℝ, Continuous β → (∀ u, ArgOf (β u) (l.liftMap z₁ - a.pos u)) →
        (∀ᶠ u in atBot, β u = (l.liftMap z₁ - a.pos u).arg) →
        β s = (z₁ - (x : ℂ)).arg + l.turn (x : ℂ) z₁ := by
      intro β hβc hβA hβbot
      obtain ⟨k, hk⟩ := hdiff_z z₁ hz₁_H
      have h1 := hk β hβc hβA hβbot
      have hnear : ∀ u ∈ Iic s, ‖l.liftMap z₁ - a.pos t‖ < ‖a.pos t - a.pos u‖ := fun u hu => by
        have hb1 : ‖l.liftMap z₁ - a.pos t‖ < Metric.infDist (a.pos t) (a.pos '' Iic s) := by
          simpa [Metric.mem_ball, Complex.dist_eq] using hε₀_ball
        have hb2 := Metric.infDist_le_dist_of_mem ⟨u, hu, rfl⟩; rw [Complex.dist_eq] at hb2; linarith
      have ha_cont_s : ContinuousOn (fun u => a.arg u t) (Iic s) := by
        rw [haArg]; exact hlog_a.1.1.comp (continuous_id.prodMk continuous_const).continuousOn
          fun u hu => ⟨mem_univ _, mem_univ _, lt_of_le_of_lt hu hst⟩
      have hbase : ∃ u ∈ Iic s, |β u - a.arg u t - ((l.liftMap z₁ - a.pos u) / (a.pos t - a.pos u)).arg| < fullTurn := by
        have hat : ∀ᶠ u in atBot, a.arg u t = (a.pos t - a.pos u).arg := by rw [haArg]; exact hlog_a.2 t
        obtain ⟨u, hu_le, huβ, hua, hre1, hre2⟩ :=
          ((eventually_le_atBot s).and (hβbot.and (hat.and
            ((ha.lo.eventually (eventually_lt_atBot (a.pos t).re)).and
              (ha.lo.eventually (eventually_lt_atBot (l.liftMap z₁).re)))))).exists
        refine ⟨u, hu_le, ?_⟩
        have h1' := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (a.pos t - a.pos u).re by rw [Complex.sub_re]; linarith))
        have h2' := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (l.liftMap z₁ - a.pos u).re by rw [Complex.sub_re]; linarith))
        have hne_u : a.pos t - a.pos u ≠ 0 := sub_ne_zero.2 (ha.inj.ne (lt_of_le_of_lt hu_le hst).ne')
        have h3_re : 0 < ((l.liftMap z₁ - a.pos u) / (a.pos t - a.pos u)).re := by
          have he : (l.liftMap z₁ - a.pos u) / (a.pos t - a.pos u) = 1 + (l.liftMap z₁ - a.pos t) / (a.pos t - a.pos u) := by field_simp [hne_u]; ring
          have hn : ‖(l.liftMap z₁ - a.pos t) / (a.pos t - a.pos u)‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 hne_u)]; exact hnear u hu_le
          rw [he, Complex.add_re, Complex.one_re]
          linarith [Complex.abs_re_le_norm ((l.liftMap z₁ - a.pos t) / (a.pos t - a.pos u)), neg_abs_le ((l.liftMap z₁ - a.pos t) / (a.pos t - a.pos u)).re]
        have h3' := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h3_re)
        rw [abs_lt] at h1' h2' h3'; rw [huβ, hua, fullTurn, abs_lt]; constructor <;> linarith [Real.pi_pos]
      have hdiff_s := arg_ratio_difference_Iic ha.cont hβc.continuousOn ha_cont_s
        (fun u _ => hβA u) (fun u hu => by rw [haArg]; exact hlog_a.1.2 (u, t) ⟨mem_univ _, mem_univ _, lt_of_le_of_lt hu hst⟩)
        hnear hbase (mem_Iic.2 le_rfl)
      have hr_lt : |((l.liftMap z₁ - a.pos s) / (a.pos t - a.pos s)).arg| < π / 2 := by
        have hne_s : a.pos t - a.pos s ≠ 0 := sub_ne_zero.2 (ha.inj.ne hst.ne')
        have h3_re : 0 < ((l.liftMap z₁ - a.pos s) / (a.pos t - a.pos s)).re := by
          have he : (l.liftMap z₁ - a.pos s) / (a.pos t - a.pos s) = 1 + (l.liftMap z₁ - a.pos t) / (a.pos t - a.pos s) := by field_simp [hne_s]; ring
          have hn : ‖(l.liftMap z₁ - a.pos t) / (a.pos t - a.pos s)‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.2 hne_s)]; exact hnear s le_rfl
          rw [he, Complex.add_re, Complex.one_re]
          linarith [Complex.abs_re_le_norm ((l.liftMap z₁ - a.pos t) / (a.pos t - a.pos s)), neg_abs_le ((l.liftMap z₁ - a.pos t) / (a.pos t - a.pos s)).re]
        exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h3_re)
      have ha_lt : |(z₁ - (x : ℂ)).arg| < π / 4 := by simpa [z₁, Metric.mem_ball, Real.dist_eq] using hε₀_arg
      have ht_lt : |l.turn (x : ℂ) z₁ - l.turn (x : ℂ) ((x + 1 : ℝ) : ℂ)| < π / 4 := by
        simpa [z₁, Metric.mem_ball, Real.dist_eq] using hε₀_turn
      have hk0 : k = 0 := by
        by_contra hne
        have h1_le : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
        have heqK : (k : ℝ) * fullTurn = ((l.liftMap z₁ - a.pos s) / (a.pos t - a.pos s)).arg -
            (z₁ - (x : ℂ)).arg - (l.turn (x : ℂ) z₁ - l.turn (x : ℂ) ((x + 1 : ℝ) : ℂ)) := by linarith
        have hpi : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
        have hbound : |(k : ℝ) * fullTurn| < fullTurn := by
          rw [heqK, fullTurn]
          have htri1 := abs_sub (((l.liftMap z₁ - a.pos s) / (a.pos t - a.pos s)).arg - (z₁ - (x : ℂ)).arg)
            (l.turn (x : ℂ) z₁ - l.turn (x : ℂ) ((x + 1 : ℝ) : ℂ))
          have htri2 := abs_sub ((l.liftMap z₁ - a.pos s) / (a.pos t - a.pos s)).arg (z₁ - (x : ℂ)).arg
          linarith [Real.pi_pos]
        rw [abs_mul, abs_of_pos hpi] at hbound; nlinarith
      rw [hk0, Int.cast_zero, zero_mul, add_zero] at h1; exact h1
    let seg : ℝ → ℂ := fun u => ((1 - u : ℝ) : ℂ) * z₁ + (u : ℂ) * z₀
    have hseg_H : ∀ u ∈ Icc (0 : ℝ) 1, seg u ∈ H := fun u hu => by
      show 0 < (seg u).im; dsimp [seg]; simp; nlinarith [hu.1, hu.2, show 0 < z₁.im from hz₁_H, show 0 < z₀.im from hz₀_H]
    have hseg_not : ∀ u ∈ Icc (0 : ℝ) 1, l.liftMap (seg u) ∉ range a.pos := fun u hu => by
      obtain ⟨w, hw, heq⟩ := hl.1.2.1 ⟨seg u, hseg_H u hu, rfl⟩
      have hw' : l.liftMap (seg u) ∈ points l.dom :=
        (packed_injective ((hL.2.2 (seg u) ⟨subset_closure (hseg_H u hu), fun h => by have := hseg_H u hu; rw [h] at this; simp [H] at this⟩).symm.trans heq)) ▸ hw
      exact ha.sides.2.2.2.2.2.1 (connectedComponentIn_subset (a.gapRegion c) hl.2.1.choose (hl.2.1.choose_spec.2 ▸ hw')).1
    have hhom := connected_homotopy_zero_turn ha hL.1 hPL hx.ne' hs (by dsimp [seg]; fun_prop) hseg_H hseg_not
      (fun u hu => hdiff_z (seg u) (hseg_H u hu))
      (by intro β hβc hβA hβbot; have h0 : seg 0 = z₁ := by simp [seg]; rw [h0] at hβA hβbot ⊢; exact hz₁_zero β hβc hβA hβbot)
    have h1 : seg 1 = z₀ := by simp [seg]
    simpa only [h1] using hhom 1 ⟨zero_le_one, le_rfl⟩ α₀ hα₀c hα₀A hα₀bot
  -- Now split on `l.entry = pt (-1)` vs finite `l.entry = packed (a.pos s₀)`:
  by_cases hent_inf : l.entry = pt (-1)
  · -- Unbounded left: pick small `u₀ ∈ Ioo 0 v₀` so `r.pos u₀` is tiny (`‖r.pos u₀‖ < ‖z₀‖ / 2` and `Re(l.liftMap (‖r.pos u₀‖ * cis φ)) < min M₀ w₀.re`)!
    obtain ⟨S_a, hSa⟩ := eventually_atBot.1 hα₀bot
    obtain ⟨S_b, hSb⟩ := eventually_atBot.1 (hlog_b.2 (τ v₀))
    obtain ⟨B_a, hBa⟩ := exists_re_lower_Ici ha S_a
    obtain ⟨B_b, hBb⟩ := exists_re_lower_Ici hb S_b
    let M₀ : ℝ := min (min B_a B_b) w₀.re
    have hre_lim : Tendsto (fun z : ℂ => (l.liftMap z).re) (𝓝[closure H \ {0}] 0) atBot :=
      tendsto_re_liftMap_atBot_of_entry_neg_one ha hc hl hL.2.2 hent_inf
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhdsWithin_iff.1 (hre_lim.eventually (eventually_lt_atBot M₀))
    let r_max : ℝ := min (δ / 2) (z₀.im / 2)
    have hrmax_pos : 0 < r_max := lt_min (by positivity) (by have : 0 < z₀.im := hz₀_H; positivity)
    obtain ⟨u₀, hu₀_pos, hu₀_lt, hu₀_norm, hu₀_arg⟩ :=
      (self_mem_nhdsWithin.and ((Iio_mem_nhds hv₀.1 |> nhdsWithin_le_nhds).and
        ((hr_lim0 (Metric.ball_mem_nhds 0 hrmax_pos)).and
          (hr_arg_lim (Metric.ball_mem_nhds z₀.arg (by positivity : 0 < π / 4)))))).exists
    refine ⟨u₀, ⟨hu₀_pos, hu₀_lt⟩, ?_⟩
    have hu₀_Ioo : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_pos, hu₀_lt.trans hv₀.2⟩
    have hru₀_cl : r.pos u₀ ∈ closure H \ {0} := by
      obtain ⟨z, hz, hzeq⟩ := hq_cl u₀ hu₀_Ioo; show value (q.run u₀) ∈ _; rw [← hzeq]; exact hz
    let rad : ℝ := ‖r.pos u₀‖
    have hrad_pos : 0 < rad := norm_pos_iff.2 hru₀_cl.2
    have hrad_lt : rad < r_max := by simpa [rad, Metric.mem_ball, dist_zero_right] using hu₀_norm
    let φ₀ : ℝ := (r.pos u₀).arg
    have hφ₀_in : φ₀ ∈ Icc (0 : ℝ) π := ⟨Complex.arg_nonneg_iff.2
      ((isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.2 (fun u (hu : 0 < u.im) => hu.le) hru₀_cl.1),
      (Complex.arg_mem_Ioc _).2⟩
    let ζ : ℝ → ℂ := fun φ => (rad : ℂ) * cis φ
    have hζ_cl : ∀ φ ∈ Icc (0 : ℝ) φ₀, ζ φ ∈ closure H \ {0} := fun φ hφ =>
      ⟨by have him : 0 ≤ (ζ φ).im := by dsimp [ζ]; simp [cis, Complex.exp_mul_I]; exact mul_nonneg hrad_pos.le (Real.sin_nonneg_of_mem_Icc ⟨hφ.1, hφ.2.trans hφ₀_in.2⟩)
          rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨ζ φ + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; linarith,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
       mul_ne_zero (Complex.ofReal_ne_zero.2 hrad_pos.ne') (Complex.exp_ne_zero _)⟩
    have hζ_re : ∀ φ ∈ Icc (0 : ℝ) φ₀, (l.liftMap (ζ φ)).re < M₀ := fun φ hφ =>
      hδ ⟨by simp only [Metric.mem_ball, dist_zero_right, ζ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hrad_pos.le, norm_cis, mul_one]; linarith [min_le_left (δ / 2) (z₀.im / 2)], hζ_cl φ hφ⟩
    have hIm_pos : ∀ φ ∈ Icc (0 : ℝ) φ₀, 0 < (z₀ - ζ φ).im := fun φ _ => by
      have hn : ‖ζ φ‖ = rad := by dsimp [ζ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad_pos.le, norm_cis, mul_one]
      rw [Complex.sub_im]; linarith [Complex.abs_im_le_norm (ζ φ), le_abs_self (ζ φ).im, min_le_right (δ / 2) (z₀.im / 2)]
    let A : ℝ → ℝ := fun φ => (w₀ - l.liftMap (ζ φ)).arg
    let B : ℝ → ℝ := fun φ => (z₀ - ζ φ).arg + l.turn (ζ φ) z₀
    have hζ_c : Continuous ζ := continuous_const.mul (by unfold cis; fun_prop)
    have hAc : ContinuousOn A (Icc 0 φ₀) := Complex.continuousOn_arg.comp
      (continuousOn_const.sub (hL.1.comp hζ_c.continuousOn hζ_cl))
      fun φ hφ => Complex.mem_slitPlane_iff.2 (Or.inl (by rw [Complex.sub_re]; linarith [hζ_re φ hφ, min_le_right (min B_a B_b) w₀.re]))
    have hBc : ContinuousOn B (Icc 0 φ₀) :=
      (Complex.continuousOn_arg.comp (continuous_const.sub hζ_c).continuousOn
          fun φ hφ => Complex.mem_slitPlane_iff.2 (Or.inr (hIm_pos φ hφ).ne')).add
        (hPL.1.comp (hζ_c.prodMk continuous_const).continuousOn
          fun φ hφ => ⟨hζ_cl φ hφ, hz₀_cl, fun h => by have := hIm_pos φ hφ; rw [h, sub_self, Complex.zero_im] at this; exact lt_irrefl 0 this⟩)
    have hAB : ∀ φ ∈ Icc (0 : ℝ) φ₀, ArgOf (A φ) (w₀ - l.liftMap (ζ φ)) ∧ ArgOf (B φ) (w₀ - l.liftMap (ζ φ)) := fun φ hφ => by
      have hre : 0 < (w₀ - l.liftMap (ζ φ)).re := by rw [Complex.sub_re]; linarith [hζ_re φ hφ, min_le_right (min B_a B_b) w₀.re]
      have hne1 : w₀ - l.liftMap (ζ φ) ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
      have hne2 : z₀ - ζ φ ≠ 0 := fun h => by have := hIm_pos φ hφ; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
      refine ⟨⟨hne1, (Complex.norm_mul_exp_arg_mul_I _).symm⟩, ?_⟩
      have hmul : (z₀ - ζ φ) * ((w₀ - l.liftMap (ζ φ)) / (z₀ - ζ φ)) = w₀ - l.liftMap (ζ φ) := by field_simp [hne2]
      rw [← hmul]; exact argOf_product ⟨hne2, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
        (hPL.2 (ζ φ) (hζ_cl φ hφ) z₀ hz₀_cl (fun h => hne2 (sub_eq_zero.2 h.symm))).1
    have hconst := arg_lifts_sub_const isPreconnected_Icc hAc hBc hAB
      (left_mem_Icc.2 hφ₀_in.1) (right_mem_Icc.2 hφ₀_in.1)
    have hζ0 : ζ 0 = (rad : ℂ) := by simp [ζ, cis]
    have hζφ : ζ φ₀ = r.pos u₀ := Complex.norm_mul_exp_arg_mul_I (r.pos u₀)
    obtain ⟨s_rad, hs_rad, hα_rad⟩ := hbank_a_id rad hrad_pos
    have hA0 : A 0 = α₀ s_rad := by
      dsimp [A]; rw [hζ0, hs_rad]
      have hlt_S : s_rad ≤ S_a := by
        by_contra hgt; push_neg at hgt
        have := hBa s_rad hgt.le
        have h1 := hζ_re 0 ⟨le_rfl, hφ₀_in.1⟩; rw [hζ0, hs_rad] at h1
        linarith [min_le_left (min B_a B_b) w₀.re, min_le_left B_a B_b]
      exact (hSa s_rad hlt_S).symm
    have hAB0 : A 0 - B 0 = 0 := by rw [hA0]; dsimp [B]; rw [hζ0]; linarith
    have hABφ : A φ₀ = B φ₀ := by linarith
    have hAφ : A φ₀ = b.arg (τ u₀) (τ v₀) := by
      dsimp [A]; rw [hζφ, ← hτ_val u₀ hu₀_Ioo, show w₀ = b.pos (τ v₀) from (hτ_val v₀ hv₀).symm]
      have hlt_S : τ u₀ ≤ S_b := by
        by_contra hgt; push_neg at hgt
        have := hBb (τ u₀) hgt.le
        have h1 := hζ_re φ₀ ⟨hφ₀_in.1, le_rfl⟩; rw [hζφ, ← hτ_val u₀ hu₀_Ioo] at h1
        linarith [min_le_left (min B_a B_b) w₀.re, min_le_right B_a B_b]
      rw [hbArg]; exact (hSb (τ u₀) hlt_S).symm
    have hBφ : B φ₀ = (z₀ - r.pos u₀).arg + l.turn (r.pos u₀) z₀ := by dsimp [B]; rw [hζφ]
    -- Finally, `r.arg u₀ v₀ = (z₀ - r.pos u₀).arg` (both are `ArgOf (z₀ - r.pos u₀)`, and both are in `(0, π)` since `Im(z₀ - r.pos u₀) > 0`,
    -- while `|r.arg u₀ v₀ - z₀.arg| < π/4` and `|(z₀ - r.pos u₀).arg - z₀.arg| < π/2`!)
    have harg_eq : r.arg u₀ v₀ = (z₀ - r.pos u₀).arg := by
      apply arg_close_eq (hr_spec.1.2 (u₀, v₀) ⟨Ioo_subset_Ico_self hu₀_Ioo, Ioo_subset_Ico_self hv₀, hu₀_lt⟩)
        ⟨fun h => by have := hIm_pos φ₀ ⟨hφ₀_in.1, le_rfl⟩; rw [hζφ, h, Complex.zero_im] at this; exact lt_irrefl 0 this,
         (Complex.norm_mul_exp_arg_mul_I _).symm⟩
      have h1 : |r.arg u₀ v₀ - z₀.arg| < π / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hu₀_arg
      have h2 : |(z₀ - r.pos u₀).arg - z₀.arg| < π / 2 := by
        have hne_z0 : z₀ ≠ 0 := hz₀_cl.2
        have hdiv : (z₀ - r.pos u₀) / z₀ = 1 - r.pos u₀ / z₀ := by field_simp [hne_z0]
        have hnorm : ‖r.pos u₀ / z₀‖ < 1 / 2 := by
          rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hne_z0)]
          have hz_ge : z₀.im ≤ ‖z₀‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z₀)
          linarith [min_le_right (δ / 2) (z₀.im / 2)]
        have hre : 0 < ((z₀ - r.pos u₀) / z₀).re := by
          rw [hdiv, Complex.sub_re, Complex.one_re]
          linarith [Complex.abs_re_le_norm (r.pos u₀ / z₀), le_abs_self (r.pos u₀ / z₀).re]
        have hq := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
        have hA1 : ArgOf (z₀ - r.pos u₀).arg (z₀ - r.pos u₀) :=
          ⟨fun h => by have := hIm_pos φ₀ ⟨hφ₀_in.1, le_rfl⟩; rw [hζφ, h, Complex.zero_im] at this; exact lt_irrefl 0 this,
           (Complex.norm_mul_exp_arg_mul_I _).symm⟩
        have hA2 : ArgOf (z₀.arg + ((z₀ - r.pos u₀) / z₀).arg) (z₀ - r.pos u₀) := by
          have hmul : z₀ * ((z₀ - r.pos u₀) / z₀) = z₀ - r.pos u₀ := by field_simp [hne_z0]
          rw [← hmul]; exact argOf_product ⟨hne_z0, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
            ⟨fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
        have hcl : |(z₀ - r.pos u₀).arg - (z₀.arg + ((z₀ - r.pos u₀) / z₀).arg)| < fullTurn := by
          have ha1 := Complex.arg_mem_Ioc (z₀ - r.pos u₀); have ha2 := Complex.arg_mem_Ioc z₀
          have him1 : 0 < (z₀ - r.pos u₀).im := hζφ ▸ hIm_pos φ₀ ⟨hφ₀_in.1, le_rfl⟩
          have hp1 : 0 ≤ (z₀ - r.pos u₀).arg := Complex.arg_nonneg_iff.2 him1.le
          have hp2 : 0 ≤ z₀.arg := Complex.arg_nonneg_iff.2 (show 0 < z₀.im from hz₀_H).le
          rw [abs_lt] at hq; rw [fullTurn, abs_lt]; constructor <;> linarith [ha1.2, ha2.2, Real.pi_pos]
        have heq := arg_close_eq hA1 hA2 hcl
        rwa [heq, add_sub_cancel_left]
      rw [fullTurn]
      have htri : |r.arg u₀ v₀ - (z₀ - r.pos u₀).arg| ≤ |r.arg u₀ v₀ - z₀.arg| + |(z₀ - r.pos u₀).arg - z₀.arg| := by
        calc |r.arg u₀ v₀ - (z₀ - r.pos u₀).arg| = |(r.arg u₀ v₀ - z₀.arg) - ((z₀ - r.pos u₀).arg - z₀.arg)| := by ring_nf
          _ ≤ |r.arg u₀ v₀ - z₀.arg| + |(z₀ - r.pos u₀).arg - z₀.arg| := abs_sub _ _
      linarith [Real.pi_pos]
    rw [← hAφ, hABφ, hBφ, harg_eq]; ring
  · -- Finite left contact `l.entry = packed (a.pos s₀) = packed (b.pos u_in)`:
    have hne_end : l.entry ≠ l.exit := fun h => OnePoint.coe_ne_infty (0 : ℂ) (hl.1.2.2.2.1.injOn
      ((image_closure_subset_closure_image OnePoint.continuous_coe) ⟨0, by
        rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨(ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
          by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩, rfl⟩)
      (by rw [mem_closure_iff_nhds]; intro U hU; obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
          obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
          refine ⟨pt (((max R 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
          intro hmem; have := hR hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R 1 + 1)] at this
          linarith [le_max_left R 1]) h)
    have hbank_a : ∀ x > 0, ∃ s : ℝ, l.liftMap (x : ℂ) = a.pos s := fun x hx => (hbank_a_id x hx).imp fun _ h => h.1
    have hbank_c : ∀ x < 0, ∃ t : ℝ, l.liftMap (x : ℂ) = c.pos t := fun x hx => by
      have hm : l.chart (pt (x : ℂ)) ∈ bank l.chart .left := ⟨pt (x : ℂ), ⟨x, by simp [Side.ray, Side.sign]; linarith, rfl⟩, rfl⟩
      rw [← hl.2.2.2.2.2] at hm
      obtain ⟨w, ⟨t, rfl⟩, hweq⟩ := openTrace_between_subset_packed_range hc hl.2.2.2.1 hne_end hm
      exact ⟨t, packed_injective ((hL.2.2 (x : ℂ) ⟨by rw [Metric.mem_closure_iff]; intro ε hε
        exact ⟨(x : ℂ) + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; positivity,
          by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
        Complex.ofReal_ne_zero.2 hx.ne⟩).symm.trans hweq.symm)⟩
    let sA : ℝ → ℝ := fun x => if hx : 0 < x then Classical.choose (hbank_a x hx) else 0
    let tC : ℝ → ℝ := fun x => if hx : x < 0 then Classical.choose (hbank_c x hx) else 0
    have hsA_eq : ∀ x > 0, l.liftMap (x : ℂ) = a.pos (sA x) := fun x hx => by dsimp [sA]; rw [dif_pos hx]; exact Classical.choose_spec (hbank_a x hx)
    have htC_eq : ∀ x < 0, l.liftMap (x : ℂ) = c.pos (tC x) := fun x hx => by dsimp [tC]; rw [dif_pos hx]; exact Classical.choose_spec (hbank_c x hx)
    obtain ⟨s₀, t₀, hwin_a, hwin_c, hsA_lim, _⟩ :=
      exists_left_contact_of_entry_ne_neg_one ha hc hl hL.2.2 hent_inf hsA_eq htC_eq
    -- `l.entry ∈ b.packedLine.trace` (by `hcr.1.1`) gives `u_in < τ v₀` with `b.pos u_in = a.pos s₀` and `τ u → u_in` as `u → 0⁺`!
    have htb : l.entry ∈ b.packedLine.trace := hcr.1.1
    rw [packedLine_trace hb] at htb
    obtain ⟨_, ⟨ub, hub, hubeq⟩, hubpt⟩ := htb
    have hub_Ioo : ub ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hub.1 fun h0 => hent_inf (by rw [← hubpt, ← hubeq, ← h0, packedRun_zero]),
        lt_of_le_of_ne hub.2 fun h1 => ?_⟩
      have : packed (a.pos s₀) = pt 1 := hwin_a.symm.trans (by rw [← hubpt, ← hubeq, h1, packedRun_one])
      exact one_notMem_openDiamond (OnePoint.coe_injective this ▸ packedC_mem_openDiamond _)
    let u_in : ℝ := Real.log (ub / (1 - ub))
    have hwin_b : l.entry = packed (b.pos u_in) := by rw [← hubpt, ← hubeq, packedRun_Ioo b.pos hub_Ioo]; rfl
    have hab_eq : a.pos s₀ = b.pos u_in := packed_injective (hwin_a.symm.trans hwin_b)
    have hlim_lift : Tendsto l.liftMap (𝓝[closure H \ {0}] 0) (𝓝 (a.pos s₀)) :=
      tendsto_liftMap_at_zero_of_entry_eq hl hL.2.2 hwin_a
    have hτ_lim : Tendsto τ (𝓝[>] 0) (𝓝 u_in) := by
      have hlim_b : Tendsto (fun u => b.pos (τ u)) (𝓝[>] 0) (𝓝 (b.pos u_in)) := by
        rw [← hab_eq]
        have h1 : Tendsto (fun u => l.liftMap (r.pos u)) (𝓝[>] 0) (𝓝 (a.pos s₀)) :=
          hlim_lift.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim0
            (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one)))
              fun u hu => by obtain ⟨z, hz, hzeq⟩ := hq_cl u hu; show value (q.run u) ∈ _; rw [← hzeq]; exact hz))
        exact h1.congr' (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds zero_lt_one)))
          fun u hu => (hτ_val u hu).symm)
      let τ' : ℝ → ℝ := fun u => if u = 0 then u_in else τ u
      have hτ'_c : ContinuousWithinAt (fun u => b.pos (τ' u)) (Ici 0) 0 := by
        rw [ContinuousWithinAt, show τ' 0 = u_in by simp [τ']]
        have h0 : Tendsto (fun u => b.pos (τ' u)) (𝓝[{0}] 0) (𝓝 (b.pos u_in)) := by simp [τ']
        have hp : Tendsto (fun u => b.pos (τ' u)) (𝓝[>] 0) (𝓝 (b.pos u_in)) :=
          hlim_b.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) => by simp [τ', hu.ne'])
        exact (h0.sup hp).mono_left (by rw [← nhdsWithin_union]; exact nhdsWithin_mono _ fun x hx => (eq_or_lt_of_le hx).imp Eq.symm id)
      have h := (properLine_homeo_inv_continuous hb hτ'_c left_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      rw [show τ' 0 = u_in by simp [τ']] at h
      exact h.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) => by simp [τ', hu.ne'])
    have hu_in_lt : u_in < τ v₀ := by
      -- Since `τ` is strictly increasing on `Ioo 0 1` and `τ u → u_in` as `u → 0⁺`, `u_in < τ (v₀/2) < τ v₀`!
      have hv2 : v₀ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv₀.1], by linarith [hv₀.2]⟩
      have hle : u_in ≤ τ (v₀ / 2) := ge_of_tendsto hτ_lim
        (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hv2.1)))
          fun u hu => (hτ_mono ⟨hu.1, hu.2.trans hv2.2⟩ hv2 hu.2).le)
      exact hle.trans_lt (hτ_mono hv2 hv₀ (by linarith [hv₀.1]))
    -- Key zero-winding equality `α₀ s₀ = b.arg u_in (τ v₀)`:
    -- Look at `w₀ = b.pos (τ v₀) ∈ points l.dom ⊆ upSet a.pos ∩ downSet c.pos`, and let `β_b(u) := b.arg u (τ v₀)` for `u < τ v₀`!
    -- Wait: `b.pos u` is disjoint from `w₀` for ALL `u ≤ u_in` (since `u_in < τ v₀` and `b.pos` is injective!),
    -- and by the EXACT same `Λ_b = a[s_*, s₀] ∪ b[u_*, u_in]⁻¹ ∪ [b u_*, a s_*]` zero-winding loop (disjoint from `points l.dom ∪ a '' Ici s₁`
    -- by `contact_order_iff` with `f = b`!!), `α₀ s₀ = b.arg u_in (τ v₀)`!
    have hα_b_eq : α₀ s₀ = b.arg u_in (τ v₀) := by
      -- Apply the zero-winding loop `Λ_b` with `b.pos '' Iic u_in` in place of `c.pos '' Iic t₀`:
      -- Note `b.pos '' Iic u_in` is disjoint from `points l.dom` (because `b.pos '' Iic u_in ⊆ (b.packedLine.between l.entry l.exit).traceᶜ ∪ {l.entry}`,
      -- and by `hcr.2.1`, `(b.packedLine.between l.entry l.exit).trace = b.packedLine.trace ∩ closure l.room`, so NO `b.pos u` for `u ≤ u_in` lies in `points l.dom`!),
      -- AND disjoint from `a.pos '' Ici s₁` when bounded (by `contact_order_iff` applied to `f = b`!).
      have hbIic_disj_dom : ∀ u ≤ u_in, b.pos u ∉ points l.dom := fun u hu hmem => by
        have htr_in : packed (b.pos u) ∈ b.packedLine.trace ∩ closure l.room :=
          ⟨(packedLine_trace hb).symm ▸ ⟨_, ⟨N24_5Ray.sig u, N24_5Ray.sig_mem u, packedRun_sig b.pos u⟩, rfl⟩,
           subset_closure ⟨b.pos u, hmem, rfl⟩⟩
        rw [← hcr.2.1] at htr_in
        have hprec : b.packedLine.precedes l.entry (packed (b.pos u)) := by
          obtain ⟨r', hr', hreq⟩ := htr_in
          exact precedes_of_mem_between_simple (packedLine_simple hb) hcr.1 ⟨r', hr', hreq⟩
        have hle : N24_5Ray.sig u_in ≤ N24_5Ray.sig u :=
          (packedLine_precedes_iff hb (N24_5Ray.sig_mem u_in) (N24_5Ray.sig_mem u)).1 (by
            simpa only [packedRun_sig, ← packed_eq_pt_packedC, ← hwin_b] using hprec)
        have hu_eq : u = u_in := le_antisymm hu (N24_5Ray.sig_strictMono.le_iff_le.1 hle)
        subst hu_eq
        have hsub_gap : points l.dom ⊆ upSet a.pos ∩ downSet c.pos :=
          hl.2.1.choose_spec.2 ▸ connectedComponentIn_subset (a.gapRegion c) hl.2.1.choose
        exact ha.sides.2.2.2.2.2.1 (hsub_gap hmem).1 ⟨s₀, hab_eq⟩
      -- Pick `M` below `Re (points l.dom)` (and `Re (a '' Ici s₁)` if bounded) and `w₀.re`:
      have hex_M : ∃ M : ℝ, (∀ z ∈ points l.dom, M < z.re) ∧ M < w₀.re ∧
          (∃ W : Set ℂ, IsPreconnected W ∧ w₀ ∈ W ∧
            (∀ z ∈ W, M < z.re ∧ z ∉ a.pos '' Iic s₀ ∧ z ∉ b.pos '' Iic u_in) ∧
            ∀ R : ℝ, ∃ z ∈ W, R + 1 < z.re) := by
        by_cases hright_inf : l.exit = pt 1
        · -- `points l.dom` itself is preconnected, bounded below in `Re`, avoids `a '' Iic s₀` and `b '' Iic u_in`, and unbounded right!
          -- Reuse the same `B_U` lower bound on `Re (points l.dom)`!
          have hcomp_sph : IsCompact (closure l.room) := by
            rw [← hl.1.2.2.2.1.image_eq]; exact isClosed_closure.isCompact.image_of_continuousOn hl.1.2.2.1
          have hnot_neg1 : pt (-1 : ℂ) ∉ closure l.room := by
            rw [← hl.1.2.2.2.1.image_eq]; rintro ⟨x, hx, hxe⟩
            induction x using OnePoint.rec with
            | infty => rw [show l.chart pole = l.exit from rfl, hright_inf] at hxe; exact absurd (OnePoint.coe_injective hxe) (by norm_num)
            | coe z =>
              by_cases hz0 : z = 0
              · rw [hz0] at hxe; exact neg_one_notMem_openDiamond (OnePoint.coe_injective (hwin_a.symm.trans hxe) ▸ packedC_mem_openDiamond _)
              · have hzcl : z ∈ closure H \ {0} := ⟨by
                  rw [mem_closure_iff_nhds]; intro U hU
                  obtain ⟨y, hyU, ⟨w, hwH, rfl⟩⟩ := mem_closure_iff_nhds.1 hx _
                    ((OnePoint.isOpenMap_coe _ hU).mem_nhds ⟨z, mem_of_mem_nhds hU, rfl⟩)
                  obtain ⟨u', hu'U, hwu'⟩ := hyU; exact ⟨w, OnePoint.coe_injective hwu' ▸ hu'U, hwH⟩, hz0⟩
                exact neg_one_notMem_openDiamond (OnePoint.coe_injective ((hL.2.2 z hzcl).symm.trans hxe) ▸ packedC_mem_openDiamond _)
          have hcl_fin : closure l.room ⊆ pt '' closedDiamond := by
            have hsub : l.room ⊆ pt '' closedDiamond := fun _ ⟨w, _, rfl⟩ =>
              ⟨packedC w, ⟨(abs_squeeze_lt_one _).le, by rw [packedC_re, packedC_im, abs_mul, abs_of_nonneg (sub_nonneg.2 (abs_squeeze_lt_one _).le)]; nlinarith [abs_squeeze_lt_one w.im, abs_squeeze_lt_one w.re]⟩, rfl⟩
            exact (isCompact_closedDiamond.image OnePoint.continuous_coe).isClosed.closure_subset_iff.2 hsub
          have hval_c : ContinuousOn (fun x => (value x).re) (closure l.room) := fun x hx => by
            obtain ⟨w, _, rfl⟩ := hcl_fin hx
            exact (Complex.continuous_re.continuousAt.tendsto.comp (N29_1.tendsto_value_pt w)).mono_left nhdsWithin_le_nhds
          obtain ⟨xm, hxm, hmin⟩ := hcomp_sph.exists_isMinOn ⟨packed w₀, subset_closure ⟨w₀, hw₀_dom, rfl⟩⟩ hval_c
          have hgt_neg1 : -1 < (value xm).re := by
            obtain ⟨wm, hwm, hxeq⟩ := hcl_fin hxm; rw [← hxeq] at hnot_neg1 ⊢
            refine lt_of_le_of_ne (abs_le.1 hwm.1).1 fun h => hnot_neg1 ?_
            have him0 : wm.im = 0 := by have := hwm.2; rw [← h] at this; norm_num at this; exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
            exact (Complex.ext h.symm him0) ▸ rfl
          let M := min (unsqueeze (value xm).re) w₀.re - 1
          refine ⟨M, fun z hz => ?_, by linarith [min_le_right (unsqueeze (value xm).re) w₀.re],
            points l.dom, hl.1.1.2.1.2.isPreconnected, hw₀_dom, fun z hz => ⟨?_, ?_, fun ⟨u, hu, heq⟩ => hbIic_disj_dom u hu (heq ▸ hz)⟩, fun R => ?_⟩
          · have hle : (value xm).re ≤ squeeze z.re := by simpa [packedC_re] using hmin (subset_closure ⟨z, hz, rfl⟩)
            have hmem : (value xm).re ∈ Ioo (-1 : ℝ) 1 := ⟨hgt_neg1, hle.trans_lt (squeeze_mem_Ioo z.re).2⟩
            rw [← squeeze_unsqueeze hmem] at hle
            linarith [strictMono_squeeze.le_iff_le.1 hle, min_le_left (unsqueeze (value xm).re) w₀.re]
          · have hle : (value xm).re ≤ squeeze z.re := by simpa [packedC_re] using hmin (subset_closure ⟨z, hz, rfl⟩)
            have hmem : (value xm).re ∈ Ioo (-1 : ℝ) 1 := ⟨hgt_neg1, hle.trans_lt (squeeze_mem_Ioo z.re).2⟩
            rw [← squeeze_unsqueeze hmem] at hle
            linarith [strictMono_squeeze.le_iff_le.1 hle, min_le_left (unsqueeze (value xm).re) w₀.re]
          · rintro ⟨s, _, rfl⟩
            exact ha.sides.2.2.2.2.2.1 (connectedComponentIn_subset (a.gapRegion c) hl.2.1.choose (hl.2.1.choose_spec.2 ▸ hz)).1 ⟨s, rfl⟩
          · have hpole_cl : pole ∈ closure half := by
              rw [mem_closure_iff_nhds]; intro U hU; obtain ⟨K, hK, hKU⟩ := OnePoint.mem_nhds_infty_iff.1 hU
              obtain ⟨R', hR'⟩ := hK.isBounded.subset_closedBall 0
              refine ⟨pt (((max R' 1 + 1 : ℝ) : ℂ) * Complex.I), hKU ?_, ⟨_, by show 0 < _; simp; positivity, rfl⟩⟩
              intro hmem; have := hR' hmem; simp [mem_closedBall, dist_zero_right, abs_of_pos (by positivity : 0 < max R' 1 + 1)] at this
              linarith [le_max_left R' 1]
            have hpt_lim : Tendsto (fun n : ℕ => pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I)) atTop (𝓝 pole) := by
              rw [OnePoint.tendsto_nhds_infty_iff_tendsto_cocompact, ← Filter.tendsto_norm_atTop_iff_cobounded]
              exact tendsto_atTop_mono (fun n => by simp [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)])
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            have hch_lim : Tendsto (fun n : ℕ => l.chart (pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I))) atTop (𝓝 (pt 1)) := by
              rw [← hright_inf]
              exact (hl.1.2.2.1 pole hpole_cl).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpt_lim
                (Filter.Eventually.of_forall fun n => subset_closure ⟨_, by show 0 < _; simp; positivity, rfl⟩))
            have hre_lim : Tendsto (fun n : ℕ => (value (l.chart (pt ((((n : ℝ) + 1 : ℝ) : ℂ) * Complex.I)))).re) atTop (𝓝 (1 : ℝ)) :=
              (Complex.continuous_re.continuousAt.tendsto.comp (N29_1.tendsto_value_pt 1)).comp hch_lim
            obtain ⟨n, hn⟩ := eventually_atTop.1 (hre_lim.eventually (Ioi_mem_nhds (squeeze_mem_Ioo (R + 1)).2))
            obtain ⟨w, hw, heq⟩ := hl.1.2.1 ⟨_, by show 0 < _; simp; positivity, rfl⟩
            refine ⟨w, hw, strictMono_squeeze.lt_iff_lt.1 ?_⟩
            rw [heq] at hn; simpa [packedC_re] using hn
        · -- Bounded lens: use `W := points l.dom ∪ a.pos '' Ici s₁` (preconnected, unbounded right, disjoint from `a '' Iic s₀` and `b '' Iic u_in`)!
          obtain ⟨s₁, t₁, hs01, _, hw1_a, hw1_c, hU_bdd, hw1_cl⟩ :=
            exists_right_contact_of_exit_ne_one ha hc hl hright_inf hwin_a hwin_c
          obtain ⟨R_U, hR_U⟩ := hU_bdd.subset_closedBall 0
          obtain ⟨B_a, hBa⟩ := exists_re_lower_Ici ha s₁
          let M := min (min (-R_U) B_a) w₀.re - 1
          refine ⟨M, fun z hz => ?_, by linarith [min_le_right (min (-R_U) B_a) w₀.re],
            points l.dom ∪ a.pos '' Ici s₁, ?_, Or.inl hw₀_dom, ?_, fun R => ?_⟩
          · have h1 : ‖z‖ ≤ R_U := by simpa [mem_closedBall, dist_zero_right] using hR_U hz
            linarith [Complex.abs_re_le_norm z, neg_abs_le z.re, min_le_left (min (-R_U) B_a) w₀.re, min_le_left (-R_U) B_a]
          · have hI_pre : IsPreconnected (a.pos '' Ici s₁) := isPreconnected_Ici.image a.pos ha.cont.continuousOn
            have hU_cl : IsPreconnected (insert (a.pos s₁) (points l.dom)) :=
              hl.1.1.2.1.2.isPreconnected.subset_closure (subset_insert _ _) (insert_subset hw1_cl subset_closure)
            have hW_eq : points l.dom ∪ a.pos '' Ici s₁ = insert (a.pos s₁) (points l.dom) ∪ a.pos '' Ici s₁ := by
              ext z; simp only [mem_union, mem_insert_iff, mem_image, mem_Ici]; tauto
            rw [hW_eq]; exact hU_cl.union' ⟨a.pos s₁, mem_insert _ _, ⟨s₁, le_rfl, rfl⟩⟩ hI_pre
          · rintro z (hz | ⟨s, hs1, rfl⟩)
            · refine ⟨?_, fun ⟨s, _, heq⟩ => ha.sides.2.2.2.2.2.1 (connectedComponentIn_subset (a.gapRegion c) hl.2.1.choose (hl.2.1.choose_spec.2 ▸ hz)).1 ⟨s, heq⟩,
                fun ⟨u, hu, heq⟩ => hbIic_disj_dom u hu (heq ▸ hz)⟩
              have h1 : ‖z‖ ≤ R_U := by simpa [mem_closedBall, dist_zero_right] using hR_U hz
              linarith [Complex.abs_re_le_norm z, neg_abs_le z.re, min_le_left (min (-R_U) B_a) w₀.re, min_le_left (-R_U) B_a]
            · refine ⟨by linarith [hBa s hs1, min_le_left (min (-R_U) B_a) w₀.re, min_le_right (-R_U) B_a],
                fun ⟨s', hs', heq⟩ => by have := ha.inj heq; linarith, fun ⟨u, hu, heq⟩ => ?_⟩
              -- Contact `a.pos s = b.pos u` with `s ≥ s₁ > s₀` and `u ≤ u_in`:
              -- Wait: `a.pos s₁ = c.pos t₁` is a contact in `contactSet a.pos c.pos` (so also on `b.packedLine` at `u_out > u_in`!),
              -- and `a.pos s₀ = c.pos t₀ = b.pos u_in`!
              -- Even simpler: by `contact_order_iff`? Wait: `a.pos s` might not be on `c`, so use `N29_5.crosscut_sides_of_line`
              -- at the vertical crosscut `K` through `packedC (a.pos s₀)`!!
              -- Under `K`: `b.pos '' Iio u_in ⊆ K.leftHalf` and `a.pos '' Ioi s₀ ⊆ K.rightHalf` (`Disjoint K.leftHalf K.rightHalf`!)!
              obtain ⟨K⟩ := N29_5.exists_verticalCrosscut ha hb hc hbet ⟨a.pos s₀, ⟨s₀, rfl⟩, rfl⟩
                ⟨c.pos t₀, ⟨t₀, rfl⟩, by rw [packed_injective (hwin_a.symm.trans hwin_c)]⟩
              have hord := N29_5.sides_ordered_of_between ha hb hc hbet
              have ha_in : range a.pos ⊆ closure (upSet a.pos) ∩ closure (downSet c.pos) :=
                fun z hz => ⟨(ha.subset_closure_sides hz).1, hord.2.2.1 hz⟩
              have hside_a := N29_5.crosscut_sides_of_line ha hb hc ha hbet ha_in K (N24_5Ray.sig_mem s₀)
                (by rw [packedRun_sig])
              have hside_b := N29_5.crosscut_sides_of_line ha hb hc hb hbet hbet K (N24_5Ray.sig_mem u_in)
                (by rw [packedRun_sig, hab_eq])
              rcases eq_or_lt_of_le hu with rfl | hu_lt
              · have := ha.inj (heq.trans hab_eq.symm); linarith
              · have h1 := hside_a.2 (N24_5Ray.sig s) ⟨N24_5Ray.sig_strictMono (hs01.trans_le hs1), (N24_5Ray.sig_lt_one s).le⟩
                have h2 := hside_b.1 (N24_5Ray.sig u) ⟨(N24_5Ray.sig_pos u).le, N24_5Ray.sig_strictMono hu_lt⟩
                rw [packedRun_sig, packedRun_sig, ← heq] at h2
                exact Set.disjoint_left.1 (K.split_openDiamond ha hc).2.1 h2 h1
          · obtain ⟨s_big, hs_ge, hs_re⟩ := ((eventually_ge_atTop s₁).and (ha.hi.eventually (eventually_gt_atTop (R + 1)))).exists
            exact ⟨a.pos s_big, Or.inr ⟨s_big, hs_ge, rfl⟩, hs_re⟩
      obtain ⟨M, _, hM_w0, W, hW_pre, hw₀_W, hW_prop, hW_big⟩ := hex_M
      obtain ⟨s_star, hs_lt, hs_M, hs_norm⟩ :=
        ((eventually_lt_atBot s₀).and ((ha.lo.eventually (eventually_lt_atBot M)).and hα₀bot)).exists
      obtain ⟨u_star, hu_lt, hu_M, hu_norm⟩ :=
        ((eventually_lt_atBot u_in).and ((hb.lo.eventually (eventually_lt_atBot M)).and (hlog_b.2 (τ v₀)))).exists
      -- Build loop `Λ_b` and compute `wind w₀ = α₀ s₀ - b.arg u_in (τ v₀) = 0`:
      let γ : ℝ → ℂ := fun u =>
        if u ≤ 1 then a.pos (s_star + u * (s₀ - s_star))
        else if u ≤ 2 then b.pos (u_in - (u - 1) * (u_in - u_star))
        else (1 - (u - 2)) • b.pos u_star + (u - 2) • a.pos s_star
      let Λ : Set ℂ := γ '' Icc 0 3
      have hγ_cont : ContinuousOn γ (Icc 0 3) := by
        have h1 : ContinuousOn (fun u : ℝ => a.pos (s_star + u * (s₀ - s_star))) (Icc 0 1) := (ha.cont.comp (by fun_prop)).continuousOn
        have h2 : ContinuousOn (fun u : ℝ => b.pos (u_in - (u - 1) * (u_in - u_star))) (Icc 1 2) := (hb.cont.comp (by fun_prop)).continuousOn
        have h3 : ContinuousOn (fun u : ℝ => (1 - (u - 2)) • b.pos u_star + (u - 2) • a.pos s_star) (Icc 2 3) := (by fun_prop : Continuous _).continuousOn
        intro u hu
        rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
        · have hnhd : Iio (1 : ℝ) ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt1)
          exact ((h1 u ⟨hu.1, hlt1.le⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhd fun x hx => by simp [γ, hx.le]) (by simp [γ, hlt1.le])
        · rw [ContinuousWithinAt]
          have hL1 : Tendsto γ (𝓝[Icc 0 1] 1) (𝓝 (γ 1)) := by
            rw [show γ 1 = a.pos s₀ by simp [γ]]
            exact (h1 1 ⟨zero_le_one, le_rfl⟩).tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => by simp [γ, hx.2])
          have hR1 : Tendsto γ (𝓝[Icc 1 2] 1) (𝓝 (γ 1)) := by
            rw [show γ 1 = b.pos u_in by simp [γ, hab_eq]]
            refine (h2 1 ⟨le_rfl, by norm_num⟩).tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
            by_cases hx1 : x ≤ 1
            · have hx_eq : x = 1 := le_antisymm hx1 hx.1; subst hx_eq; simp [γ, hab_eq]
            · simp [γ, hx1, hx.2]
          have h02 : Icc (0 : ℝ) 2 ∈ 𝓝[Icc 0 3] (1 : ℝ) :=
            Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (1 : ℝ) < 2))))
              fun x ⟨hx, h2'⟩ => ⟨hx.1, h2'.le⟩
          exact (hL1.sup hR1).mono_left (by rw [← nhdsWithin_union]; exact (nhdsWithin_mono _ fun x (hx : x ∈ Icc (0 : ℝ) 2) =>
            (le_total x 1).imp (fun h => ⟨hx.1, h⟩) (fun h => ⟨h, hx.2⟩)).trans (nhdsWithin_le_iff.2 h02))
        · rcases lt_trichotomy u 2 with hlt2 | rfl | hgt2
          · have hnhd : Ioo (1 : ℝ) 2 ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩)
            exact ((h2 u ⟨hgt1.le, hlt2.le⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnhd fun x hx => by simp [γ, not_le.2 hx.1, hx.2.le]) (by simp [γ, not_le.2 hgt1, hlt2.le])
          · rw [ContinuousWithinAt]
            have hL2 : Tendsto γ (𝓝[Icc 1 2] 2) (𝓝 (γ 2)) := by
              rw [show γ 2 = b.pos u_star by simp [γ]]
              exact (h2 2 ⟨by norm_num, le_rfl⟩).tendsto.congr' (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
                (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)))) fun x ⟨hx, h1x⟩ => by simp [γ, not_le.2 h1x, hx.2])
            have hR2 : Tendsto γ (𝓝[Icc 2 3] 2) (𝓝 (γ 2)) := by
              rw [show γ 2 = (1 - (2 - 2 : ℝ)) • b.pos u_star + (2 - 2 : ℝ) • a.pos s_star by simp [γ]]
              refine (h3 2 ⟨le_rfl, by norm_num⟩).tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
              by_cases hx2 : x ≤ 2
              · have hx_eq : x = 2 := le_antisymm hx2 hx.1; subst hx_eq; simp [γ]
              · simp [γ, show ¬x ≤ 1 by linarith, hx2]
            have h13 : Icc (1 : ℝ) 3 ∈ 𝓝[Icc 0 3] (2 : ℝ) :=
              Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2))))
                fun x ⟨hx, h1x⟩ => ⟨h1x.le, hx.2⟩
            exact (hL2.sup hR2).mono_left (by rw [← nhdsWithin_union]; exact (nhdsWithin_mono _ fun x (hx : x ∈ Icc (1 : ℝ) 3) =>
              (le_total x 2).imp (fun h => ⟨hx.1, h⟩) (fun h => ⟨h, hx.2⟩)).trans (nhdsWithin_le_iff.2 h13))
          · have hnhd : Ioi (2 : ℝ) ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt2)
            exact ((h3 u ⟨hgt2.le, hu.2⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnhd fun x hx => by simp [γ, show ¬x ≤ 1 by linarith, not_le.2 hx])
              (by simp [γ, show ¬u ≤ 1 by linarith, not_le.2 hgt2])
      have hΛ_comp : IsCompact Λ := isCompact_Icc.image_of_continuousOn hγ_cont
      have hW_disj : Disjoint W Λ := by
        rw [Set.disjoint_left]; rintro z hz ⟨u, hu, rfl⟩
        have hp := hW_prop z hz
        dsimp [γ]; split_ifs with h1 h2
        · exact hp.2.1 ⟨s_star + u * (s₀ - s_star), by nlinarith [h1, hs_lt], rfl⟩
        · exact hp.2.2 ⟨u_in - (u - 1) * (u_in - u_star), by nlinarith [not_le.1 h1, hu_lt], rfl⟩
        · have hre : ((1 - (u - 2)) • b.pos u_star + (u - 2) • a.pos s_star).re < M := by
            simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            nlinarith [hs_M, hu_M, not_le.1 h2, hu.2]
          exact not_lt.2 hp.1.le hre
      have hex_arg : ∀ z ∈ Λᶜ, ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc 0 3) ∧ ∀ u ∈ Icc 0 3, ArgOf (θ u) (z - γ u) := fun z hz => by
        let δ : unitInterval → ℂ := fun r => z - γ (3 * (r : ℝ))
        have hδc : Continuous δ := continuous_const.sub (hγ_cont.comp_continuous (continuous_const.mul continuous_subtype_val)
          fun r => ⟨by linarith [r.2.1], by linarith [r.2.2]⟩)
        have hδne : ∀ r : unitInterval, δ r ≠ 0 := fun r h0 =>
          hz ⟨3 * (r : ℝ), ⟨by linarith [r.2.1], by linarith [r.2.2]⟩, (sub_eq_zero.1 h0).symm⟩
        let cδ : C(unitInterval, Circle) := ⟨fun r => N4_2.unit (δ r),
          Continuous.subtype_mk (hδc.div (continuous_complex_ofReal.comp hδc.norm) fun r =>
            Complex.ofReal_ne_zero.2 (norm_pos_iff.2 (hδne r)).ne') fun r => (N4_2.coe_unit (hδne r)).symm⟩
        let a₀ : ℝ := (δ 0).arg
        have ha₀ : Circle.exp a₀ = cδ 0 := by
          apply Subtype.ext; change Complex.exp ((a₀ : ℂ) * Complex.I) = δ 0 / (‖δ 0‖ : ℂ)
          exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.2 (norm_pos_iff.2 (hδne 0)).ne')
            (by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I (δ 0))
        let lift := Circle.isCoveringMap_exp.liftPath cδ a₀ ha₀.symm
        refine ⟨fun u => lift (Set.projIcc 0 1 zero_le_one (u / 3)),
          (lift.continuous.comp (continuous_projIcc.comp (continuous_id.div_const 3))).continuousOn, fun u hu => ?_⟩
        have hru : (Set.projIcc 0 1 zero_le_one (u / 3) : ℝ) = u / 3 :=
          Set.projIcc_of_mem zero_le_one ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hδr : δ (Set.projIcc 0 1 zero_le_one (u / 3)) = z - γ u := by dsimp [δ]; rw [hru]; ring_nf
        exact hδr ▸ N27_2.arg_of_exp_unit (hδne _) (congrFun (Circle.isCoveringMap_exp.liftPath_lifts cδ a₀ ha₀.symm) _)
      let wind : ℂ → ℝ := fun z =>
        if hz : z ∈ Λᶜ then (Classical.choose (hex_arg z hz)) 3 - (Classical.choose (hex_arg z hz)) 0 else 0
      have hwind_eq : ∀ {z : ℂ} (hz : z ∈ Λᶜ) {θ : ℝ → ℝ} (hθc : ContinuousOn θ (Icc 0 3))
          (hθA : ∀ u ∈ Icc 0 3, ArgOf (θ u) (z - γ u)), wind z = θ 3 - θ 0 := fun {z} hz {θ} hθc hθA => by
        dsimp [wind]; rw [dif_pos hz]
        let θ₀ := Classical.choose (hex_arg z hz); have hθ₀ := Classical.choose_spec (hex_arg z hz)
        have hconst := arg_lifts_sub_const isPreconnected_Icc hθ₀.1 hθc
          (fun u hu => ⟨hθ₀.2 u hu, hθA u hu⟩) (right_mem_Icc.2 (by norm_num)) (left_mem_Icc.2 (by norm_num))
        linarith
      have hwind_loc : ∀ z ∈ Λᶜ, ∀ᶠ z' in 𝓝 z, wind z' = wind z := by
        intro z hz
        obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.1 hΛ_comp.isClosed.isOpen_compl z hz
        filter_upwards [Metric.ball_mem_nhds z (by positivity : 0 < δ / 2)] with z' hz'
        have hz'c : z' ∈ Λᶜ := hδ (Metric.ball_subset_ball (by linarith) hz')
        let θ₀ := Classical.choose (hex_arg z hz); have hθ₀ := Classical.choose_spec (hex_arg z hz)
        let q' : ℝ → ℂ := fun u => (z' - γ u) / (z - γ u)
        have hq_re : ∀ u ∈ Icc (0 : ℝ) 3, 0 < (q' u).re := fun u hu => by
          have hne : z - γ u ≠ 0 := (hθ₀.2 u hu).1
          have hδle : δ ≤ ‖z - γ u‖ := by by_contra hlt; push_neg at hlt; exact hδ (by simpa [Metric.mem_ball, Complex.dist_eq, norm_sub_rev] using hlt) ⟨u, hu, rfl⟩
          have h1 : q' u = 1 + (z' - z) / (z - γ u) := by dsimp [q']; field_simp [hne]; ring
          have h2 : ‖(z' - z) / (z - γ u)‖ < 1 / 2 := by rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hne)]; have : ‖z' - z‖ < δ / 2 := by simpa [Metric.mem_ball, Complex.dist_eq] using hz'; linarith
          rw [h1, Complex.add_re, Complex.one_re]; linarith [Complex.abs_re_le_norm ((z' - z) / (z - γ u)), neg_abs_le ((z' - z) / (z - γ u)).re]
        let θ' : ℝ → ℝ := fun u => θ₀ u + (q' u).arg
        rw [hwind_eq hz'c (hθ₀.1.add (Complex.continuousOn_arg.comp ((continuousOn_const.sub hγ_cont).div (continuousOn_const.sub hγ_cont) fun u hu => (hθ₀.2 u hu).1)
            fun u hu => Complex.mem_slitPlane_iff.2 (Or.inl (hq_re u hu))))
          (fun u hu => by
            have hne : z - γ u ≠ 0 := (hθ₀.2 u hu).1
            have hqne : q' u ≠ 0 := fun h0 => by have := hq_re u hu; rw [h0] at this; simp at this
            have hmul : (z - γ u) * q' u = z' - γ u := by dsimp [q']; field_simp [hne]
            simpa only [hmul] using argOf_product (hθ₀.2 u hu) ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩),
          hwind_eq hz hθ₀.1 hθ₀.2]
        have hγ30 : γ 3 = γ 0 := by simp [γ]
        have hq30 : q' 3 = q' 0 := by dsimp [q']; rw [hγ30]
        dsimp [θ']; rw [hq30]; ring
      obtain ⟨R_Λ, hR_Λ⟩ := hΛ_comp.isBounded.subset_closedBall 0
      obtain ⟨w_big, hw_big_W, hw_big_re⟩ := hW_big R_Λ
      have hwind_big : wind w_big = 0 := by
        have hbig_c : w_big ∈ Λᶜ := Set.disjoint_left.1 hW_disj hw_big_W
        have hre_pos : ∀ u ∈ Icc (0 : ℝ) 3, 0 < (w_big - γ u).re := fun u hu => by
          have h1 : ‖γ u‖ ≤ R_Λ := by simpa [mem_closedBall, dist_zero_right] using hR_Λ ⟨u, hu, rfl⟩
          have h2 : (γ u).re ≤ R_Λ := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h1)
          rw [Complex.sub_re]; linarith
        rw [hwind_eq hbig_c (Complex.continuousOn_arg.comp (continuousOn_const.sub hγ_cont) fun u hu => Complex.mem_slitPlane_iff.2 (Or.inl (hre_pos u hu)))
          (fun u hu => ⟨fun h0 => by have := hre_pos u hu; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this, (Complex.norm_mul_exp_arg_mul_I _).symm⟩)]
        have hγ30 : γ 3 = γ 0 := by simp [γ]
        rw [hγ30, sub_self]
      have hw0_zero : wind w₀ = 0 := by
        have hS0 : IsOpen ({z ∈ Λᶜ | wind z = 0}) := isOpen_iff_mem_nhds.2 fun z ⟨hz, h0⟩ =>
          ((hΛ_comp.isClosed.isOpen_compl.mem_nhds hz).and (hwind_loc z hz)).mono fun w ⟨hwc, hwe⟩ => ⟨hwc, hwe.trans h0⟩
        have hS1 : IsOpen ({z ∈ Λᶜ | wind z ≠ 0}) := isOpen_iff_mem_nhds.2 fun z ⟨hz, h1⟩ =>
          ((hΛ_comp.isClosed.isOpen_compl.mem_nhds hz).and (hwind_loc z hz)).mono fun w ⟨hwc, hwe⟩ => ⟨hwc, hwe.symm ▸ h1⟩
        exact (hW_pre.subset_left_of_subset_union hS0 hS1 (Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1.2)
          (fun z hz => by by_cases h0 : wind z = 0; exact Or.inl ⟨Set.disjoint_left.1 hW_disj hz, h0⟩; exact Or.inr ⟨Set.disjoint_left.1 hW_disj hz, h0⟩)
          ⟨w_big, hw_big_W, Set.disjoint_left.1 hW_disj hw_big_W, hwind_big⟩ hw₀_W).2
      -- Compute `wind w₀ = α₀ s₀ - b.arg u_in (τ v₀)`:
      have hw0_eq_b : w₀ = b.pos (τ v₀) := (hτ_val v₀ hv₀).symm
      have hb_arg_A : ∀ u ≤ u_in, ArgOf (b.arg u (τ v₀)) (w₀ - b.pos u) := fun u hu => by
        rw [hw0_eq_b, hbArg]; exact hlog_b.1.2 (u, τ v₀) ⟨mem_univ _, mem_univ _, hu.trans_lt hu_in_lt⟩
      obtain ⟨k, hk⟩ := ArcTurn.argOf_sub (hα₀A s₀) (hab_eq ▸ hb_arg_A u_in le_rfl)
      let θ : ℝ → ℝ := fun u =>
        if u ≤ 1 then α₀ (s_star + u * (s₀ - s_star))
        else if u ≤ 2 then α₀ s₀ + (b.arg (u_in - (u - 1) * (u_in - u_star)) (τ v₀) - b.arg u_in (τ v₀))
        else α₀ s₀ - b.arg u_in (τ v₀) + (w₀ - ((1 - (u - 2)) • b.pos u_star + (u - 2) • a.pos s_star)).arg
      have hseg_re : ∀ u ∈ Icc (2 : ℝ) 3, 0 < (w₀ - ((1 - (u - 2)) • b.pos u_star + (u - 2) • a.pos s_star)).re := fun u hu => by
        simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        nlinarith [hs_M, hu_M, hM_w0, hu.1, hu.2]
      have hθc : ContinuousOn θ (Icc 0 3) := by
        have h1 : ContinuousOn (fun u : ℝ => α₀ (s_star + u * (s₀ - s_star))) (Icc 0 1) := (hα₀c.comp (by fun_prop)).continuousOn
        have h2 : ContinuousOn (fun u : ℝ => α₀ s₀ + (b.arg (u_in - (u - 1) * (u_in - u_star)) (τ v₀) - b.arg u_in (τ v₀))) (Icc 1 2) := by
          rw [hbArg]
          exact continuousOn_const.add ((hlog_b.1.1.comp ((by fun_prop : Continuous fun u : ℝ => (u_in - (u - 1) * (u_in - u_star), τ v₀)).continuousOn)
            fun u hu => ⟨mem_univ _, mem_univ _, by nlinarith [hu.1, hu_lt, hu_in_lt]⟩).sub continuousOn_const)
        have h3 : ContinuousOn (fun u : ℝ => α₀ s₀ - b.arg u_in (τ v₀) + (w₀ - ((1 - (u - 2)) • b.pos u_star + (u - 2) • a.pos s_star)).arg) (Icc 2 3) :=
          continuousOn_const.add (Complex.continuousOn_arg.comp (by fun_prop : Continuous _).continuousOn
            fun u hu => Complex.mem_slitPlane_iff.2 (Or.inl (hseg_re u hu)))
        intro u hu
        rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
        · have hnhd : Iio (1 : ℝ) ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt1)
          exact ((h1 u ⟨hu.1, hlt1.le⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhd fun x hx => by simp [θ, hx.le]) (by simp [θ, hlt1.le])
        · rw [ContinuousWithinAt]
          have hL1 : Tendsto θ (𝓝[Icc 0 1] 1) (𝓝 (θ 1)) := by
            rw [show θ 1 = α₀ s₀ by simp [θ]]
            exact (h1 1 ⟨zero_le_one, le_rfl⟩).tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => by simp [θ, hx.2])
          have hR1 : Tendsto θ (𝓝[Icc 1 2] 1) (𝓝 (θ 1)) := by
            rw [show θ 1 = α₀ s₀ + (b.arg u_in (τ v₀) - b.arg u_in (τ v₀)) by simp [θ]]
            refine (h2 1 ⟨le_rfl, by norm_num⟩).tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
            by_cases hx1 : x ≤ 1
            · have hx_eq : x = 1 := le_antisymm hx1 hx.1; subst hx_eq; simp [θ]
            · simp [θ, hx1, hx.2]
          have h02 : Icc (0 : ℝ) 2 ∈ 𝓝[Icc 0 3] (1 : ℝ) :=
            Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (1 : ℝ) < 2))))
              fun x ⟨hx, h2'⟩ => ⟨hx.1, h2'.le⟩
          exact (hL1.sup hR1).mono_left (by rw [← nhdsWithin_union]; exact (nhdsWithin_mono _ fun x (hx : x ∈ Icc (0 : ℝ) 2) =>
            (le_total x 1).imp (fun h => ⟨hx.1, h⟩) (fun h => ⟨h, hx.2⟩)).trans (nhdsWithin_le_iff.2 h02))
        · rcases lt_trichotomy u 2 with hlt2 | rfl | hgt2
          · have hnhd : Ioo (1 : ℝ) 2 ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩)
            exact ((h2 u ⟨hgt1.le, hlt2.le⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnhd fun x hx => by simp [θ, not_le.2 hx.1, hx.2.le]) (by simp [θ, not_le.2 hgt1, hlt2.le])
          · rw [ContinuousWithinAt]
            have hL2 : Tendsto θ (𝓝[Icc 1 2] 2) (𝓝 (θ 2)) := by
              rw [show θ 2 = α₀ s₀ + (b.arg u_star (τ v₀) - b.arg u_in (τ v₀)) by simp [θ]]
              exact (h2 2 ⟨by norm_num, le_rfl⟩).tendsto.congr' (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin
                (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)))) fun x ⟨hx, h1x⟩ => by simp [θ, not_le.2 h1x, hx.2])
            have hR2 : Tendsto θ (𝓝[Icc 2 3] 2) (𝓝 (θ 2)) := by
              have hbu : b.arg u_star (τ v₀) = (w₀ - b.pos u_star).arg := by rw [hbArg, hw0_eq_b]; exact hu_norm
              rw [show θ 2 = α₀ s₀ - b.arg u_in (τ v₀) + (w₀ - b.pos u_star).arg by simp [θ, hbu]; ring]
              refine (h3 2 ⟨le_rfl, by norm_num⟩).tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_)
              by_cases hx2 : x ≤ 2
              · have hx_eq : x = 2 := le_antisymm hx2 hx.1; subst hx_eq; simp [θ, hbu]; ring
              · simp [θ, show ¬x ≤ 1 by linarith, hx2]
            have h13 : Icc (1 : ℝ) 3 ∈ 𝓝[Icc 0 3] (2 : ℝ) :=
              Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2))))
                fun x ⟨hx, h1x⟩ => ⟨h1x.le, hx.2⟩
            exact (hL2.sup hR2).mono_left (by rw [← nhdsWithin_union]; exact (nhdsWithin_mono _ fun x (hx : x ∈ Icc (1 : ℝ) 3) =>
              (le_total x 2).imp (fun h => ⟨hx.1, h⟩) (fun h => ⟨h, hx.2⟩)).trans (nhdsWithin_le_iff.2 h13))
          · have hnhd : Ioi (2 : ℝ) ∈ 𝓝[Icc 0 3] u := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt2)
            exact ((h3 u ⟨hgt2.le, hu.2⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hnhd)).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnhd fun x hx => by simp [θ, show ¬x ≤ 1 by linarith, not_le.2 hx])
              (by simp [θ, show ¬u ≤ 1 by linarith, not_le.2 hgt2])
      have hθA : ∀ u ∈ Icc (0 : ℝ) 3, ArgOf (θ u) (w₀ - γ u) := fun u hu => by
        dsimp [θ, γ]; split_ifs with h1 h2
        · exact hα₀A _
        · have he : α₀ s₀ + (b.arg (u_in - (u - 1) * (u_in - u_star)) (τ v₀) - b.arg u_in (τ v₀)) =
              b.arg (u_in - (u - 1) * (u_in - u_star)) (τ v₀) + (k : ℝ) * fullTurn := by linarith
          rw [he]; exact (argOf_add_int_mul k).2 (hb_arg_A _ (by nlinarith [not_le.1 h1, hu_lt]))
        · have he : α₀ s₀ - b.arg u_in (τ v₀) + (w₀ - ((1 - (u - 2)) • b.pos u_star + (u - 2) • a.pos s_star)).arg =
              (w₀ - ((1 - (u - 2)) • b.pos u_star + (u - 2) • a.pos s_star)).arg + (k : ℝ) * fullTurn := by linarith
          rw [he]; apply (argOf_add_int_mul k).2
          have hre := hseg_re u ⟨(not_le.1 h2).le, hu.2⟩
          exact ⟨fun h0 => by rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
      have hwind_w0 := hwind_eq (Set.disjoint_left.1 hW_disj hw₀_W) hθc hθA
      have hθ0 : θ 0 = (w₀ - a.pos s_star).arg := by simp [θ, hs_norm]
      have hθ3 : θ 3 = α₀ s₀ - b.arg u_in (τ v₀) + (w₀ - a.pos s_star).arg := by simp [θ]
      rw [hθ3, hθ0] at hwind_w0; linarith
    -- Now pick tiny `u₀ ∈ Ioo 0 v₀` so `l.liftMap (‖r.pos u₀‖ * cis φ)` stays inside `ball (a.pos s₀) (‖w₀ - a.pos s₀‖ / 2)`,
    -- `|α₀ (sA ‖r.pos u₀‖) - α₀ s₀| < π/4`, `|b.arg (τ u₀) (τ v₀) - b.arg u_in (τ v₀)| < π/4`, and `|r.arg u₀ v₀ - z₀.arg| < π/4`!
    let w_in := a.pos s₀
    have hw_ne : w₀ - w_in ≠ 0 := (hα₀A s₀).1
    let δ_w : ℝ := ‖w₀ - w_in‖ / 2
    have hδw_pos : 0 < δ_w := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.1 (hlim_lift (Metric.ball_mem_nhds w_in hδw_pos))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.1
      ((hα₀c.continuousAt.tendsto.comp hsA_lim) (Metric.ball_mem_nhds (α₀ s₀) (by positivity : 0 < π / 4)))
    have hb_arg_lim : Tendsto (fun u => b.arg (τ u) (τ v₀)) (𝓝[>] 0) (𝓝 (b.arg u_in (τ v₀))) := by
      rw [hbArg]
      exact (hlog_b.1.1 (u_in, τ v₀) ⟨mem_univ _, mem_univ _, hu_in_lt⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hτ_lim.prodMk tendsto_const_nhds)
          (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hv₀.1)))
            fun u hu => ⟨mem_univ _, mem_univ _, hτ_mono ⟨hu.1, hu.2.trans hv₀.2⟩ hv₀ hu.2⟩))
    let r_max : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (z₀.im / 2)
    have hrmax_pos : 0 < r_max := lt_min (lt_min (by positivity) (by positivity)) (by have : 0 < z₀.im := hz₀_H; positivity)
    obtain ⟨u₀, hu₀_pos, hu₀_lt, hu₀_norm, hu₀_barg, hu₀_rarg⟩ :=
      (self_mem_nhdsWithin.and ((Iio_mem_nhds hv₀.1 |> nhdsWithin_le_nhds).and
        ((hr_lim0 (Metric.ball_mem_nhds 0 hrmax_pos)).and
          ((hb_arg_lim (Metric.ball_mem_nhds (b.arg u_in (τ v₀)) (by positivity : 0 < π / 4))).and
            (hr_arg_lim (Metric.ball_mem_nhds z₀.arg (by positivity : 0 < π / 4))))))).exists
    refine ⟨u₀, ⟨hu₀_pos, hu₀_lt⟩, ?_⟩
    have hu₀_Ioo : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨hu₀_pos, hu₀_lt.trans hv₀.2⟩
    have hru₀_cl : r.pos u₀ ∈ closure H \ {0} := by
      obtain ⟨z, hz, hzeq⟩ := hq_cl u₀ hu₀_Ioo; show value (q.run u₀) ∈ _; rw [← hzeq]; exact hz
    let rad : ℝ := ‖r.pos u₀‖
    have hrad_pos : 0 < rad := norm_pos_iff.2 hru₀_cl.2
    have hrad_lt : rad < r_max := by simpa [rad, Metric.mem_ball, dist_zero_right] using hu₀_norm
    let φ₀ : ℝ := (r.pos u₀).arg
    have hφ₀_in : φ₀ ∈ Icc (0 : ℝ) π := ⟨Complex.arg_nonneg_iff.2
      ((isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.2 (fun u (hu : 0 < u.im) => hu.le) hru₀_cl.1),
      (Complex.arg_mem_Ioc _).2⟩
    let ζ : ℝ → ℂ := fun φ => (rad : ℂ) * cis φ
    have hζ_cl : ∀ φ ∈ Icc (0 : ℝ) φ₀, ζ φ ∈ closure H \ {0} := fun φ hφ =>
      ⟨by have him : 0 ≤ (ζ φ).im := by dsimp [ζ]; simp [cis, Complex.exp_mul_I]; exact mul_nonneg hrad_pos.le (Real.sin_nonneg_of_mem_Icc ⟨hφ.1, hφ.2.trans hφ₀_in.2⟩)
          rw [Metric.mem_closure_iff]; intro ε hε; exact ⟨ζ φ + (ε / 2 : ℝ) * Complex.I, by show 0 < _; simp; linarith,
            by simp [Complex.dist_eq, abs_of_pos (by positivity : 0 < ε / 2)]; linarith⟩,
       mul_ne_zero (Complex.ofReal_ne_zero.2 hrad_pos.ne') (Complex.exp_ne_zero _)⟩
    let q_arc : ℝ → ℂ := fun φ => (w₀ - l.liftMap (ζ φ)) / (w₀ - w_in)
    have hq_re : ∀ φ ∈ Icc (0 : ℝ) φ₀, 0 < (q_arc φ).re := fun φ hφ => by
      have hball : ‖l.liftMap (ζ φ) - w_in‖ < δ_w := by
        simpa [Metric.mem_ball, Complex.dist_eq] using hδ₁ ⟨by
          simp only [Metric.mem_ball, dist_zero_right, ζ, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hrad_pos.le, norm_cis, mul_one]
          linarith [min_le_left (min (δ₁ / 2) (δ₂ / 2)) (z₀.im / 2), min_le_left (δ₁ / 2) (δ₂ / 2)], hζ_cl φ hφ⟩
      have h1 : q_arc φ = 1 - (l.liftMap (ζ φ) - w_in) / (w₀ - w_in) := by dsimp [q_arc]; field_simp [hw_ne]; ring
      have h2 : ‖(l.liftMap (ζ φ) - w_in) / (w₀ - w_in)‖ < 1 / 2 := by
        rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hw_ne)]; dsimp [δ_w] at hball; linarith
      rw [h1, Complex.sub_re, Complex.one_re]
      linarith [Complex.abs_re_le_norm ((l.liftMap (ζ φ) - w_in) / (w₀ - w_in)),
        le_abs_self ((l.liftMap (ζ φ) - w_in) / (w₀ - w_in)).re]
    have hIm_pos : ∀ φ ∈ Icc (0 : ℝ) φ₀, 0 < (z₀ - ζ φ).im := fun φ _ => by
      have hn : ‖ζ φ‖ = rad := by dsimp [ζ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrad_pos.le, norm_cis, mul_one]
      rw [Complex.sub_im]; linarith [Complex.abs_im_le_norm (ζ φ), le_abs_self (ζ φ).im, min_le_right (min (δ₁ / 2) (δ₂ / 2)) (z₀.im / 2)]
    let A : ℝ → ℝ := fun φ => α₀ s₀ + (q_arc φ).arg
    let B : ℝ → ℝ := fun φ => (z₀ - ζ φ).arg + l.turn (ζ φ) z₀
    have hζ_c : Continuous ζ := continuous_const.mul (by unfold cis; fun_prop)
    have hAc : ContinuousOn A (Icc 0 φ₀) := continuousOn_const.add (Complex.continuousOn_arg.comp
      ((continuousOn_const.sub (hL.1.comp hζ_c.continuousOn hζ_cl)).div_const _)
      fun φ hφ => Complex.mem_slitPlane_iff.2 (Or.inl (hq_re φ hφ)))
    have hBc : ContinuousOn B (Icc 0 φ₀) :=
      (Complex.continuousOn_arg.comp (continuous_const.sub hζ_c).continuousOn
          fun φ hφ => Complex.mem_slitPlane_iff.2 (Or.inr (hIm_pos φ hφ).ne')).add
        (hPL.1.comp (hζ_c.prodMk continuous_const).continuousOn
          fun φ hφ => ⟨hζ_cl φ hφ, hz₀_cl, fun h => by have := hIm_pos φ hφ; rw [h, sub_self, Complex.zero_im] at this; exact lt_irrefl 0 this⟩)
    have hAB : ∀ φ ∈ Icc (0 : ℝ) φ₀, ArgOf (A φ) (w₀ - l.liftMap (ζ φ)) ∧ ArgOf (B φ) (w₀ - l.liftMap (ζ φ)) := fun φ hφ => by
      have hqne : q_arc φ ≠ 0 := fun h => by have := hq_re φ hφ; rw [h, Complex.zero_re] at this; exact lt_irrefl 0 this
      have hne2 : z₀ - ζ φ ≠ 0 := fun h => by have := hIm_pos φ hφ; rw [h, Complex.zero_im] at this; exact lt_irrefl 0 this
      constructor
      · have hmul : (w₀ - w_in) * q_arc φ = w₀ - l.liftMap (ζ φ) := by dsimp [q_arc]; field_simp [hw_ne]
        rw [← hmul]; exact argOf_product (hα₀A s₀) ⟨hqne, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
      · have hmul : (z₀ - ζ φ) * ((w₀ - l.liftMap (ζ φ)) / (z₀ - ζ φ)) = w₀ - l.liftMap (ζ φ) := by field_simp [hne2]
        rw [← hmul]; exact argOf_product ⟨hne2, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
          (hPL.2 (ζ φ) (hζ_cl φ hφ) z₀ hz₀_cl (fun h => hne2 (sub_eq_zero.2 h.symm))).1
    have hconst := arg_lifts_sub_const isPreconnected_Icc hAc hBc hAB
      (left_mem_Icc.2 hφ₀_in.1) (right_mem_Icc.2 hφ₀_in.1)
    have hζ0 : ζ 0 = (rad : ℂ) := by simp [ζ, cis]
    have hζφ : ζ φ₀ = r.pos u₀ := Complex.norm_mul_exp_arg_mul_I (r.pos u₀)
    obtain ⟨s_rad, hs_rad, hα_rad⟩ := hbank_a_id rad hrad_pos
    have hs_rad_eq : s_rad = sA rad := ha.inj (hs_rad.symm.trans (hsA_eq rad hrad_pos))
    have hA0 : A 0 = α₀ s_rad := by
      apply arg_close_eq
      · have := (hAB 0 ⟨le_rfl, hφ₀_in.1⟩).1; rwa [hζ0, hs_rad] at this
      · exact hα₀A s_rad
      · have hq0 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hq_re 0 ⟨le_rfl, hφ₀_in.1⟩))
        have hclose_a : |α₀ s_rad - α₀ s₀| < π / 4 := by
          rw [hs_rad_eq]
          simpa [Metric.mem_ball, Real.dist_eq] using hδ₂ ⟨by
            simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hrad_pos]
            linarith [min_le_left (min (δ₁ / 2) (δ₂ / 2)) (z₀.im / 2), min_le_right (δ₁ / 2) (δ₂ / 2)], hrad_pos⟩
        dsimp [A]; rw [fullTurn]
        have htri : |α₀ s₀ + (q_arc 0).arg - α₀ s_rad| ≤ |α₀ s_rad - α₀ s₀| + |(q_arc 0).arg| := by
          calc |α₀ s₀ + (q_arc 0).arg - α₀ s_rad| = |(q_arc 0).arg - (α₀ s_rad - α₀ s₀)| := by ring_nf
            _ ≤ |(q_arc 0).arg| + |α₀ s_rad - α₀ s₀| := abs_sub _ _
            _ = |α₀ s_rad - α₀ s₀| + |(q_arc 0).arg| := add_comm _ _
        linarith [Real.pi_pos]
    have hAφ : A φ₀ = b.arg (τ u₀) (τ v₀) := by
      apply arg_close_eq
      · have := (hAB φ₀ ⟨hφ₀_in.1, le_rfl⟩).1
        rwa [hζφ, ← hτ_val u₀ hu₀_Ioo, show w₀ = b.pos (τ v₀) from (hτ_val v₀ hv₀).symm] at this
      · rw [hbArg]; exact hlog_b.1.2 (τ u₀, τ v₀) ⟨mem_univ _, mem_univ _, hτ_mono hu₀_Ioo hv₀ hu₀_lt⟩
      · have hqφ := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hq_re φ₀ ⟨hφ₀_in.1, le_rfl⟩))
        have hclose_b : |b.arg (τ u₀) (τ v₀) - b.arg u_in (τ v₀)| < π / 4 := by
          simpa [Metric.mem_ball, Real.dist_eq] using hu₀_barg
        dsimp [A]; rw [hα_b_eq, fullTurn]
        have htri : |b.arg u_in (τ v₀) + (q_arc φ₀).arg - b.arg (τ u₀) (τ v₀)| ≤
            |b.arg (τ u₀) (τ v₀) - b.arg u_in (τ v₀)| + |(q_arc φ₀).arg| := by
          calc |b.arg u_in (τ v₀) + (q_arc φ₀).arg - b.arg (τ u₀) (τ v₀)| =
                |(q_arc φ₀).arg - (b.arg (τ u₀) (τ v₀) - b.arg u_in (τ v₀))| := by ring_nf
            _ ≤ |(q_arc φ₀).arg| + |b.arg (τ u₀) (τ v₀) - b.arg u_in (τ v₀)| := abs_sub _ _
            _ = |b.arg (τ u₀) (τ v₀) - b.arg u_in (τ v₀)| + |(q_arc φ₀).arg| := add_comm _ _
        linarith [Real.pi_pos]
    have hAB0 : A 0 - B 0 = 0 := by rw [hA0]; dsimp [B]; rw [hζ0]; linarith
    have hABφ : A φ₀ = B φ₀ := by linarith
    have hBφ : B φ₀ = (z₀ - r.pos u₀).arg + l.turn (r.pos u₀) z₀ := by dsimp [B]; rw [hζφ]
    have harg_eq : r.arg u₀ v₀ = (z₀ - r.pos u₀).arg := by
      apply arg_close_eq (hr_spec.1.2 (u₀, v₀) ⟨Ioo_subset_Ico_self hu₀_Ioo, Ioo_subset_Ico_self hv₀, hu₀_lt⟩)
        ⟨fun h => by have := hIm_pos φ₀ ⟨hφ₀_in.1, le_rfl⟩; rw [hζφ, h, Complex.zero_im] at this; exact lt_irrefl 0 this,
         (Complex.norm_mul_exp_arg_mul_I _).symm⟩
      have h1 : |r.arg u₀ v₀ - z₀.arg| < π / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hu₀_rarg
      have h2 : |(z₀ - r.pos u₀).arg - z₀.arg| < π / 2 := by
        have hne_z0 : z₀ ≠ 0 := hz₀_cl.2
        have hdiv : (z₀ - r.pos u₀) / z₀ = 1 - r.pos u₀ / z₀ := by field_simp [hne_z0]
        have hnorm : ‖r.pos u₀ / z₀‖ < 1 / 2 := by
          rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hne_z0)]
          have hz_ge : z₀.im ≤ ‖z₀‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z₀)
          linarith [min_le_right (min (δ₁ / 2) (δ₂ / 2)) (z₀.im / 2)]
        have hre : 0 < ((z₀ - r.pos u₀) / z₀).re := by
          rw [hdiv, Complex.sub_re, Complex.one_re]
          linarith [Complex.abs_re_le_norm (r.pos u₀ / z₀), le_abs_self (r.pos u₀ / z₀).re]
        have hq := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
        have hA1 : ArgOf (z₀ - r.pos u₀).arg (z₀ - r.pos u₀) :=
          ⟨fun h => by have := hIm_pos φ₀ ⟨hφ₀_in.1, le_rfl⟩; rw [hζφ, h, Complex.zero_im] at this; exact lt_irrefl 0 this,
           (Complex.norm_mul_exp_arg_mul_I _).symm⟩
        have hA2 : ArgOf (z₀.arg + ((z₀ - r.pos u₀) / z₀).arg) (z₀ - r.pos u₀) := by
          have hmul : z₀ * ((z₀ - r.pos u₀) / z₀) = z₀ - r.pos u₀ := by field_simp [hne_z0]
          rw [← hmul]; exact argOf_product ⟨hne_z0, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
            ⟨fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
        have hcl : |(z₀ - r.pos u₀).arg - (z₀.arg + ((z₀ - r.pos u₀) / z₀).arg)| < fullTurn := by
          have ha1 := Complex.arg_mem_Ioc (z₀ - r.pos u₀); have ha2 := Complex.arg_mem_Ioc z₀
          have him1 : 0 < (z₀ - r.pos u₀).im := hζφ ▸ hIm_pos φ₀ ⟨hφ₀_in.1, le_rfl⟩
          have hp1 : 0 ≤ (z₀ - r.pos u₀).arg := Complex.arg_nonneg_iff.2 him1.le
          have hp2 : 0 ≤ z₀.arg := Complex.arg_nonneg_iff.2 (show 0 < z₀.im from hz₀_H).le
          rw [abs_lt] at hq; rw [fullTurn, abs_lt]; constructor <;> linarith [ha1.2, ha2.2, Real.pi_pos]
        have heq := arg_close_eq hA1 hA2 hcl; rwa [heq, add_sub_cancel_left]
      rw [fullTurn]
      have htri : |r.arg u₀ v₀ - (z₀ - r.pos u₀).arg| ≤ |r.arg u₀ v₀ - z₀.arg| + |(z₀ - r.pos u₀).arg - z₀.arg| := by
        calc |r.arg u₀ v₀ - (z₀ - r.pos u₀).arg| = |(r.arg u₀ v₀ - z₀.arg) - ((z₀ - r.pos u₀).arg - z₀.arg)| := by ring_nf
          _ ≤ |r.arg u₀ v₀ - z₀.arg| + |(z₀ - r.pos u₀).arg - z₀.arg| := abs_sub _ _
      linarith [Real.pi_pos]
    rw [← hAφ, hABφ, hBφ, harg_eq]; ring

end IGBlueprint.Lib.N29_7
