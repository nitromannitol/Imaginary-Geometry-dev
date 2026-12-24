import IGBlueprint.Lib.N69_2FinBnkGo
import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.N62_8FinStMis

/-!
# Node 69.2, `BankStep`: a strand misses a given real point

`miss_pt`: a strand does not visit a given real point if the weight is constant near the point and above `-2`. `fit_flat`: in the chart of a stage the weight is constant near a point which
is sent to a real point where the data have no jump. **`fib_miss`**: in a fibre the strand of a flow stage does not visit a given real point where the data have no jump.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Fit Geo Skel FibOK turnW)
open IGBlueprint.Lib.N43_3Fin.Cho (exists_ins base_of_ready measurableSet_meets)
open IGBlueprint.Lib.N62_8Fin (Flat ae_mark_high ae_coreSet core_facts)

variable {k : ℝ} {v w : Word} {x y C θ : ℝ} {σ : Side} {b : Steps} {u : BoundaryPlan} {f : SphereMap} {q : Curve} {l : ℝ}

/-- **A strand misses a given real point.** -/
theorem miss_pt (hk : flowing k) (hv : v.ready) (hx : x ∈ σ.ray) {ε : ℝ} (hε : 0 < ε) (hc : ∀ r, abs (r - |x|) < ε → v.cum σ r = C) (hC : -2 < C) :
    ∀ᵐ a ∂stageLaw k v, realPt x ∉ a.path.trace := by
  have hx0 : x ≠ 0 := N7_2Fin.ray_ne hx
  have hax : 0 < |x| := abs_pos.2 hx0
  obtain ⟨v', s, ho, hcum, hch, hs, hsite, -⟩ := exists_ins hk.1 hv.1 hx0
  obtain rfl : s = σ := N59_1Fin.side_unique hs hx
  have hw' : v'.ready := N5_2Fin.ready_of_cum ho fun e => by rw [hcum]; exact base_of_ready hv e
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show max 0 (|x| - ε) < |x| from max_lt hax (by linarith))
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show |x| < |x| + ε by linarith)
  have hin : ∀ r : ℝ, (c : ℝ) < r → r < d → v'.cum s r = C := fun r h1 h2 => by
    rw [hcum]
    refine hc r (abs_lt.2 ⟨?_, by linarith⟩)
    linarith [(le_max_right 0 (|x| - ε)).trans_lt hc1]
  have hcd : c < d := by exact_mod_cast hc2.trans hd1
  have hcd' : (c : ℝ) < d := by exact_mod_cast hcd
  have hmid : v'.cum s ((c + d) / 2 : ℚ) = C := hin _ (by push_cast; linarith) (by push_cast; linarith)
  have hf : Flat v' s c d := ⟨by exact_mod_cast (le_max_left 0 (|x| - ε)).trans_lt hc1, hcd, fun r h1 h2 => by
    rw [hmid]; exact hin _ (by exact_mod_cast h1) (by exact_mod_cast h2)⟩
  have h1 : ∀ᵐ a ∂stageLaw k v', realPt x ∉ a.path.trace := by
    filter_upwards [ae_mark_high hk hw' hf (by rw [hmid]; exact hC) hsite ⟨hc2, hd1⟩, ae_coreSet hk hw'] with a h h2 hm
    obtain ⟨t, ht, e⟩ := N43_3Fin.Cho.exists_time (core_facts h2).2.1.gen hm
    exact h t e
  have hm : MeasurableSet {c : Curve | realPt x ∉ c.trace} := by
    convert (measurableSet_meets (isClosed_singleton (x := realPt x))).compl using 1
    ext c
    simp [inter_singleton_nonempty]
  have h2 : ∀ᵐ c ∂chordal k v', realPt x ∉ c.trace :=
    (ae_map_iff (PathMeasurable.aemeasurable_path hk.1 ho) hm).2 h1
  rw [hch] at h2
  exact ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hv.1) h2

/-- **The weight near a real point where the data have no jump.** -/
theorem fit_flat (hk : 0 < k) (h : Fit k b u f q w l) (hx : x ∈ σ.ray) (hf : f (realPt x) = realPt y) (hq : realPt y ∉ q.trace) {c : ℝ}
    (hb : ∀ᶠ z in 𝓝[≠] y, b.value z = c) : ∃ ε > 0, ∀ r, abs (r - |x|) < ε → (turnW k w (θ - l)).cum σ r = -1 + σ.sign * (c + θ * chi k) / lam k := by
  obtain ⟨T, hT, hv⟩ := h.vis
  set v := turnW k w (θ - l) with hvd
  have hvo : v.ordered := N42_1Fin.turnW_ordered h.ord _
  have hx0 : x ≠ 0 := N7_2Fin.ray_ne hx
  have hax : 0 < |x| := abs_pos.2 hx0
  have hsx : σ.sign * |x| = x := (N62_8Fin.sign_mul_abs hx).1
  -- the real points near `x`
  have hcf : ContinuousAt (fun z : ℝ => f (realPt z)) x := by
    have h1 : ContinuousOn (fun z : ℝ => f (realPt z)) univ := h.geo.cont.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
      fun z _ => N7_3Fin.realPt_mem z
    exact h1.continuousAt univ_mem
  obtain ⟨O, hO, hOy⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hb
  have hYo : {p : Sph | p ∉ q.trace} ∩ {p : Sph | (value p).re ∈ O ∧ p ≠ pole} ∈ 𝓝 (realPt y) := by
    refine inter_mem ((N4_1.isCompact_trace q).isClosed.isOpen_compl.mem_nhds hq) (inter_mem ?_ (isOpen_ne.mem_nhds (OnePoint.coe_ne_infty _)))
    exact (Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value (OnePoint.coe_ne_infty _))).preimage_mem_nhds hO
  have h2 : ∀ᶠ z in 𝓝 x, f (realPt z) ∉ q.trace ∧ (value (f (realPt z))).re ∈ O ∧ f (realPt z) ≠ pole := by
    have := hcf.preimage_mem_nhds (by rw [hf]; exact hYo)
    exact this
  have h3 : ∀ᶠ z in 𝓝 x, z ∈ σ.ray := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 (h2.and h3)
  have key : ∀ z, z ≠ x → |z - x| < ε → z ∉ T → z ∉ v.marks → v.cum σ |z| = -1 + σ.sign * (c + θ * chi k) / lam k := fun z hz hz' hzT hzm => by
    obtain ⟨⟨a1, a2, a3⟩, a4⟩ := h4 (y := z) (by rwa [Real.dist_eq])
    have h5 : ∃ y', f (realPt z) = realPt y' := by
      rcases h.geo.bd σ z a4 with h | ⟨y', -, h⟩
      · exact absurd h a1
      · exact ⟨y', h⟩
    obtain ⟨y', hy'⟩ := h5
    have h6 := hv σ z a4 hzT y' hy' (hy' ▸ a1)
    have h7 : y' ∈ O := by rw [hy'] at a2; exact a2
    have h8 : y' ≠ y := fun e => by
      have h9 : realPt z = realPt x := h.geo.inj_seen (Or.inr (Or.inr (Or.inr ⟨σ, z, a4, rfl, a1⟩))) (Or.inr (Or.inr (Or.inr ⟨σ, x, hx, rfl, hf ▸ hq⟩)))
        (by rw [hy', hf, e])
      exact hz (N43_3Fin.realPt_injective h9)
    have h9 : b.value y' = c := hOy ⟨h7, h8⟩
    rw [N42_1Fin.cum_heights hk hvo a4 hzm, hvd, N42_1Fin.turnW_heights hk _ _ (N7_2Fin.ray_ne a4), ← h9, ← h6]
    ring_nf
  refine ⟨min ε |x|, lt_min hε hax, fun r hr => ?_⟩
  have hr1 := (abs_lt.1 (hr.trans_le (min_le_left _ _)))
  have hr2 := (abs_lt.1 (hr.trans_le (min_le_right _ _)))
  have hr0 : 0 < r := by linarith [hr2.1]
  have h5 : ((fun r => σ.sign * r) ⁻¹' (T ∪ v.marks ∪ {x})).Finite := ((hT.union (N7_1H.finite_marks v)).union (finite_singleton x)).preimage fun a _ b _ h => by
    cases σ <;> simpa [Side.sign] using h
  have h6 : ∀ᶠ t in 𝓝[>] r, t < |x| + ε := nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
  obtain ⟨t, ⟨⟨h7, h8⟩, h9⟩, h10⟩ := (((N42_1Fin.cum_right v σ r).and (N42_1Fin.avoid_finite h5 r)).and h6).and self_mem_nhdsWithin |>.exists
  have h10 : r < t := h10
  have ht0 : 0 < t := hr0.trans h10
  simp only [mem_preimage, mem_union, not_or] at h8
  have e1 : |σ.sign * t| = t := by rw [abs_mul, abs_of_pos ht0]; cases σ <;> simp [Side.sign]
  have h11 := key (σ.sign * t) h8.2 (by
    rw [← hsx, ← mul_sub, abs_mul, show |σ.sign| = 1 by cases σ <;> simp [Side.sign], one_mul, abs_lt]; constructor <;> linarith) h8.1.1 h8.1.2
  rw [← h7, ← h11, e1]

/-- The path of a strand is in the closed half-plane. -/
theorem path_sub (hk : flowing k) (hv : v.ready) : ∀ᵐ a ∂stageLaw k v, a.path.trace ⊆ closure half :=
  (ae_coreSet hk hv).mono fun _ h => N4_1.trace_path_subset (core_facts h).2.1.gen

/-- **In a fibre the strand misses a given real point.** -/
theorem fib_miss {κ : Measure HField} [IsProbabilityMeasure κ] {S : Skel} {i : BoundaryTurn} (hk : flowing k) (hF : FibOK κ k b u S) (hd : S.done = false)
    (hr : (S.turn k i).ready) {c : ℝ} (hb : ∀ᶠ z in 𝓝[≠] y, b.value z = c) (hC : ∀ σ : Side, 0 < σ.sign * y → -2 < -1 + σ.sign * (c + i.θ * chi k) / lam k) :
    ∀ᵐ h ∂κ, realPt y ∉ S.q.trace → ∀ p ∈ (S.strand k i h).path.trace, S.f p ≠ realPt y := by
  obtain ⟨hfit, -, -⟩ := hF.sst.conf hd
  have hg := hfit.geo
  have tr : ∀ {P : Stage → Prop}, (∀ᵐ a ∂stageLaw k (S.turn k i), P a) → ∀ᵐ h ∂κ, P (S.strand k i h) := fun {P} h => by
    rw [← N15_6.coupled_fst hk.1 hr.1, ← N42_1Fin.strand_law hk hF hd hr] at h
    exact ae_of_ae_map ((hF.sst.meas_strand hd i).prodMk (hF.sst.meas_src hd i)).aemeasurable (ae_of_ae_map measurable_fst.aemeasurable h)
  have hsub := tr (path_sub hk hr)
  by_cases hq : realPt y ∈ S.q.trace
  · exact Eventually.of_forall fun h h' => absurd hq h'
  have base : ∀ p ∈ closure half, S.f p = realPt y → ∃ (σ : Side) (x : ℝ), x ∈ σ.ray ∧ p = realPt x := fun p hp he => by
    rcases N7_3Fin.closed_cases hp with h1 | h1 | ⟨x, rfl⟩
    · exact absurd (he ▸ (hg.up h1).1) (real_out y)
    · rw [h1, hg.inf] at he; exact absurd he.symm (OnePoint.coe_ne_infty _)
    · by_cases hx : x = 0
      · rw [hx, show realPt 0 = pt 0 by unfold realPt; rw [Complex.ofReal_zero], hg.tip] at he
        exact absurd (he ▸ N7_3Fin.finish_mem S.q) hq
      · obtain ⟨σ, hσ⟩ := N19_2.exists_side hx; exact ⟨σ, x, hσ, rfl⟩
  by_cases hex : ∃ (σ : Side) (x : ℝ), x ∈ σ.ray ∧ S.f (realPt x) = realPt y
  swap
  · filter_upwards [hsub] with h h1 _ p hp he
    obtain ⟨σ, x, hx, rfl⟩ := base p (h1 hp) he
    exact hex ⟨σ, x, hx, he⟩
  obtain ⟨σ, x, hx, he⟩ := hex
  obtain ⟨ε, hε, h1⟩ := fit_flat (θ := i.θ) hk.1 hfit hx he hq hb
  have hy : 0 < σ.sign * y := by
    rcases hg.bd σ x hx with h | ⟨y', hy', h⟩
    · exact absurd (he ▸ h) hq
    · rwa [N43_3Fin.realPt_injective (he.symm.trans h)]
  filter_upwards [hsub, tr (miss_pt hk hr hx hε h1 (hC σ hy))] with h h2 h3 _ p hp he'
  obtain ⟨σ', x', hx', rfl⟩ := base p (h2 hp) he'
  have h4 : realPt x' = realPt x := hg.inj_seen (Or.inr (Or.inr (Or.inr ⟨σ', x', hx', rfl, he' ▸ hq⟩))) (Or.inr (Or.inr (Or.inr ⟨σ, x, hx, rfl, he ▸ hq⟩))) (he'.trans he.symm)
  exact h3 (h4 ▸ hp)

end IGBlueprint.Lib.N69_2Fin
