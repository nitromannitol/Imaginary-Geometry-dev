import IGBlueprint.Lib.N29_12FinArc
import IGBlueprint.Lib.N30_1FinRule

/-!
# IG IV, Theorem 1.7: a stopped path as finitely many simple parts

A path which is locally injective at positive times is stopped at time `T`. The curve that is recorded
is known only up to a change of time. `exists_simple_parts` covers the trace over any interval of times
by finitely many simple parts of the recorded curve, and gives each part a clock which reads the path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_12Fin

local notation "I" => unitInterval

variable {α : ℝ → ℂ}

/-- An arc over `[p, q]` is an arc over `[0, 1]`. -/
theorem arc_unit (p q : ℝ) : arc α p q = arc (fun r => α (p + (q - p) * r)) 0 1 :=
  N17_2Chart.ofFun_congr fun r => by simp

/-- An injective arc is simple, and it has a clock. -/
theorem simple_arc {p q : ℝ} (hpq : p < q) (hc : ContinuousOn α (Icc p q)) (hi : InjOn α (Icc p q)) :
    (arc α p q).Simple ∧ (arc α p q).finiteTrace = α '' Icc p q ∧
      ∃ g : ℝ → ℝ, ContinuousOn g (Ioo 0 1) ∧ StrictMonoOn g (Ioo 0 1) ∧
        MapsTo g (Ioo 0 1) (Ioo p q) ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, value ((arc α p q).run r) = α (g r) := by
  have hd : 0 < q - p := by linarith
  have hin : ∀ r ∈ Icc (0 : ℝ) 1, p + (q - p) * r ∈ Icc p q := fun r hr =>
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hl : ∀ s ∈ Ioo p q, LocArc α s := fun s hs => by
    have h1 : 0 < min (s - p) (q - s) := lt_min (by linarith [hs.1]) (by linarith [hs.2])
    have h2 : Icc (s - min (s - p) (q - s)) (s + min (s - p) (q - s)) ⊆ Icc p q :=
      Icc_subset_Icc (by linarith [min_le_left (s - p) (q - s)])
        (by linarith [min_le_right (s - p) (q - s)])
    exact ⟨_, h1, hc.mono h2, hi.mono h2⟩
  obtain ⟨E, hE, -, -, -, hrun⟩ := N30_1RawClock.exists_raw_clock (arc_moves hpq hc hl)
  rw [← arc_eq hpq.le hc] at hrun
  let G : I ≃o I := hE.orderIsoOfSurjective _ E.surjective
  have hrun' : ∀ r : I, (arc α p q).run r = pt (α (p + (q - p) * (G.symm r : I))) := fun r => by
    have h := hrun (G.symm r)
    rw [show E (G.symm r) = r from G.apply_symm_apply r] at h
    exact h
  refine ⟨fun a ha b hb hab => ?_, ?_, fun r => p + (q - p) * (G.symm (projIcc 0 1 zero_le_one r) : I),
    ?_, fun a ha b hb hab => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := (hrun' ⟨a, ha⟩).symm.trans (hab.trans (hrun' ⟨b, hb⟩))
    have h2 := hi (hin _ (G.symm ⟨a, ha⟩).2) (hin _ (G.symm ⟨b, hb⟩).2) (OnePoint.coe_injective h1)
    have h3 : ((G.symm ⟨a, ha⟩ : I) : ℝ) = (G.symm ⟨b, hb⟩ : I) :=
      mul_left_cancel₀ hd.ne' (add_left_cancel h2)
    exact congrArg Subtype.val (G.symm.injective (Subtype.ext h3))
  · ext z
    constructor
    · rintro ⟨r, hr, hz⟩
      exact ⟨_, hin _ (G.symm ⟨r, hr⟩).2, OnePoint.coe_injective ((hrun' ⟨r, hr⟩).symm.trans hz)⟩
    · rintro ⟨s, hs, rfl⟩
      have hm : (s - p) / (q - p) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hs.1]) hd.le, (div_le_one hd).2 (by linarith [hs.2])⟩
      refine ⟨(G ⟨_, hm⟩ : I), (G ⟨_, hm⟩).2, ?_⟩
      rw [hrun', G.symm_apply_apply]
      show pt (α (p + (q - p) * ((s - p) / (q - p)))) = pt (α s)
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  · exact (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp
      (G.symm.continuous.comp continuous_projIcc)))).continuousOn
  · have h1 : projIcc 0 1 zero_le_one a < projIcc 0 1 zero_le_one b := by
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self ha), projIcc_of_mem _ (Ioo_subset_Icc_self hb)]
      exact hab
    have h2 : ((G.symm (projIcc 0 1 zero_le_one a) : I) : ℝ) < G.symm (projIcc 0 1 zero_le_one b) :=
      G.symm.strictMono h1
    show p + (q - p) * _ < p + (q - p) * _
    nlinarith
  · have h0 : (0 : I) < projIcc 0 1 zero_le_one r := by
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self hr)]; exact hr.1
    have h1 : projIcc 0 1 zero_le_one r < (1 : I) := by
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self hr)]; exact hr.2
    have h2 : (0 : ℝ) < (G.symm (projIcc 0 1 zero_le_one r) : I) := by
      have := G.symm.strictMono h0
      rwa [N1_2.orderIso_zero] at this
    have h3 : ((G.symm (projIcc 0 1 zero_le_one r) : I) : ℝ) < 1 := by
      have := G.symm.strictMono h1
      rwa [N1_2.orderIso_one] at this
    exact ⟨by nlinarith, by nlinarith⟩
  · have h1 := hrun' ⟨r, Ioo_subset_Icc_self hr⟩
    show value ((arc α p q).run r) = α (p + (q - p) * (G.symm (projIcc 0 1 zero_le_one r) : I))
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hr), h1]
    rfl

/-- **A piece of a stopped path is a part of the recorded curve.** -/
theorem exists_part {T : ℝ} (hT : 0 < T) (hc : Continuous α) (hl : ∀ s > 0, LocArc α s)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ T) :
    ∃ u v : ℝ, 0 ≤ u ∧ u < v ∧ v ≤ 1 ∧ (arc α 0 T).part u v = arc α p q := by
  have hY : Continuous fun r => α (0 + (T - 0) * r) := hc.comp (by fun_prop)
  have hYl : ∀ r ∈ Ioo (0 : ℝ) 1, LocArc (fun r => α (0 + (T - 0) * r)) r := fun r hr => by
    have hf : Fol (fun r => α (0 + (T - 0) * r)) α (r - 1) (r + 1) fun r => 0 + (T - 0) * r :=
      ⟨by fun_prop, fun a _ b _ hab => by
        show 0 + (T - 0) * a < 0 + (T - 0) * b
        nlinarith, fun _ _ => rfl⟩
    exact locArc_of_germ (germ_of_fol hf ⟨by linarith, by linarith⟩)
      (hl _ (by have := mul_pos hT hr.1; simpa using this))
  obtain ⟨E, hE⟩ := part_arc hY.continuousOn hYl
  let a : I := ⟨p / T, div_nonneg hp hT.le, (div_le_one hT).2 (hpq.le.trans hq)⟩
  let b : I := ⟨q / T, div_nonneg (hp.trans hpq.le) hT.le, (div_le_one hT).2 hq⟩
  have hab : a < b := show p / T < q / T from div_lt_div_of_pos_right hpq hT
  refine ⟨E a, E b, (E a).2.1, E.strictMono hab, (E b).2.2, ?_⟩
  rw [arc_unit 0 T, hE a b hab.le]
  refine N17_2Chart.ofFun_congr fun r => ?_
  show pt (α (0 + (T - 0) * (p / T + (q / T - p / T) * r))) = pt (α (p + (q - p) * r))
  congr 2
  field_simp
  ring

/-- **Finitely many simple parts.** The path is stopped at time `T`. Its trace over `[S, R]` is the
union of finitely many simple parts of the recorded curve, and each part reads the path on a clock. If
`S = 0`, the path must be injective at its start. -/
theorem exists_simple_parts {T S R : ℝ} (hc : Continuous α) (hl : ∀ s > 0, LocArc α s) (hS : 0 ≤ S)
    (hSR : S < R) (hR : R ≤ T) (h0 : S = 0 → ∃ v > 0, InjOn α (Icc 0 v)) :
    ∃ (k : ℕ) (u v : Fin k → ℝ) (g : Fin k → ℝ → ℝ),
      (∀ i, 0 ≤ u i ∧ u i < v i ∧ v i ≤ 1 ∧ ((arc α 0 T).part (u i) (v i)).Simple) ∧
      (⋃ i, ((arc α 0 T).part (u i) (v i)).finiteTrace) = α '' Icc S R ∧
      ∀ i, ContinuousOn (g i) (Ioo 0 1) ∧ StrictMonoOn (g i) (Ioo 0 1) ∧
        MapsTo (g i) (Ioo 0 1) (Ioo S R) ∧
        ∀ r ∈ Ioo (0 : ℝ) 1, value (((arc α 0 T).part (u i) (v i)).run r) = α (g i r) := by
  have hT : 0 < T := hS.trans_lt (hSR.trans_le hR)
  -- the path is injective near every time of `[S, R]`
  have h1 : ∀ s : Icc S R, ∃ d > 0, InjOn α (Metric.ball (s : ℝ) d ∩ Icc S R) := by
    rintro ⟨s, hs⟩
    rcases (hS.trans hs.1).eq_or_lt with h | h
    · obtain ⟨v, hv, hi⟩ := h0 (le_antisymm (hs.1.trans h.ge) hS)
      refine ⟨v, hv, hi.mono fun r hr => ?_⟩
      refine ⟨hS.trans hr.2.1, ?_⟩
      have : |r - s| < v := hr.1
      rw [← h, sub_zero] at this
      exact (le_abs_self r).trans this.le
    · obtain ⟨d, hd, -, hi⟩ := hl s h
      refine ⟨d, hd, hi.mono fun r hr => ?_⟩
      have := hr.1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  choose d hd hi using h1
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := Icc S R)
    (c := fun s : Icc S R => Metric.ball (s : ℝ) (d s)) isCompact_Icc (fun _ => Metric.isOpen_ball)
    fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, Metric.mem_ball_self (hd _)⟩
  -- equal steps
  obtain ⟨n, hn⟩ := exists_nat_gt ((R - S) / δ)
  have hn0 : (0 : ℝ) < n := (div_pos (by linarith) hδ).trans hn
  set h := (R - S) / n with hh
  have hhp : 0 < h := div_pos (by linarith) hn0
  have hhδ : h < δ := by
    rw [hh, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have hnh : (n : ℝ) * h = R - S := by rw [hh]; field_simp
  let P : Fin n → ℝ := fun i => S + i * h
  have hP : ∀ i : Fin n, S ≤ P i ∧ P i + h ≤ R := fun i => by
    have h2 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have h3 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    refine ⟨?_, ?_⟩
    · show S ≤ S + _ * h
      nlinarith
    · show S + _ * h + h ≤ R
      nlinarith
  have hinj : ∀ i, InjOn α (Icc (P i) (P i + h)) := fun i => by
    obtain ⟨s, hs⟩ := hball (P i) ⟨(hP i).1, by linarith [(hP i).2]⟩
    refine (hi s).mono fun r hr => ?_
    refine ⟨hs ?_, (hP i).1.trans hr.1, hr.2.trans (hP i).2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
    linarith [hr.2]
  have h4 := fun i => simple_arc (by linarith : P i < P i + h) hc.continuousOn (hinj i)
  choose u v hu huv hv huv' using fun i => exists_part hT hc hl (hS.trans (hP i).1)
    (by linarith : P i < P i + h) ((hP i).2.trans hR)
  choose g g1 g2 g3 g4 using fun i => (h4 i).2.2
  refine ⟨n, u, v, g, fun i => ⟨hu i, huv i, hv i, ?_⟩, ?_, fun i => ⟨g1 i, g2 i, fun r hr => ?_, ?_⟩⟩
  · rw [huv' i]; exact (h4 i).1
  · ext z
    simp only [mem_iUnion, huv', fun i => (h4 i).2.1]
    constructor
    · rintro ⟨i, s, hs, rfl⟩
      exact ⟨s, ⟨(hP i).1.trans hs.1, hs.2.trans (hP i).2⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      rcases hs.2.eq_or_lt with rfl | hsR
      · have hn1 : 0 < n := by exact_mod_cast hn0
        refine ⟨⟨n - 1, by omega⟩, s, ⟨?_, ?_⟩, rfl⟩
        · show S + ((n - 1 : ℕ) : ℝ) * h ≤ s
          rw [Nat.cast_sub hn1]; push_cast; nlinarith
        · show s ≤ S + ((n - 1 : ℕ) : ℝ) * h + h
          rw [Nat.cast_sub hn1]; push_cast; nlinarith
      · have hq : 0 ≤ (s - S) / h := div_nonneg (by linarith [hs.1]) hhp.le
        have h5 := Nat.floor_le hq
        have h6 := Nat.lt_floor_add_one ((s - S) / h)
        rw [le_div_iff₀ hhp] at h5
        rw [div_lt_iff₀ hhp] at h6
        have h7 : ⌊(s - S) / h⌋₊ < n := by
          rw [Nat.floor_lt hq, div_lt_iff₀ hhp]; linarith
        refine ⟨⟨_, h7⟩, s, ⟨?_, ?_⟩, rfl⟩
        · show S + (⌊(s - S) / h⌋₊ : ℝ) * h ≤ s
          linarith
        · show s ≤ S + (⌊(s - S) / h⌋₊ : ℝ) * h + h
          linarith
  · exact ⟨(hP i).1.trans_lt (g3 i hr).1, (g3 i hr).2.trans_le (hP i).2⟩
  · rw [huv' i]; exact g4 i

/-- The recorded curve of a line stopped at time `T`. -/
theorem front_arc (a : OffRay) (T : ℝ) : a.front T = arc a.pos 0 T := rfl

end IGBlueprint.PrintedP5
