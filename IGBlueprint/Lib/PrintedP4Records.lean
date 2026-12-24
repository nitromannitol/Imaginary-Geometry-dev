import IGBlueprint.Lib.PrintedP4Chains
import IGBlueprint.Lib.N27_1FinSecant

/-!
# A stopped line and a stopped ray, rebuilt from their values at rational times

The closure of the values of a stopped flow line at rational times, together with the real line, and the closure of
the points read from the lifted logarithm of a stopped ray at rational times. Both are the closed traces, and both
families are chained.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV

/-- Whether a compact set avoids the closure of a countable family is measurable in a parameter. -/
theorem measurableSet_subset_compl_closure {X ι : Type*} [MeasurableSpace X] [Countable ι] {f : X → ι → ℂ}
    (hf : ∀ a, Measurable fun x => f x a) {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {x | K ⊆ (closure (range (f x)))ᶜ} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have e : {x | K ⊆ (closure (range (f x)))ᶜ} = ⋃ n : ℕ, ⋂ a : ι, {x | 1 / ((n : ℝ) + 1) ≤ infDist (f x a) K} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open isClosed_closure.isOpen_compl h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine ⟨n, fun a => le_of_not_gt fun ha => ?_⟩
      exact hδK (mem_thickening_iff_infDist_lt hne |>.2 (ha.trans hn)) (subset_closure (mem_range_self a))
    · rintro ⟨n, hn⟩ y hy hyc
      obtain ⟨w, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.1 hyc _ (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
      have h1 := infDist_le_dist_of_mem (x := f x a) hy
      rw [dist_comm] at h1
      exact absurd (hn a) (not_le.2 (h1.trans_lt ha))
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun a =>
    measurableSet_le measurable_const ((continuous_infDist_pt K).measurable.comp (hf a))

/-- A time is a limit of rational times before it. -/
theorem mem_closure_rat_le (t : ℝ≥0) : t ∈ closure {s : ℝ≥0 | (∃ q : ℚ≥0, s = q) ∧ s ≤ t} := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact subset_closure ⟨⟨0, by simp⟩, le_rfl⟩
  have ht0 : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show max ((t : ℝ) - ε) 0 < t from max_lt (by linarith) ht0)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast ((le_max_right _ _).trans h1.le)
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = q := by
    have h3 : (((q.toNNRat : ℚ≥0) : ℚ) : ℝ) = q := by rw [Rat.coe_toNNRat q hq]
    rw [← h3]
    norm_cast
  refine ⟨(q.toNNRat : ℚ≥0), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · rw [← NNReal.coe_le_coe, e]
    exact h2.le
  · rw [NNReal.dist_eq, e, abs_of_pos (by linarith)]
    linarith [(le_max_left _ _).trans_lt h1]

/-- The values of a stopped line at rational times, and the rational points of the real line. -/
def linePts (η : ℝ≥0 → ℂ) (σ ζ : ℝ≥0∞) : ℚ ⊕ ℚ → ℂ :=
  Sum.elim (fun a => η (min (min ((a.toNNRat : ℝ≥0) : ℝ≥0∞) σ) ζ).toNNReal) (fun b => ((b : ℝ) : ℂ))

theorem line_record (η : ℝ≥0 → ℂ) (x : ℝ) {σ ζ : ℝ≥0∞} (hσζ : σ ≤ ζ)
    (hc : ContinuousOn η {t | (t : ℝ≥0∞) ≤ ζ}) (h0 : η 0 = x) :
    closure (range (linePts η σ ζ)) = closure (η '' {t | (t : ℝ≥0∞) ≤ σ}) ∪ range ((↑) : ℝ → ℂ) ∧
      Chained (linePts η σ ζ) := by
  set D := linePts η σ ζ with hD
  have hval : ∀ a : ℚ, ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ σ ∧ D (.inl a) = η t := by
    intro a
    have h1 : min ((a.toNNRat : ℝ≥0) : ℝ≥0∞) σ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    refine ⟨(min ((a.toNNRat : ℝ≥0) : ℝ≥0∞) σ).toNNReal, ?_, ?_⟩
    · rw [ENNReal.coe_toNNReal h1]; exact min_le_right _ _
    · show η _ = _
      rw [min_eq_left ((min_le_right _ _).trans hσζ)]
  have hrat : ∀ q : ℚ≥0, ((q : ℝ≥0) : ℝ≥0∞) ≤ σ → D (.inl (q : ℚ)) = η (q : ℝ≥0) := fun q hq => by
    show η _ = _
    rw [show ((q : ℚ)).toNNRat = q from NNRat.toNNRat_coe q, min_eq_left hq, min_eq_left (hq.trans hσζ),
      ENNReal.toNNReal_coe]
  have happ : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ σ →
      η t ∈ closure (η '' {s : ℝ≥0 | (∃ q : ℚ≥0, s = q) ∧ s ≤ t}) := fun t ht => by
    refine ContinuousWithinAt.mem_closure_image ?_ (mem_closure_rat_le t)
    exact (hc t (ht.trans hσζ)).mono fun s hs => ((ENNReal.coe_le_coe.2 hs.2).trans ht).trans hσζ
  have hreal : closure (range fun b : ℚ => ((b : ℝ) : ℂ)) = range ((↑) : ℝ → ℂ) := by
    rw [show (fun b : ℚ => ((b : ℝ) : ℂ)) = ((↑) : ℝ → ℂ) ∘ ((↑) : ℚ → ℝ) from rfl, range_comp,
      Complex.isometry_ofReal.isClosedEmbedding.closure_image_eq, Rat.denseRange_cast.closure_range, image_univ]
  constructor
  · have e : range D = range (fun a => D (.inl a)) ∪ range fun b : ℚ => ((b : ℝ) : ℂ) := by
      ext w
      constructor
      · rintro ⟨a | b, rfl⟩
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr ⟨b, rfl⟩
      · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
        · exact ⟨_, rfl⟩
        · exact ⟨.inr b, rfl⟩
    rw [e, closure_union, hreal]
    congr 1
    refine Subset.antisymm (closure_mono ?_) (closure_minimal ?_ isClosed_closure)
    · rintro _ ⟨a, rfl⟩
      obtain ⟨t, ht, h1⟩ := hval a
      exact ⟨t, ht, h1.symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine closure_mono ?_ (happ t ht)
      rintro _ ⟨s, ⟨⟨q, rfl⟩, hs⟩, rfl⟩
      exact ⟨(q : ℚ), hrat q ((ENNReal.coe_le_coe.2 hs).trans ht)⟩
  · intro a b
    have htm : ∀ c : ℚ ⊕ ℚ, ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ σ ∧ (∀ a', c = .inl a' → D c = η t) := by
      rintro (a' | b')
      · obtain ⟨t, ht, h1⟩ := hval a'
        exact ⟨t, ht, fun _ _ => h1⟩
      · exact ⟨0, by simp, fun _ h => by cases h⟩
    obtain ⟨ta, hta, ha⟩ := htm a
    obtain ⟨tb, htb, hb⟩ := htm b
    let rv : ℚ ⊕ ℚ → ℝ := Sum.elim (fun _ => 0) fun b => (b : ℝ)
    obtain ⟨A, hA⟩ := exists_nat_ge (max |x| (max |rv a| |rv b|) + 1)
    have hA1 : |x| ≤ A := by linarith [le_max_left |x| (max |rv a| |rv b|)]
    have hAa : |rv a| ≤ A := by
      linarith [(le_max_left |rv a| |rv b|).trans (le_max_right |x| _)]
    have hAb : |rv b| ≤ A := by
      linarith [(le_max_right |rv a| |rv b|).trans (le_max_right |x| _)]
    have hA0 : (0 : ℝ) < A := by
      linarith [(abs_nonneg x).trans (le_max_left |x| (max |rv a| |rv b|))]
    set m := max ta tb with hm
    have hmσ : (m : ℝ≥0∞) ≤ σ := by
      rcases max_choice ta tb with h | h <;> rw [hm, h] <;> assumption
    let T : Set ℂ := η '' Iic m ∪ ((↑) : ℝ → ℂ) '' Icc (-(A : ℝ)) A
    have hcm : ContinuousOn η (Iic m) := hc.mono fun s hs => ((ENNReal.coe_le_coe.2 hs).trans hmσ).trans hσζ
    have hT : IsPreconnected T := by
      refine IsPreconnected.union (x : ℂ) ?_ ?_ (isPreconnected_Iic.image _ hcm)
        (isPreconnected_Icc.image _ continuous_ofReal.continuousOn)
      · exact ⟨0, zero_le (a := m), h0⟩
      · exact ⟨x, abs_le.1 hA1, rfl⟩
    have hTc : IsCompact T := by
      refine IsCompact.union (IsCompact.image_of_continuousOn ?_ hcm) (isCompact_Icc.image continuous_ofReal)
      rw [← Icc_bot]
      exact isCompact_Icc
    obtain ⟨M, hM⟩ := hTc.isBounded.exists_norm_le
    obtain ⟨M', hM'⟩ := exists_nat_ge M
    have hmem : ∀ (c : ℚ ⊕ ℚ) (t : ℝ≥0), t ≤ m → (∀ a', c = .inl a' → D c = η t) → |rv c| ≤ A → D c ∈ T := by
      rintro (a' | b') t ht h1 h2
      · exact Or.inl ⟨t, ht, (h1 a' rfl).symm⟩
      · exact Or.inr ⟨(b' : ℝ), abs_le.1 h2, rfl⟩
    have hdense : T ⊆ closure (range D ∩ T) := by
      rintro w (⟨t, ht, rfl⟩ | ⟨y, hy, rfl⟩)
      · refine closure_mono ?_ (happ t ((ENNReal.coe_le_coe.2 ht).trans hmσ))
        rintro _ ⟨s, ⟨⟨q, rfl⟩, hs⟩, rfl⟩
        have h1 := hrat q ((ENNReal.coe_le_coe.2 (hs.trans ht)).trans hmσ)
        exact ⟨⟨_, h1⟩, Or.inl ⟨_, hs.trans ht, rfl⟩⟩
      · have h1 : y ∈ closure (Ioo (-(A : ℝ)) A ∩ range ((↑) : ℚ → ℝ)) := by
          have hd : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
          have h2 := hd.open_subset_closure_inter (isOpen_Ioo (a := -(A : ℝ)) (b := (A : ℝ)))
          have h3 := closure_mono h2
          rw [closure_closure, closure_Ioo (by linarith : -(A : ℝ) ≠ A)] at h3
          exact h3 hy
        refine closure_mono ?_ (map_mem_closure continuous_ofReal h1 (mapsTo_image _ _))
        rintro _ ⟨s, ⟨hs, q, rfl⟩, rfl⟩
        exact ⟨⟨.inr q, rfl⟩, Or.inr ⟨_, Ioo_subset_Icc_self hs, rfl⟩⟩
    refine ⟨M', fun n => reflTransGen_of_dense hT (by positivity) (fun c hc' => (hM _ hc').trans hM') hdense
      (hmem a ta (le_max_left _ _) ha hAa) (hmem b tb (le_max_right _ _) hb hAb)⟩

/-- The points read from the lifted logarithm of a stopped ray. -/
def rayPts (g : ℚ → ℂ) (z : ℂ) : ℚ ⊕ ℚ → ℂ :=
  Sum.elim (fun a => if g a ≠ 0 then exp (g a) + z else z) fun _ => z

theorem ray_record {I : Set ℝ} {l : ℝ → ℂ} (hI : Lib.N27_1Fin.LogArc I l) (hne : I.Nonempty) (z : ℂ) (ρ : ℝ)
    {g : ℚ → ℂ} (hg : ∀ a : ℚ, g a = if min (a : ℝ) ρ ∈ I then l (min (a : ℝ) ρ) else 0) :
    closure (range (rayPts g z)) = closure ((fun t => exp (l t) + z) '' (I ∩ Iic ρ)) ∧ Chained (rayPts g z) := by
  set D := rayPts g z with hD
  set pos := fun t => exp (l t) + z with hpos
  have hlim : Tendsto pos atBot (𝓝 z) := by
    have h1 : Tendsto (fun t => exp (l t)) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_exp]
      exact Real.tendsto_exp_atBot.comp hI.far
    simpa using h1.add_const z
  obtain ⟨t0, ht0⟩ := hne
  set m0 := min t0 ρ with hm0
  have hm0I : m0 ∈ I := hI.low _ ht0 (show m0 ≤ t0 from min_le_left t0 ρ)
  have hcont : ∀ t ∈ I, ContinuousAt pos t := fun t ht =>
    ((hI.cont.continuousAt (hI.op.mem_nhds ht)).cexp).add_const z
  have hz : ∀ m : ℝ, z ∈ closure (pos '' Iic m) := fun m =>
    mem_closure_of_tendsto hlim ((eventually_le_atBot m).mono fun t ht => mem_image_of_mem _ ht)
  have happ : ∀ t ∈ I, t ≤ ρ → pos t ∈ closure (range D ∩ pos '' Iic t) := by
    intro t ht htρ
    set S : Set ℝ := {s | (∃ a : ℚ, s = a) ∧ s < t ∧ l s ≠ 0}
    have hS : t ∈ closure S := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      obtain ⟨q1, h1, h2⟩ := exists_rat_btwn (show t - ε < t by linarith)
      have key : ∀ q : ℚ, t - ε < q → (q : ℝ) < t → l q ≠ 0 → ∃ s ∈ S, dist t s < ε := fun q a b c =>
        ⟨q, ⟨⟨q, rfl⟩, b, c⟩, by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith⟩
      by_cases h0 : l q1 = 0
      · obtain ⟨q2, h3, h4⟩ := exists_rat_btwn h2
        refine key q2 (h1.trans h3) h4 fun h5 => ?_
        have h6 := hI.inj (hI.low t ht h4.le) (hI.low t ht h2.le) (h5.trans h0.symm)
        exact h3.ne' h6
      · exact key q1 h1 h2 h0
    refine closure_mono ?_ ((hcont t ht).continuousWithinAt.mem_closure_image hS)
    rintro _ ⟨s, ⟨⟨a, rfl⟩, hs, h0⟩, rfl⟩
    refine ⟨⟨.inl a, ?_⟩, mem_image_of_mem _ (show (a : ℝ) ≤ t from hs.le)⟩
    have h1 : min (a : ℝ) ρ = a := min_eq_left (hs.le.trans htρ)
    have h2 : g a = l a := by rw [hg, h1, ite_eq_left (hI.low t ht hs.le)]
    show (if g a ≠ 0 then exp (g a) + z else z) = pos a
    rw [h2, ite_eq_left h0]
  have hval : ∀ c : ℚ ⊕ ℚ, ∃ t ∈ I, t ≤ ρ ∧ ∀ m : ℝ, t ≤ m → D c ∈ closure (pos '' Iic m) := by
    rintro (a | b)
    · by_cases h1 : min (a : ℝ) ρ ∈ I
      · refine ⟨_, h1, min_le_right _ _, fun m hm => ?_⟩
        show (if g a ≠ 0 then exp (g a) + z else z) ∈ _
        split
        · rw [hg, ite_eq_left h1]
          exact subset_closure ⟨_, hm, rfl⟩
        · exact hz m
      · refine ⟨m0, hm0I, min_le_right _ _, fun m _ => ?_⟩
        show (if g a ≠ 0 then exp (g a) + z else z) ∈ _
        rw [hg, ite_eq_right h1, ite_eq_right (not_not_intro rfl)]
        exact hz m
    · exact ⟨m0, hm0I, min_le_right _ _, fun m _ => hz m⟩
  constructor
  · refine Subset.antisymm (closure_minimal ?_ isClosed_closure) (closure_minimal ?_ isClosed_closure)
    · rintro _ ⟨c, rfl⟩
      obtain ⟨t, ht, htρ, h1⟩ := hval c
      refine closure_mono ?_ (h1 t le_rfl)
      exact image_mono fun s hs => ⟨hI.low t ht hs, le_trans hs htρ⟩
    · rintro _ ⟨t, ⟨ht, htρ⟩, rfl⟩
      exact closure_mono inter_subset_left (happ t ht htρ)
  · intro a b
    obtain ⟨ta, hta, htaρ, ha⟩ := hval a
    obtain ⟨tb, htb, htbρ, hb⟩ := hval b
    set m := max ta tb with hm
    have hmI : m ∈ I := by
      rcases max_choice ta tb with h | h <;> rw [hm, h] <;> assumption
    have hmρ : m ≤ ρ := max_le htaρ htbρ
    let T := closure (pos '' Iic m)
    have hcm : ContinuousOn pos (Iic m) := fun s hs => (hcont s (hI.low m hmI hs)).continuousWithinAt
    have hT : IsPreconnected T := (isPreconnected_Iic.image _ hcm).closure
    have hdense : T ⊆ closure (range D ∩ T) := by
      refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨t, ht, rfl⟩
      refine closure_mono ?_ (happ t (hI.low m hmI ht) (le_trans ht hmρ))
      exact inter_subset_inter_right _ ((image_mono (Iic_subset_Iic.2 ht)).trans subset_closure)
    have hTb : Bornology.IsBounded T := by
      refine Bornology.IsBounded.closure ?_
      obtain ⟨t1, ht1⟩ := eventually_atBot.1 (hlim.eventually (ball_mem_nhds z one_pos))
      have hb1 : Bornology.IsBounded (pos '' Icc t1 m) :=
        (IsCompact.image_of_continuousOn isCompact_Icc (hcm.mono (Icc_subset_Iic_self (a := t1)))).isBounded
      refine ((isBounded_ball (x := z) (r := 1)).union hb1).subset ?_
      rintro _ ⟨t, ht, rfl⟩
      rcases le_total t t1 with h | h
      · exact Or.inl (ht1 t h)
      · exact Or.inr ⟨t, ⟨h, ht⟩, rfl⟩
    obtain ⟨M, hM⟩ := hTb.exists_norm_le
    obtain ⟨M', hM'⟩ := exists_nat_ge M
    exact ⟨M', fun n => reflTransGen_of_dense hT (by positivity) (fun c hc' => (hM _ hc').trans hM') hdense
      (ha m (le_max_left _ _)) (hb m (le_max_right _ _))⟩

end IGBlueprint.PrintedIV
