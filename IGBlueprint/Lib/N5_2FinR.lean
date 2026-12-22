import IGBlueprint.Lib.N5_1End
import IGBlueprint.Lib.N4_6TipClass
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N5_2FinM

/-!
# Node 5.2, final assembly, part R: real points of one stage

* `legal_record`: at a real record before the lifetime the cumulative up to the tip exceeds `-2`;
* `dead_end`: a real end point at a finite lifetime, exposed until then, has cumulative at most `-2`;
* `swallow_before`: a real point which is not exposed was swallowed before;
* `interior_time`: every time interval before the lifetime contains an interior tip;
* `run_inj`: the path of a simple stage is injective before its end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib

variable {a : Stage} {w : Word} {k : ℝ} {β : ℝ≥0 → ℝ}

/-- **At a real record before the lifetime, the cumulative up to the tip exceeds `-2`.** -/
theorem legal_record (hw : w.ordered) (hg : a.generated)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i t => a.toDrive.left w i t)
      (fun j t => a.toDrive.right w j t) β a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {s : Side}
    (hrec : NewRecord a s t) : -2 < w.cum s |(a.η t).re| := by
  have hnt := hp.isForcePath.not_threshold ht
  by_contra hle
  push Not at hle
  cases s
  · have hx : (a.η t).re < 0 := by simpa [Side.ray, Side.sign] using hrec.2.1
    refine hnt (Or.inl (le_of_eq_of_le ?_ hle))
    rw [Finset.sum_filter]
    show _ = ∑ i : Fin w.left.length, if |w.xL i| ≤ |(a.η t).re| then w.ρL i else 0
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [N4_6TipClass.left_collision_iff hg hp ht hrec i, abs_of_nonpos (hw.2.1 i),
      abs_of_neg hx, neg_le_neg_iff]
  · have hx : 0 < (a.η t).re := by simpa [Side.ray, Side.sign] using hrec.2.1
    refine hnt (Or.inr (le_of_eq_of_le ?_ hle))
    rw [Finset.sum_filter]
    show _ = ∑ j : Fin w.right.length, if |w.xR j| ≤ |(a.η t).re| then w.ρR j else 0
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [N4_6TipClass.right_collision_iff hg hp ht hrec j, abs_of_nonneg (hw.2.2.2 j),
      abs_of_pos hx]

/-- **A real end point at a finite lifetime**, exposed until then, has cumulative at most `-2`. -/
theorem dead_end (hw : w.ordered) (hg : a.generated) (hfr : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i t => a.toDrive.left w i t)
      (fun j t => a.toDrive.right w j t) β a.life) {T : ℝ≥0} (hT : (T : ℝ≥0∞) = a.life) {s : Side}
    {x : ℝ} (hx : x ∈ s.ray) (hη : a.η T = (x : ℂ))
    (hexp : ∀ t : ℝ≥0, t < T → a.toDrive.exposed x t) : w.cum s |x| ≤ -2 := by
  by_contra hlt
  push Not at hlt
  have hfp := hp.isForcePath
  have hWc : Continuous a.W := hfr.1
  cases s with
  | right =>
    have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hx
    refine N5_1End.end_core hfp hw hWc (fun i => hfr.2.1 .left i) (fun j => hfr.2.1 .right j) hg.1
      hT hx0 hη hexp ?_
    rw [← N5_1End.cum_right_eq w hw x, ← abs_of_pos hx0]
    exact hlt
  | left =>
    have hx0 : x < 0 := by simpa [Side.ray, Side.sign] using hx
    have hord : IsOrderedForceWord (-w.xR) (-w.xL) :=
      ⟨fun i j hij => neg_le_neg (hw.2.2.1 hij), fun i => neg_nonpos.2 (hw.2.2.2 i),
        fun i j hij => neg_le_neg (hw.1 hij), fun i => neg_nonneg.2 (hw.2.1 i)⟩
    refine N5_1End.end_core hp.reflect.isForcePath hord hWc.neg
      (fun i => (hfr.2.1 .right i).neg) (fun j => (hfr.2.1 .left j).neg)
      (LP.isGeneratingTrace_reflect hg.1) hT (x := -x) (by linarith) ?_
      (fun t ht => ?_) ?_
    · simp [LP.reflectC, hη]
    · exact (N15_2.exposed_negDrive a.toDrive x t).2 (hexp t ht)
    · rw [← N5_1End.cum_left_eq w hw hx0]
      exact hlt

/-- **A real point which is not exposed was swallowed.** -/
theorem swallow_before (hWc : Continuous a.W) (hW0 : a.W 0 = 0) {s : Side} {x : ℝ} (hx : x ∈ s.ray)
    {T : ℝ≥0} (hT : (T : ℝ≥0∞) ≤ a.life) (hn : ¬ a.toDrive.exposed x T) :
    ∃ t ≤ T, a.toDrive.swallows x t := by
  have hle : ∀ t, a.toDrive.swallows x t → t ≤ T := fun t h => by
    by_contra hlt
    exact hn (h.2.2.2 T (not_le.1 hlt))
  cases s with
  | right =>
    have hx0 : 0 < x := by simpa [Side.ray, Side.sign] using hx
    obtain ⟨t, ht⟩ := N2_6.exists_swallows_of_not_exposed a.toDrive hWc (by rw [hW0]; exact hx0) hn hT
    exact ⟨t, hle t ht, ht⟩
  | left =>
    have hx0 : x < 0 := by simpa [Side.ray, Side.sign] using hx
    have hnW0 : (N15_2.negDrive a.toDrive).W 0 = 0 := by
      show -a.W 0 = 0
      rw [hW0, neg_zero]
    obtain ⟨t, ht⟩ := N2_6.exists_swallows_of_not_exposed (N15_2.negDrive a.toDrive)
      (x := -x) hWc.neg (by rw [hnW0]; linarith)
      (fun h => hn ((N15_2.exposed_negDrive a.toDrive x T).1 h)) hT
    have ht' : a.toDrive.swallows x t := ⟨ht.1, ht.2.1,
      fun h => ht.2.2.1 ((N15_2.exposed_negDrive a.toDrive x t).2 h),
      fun v hv => (N15_2.exposed_negDrive a.toDrive x v).1 (ht.2.2.2 v hv)⟩
    exact ⟨t, hle t ht', ht'⟩

/-- **Every time interval before the lifetime contains an interior tip**, when the origin is marked
on both sides. -/
theorem interior_time (hg : a.generated) (hs : SimpleStage a)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (fun i t => a.toDrive.left w i t)
      (fun j t => a.toDrive.right w j t) β a.life) (h0 : ∀ s, (0 : ℝ) ∈ w.sites s) {t₁ t₂ : ℝ≥0}
    (h12 : t₁ < t₂) (h2 : (t₂ : ℝ≥0∞) ≤ a.life) :
    ∃ t, t₁ < t ∧ t < t₂ ∧ 0 < (a.η t).im := by
  have hfp := hp.isForcePath
  obtain ⟨i, hi⟩ : ∃ i, w.xL i = 0 := by
    obtain ⟨b, hb⟩ := h0 .left
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show ((0 : ℝ), b) ∈ w.left from hb)
    exact ⟨i, congrArg Prod.fst hi⟩
  obtain ⟨j, hj⟩ : ∃ j, w.xR j = 0 := by
    obtain ⟨b, hb⟩ := h0 .right
    obtain ⟨j, hj⟩ := List.mem_iff_get.1 (show ((0 : ℝ), b) ∈ w.right from hb)
    exact ⟨j, congrArg Prod.fst hj⟩
  have hnull := measure_union_null (hfp.volume_collisionL i) (hfp.volume_collisionR j)
  have hpos : 0 < volume (Ioo (t₁ : ℝ) t₂) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.2 (NNReal.coe_lt_coe.2 h12)
  obtain ⟨r, hr, hrn⟩ : ∃ r ∈ Ioo (t₁ : ℝ) t₂, r ∉ _ := by
    by_contra hall
    push Not at hall
    exact absurd (measure_mono_null hall hnull) hpos.ne'
  have hr0 : 0 ≤ r := t₁.coe_nonneg.trans hr.1.le
  have h3 : t₁ < r.toNNReal := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0]; exact hr.1
  have h4 : r.toNNReal < t₂ := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hr0]; exact hr.2
  have h5 : (r.toNNReal : ℝ≥0∞) < a.life := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 h4) h2
  refine ⟨r.toNNReal, h3, h4, lt_of_le_of_ne (hg.2.1 _ h5.le) fun him => hrn ?_⟩
  obtain ⟨s, hrec⟩ := hs.2.1 _ (lt_of_le_of_lt bot_le h3) h5 him.symm
  cases s
  · have hx : (a.η r.toNNReal).re < 0 := by simpa [Side.ray, Side.sign] using hrec.2.1
    exact Or.inl ⟨hr0, h5, ((N4_6TipClass.left_collision_iff hg hp h5 hrec i).2
      (by rw [hi]; exact hx.le)).symm⟩
  · have hx : 0 < (a.η r.toNNReal).re := by simpa [Side.ray, Side.sign] using hrec.2.1
    exact Or.inr ⟨hr0, h5, ((N4_6TipClass.right_collision_iff hg hp h5 hrec j).2
      (by rw [hj]; exact hx.le)).symm⟩

/-- **The path of a simple stage is injective before its end.** -/
theorem run_inj (hg : a.generated) (hs : SimpleStage a) (hl : 0 < a.life) :
    InjOn a.path.run (Ico (0 : ℝ) 1) := by
  obtain ⟨φ, hm, hsurj, hφ0, hφ1, hrun, hlife⟩ := path_clock hg hs hl
  intro s hs' t ht he
  obtain ⟨u, hu⟩ := hsurj ⟨s, hs'.1, hs'.2.le⟩
  obtain ⟨v, hv⟩ := hsurj ⟨t, ht.1, ht.2.le⟩
  have hu' : (φ u : ℝ) = s := congrArg Subtype.val hu
  have hv' : (φ v : ℝ) = t := congrArg Subtype.val hv
  obtain ⟨u1, u2⟩ := hlife u (by rw [hu']; exact hs'.2)
  obtain ⟨v1, v2⟩ := hlife v (by rw [hv']; exact ht.2)
  rw [← hu', ← hv', hrun, hrun, Stage.fromTime, ite_eq_left u1, Stage.fromTime, ite_eq_left v1] at he
  have h1 := hs.1 u2 v2 (OnePoint.coe_injective he)
  have h2 : (u : ℝ) = v := by
    rcases lt_trichotomy (u : ℝ) v with h | h | h
    · exact absurd h1 (N4_5I.tau_lt u.2.1 h v1).ne
    · exact h
    · exact absurd h1 (N4_5I.tau_lt v.2.1 h u1).ne'
  rw [← hu', ← hv', show u = v from Subtype.ext h2]

end IGBlueprint.Lib.N5_2Fin
