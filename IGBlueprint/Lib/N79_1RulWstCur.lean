import IGBlueprint.Lib.N79_1RulWstRea
import IGBlueprint.Lib.N4_6PrefixGeom
import IGBlueprint.Lib.N40_4FinHc
import IGBlueprint.Lib.N49_3FinSpl

/-!
# Step 1b of 79.1, `StopRun`: first visits, and the curve up to the stop

`Far F R`: the set `F` and all points of norm at least `R`. The first visit of it is finite, and it is the first visit of `F` if `R` is large.
`run_eq`: if the path is on the trace of the stage of the field up to each first visit of `Far F (n + 1)`, then it is a piece of the graph path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real unitInterval

namespace IGBlueprint.Lib.N79_1RulWst

open IGBlueprint IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N29_4Fin (cap_cont cap_mono cap_zero)

variable {X : HalfPath} {F : Set ℂ} {c : ℝ≥0∞} {t : ℝ≥0}

theorem firstAt_le (h : X.η t ∈ F) : firstAt F X ≤ t := sInf_le (mem_image_of_mem _ h)

theorem le_firstAt (h : ∀ s : ℝ≥0, X.η s ∈ F → c ≤ s) : c ≤ firstAt F X := by
  refine le_sInf ?_
  rintro _ ⟨s, hs, rfl⟩; exact h s hs

theorem not_before (h : (t : ℝ≥0∞) < firstAt F X) : X.η t ∉ F := fun h1 => absurd h (not_lt.2 (firstAt_le h1))

/-- The first visit is a visit. -/
theorem firstAt_mem (hX : X.valid) (hF : IsClosed F) (h : firstAt F X = t) : X.η t ∈ F := by
  by_contra h1
  have h2 : ∀ᶠ s in 𝓝 t, X.η s ∉ F := (hX.1.tendsto t).eventually (hF.isOpen_compl.mem_nhds h1)
  obtain ⟨u, hu, h3⟩ := exists_Ico_subset_of_mem_nhds h2 ⟨t + 1, lt_add_one t⟩
  have h4 : (u : ℝ≥0∞) ≤ firstAt F X := le_firstAt fun s hs => by
    by_contra h5
    have h6 : s < u := by exact_mod_cast not_le.1 h5
    rcases lt_or_ge s t with h7 | h7
    · exact not_before (by rw [h]; exact_mod_cast h7) hs
    · exact h3 ⟨h7, h6⟩ hs
  rw [h] at h4
  exact absurd hu (not_lt.2 (by exact_mod_cast h4))

theorem lt_firstAt (hX : X.valid) (hF : IsClosed F) (h : ∀ s ≤ t, X.η s ∉ F) : (t : ℝ≥0∞) < firstAt F X := by
  refine lt_of_le_of_ne (le_firstAt fun s hs => ?_) fun h1 => h t le_rfl (firstAt_mem hX hF h1.symm)
  by_contra h2
  exact h s (by exact_mod_cast (not_le.1 h2).le) hs

/-- `F` and the far points. -/
def Far (F : Set ℂ) (R : ℝ) : Set ℂ := F ∪ {z | R ≤ ‖z‖}

theorem far_closed (hF : IsClosed F) (R : ℝ) : IsClosed (Far F R) := hF.union (isClosed_le continuous_const continuous_norm)

theorem far_fin (hX : X.valid) (R : ℝ) : ((firstAt (Far F R) X).toNNReal : ℝ≥0∞) = firstAt (Far F R) X := by
  obtain ⟨t, ht⟩ := ((N29_3.tendsto_norm_of_pole hX.2.2.2.1).eventually (eventually_ge_atTop R)).exists
  exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (firstAt_le (X := X) (Or.inr ht)))

theorem far_le (R : ℝ) : firstAt (Far F R) X ≤ firstAt F X := le_firstAt fun _ hs => firstAt_le (Or.inl hs)

theorem far_ge (hX : X.valid) (h : (t : ℝ≥0∞) ≤ firstAt F X) : ∃ n : ℕ, (t : ℝ≥0∞) ≤ firstAt (Far F (n + 1)) X := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hX.1 (s := Icc 0 t)).isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine ⟨n, le_firstAt fun s hs => ?_⟩
  rcases hs with hs | hs
  · exact h.trans (firstAt_le hs)
  · by_contra h1
    have h2 : s ≤ t := by exact_mod_cast (not_le.1 h1).le
    have h3 := hM _ (mem_image_of_mem _ ⟨zero_le, h2⟩)
    have h4 : (n : ℝ) + 1 ≤ ‖X.η s‖ := hs
    linarith

/-- The points of the path up to `c` are on the curve. -/
theorem mem_run (hX : X.valid) (h : (t : ℝ≥0∞) ≤ c) : pt (X.η t) ∈ (runTo X c).trace := by
  unfold runTo
  split_ifs with hc
  · obtain ⟨r, h1, h2⟩ := N40_4Fin.hc_raw hX
    rw [h1, N19_2.trace_ofRaw]
    have h3 : (0 : ℝ) < 1 + t := by positivity
    have h4 : (t : ℝ) / (1 + t) < 1 := (div_lt_one h3).2 (by linarith)
    refine ⟨⟨t / (1 + t), by positivity, h4.le⟩, ?_⟩
    rw [h2]
    unfold N40_4Fin.hcf
    rw [ite_eq_left h4]
    congr 2
    have h5 : (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t := by field_simp; ring
    rw [h5, Real.toNNReal_coe]
  · have h1 : ContinuousOn (fun u : ℝ => pt (X.η (c.toReal * u).toNNReal)) I :=
      (OnePoint.continuous_coe.comp (hX.1.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
    rw [N1_1.ofFun_eq_rawOf h1, N15_3G1Cut.trace_ofRaw]
    have h2 : (t : ℝ) ≤ c.toReal := by
      have := ENNReal.toReal_mono hc h
      rwa [ENNReal.coe_toReal] at this
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from t.2) with h3 | h3
    · refine ⟨⟨0, by simp⟩, ?_⟩
      show pt (X.η (c.toReal * 0).toNNReal) = _
      rw [mul_zero, h3, Real.toNNReal_coe]
    · have h4 := h3.trans_le h2
      refine ⟨⟨t / c.toReal, by positivity, (div_le_one h4).2 h2⟩, ?_⟩
      show pt (X.η (c.toReal * (t / c.toReal)).toNNReal) = _
      rw [mul_div_cancel₀ _ h4.ne', Real.toNNReal_coe]

section
variable {Y : Stage} (hX : X.valid) (hi : Function.Injective X.η) (hY : Y.generated)
include hX hi hY

/-- **The curve up to a finite time** is the segment of the stage. -/
theorem runTo_seg {T : ℝ≥0} (h0 : 0 < T) (he : ∀ t ≤ T, X.η t = Y.η (X.cap t)) : runTo X T = Y.segment (X.cap T) := by
  have hm := cap_strict hX hi
  have hV : (0 : ℝ) < X.cap T := by
    have := hm h0
    rw [cap_zero hX] at this; exact_mod_cast this
  set φ : ℝ → ℝ := fun u => (X.cap ((T : ℝ) * u).toNNReal : ℝ) / X.cap T with hφ
  have hle : ∀ u ∈ I, ((T : ℝ) * u).toNNReal ≤ T := fun u hu => by
    rw [Real.toNNReal_le_iff_le_coe]; exact mul_le_of_le_one_right T.2 hu.2
  have h1 : runTo X T = Curve.ofFun ((fun s : ℝ => pt (Y.η ((X.cap T : ℝ) * s).toNNReal)) ∘ φ) := by
    unfold runTo
    rw [ite_eq_right ENNReal.coe_ne_top]
    refine N6_3.ofFun_congr fun u hu => ?_
    rw [ENNReal.coe_toReal, he _ (hle u hu)]
    show _ = pt (Y.η ((X.cap T : ℝ) * φ u).toNNReal)
    rw [hφ]; simp only []
    rw [mul_div_cancel₀ _ hV.ne', Real.toNNReal_coe]
  rw [h1]
  refine StrongMarkov.ofFun_comp' ?_ (fun u hu => ⟨by positivity, (div_le_one hV).2 (by exact_mod_cast hm.monotone (hle u hu))⟩) ?_ ?_ ?_ ?_
  · exact (OnePoint.continuous_coe.comp ((N2_5.continuous_eta_of_generated hY).comp
      (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).continuousOn
  · exact ((NNReal.continuous_coe.comp ((cap_cont hX).comp
      (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))).div_const _).continuousOn
  · intro u _ v _ huv
    refine div_le_div_of_nonneg_right ?_ hV.le
    exact_mod_cast hm.monotone (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left huv T.2))
  · simp [hφ, cap_zero hX]
  · simp only [hφ, mul_one, Real.toNNReal_coe]; exact div_self hV.ne'

/-- **The whole path.** -/
theorem hcurve_all (he : ∀ t, X.η t = Y.η (X.cap t)) (hl : ∀ t, (X.cap t : ℝ≥0∞) ≤ Y.life) : hcurve X = Y.path := by
  have hm := cap_strict hX hi
  have ht : Tendsto X.cap atTop atTop := by
    by_cases hb : BddAbove (range X.cap)
    · exfalso
      obtain ⟨K, hK⟩ : ∃ K, Tendsto X.cap atTop (𝓝 K) := ⟨_, tendsto_atTop_ciSup hm.monotone hb⟩
      have h1 : Tendsto (fun t => pt (Y.η (X.cap t))) atTop (𝓝 (pt (Y.η K))) :=
        (OnePoint.continuous_coe.tendsto _).comp (((N2_5.continuous_eta_of_generated hY).tendsto K).comp hK)
      have h2 : Tendsto (pt ∘ X.η) atTop (𝓝 (pt (Y.η K))) := h1.congr fun t => by simp only [Function.comp_apply, he t]
      exact OnePoint.coe_ne_infty _ (tendsto_nhds_unique h2 hX.2.2.2.1)
    · exact tendsto_atTop_atTop_of_monotone' hm.monotone hb
  have htop : Y.life = ⊤ := by
    by_contra h1
    obtain ⟨t, h2⟩ := (ht.eventually (eventually_gt_atTop Y.life.toNNReal)).exists
    have h3 := hl t
    rw [← ENNReal.coe_toNNReal h1, ENNReal.coe_le_coe] at h3
    exact absurd h2 (not_lt.2 h3)
  have e : (fun u : ℝ => if u < 1 then pt (X.η (u / (1 - u)).toNNReal) else pole) = Y.fromTime ∘ chg X := by
    funext u
    by_cases hu : u < 1
    · obtain ⟨h1, -, h3⟩ := chg_lt (X := X) hu
      show ite _ _ _ = Y.fromTime (chg X u)
      unfold Stage.fromTime
      rw [ite_eq_left hu, ite_eq_left h1, h3, he _]
    · show ite _ _ _ = Y.fromTime (chg X u)
      have : chg X u = 1 := by unfold chg; rw [ite_eq_right hu]
      unfold Stage.fromTime Stage.endPoint
      rw [ite_eq_right hu, this, ite_eq_right (lt_irrefl _), ite_eq_left htop]
  unfold hcurve
  rw [e]
  refine StrongMarkov.ofFun_comp' (fromTime_cont hY htop) (fun u hu => ?_) (chg_cont hX ht) (chg_mono hX) ?_ ?_
  · rcases hu.2.lt_or_eq with h | h
    · exact ⟨(chg_lt h).2.1, (chg_lt h).1.le⟩
    · unfold chg; rw [ite_eq_right (by linarith)]; exact ⟨zero_le_one, le_rfl⟩
  · unfold chg; simp [cap_zero hX]
  · unfold chg; rw [ite_eq_right (lt_irrefl _)]

end

/-- **The curve up to the stop is a piece of the graph path.** -/
theorem run_eq {q : ℝ} {w : Word} {h : HField} {Y : Stage} (hX : X.valid) (hi : Function.Injective X.η) (h0 : 0 < c) (hc : c = firstAt F X)
    (hR : ∀ n : ℕ, Reads q w h X (firstAt (Far F (n + 1)) X).toNNReal Y) :
    ∃ u ∈ Ioc (0 : ℝ) 1, (c = ⊤ → u = 1) ∧ runTo X c = (graphPath q w h).part 0 u := by
  have hm := cap_strict hX hi
  have hY := (hR 0).gen
  have key : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ c → X.η t = Y.η (X.cap t) ∧ (X.cap t : ℝ≥0∞) ≤ Y.life := fun t ht => by
    obtain ⟨n, hn⟩ := far_ge (F := F) hX (hc ▸ ht)
    rw [← far_fin hX, ENNReal.coe_le_coe] at hn
    exact ⟨(hR n).eta t hn, le_trans (by exact_mod_cast hm.monotone hn) (hR n).life⟩
  rw [(hR 0).path]
  by_cases hct : c = ⊤
  · refine ⟨1, ⟨one_pos, le_rfl⟩, fun _ => rfl, ?_⟩
    rw [StrongMarkov.part_zero_one']
    unfold runTo
    rw [ite_eq_left hct]
    exact hcurve_all hX hi hY (fun t => (key t (hct ▸ le_top)).1) fun t => (key t (hct ▸ le_top)).2
  · lift c to ℝ≥0 using hct
    have hT : 0 < c := by exact_mod_cast h0
    have hV : 0 < X.cap c := by have := hm hT; rwa [cap_zero hX] at this
    have h1 := runTo_seg hX hi hY hT fun t ht => (key t (by exact_mod_cast ht)).1
    have hL := N4_6PrefixGeom.clock_raw_pos_alive hY (hR 0).cont (hR 0).zero (lt_of_lt_of_le (by exact_mod_cast hV) (key c le_rfl).2)
    have h2 := N4_6PrefixGeom.segment_eq_part_alive hY hL (X.cap c)
    have hmem := StrongMarkov.cl_mem Y (X.cap c)
    refine ⟨StrongMarkov.cl Y (X.cap c), ⟨lt_of_le_of_ne hmem.1 fun h3 => ?_, hmem.2⟩, fun h => absurd h ENNReal.coe_ne_top, h1.trans h2⟩
    rw [← h3] at h2
    have h4 : (runTo X c).trace = Y.path.run '' Icc 0 0 := by rw [h1, h2, N49_3Fin.trace_part _ ⟨le_rfl, zero_le_one⟩]
    have a1 := mem_run (c := (c : ℝ≥0∞)) (t := 0) hX (by simp)
    have a2 := mem_run (c := (c : ℝ≥0∞)) (t := c) hX le_rfl
    rw [h4, Icc_self, image_singleton, mem_singleton_iff] at a1 a2
    exact hT.ne (hi (OnePoint.coe_injective (a1.trans a2.symm)))

end IGBlueprint.Lib.N79_1RulWst
