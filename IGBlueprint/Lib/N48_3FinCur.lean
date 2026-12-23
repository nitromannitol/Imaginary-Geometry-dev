import IGBlueprint.Lib.N48_3FinChdDefs
import IGBlueprint.Lib.N29_8FinGraph
import IGBlueprint.Lib.N17_3FinComp
import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.N15_1Simple

/-!
# Node 48.3, `CurveStep`: from the half path to the curve

`active_eq`: off a compact set the region of the pole is the complement of the filling. `curveStep`: a half path which collapses onto a stage
follows a curve which collapses onto the curve of the stage.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N48_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin InteractingSLE

local notation "I" => unitInterval

theorem pole_closure_iff (S : Set ℂ) : pole ∈ closure (pt '' S) ↔ ¬ Bornology.IsBounded S := by
  constructor
  · intro h hb
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have h1 : closure (pt '' S) ⊆ pt '' Metric.closedBall 0 R :=
      closure_minimal (image_mono hR) ((isCompact_closedBall 0 R).image OnePoint.continuous_coe).isClosed
    obtain ⟨w, -, hw⟩ := h1 h
    exact OnePoint.coe_ne_infty w hw
  · intro h
    refine IGBlueprint.Lib.N15_3Acc.pole_mem_closure fun R => ?_
    by_contra hn
    push Not at hn
    exact h (Metric.isBounded_closedBall.subset fun w hw => mem_closedBall_zero_iff.2 (hn w hw))

/-- **Off a compact set the region of the pole is the complement of the filling.** -/
theorem active_eq {K : Set ℂ} (hK : IsCompact K) : activeRegion half pole (pt '' K) = pt '' (H \ fillH K) := by
  have h0 : pole ∉ pt '' K := fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
  have e : half \ pt '' K = pt '' (H \ K) := by
    show pt '' H \ pt '' K = _
    exact (image_sdiff (f := pt) OnePoint.coe_injective H K).symm
  unfold activeRegion
  rw [ite_eq_right h0, e]
  ext y
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, h⟩
    rw [← N17_3Fin.pt_comp hw, pole_closure_iff] at h
    exact ⟨w, (HalfPlaneSep.mem_H_diff_fillH_of_isClosed hK.isClosed).2 ⟨hw, h⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have h := (HalfPlaneSep.mem_H_diff_fillH_of_isClosed hK.isClosed).1 hw
    refine ⟨⟨w, h.1, rfl⟩, ?_⟩
    rw [← N17_3Fin.pt_comp (show w ∈ H \ K from h.1), pole_closure_iff]
    exact h.2

section
variable {a : Curve} {x : HalfPath} {τ : ℝ≥0 → ℝ} {Y : Stage}

/-- The past of the curve is the track. -/
theorem Follows.past (h : Follows a x τ) (t : ℝ≥0) : (a.part 0 (τ t)).trace = pt '' x.track t := by
  have h1 : τ t ∈ Ico (0:ℝ) 1 := h.range ▸ mem_range_self t
  rw [N15_1.trace_part a le_rfl h1.1 h1.2.le]
  ext y
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨r, rfl⟩ : s ∈ Set.range τ := by rw [h.range]; exact ⟨hs.1, hs.2.trans_lt h1.2⟩
    exact ⟨_, ⟨r, ⟨zero_le, h.mono.le_iff_le.1 hs.2⟩, rfl⟩, (h.run r).symm⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have h2 : τ r ∈ Ico (0:ℝ) 1 := h.range ▸ mem_range_self r
    exact ⟨τ r, ⟨h2.1, h.mono.monotone hr.2⟩, h.run r⟩

theorem track_compact (hx : x.valid) (t : ℝ≥0) : IsCompact (x.track t) := N29_3.isCompact_image hx.1 t

theorem Follows.surv (h : Follows a x τ) (t : ℝ≥0) : a.survivor half pole (τ t) = pt '' x.exterior t := by
  unfold Curve.survivor
  rw [h.past, active_eq (track_compact h.valid t), ext_eq h.valid]
  rfl

theorem cap_of_ext {t u : ℝ≥0} (h : x.exterior t = x.exterior u) : x.cap t = x.cap u := by
  unfold HalfPath.cap HalfPath.data HalfPath.hydro; rw [h]

/-- The region of the pole of the curve of a stage. -/
theorem stage_surv (hY : Y.generated) (hl : Y.life = ⊤) {e : I ≃o I} (he : ∀ t : I, Y.path.run (e t) = Y.fromTime t) (c : ℝ≥0) {u : I}
    (hu : (u:ℝ) = c / (1 + c)) : Y.path.survivor half pole (e u) = pt '' (H \ Y.toDrive.hull c) := by
  have hc0 : (0:ℝ) ≤ c := c.2
  have hu1 : (u:ℝ) < 1 := by rw [hu]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hcη : ContinuousOn Y.η (Icc 0 c) := hY.1.2.1.mono fun t _ => by show (t : ℝ≥0∞) ≤ Y.life; rw [hl]; exact le_top
  have hK : IsCompact (Y.η '' Icc 0 c) := isCompact_Icc.image_of_continuousOn hcη
  have h1 : (Y.path.part 0 (e u)).trace = pt '' (Y.η '' Icc 0 c) := by
    rw [N15_1.trace_part _ le_rfl (e u).2.1 (e u).2.2]
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      set v := e.symm ⟨s, hs.1, hs.2.trans (e u).2.2⟩ with hv
      have h2 : e v = ⟨s, hs.1, hs.2.trans (e u).2.2⟩ := e.apply_symm_apply _
      have h3 : v ≤ u := e.le_iff_le.1 (by rw [h2]; exact hs.2)
      have h4 := he v
      rw [h2] at h4
      have h5 : (v:ℝ) < 1 := lt_of_le_of_lt h3 hu1
      rw [show Y.path.run s = _ from h4, N6_2.fromTime_of_lt h5]
      refine ⟨_, ⟨_, ⟨zero_le, ?_⟩, rfl⟩, rfl⟩
      rw [← NNReal.coe_le_coe]
      show ((N15_1.tau v : ℝ≥0) : ℝ) ≤ c
      rw [N15_1.coe_tau v.2.1 h5]
      exact (N15_1.le_div_iff_tau h5 hc0).1 (hu ▸ h3)
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      have hr0 : (0:ℝ) ≤ r := r.2
      have h5 : (r:ℝ) / (1 + r) < 1 := (div_lt_one (by linarith)).2 (by linarith)
      set v : I := ⟨(r:ℝ) / (1 + r), div_nonneg hr0 (by linarith), h5.le⟩ with hv
      have h6 : v ≤ u := by
        show (r:ℝ) / (1 + r) ≤ u
        rw [hu]
        have : (r:ℝ) ≤ c := by exact_mod_cast hr.2
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      refine ⟨e v, ⟨(e v).2.1, e.monotone h6⟩, ?_⟩
      rw [he v, N6_2.fromTime_of_lt h5]
      congr 2
      apply NNReal.coe_injective
      show ((N15_1.tau v : ℝ≥0) : ℝ) = r
      rw [N15_1.coe_tau v.2.1 h5]
      exact N15_1.tau_inv hr0
  unfold Curve.survivor
  rw [h1, active_eq hK]
  congr 1
  have h2 := (isFilling_iff_inter_H_eq_fillH hK.isBounded hK.isClosed).1 (hY.1.2.2 c (by rw [hl]; exact ENNReal.coe_lt_top))
  rw [← h2]
  ext y
  constructor
  · rintro ⟨h3, h4⟩; exact ⟨h3, fun h5 => h4 ⟨h5, h3⟩⟩
  · rintro ⟨h3, h4⟩; exact ⟨h3, fun h5 => h4 h5.1⟩

/-- The capacity as a change of the clock of the curve. -/
theorem Follows.clock (h : Follows a x τ) (ht : Tendsto x.cap atTop atTop) : ∃ C : I → I, Monotone C ∧ Continuous C ∧ Function.Surjective C ∧
    C 1 = 1 ∧ ∀ (t : ℝ≥0) (s : I), (s:ℝ) = τ t → (C s : ℝ) = x.cap t / (1 + x.cap t) := by
  have hσ : ∀ s : I, (s:ℝ) < 1 → ∃ t, τ t = s := fun s hs => by
    have : (s:ℝ) ∈ Set.range τ := by rw [h.range]; exact ⟨s.2.1, hs⟩
    exact this
  choose σ hσ using hσ
  have hm : ∀ c : ℝ≥0, (c:ℝ) / (1 + c) ∈ I ∧ (c:ℝ) / (1 + c) < 1 := fun c => by
    have h1 := c.2
    have h2 : (c:ℝ) / (1 + c) < 1 := (div_lt_one (by linarith [c.2])).2 (by linarith)
    exact ⟨⟨div_nonneg c.2 (by linarith [c.2]), h2.le⟩, h2⟩
  set C : I → I := fun s => if hs : (s:ℝ) < 1 then ⟨x.cap (σ s hs) / (1 + x.cap (σ s hs)), (hm _).1⟩ else 1 with hC
  have h1 : ∀ (t : ℝ≥0) (s : I), (s:ℝ) = τ t → (C s : ℝ) = x.cap t / (1 + x.cap t) := fun t s hs => by
    have h2 : (s:ℝ) < 1 := by rw [hs]; exact (h.range ▸ mem_range_self t : τ t ∈ Ico (0:ℝ) 1).2
    have h3 : σ s h2 = t := h.mono.injective (by rw [hσ, hs])
    simp only [hC, h2, dite_true, h3]
  have h11 : C 1 = 1 := by simp [hC]
  have hmono : Monotone C := by
    intro s u hsu
    by_cases hu : (u:ℝ) < 1
    · have hs : (s:ℝ) < 1 := lt_of_le_of_lt hsu hu
      show (C s : ℝ) ≤ C u
      rw [h1 _ s (hσ s hs).symm, h1 _ u (hσ u hu).symm]
      have h4 : σ s hs ≤ σ u hu := h.mono.le_iff_le.1 (by rw [hσ, hσ]; exact hsu)
      have h5 : (x.cap (σ s hs) : ℝ) ≤ x.cap (σ u hu) := by exact_mod_cast cap_mono h.valid h4
      have h6 := (x.cap (σ s hs)).2
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · have : u = 1 := Subtype.ext (le_antisymm u.2.2 (not_lt.1 hu))
      rw [this, h11]; exact (C s).2.2
  have hsurj : Function.Surjective C := by
    intro u
    by_cases hu : (u:ℝ) < 1
    · obtain ⟨t, ht'⟩ : ∃ t, x.cap t = N15_1.tau u := by
        have h2 : Function.Surjective x.cap := by
          intro c
          obtain ⟨T, hT⟩ := (ht.eventually_ge_atTop c).exists
          obtain ⟨t, -, h3⟩ := intermediate_value_Icc (zero_le (a := T)) (cap_cont h.valid).continuousOn (show c ∈ Icc (x.cap 0) (x.cap T) from
            ⟨by rw [cap_zero h.valid]; exact zero_le, hT⟩)
          exact ⟨t, h3⟩
        exact h2 _
      have h3 : τ t ∈ Ico (0:ℝ) 1 := h.range ▸ mem_range_self t
      refine ⟨⟨τ t, h3.1, h3.2.le⟩, Subtype.ext ?_⟩
      rw [h1 t _ rfl, ht', N15_1.coe_tau u.2.1 hu]
      have : 1 - (u:ℝ) ≠ 0 := by linarith
      field_simp
      ring
    · exact ⟨1, by rw [h11]; exact Subtype.ext (le_antisymm (not_lt.1 hu) u.2.2)⟩
  exact ⟨C, hmono, hmono.continuous_of_surjective hsurj, hsurj, h11, h1⟩

/-- The curve of the stage moves in each interval of time. -/
theorem stage_nc (h : Follows a x τ) (hc : x.collapse Y) (hY : Y.generated) : N36_2Fin.NC Y.fromTime := by
  obtain ⟨hl, ht, hext, -⟩ := hc
  intro u hu v hv huv
  by_contra hn
  push Not at hn
  obtain ⟨v', h1, h2⟩ := exists_between huv
  have hv1 : v' < 1 := h2.trans_le hv.2
  have hsurj : ∀ c : ℝ≥0, ∃ t, x.cap t = c := by
    obtain ⟨C, -, -, hs, -, hC⟩ := h.clock ht
    intro c
    obtain ⟨T, hT⟩ := (ht.eventually_ge_atTop c).exists
    obtain ⟨t, -, h3⟩ := intermediate_value_Icc (zero_le (a := T)) (cap_cont h.valid).continuousOn (show c ∈ Icc (x.cap 0) (x.cap T) from
      ⟨by rw [cap_zero h.valid]; exact zero_le, hT⟩)
    exact ⟨t, h3⟩
  obtain ⟨t, ht1⟩ := hsurj (N15_1.tau u)
  obtain ⟨t', ht2⟩ := hsurj (N15_1.tau v')
  have hlt := N15_1.tau_lt hu.1 h1 hv1
  have hη : ∀ r ∈ Icc (N15_1.tau u) (N15_1.tau v'), Y.η r = Y.η (N15_1.tau u) := fun r hr => by
    have hr0 : (0:ℝ) ≤ r := r.2
    have h5 : (r:ℝ) / (1 + r) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have h6 : u ≤ (r:ℝ) / (1 + r) := (N15_1.le_div_iff_tau (h1.trans hv1) hr0).2 (by
      rw [← N15_1.coe_tau hu.1 (h1.trans hv1)]; exact_mod_cast hr.1)
    have h7 : (r:ℝ) / (1 + r) ≤ v' := (N15_1.div_le_iff_tau hv1 hr0).2 (by
      rw [← N15_1.coe_tau (hu.1.trans h1.le) hv1]; exact_mod_cast hr.2)
    have h8 := hn _ ⟨h6, h7.trans h2.le⟩
    rw [N6_2.fromTime_of_lt h5, N6_2.fromTime_of_lt (h1.trans hv1)] at h8
    have h9 : N15_1.tau ((r:ℝ) / (1 + r)) = r := by
      apply NNReal.coe_injective
      rw [N15_1.coe_tau (hu.1.trans h6) h5]; exact N15_1.tau_inv hr0
    have h10 : Y.η (N15_1.tau ((r:ℝ) / (1 + r))) = Y.η (N15_1.tau u) := OnePoint.coe_injective h8
    rwa [h9] at h10
  have himg : Y.η '' Icc 0 (N15_1.tau v') = Y.η '' Icc 0 (N15_1.tau u) := by
    refine Subset.antisymm ?_ (image_mono (Icc_subset_Icc_right hlt.le))
    rintro _ ⟨r, hr, rfl⟩
    rcases le_total r (N15_1.tau u) with h3 | h3
    · exact ⟨r, ⟨hr.1, h3⟩, rfl⟩
    · exact ⟨_, ⟨zero_le, le_rfl⟩, (hη r ⟨h3, hr.2⟩).symm⟩
  have hH : ∀ c : ℝ≥0, H \ Y.toDrive.hull c = H \ fillH (Y.η '' Icc 0 c) := fun c => by
    have hcη : ContinuousOn Y.η (Icc 0 c) := hY.1.2.1.mono fun t _ => by show (t : ℝ≥0∞) ≤ Y.life; rw [hl]; exact le_top
    have hK : IsCompact (Y.η '' Icc 0 c) := isCompact_Icc.image_of_continuousOn hcη
    have h2 := (isFilling_iff_inter_H_eq_fillH hK.isBounded hK.isClosed).1 (hY.1.2.2 c (by rw [hl]; exact ENNReal.coe_lt_top))
    rw [← h2]
    ext y
    constructor
    · rintro ⟨h3, h4⟩; exact ⟨h3, fun h5 => h4 h5.1⟩
    · rintro ⟨h3, h4⟩; exact ⟨h3, fun h5 => h4 ⟨h5, h3⟩⟩
  have h3 : x.exterior t = x.exterior t' := by rw [hext, hext, ht1, ht2, hH, hH, himg]
  have h4 := cap_of_ext h3
  rw [ht1, ht2] at h4
  exact hlt.ne h4

end

/-- **`CurveStep`.** -/
theorem curveStep : CurveStep := by
  intro a x τ Y h hf hp hc hY
  obtain ⟨C, hCm, hCc, hCs, hC1, hC⟩ := h.clock hc.2.1
  obtain ⟨e, he⟩ := N36_2Fin.run_iso (N29_8Fin.fromTime_cont hY hc.1) (stage_nc h hc hY)
  have he' : ∀ t : I, Y.path.run (e t) = Y.fromTime t := he
  have e1 : e 1 = 1 := map_top e
  have ht1 : ∀ t, τ t ∈ Ico (0:ℝ) 1 := fun t => h.range ▸ mem_range_self t
  have hYf : Y.path.finish = pole := by
    have := he' 1
    rw [e1] at this
    show Y.path.run ((1:I):ℝ) = pole
    rw [this]
    show Y.fromTime 1 = pole
    rw [N6_2.fromTime_one]; unfold Stage.endPoint; rw [ite_eq_left hc.1]
  set T : ℝ → ℝ := fun s => e (C (projIcc 0 1 zero_le_one s)) with hT
  have hTI : ∀ s : I, T s = e (C s) := fun s => by simp only [hT, projIcc_val]
  have hTc : Continuous T := continuous_subtype_val.comp (e.continuous.comp (hCc.comp continuous_projIcc))
  have hTm : Monotone T := fun s t hst => e.monotone (hCm (monotone_projIcc _ hst))
  have hcases : ∀ s ∈ I, s = 1 ∨ ∃ t, τ t = s := fun s hs => by
    rcases hs.2.eq_or_lt with h1 | h1
    · exact .inl h1
    · right; have : s ∈ Set.range τ := by rw [h.range]; exact ⟨hs.1, h1⟩
      exact this
  have hT1 : T 1 = 1 := by
    have := hTI 1
    rw [hC1, e1] at this; exact this
  have hTτ : ∀ t, ∃ u : I, T (τ t) = e u ∧ (u:ℝ) = x.cap t / (1 + x.cap t) := fun t =>
    ⟨C ⟨τ t, (ht1 t).1, (ht1 t).2.le⟩, hTI ⟨τ t, (ht1 t).1, (ht1 t).2.le⟩, hC t _ rfl⟩
  have hs1 : ∀ c : Curve, c.finish = pole → c.survivor half pole 1 = ∅ := fun c hc' => by
    unfold Curve.survivor activeRegion
    rw [N1_1.part_zero_one, ite_eq_left (show pole ∈ c.trace from ⟨1, ⟨zero_le_one, le_rfl⟩, hc'⟩)]
  have hYs : ∀ t, Y.path.survivor half pole (T (τ t)) = pt '' x.exterior t := fun t => by
    obtain ⟨u, h1, h2⟩ := hTτ t
    rw [h1, stage_surv hY hc.1 he' _ h2, hc.2.2.1 t]
  have hne : ∀ t, (pt '' x.exterior t).Nonempty := fun t => by
    have hK := track_compact h.valid t
    have h1 := HalfPlaneSep.not_isBounded_H_diff_fillH hK.isClosed hK.isBounded
    rw [ext_eq h.valid]
    refine Set.Nonempty.image _ (nonempty_iff_ne_empty.2 fun h2 => h1 ?_)
    show Bornology.IsBounded (QuantumZipper.H \ Kf x t)
    rw [h2]; exact Bornology.isBounded_empty
  have hTlt : ∀ t, T (τ t) < 1 := fun t => by
    obtain ⟨u, h1, h2⟩ := hTτ t
    have h3 : u < 1 := by
      show (u:ℝ) < 1
      rw [h2]; exact (div_lt_one (by linarith [(x.cap t).2])).2 (by linarith)
    rw [h1, ← show ((1:I):ℝ) = 1 from rfl, ← e1]
    exact e.strictMono h3
  have hcapT : ∀ t t', T (τ t) = T (τ t') ↔ x.cap t = x.cap t' := fun t t' => by
    obtain ⟨u, h1, h2⟩ := hTτ t
    obtain ⟨u', h1', h2'⟩ := hTτ t'
    constructor
    · intro h3
      rw [h1, h1'] at h3
      have h4 : u = u' := e.injective (Subtype.ext h3)
      have h5 : (x.cap t : ℝ) / (1 + x.cap t) = x.cap t' / (1 + x.cap t') := by rw [← h2, ← h2', h4]
      have h6 := (x.cap t).2
      have h7 := (x.cap t').2
      rw [div_eq_div_iff (by linarith) (by linarith)] at h5
      apply NNReal.coe_injective
      linarith
    · intro h3
      have h4 : u = u' := Subtype.ext (by rw [h2, h2', h3])
      rw [h1, h1', h4]
  refine ⟨T, ⟨hTc.continuousOn, hTm.monotoneOn _, ?_⟩, hf, hYf, fun s hs => ⟨?_, fun hfl => ?_, fun t ht => ?_⟩⟩
  · refine Subset.antisymm ?_ fun u hu => ?_
    · rintro _ ⟨s, -, rfl⟩; exact (e (C _)).2
    · obtain ⟨s, hs⟩ := hCs (e.symm ⟨u, hu⟩)
      exact ⟨s, s.2, by rw [hTI, hs, e.apply_symm_apply]⟩
  · rcases hcases s hs with rfl | ⟨t, rfl⟩
    · rw [hT1, hs1 a hf, hs1 _ hYf]
    · rw [h.surv, hYs]
  · rcases hcases s hs with rfl | ⟨t, rfl⟩
    · rw [hT1]; exact hf.trans hYf.symm
    · have hact : x.active t := by
        rintro ⟨u, v, h1, h2, h3⟩
        exact hfl ⟨τ u, ⟨(ht1 u).1, (ht1 u).2.le⟩, τ v, ⟨(ht1 v).1, (ht1 v).2.le⟩, h.mono h1, h.mono h2, (hcapT u v).2 h3⟩
      obtain ⟨u, h1, h2⟩ := hTτ t
      have h3 : (u:ℝ) < 1 := by rw [h2]; exact (div_lt_one (by linarith [(x.cap t).2])).2 (by linarith)
      rw [h.run, hc.2.2.2 t hact, h1, he' u, N6_2.fromTime_of_lt h3]
      congr 2
      apply NNReal.coe_injective
      show (x.cap t : ℝ) = (N15_1.tau u : ℝ≥0)
      rw [N15_1.coe_tau u.2.1 h3, h2]
      exact (N15_1.tau_inv (x.cap t).2).symm
  · rcases hcases s hs with rfl | ⟨u, rfl⟩ <;> rcases hcases t ht with rfl | ⟨v, rfl⟩
    · simp
    · rw [hT1, hs1 a hf, h.surv]
      exact ⟨fun h1 => absurd h1.symm (hTlt v).ne, fun h1 => absurd h1.symm (hne v).ne_empty⟩
    · rw [hT1, hs1 a hf, h.surv]
      exact ⟨fun h1 => absurd h1 (hTlt u).ne, fun h1 => absurd h1 (hne u).ne_empty⟩
    · rw [h.surv, h.surv, hcapT]
      refine ⟨fun h1 => by rw [(n29_3 x h.valid).2.2.2.2.1 u v h1], fun h1 => ?_⟩
      exact cap_of_ext (OnePoint.coe_injective.image_injective h1)

end IGBlueprint.Lib.N48_3Fin
