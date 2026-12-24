import IGBlueprint.Boundary
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N9_2Path
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N38_3FinDet
import IGBlueprint.Lib.ExtWangWuLevelFollow
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N1_1Mirror
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.PrintedP8aTrace

/-!
# The path of a stage, its points off the real line, and its translates

The path of a generated stage with positive lifetime is the closure of its points off the real line; its part in the
half plane, as a random set, is measurable.  These facts are kept under translation along the real line.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open InteractingSLE InteractingSLE.MartChar.RealFlow
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib

/-- The part of the trace of a curve in the half plane is a measurable random set. -/
theorem measurable_finiteTrace_H :
    @Measurable Curve (Set ℂ) _ InteractingSLE.hittingSigma fun c => c.finiteTrace ∩ QuantumZipper.H := by
  refine @measurable_generateFrom Curve (Set ℂ) _ _ _ ?_
  rintro _ ⟨U, hU, hUH, rfl⟩
  have e : (fun c : Curve => c.finiteTrace ∩ QuantumZipper.H) ⁻¹' {A | (A ∩ U).Nonempty}
      = {c : Curve | (c.trace ∩ pt '' U).Nonempty} := by
    ext c
    constructor
    · rintro ⟨z, ⟨hz, -⟩, hzU⟩
      exact ⟨pt z, hz, z, hzU, rfl⟩
    · rintro ⟨_, hc, z, hzU, rfl⟩
      exact ⟨z, ⟨hc, hUH hzU⟩, hzU⟩
  rw [e]
  exact measurableSet_hits (OnePoint.isOpenEmbedding_coe.isOpenMap _ hU)

/-- **A trace leaves the real line in every time interval before its lifetime.** -/
theorem off_real_of_le {w : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} {T : ℝ≥0∞} (hW : Continuous w) (hW0 : w 0 = 0)
    (h : IsGeneratingTrace w T η) {s t : ℝ≥0} (hst : s < t) (htT : (t : ℝ≥0∞) ≤ T) :
    ∃ u ∈ Ioo s t, 0 < (η u).im := by
  by_contra! hno
  have hst' : (s : ℝ) < t := NNReal.coe_lt_coe.2 hst
  have hfill : ∀ r : ℝ≥0, r < t →
      QuantumZipper.fwdHull (fun s : ℝ => w s.toNNReal) r = fillH (η '' Icc 0 r) := fun r hr => by
    have h1 := (GB7a.isLoewnerTraceLT_of_agree h (T := t) htT (U := fun s : ℝ => w s.toNNReal)
      fun _ _ _ => rfl).2.2 r r.2 (NNReal.coe_lt_coe.2 hr)
    rw [h1]
    congr 1
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.toNNReal, ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 hu.2⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, ⟨u.2, NNReal.coe_le_coe.2 hu.2⟩, by simp⟩
  refine Supp7.G11.false_of_hull_stable h hW.continuousOn hW0 (bot_le.trans_lt hst) htT (U := univ) isOpen_univ
    (mem_univ _) (ε := (t : ℝ) - s) (by linarith) fun s₁ s₂ h1 h2 h3 => ?_
  have hs1 : s < s₁ := NNReal.coe_lt_coe.1 (by linarith)
  have h12 : s₁ < s₂ := h2
  have h2t : s₂ < t := h3
  rw [univ_inter, hfill s₂ h2t, hfill s₁ (h12.trans h2t)]
  have hcl : ∀ r : ℝ≥0, r < t → closure (η '' Icc 0 r) = η '' Icc 0 r := fun r hr => by
    refine (isCompact_Icc.image_of_continuousOn (h.2.1.mono fun u hu => ?_)).isClosed.closure_eq
    exact (ENNReal.coe_le_coe.2 (hu.2.trans hr.le)).trans htT
  have hin : ∀ z ∈ QuantumZipper.H, z ∈ η '' Icc 0 s₂ → z ∈ η '' Icc 0 s₁ := by
    rintro _ hz ⟨u, hu, rfl⟩
    rcases le_or_gt u s₁ with h4 | h4
    · exact ⟨u, ⟨bot_le, h4⟩, rfl⟩
    · exact absurd hz (not_lt.2 (hno u ⟨hs1.trans h4, hu.2.trans_lt h2t⟩))
  have hdiff : QuantumZipper.H \ η '' Icc 0 s₂ = QuantumZipper.H \ η '' Icc 0 s₁ := by
    ext z
    refine ⟨fun hz => ⟨hz.1, fun h4 => hz.2 ?_⟩, fun hz => ⟨hz.1, fun h4 => hz.2 (hin z hz.1 h4)⟩⟩
    exact image_mono (Icc_subset_Icc_right h12.le) h4
  rintro z ⟨hzH, hz⟩
  refine ⟨hzH, ?_⟩
  rw [hcl _ h2t] at hz
  rw [hcl _ (h12.trans h2t)]
  rw [hdiff] at hz
  exact hz.imp_left (hin z hzH)

/-- Times before the lifetime at which the trace is off the real line come close to every time before it. -/
theorem mem_closure_off_real {a : Stage} (ha : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hpos : 0 < a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) :
    t ∈ closure {u : ℝ≥0 | (u : ℝ≥0∞) ≤ a.life ∧ 0 < (a.η u).im} := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hε' : (0 : ℝ≥0) < ε.toNNReal := Real.toNNReal_pos.2 hε
  have he : (ε.toNNReal : ℝ) = ε := Real.coe_toNNReal ε hε.le
  rcases eq_or_ne t 0 with rfl | ht0
  · obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hpos
    have hr0' : (0 : ℝ≥0) < r := ENNReal.coe_lt_coe.1 hr0
    have hm : (0 : ℝ≥0) < min r ε.toNNReal := lt_min hr0' hε'
    have hmle : ((min r ε.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life :=
      (ENNReal.coe_le_coe.2 (min_le_left _ _)).trans hr.le
    obtain ⟨u, hu, him⟩ := off_real_of_le hW hW0 ha.1 hm hmle
    refine ⟨u, ⟨(ENNReal.coe_le_coe.2 hu.2.le).trans hmle, him⟩, ?_⟩
    have h2 : (u : ℝ) < ε := he ▸ NNReal.coe_lt_coe.2 (hu.2.trans_le (min_le_right _ _))
    rw [NNReal.dist_eq, NNReal.coe_zero, zero_sub, abs_neg, NNReal.abs_eq]
    exact h2
  · have hlt : t - min t ε.toNNReal < t :=
      tsub_lt_self (pos_iff_ne_zero.2 ht0) (lt_min (pos_iff_ne_zero.2 ht0) hε')
    obtain ⟨u, hu, him⟩ := off_real_of_le hW hW0 ha.1 hlt ht
    refine ⟨u, ⟨(ENNReal.coe_le_coe.2 hu.2.le).trans ht, him⟩, ?_⟩
    have h1 : (t : ℝ) - min (t : ℝ) ε < u := by
      have h3 := NNReal.coe_lt_coe.2 hu.1
      rw [NNReal.coe_sub (min_le_left _ _), NNReal.coe_min, he] at h3
      exact h3
    have h2 : (u : ℝ) < t := NNReal.coe_lt_coe.2 hu.2
    have h4 : min (t : ℝ) ε ≤ ε := min_le_right _ _
    rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]
    linarith

/-- **The path of a stage is the closure of its points off the real line.** -/
theorem path_trace_subset_closure {a : Stage} (ha : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hpos : 0 < a.life) : a.path.trace ⊆ closure (a.path.trace ∩ pt '' QuantumZipper.H) := by
  set S : Set Sph := a.path.trace ∩ pt '' QuantumZipper.H with hS
  have htr : a.path.trace = a.fromTime '' unitInterval := N9_2Path.trace_path ha
  have hη : Continuous fun u => pt (a.η u) := OnePoint.continuous_coe.comp (N4_3Start.eta_continuous ha)
  have h1 : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → pt (a.η t) ∈ closure S := by
    intro t ht
    have h2 : (fun u => pt (a.η u)) '' {u : ℝ≥0 | (u : ℝ≥0∞) ≤ a.life ∧ 0 < (a.η u).im} ⊆ S := by
      rintro _ ⟨u, ⟨hu, him⟩, rfl⟩
      refine ⟨?_, a.η u, him, rfl⟩
      rw [htr]
      have hu1 : (0 : ℝ) < 1 + u := by have := u.2; linarith
      have hv : (u : ℝ) / (1 + u) < 1 := (div_lt_one hu1).2 (by linarith)
      refine ⟨(u : ℝ) / (1 + u), ⟨div_nonneg u.2 hu1.le, hv.le⟩, ?_⟩
      have he : (u : ℝ) / (1 + u) / (1 - (u : ℝ) / (1 + u)) = u := by
        field_simp
        ring
      rw [Stage.fromTime, if_pos hv, he, Real.toNNReal_coe]
    exact closure_mono h2 (mem_closure_image hη.continuousAt (mem_closure_off_real ha hW hW0 hpos ht))
  have h3 : a.fromTime '' Ico (0 : ℝ) 1 ⊆ closure S := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Stage.fromTime, if_pos hu.2]
    set t : ℝ≥0 := (u / (1 - u)).toNNReal
    rcases le_or_gt (t : ℝ≥0∞) a.life with ht | ht
    · exact h1 t ht
    · rw [ha.2.2.1 t ht.le]
      exact h1 _ ENNReal.coe_toNNReal_le_self
  have h4 : ContinuousOn a.fromTime (closure (Ico (0 : ℝ) 1)) := by
    rw [closure_Ico zero_ne_one]
    exact N4_3Start.fromTime_continuousOn ha
  have h5 := h4.image_closure
  rw [closure_Ico zero_ne_one] at h5
  rw [htr]
  exact h5.trans (closure_minimal h3 isClosed_closure)

theorem translate_injective (x : ℝ) : Function.Injective (translate (x : ℂ)) :=
  show Function.Injective (Option.map fun z : ℂ => z + (x : ℂ)) from
    Option.map_injective (add_left_injective (x : ℂ))

theorem translate_back (x : ℝ) (p : Sph) : translate (-(x : ℂ)) (translate (x : ℂ) p) = p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (add_neg_cancel_right z _)

theorem map_translate_back {c : Curve} (hc : c.Simple) (x : ℝ) :
    (c.map (translate (x : ℂ))).map (translate (-(x : ℂ))) = c := by
  have h1 := N5_2.continuous_translate (x : ℂ)
  have h2 := N5_2.continuous_translate (-(x : ℂ))
  have h3 : (c.map (translate (x : ℂ))).map (translate (-(x : ℂ)))
      = c.map (translate (-(x : ℂ)) ∘ translate (x : ℂ)) :=
    N17_2Chart.map_map (K := univ) (L := univ) isCompact_univ isCompact_univ (subset_univ _) h1.continuousOn
      (mapsTo_univ _ _) h2.continuousOn
  have h4 : translate (-(x : ℂ)) ∘ translate (x : ℂ) = id := funext (translate_back x)
  rw [h3, h4]
  exact N1_1.map_id c

/-- **The translated path of a stage is explored from its start by its part off the real line.** -/
theorem map_path_mem_exploredBy {a : Stage} (ha : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    (hpos : 0 < a.life) (hs : a.path.Simple) (x : ℝ) :
    a.path.map (translate (x : ℂ)) ∈ exploredBy (pt (x : ℂ)) := by
  have hc := N5_2.continuous_translate (x : ℂ)
  have h1 := ExtWangWuLevel.map_simple hs hc (translate_injective x)
  refine ⟨h1.1, ?_, ?_⟩
  · have h2 : a.path.run 0 = realPt 0 := N4_3Start.path_start ha
    show (a.path.map (translate (x : ℂ))).run 0 = pt (x : ℂ)
    rw [h1.2.1, h2]
    show pt (((0 : ℝ) : ℂ) + (x : ℂ)) = pt (x : ℂ)
    rw [Complex.ofReal_zero, zero_add]
  · rw [N30_2Trace.trace_map _ hc]
    refine (image_mono (path_trace_subset_closure ha hW hW0 hpos)).trans
      ((image_closure_subset_closure_image hc).trans (closure_mono ?_))
    rintro _ ⟨p, ⟨hp, z, hz, rfl⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hp, z + (x : ℂ), ?_, rfl⟩
    show 0 < (z + (x : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hz

/-- The finite part of a translated trace. -/
theorem finiteTrace_map_translate (c : Curve) (x : ℝ) :
    (c.map (translate (x : ℂ))).finiteTrace = (fun z => z - (x : ℂ)) ⁻¹' c.finiteTrace := by
  ext z
  show pt z ∈ (c.map (translate (x : ℂ))).trace ↔ pt (z - (x : ℂ)) ∈ c.trace
  rw [N30_2Trace.trace_map _ (N5_2.continuous_translate (x : ℂ))]
  have h1 : translate (x : ℂ) (pt (z - (x : ℂ))) = pt z := congrArg pt (sub_add_cancel z (x : ℂ))
  rw [← h1]
  exact (translate_injective x).mem_set_image

end IGBlueprint.PrintedIV
