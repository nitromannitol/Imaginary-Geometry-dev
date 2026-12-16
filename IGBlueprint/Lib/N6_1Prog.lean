import InteractingSLE.Spec.Sec2.GirsanovCut

/-!
# Node 6.1: progressive drifts from adapted integrands, and the energy cut

* `gridLim I`: the `limsup` of the left-point dyadic values of an adapted process `I`. It is
  progressive (`isStronglyProgressive_gridLim`) and equals `I` at every continuity time
  (`gridLim_eq`), so it is continuous on every open set where `I` is.
* `eAcc θ t ω = ∫⁻_{(0,t]} θ²` and `eCut e G θ`: `θ` while `ω ∈ G` and `eAcc θ t ω ≤ e`, and `0`
  otherwise. The cut drift is progressive (`isStronglyProgressive_eCut`), of energy at most `e` for
  every path (`lintegral_eCut_le`, `quadInt_eCut_le`), and left-continuous almost everywhere when
  `θ` is continuous almost everywhere (`isRiemannRegular_eCut`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_1

open InteractingSLE InteractingSLE.Girsanov

/-! ### The dyadic limit of an adapted process -/

section Grid

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ}

/-- The `limsup` of the left-point dyadic values. -/
def gridLim (I : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  limsup (fun n => I (grid n (stepIdx n (t : ℝ))) ω) atTop

theorem isStronglyProgressive_gridLim {I : ℝ≥0 → Ω → ℝ} (hI : ∀ t, Measurable[𝓗 t] (I t)) :
    IsStronglyProgressive 𝓗 (gridLim I) := fun t =>
  (@measurable_limsup_gridEval_aux Ω (𝓗 t) t I
    (fun s hs => (hI s).mono (𝓗.mono hs) le_rfl)).stronglyMeasurable

theorem gridLim_eq {I : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0} (h : ContinuousAt (fun s => I s ω) t) :
    gridLim I t ω = I t ω :=
  (h.tendsto.comp (tendsto_grid_stepIdx t)).limsup_eq

theorem continuousAt_gridLim {I : ℝ≥0 → Ω → ℝ} {ω : Ω} {O : Set ℝ≥0} (hO : IsOpen O)
    (hc : ContinuousOn (fun s => I s ω) O) {t : ℝ≥0} (ht : t ∈ O) :
    ContinuousAt (fun s => gridLim I s ω) t := by
  have hca : ∀ s ∈ O, ContinuousAt (fun s => I s ω) s := fun s hs =>
    hc.continuousAt (hO.mem_nhds hs)
  refine (hca t ht).congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds ht] with s hs
  exact gridLim_eq (hca s hs)

end Grid

/-! ### The energy cut -/

section Energy

variable {Ω : Type*}

/-- The accumulated energy `∫⁻_{(0,t]} θ²`. -/
def eAcc (θ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (θ u.toNNReal ω ^ 2)

open Classical in
/-- The drift cut when the energy exceeds `e`, and off `G`. -/
def eCut (e : ℝ) (G : Set Ω) (θ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G ∧ eAcc θ t ω ≤ ENNReal.ofReal e then θ t ω else 0

theorem eAcc_mono (θ : ℝ≥0 → Ω → ℝ) (ω : Ω) : Monotone fun t => eAcc θ t ω := fun _ _ h =>
  lintegral_mono_set (Ioc_subset_Ioc_right (by exact_mod_cast h))

theorem measurable_eAcc [MeasurableSpace Ω] (t : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ}
    (hθ : Measurable fun p : Iic t × Ω => θ p.1 p.2) :
    Measurable fun p : Iic t × Ω => eAcc θ p.1 p.2 := by
  set Φ : (Iic t × Ω) × ℝ → ℝ≥0∞ := fun x =>
    if 0 < x.2 ∧ x.2 ≤ ((x.1.1 : ℝ≥0) : ℝ) then
      ENNReal.ofReal (θ (min x.2.toNNReal t) x.1.2 ^ 2) else 0 with hΦdef
  have hc : Measurable fun x : (Iic t × Ω) × ℝ => ((x.1.1 : ℝ≥0) : ℝ) :=
    measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst))
  have hm : Measurable fun x : (Iic t × Ω) × ℝ =>
      ((⟨min x.2.toNNReal t, Set.mem_Iic.2 (min_le_right _ _)⟩ : Iic t), x.1.2) :=
    ((measurable_real_toNNReal.comp measurable_snd).min measurable_const).subtype_mk.prodMk
      (measurable_snd.comp measurable_fst)
  have hΦ : Measurable Φ := by
    refine Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd hc)) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp ((hθ.comp hm).pow_const 2)
  have h := hΦ.lintegral_prod_right' (ν := (volume : Measure ℝ))
  convert h using 1
  funext p
  rw [eAcc, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun u => ?_
  simp only [indicator, mem_Ioc, hΦdef]
  split_ifs with h1
  · have hu : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 (h1.2.trans (by exact_mod_cast p.1.2))
    rw [min_eq_left hu]
  · rfl

theorem measurable_eCut [MeasurableSpace Ω] (e : ℝ) {G : Set Ω} (hG : MeasurableSet G)
    (t : ℝ≥0) {θ : ℝ≥0 → Ω → ℝ} (hθ : Measurable fun p : Iic t × Ω => θ p.1 p.2) :
    Measurable fun p : Iic t × Ω => eCut e G θ p.1 p.2 := by
  have hS : MeasurableSet {p : Iic t × Ω | p.2 ∈ G ∧ eAcc θ p.1 p.2 ≤ ENNReal.ofReal e} :=
    (measurable_snd hG).inter (measurableSet_le (measurable_eAcc t hθ) measurable_const)
  unfold eCut
  exact Measurable.ite hS hθ measurable_const

theorem isStronglyProgressive_eCut {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ} (e : ℝ)
    {G : Set Ω} (hG : MeasurableSet[𝓗 0] G) {θ : ℝ≥0 → Ω → ℝ}
    (hθ : IsStronglyProgressive 𝓗 θ) : IsStronglyProgressive 𝓗 (eCut e G θ) := fun t =>
  (@measurable_eCut Ω (𝓗 t) e G (𝓗.mono zero_le _ hG) t θ (hθ t).measurable).stronglyMeasurable

/-- **The energy cut of a function**: `∫⁻_{(0,t]} f · 1{∫⁻_{(0,u]} f ≤ c} ≤ c`. -/
theorem lintegral_cut_le {f : ℝ → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) (t : ℝ) :
    ∫⁻ u in Ioc (0 : ℝ) t, (if ∫⁻ r in Ioc (0 : ℝ) u, f r ≤ c then f u else 0) ≤ c := by
  set F : ℝ → ℝ≥0∞ := fun u => ∫⁻ r in Ioc (0 : ℝ) u, f r with hF
  have hFm : Monotone F := fun _ _ h => lintegral_mono_set (Ioc_subset_Ioc_right h)
  set S := {u : ℝ | F u ≤ c} with hS
  have hSm : MeasurableSet S := (hFm.measurable) measurableSet_Iic
  have e1 : (fun u => if F u ≤ c then f u else 0) = S.indicator f := by
    funext u; simp only [indicator, hS, mem_setOf_eq]
  show ∫⁻ u in Ioc (0 : ℝ) t, (if F u ≤ c then f u else 0) ≤ c
  rw [e1, lintegral_indicator hSm, Measure.restrict_restrict hSm]
  set A := S ∩ Ioc 0 t with hA
  rcases A.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Measure.restrict_empty, lintegral_zero_measure]; exact zero_le
  have hbdd : BddAbove A := ⟨t, fun u hu => hu.2.2⟩
  obtain ⟨s, hsm, hst, hsA⟩ := exists_seq_tendsto_sSup hne hbdd
  have hsub : A ⊆ (⋃ n, Ioc 0 (s n)) ∪ {sSup A} := by
    intro a ha
    rcases eq_or_lt_of_le (le_csSup hbdd ha) with h | h
    · exact Or.inr (mem_singleton_iff.2 h)
    · obtain ⟨n, hn⟩ := (hst.eventually (lt_mem_nhds h)).exists
      exact Or.inl (mem_iUnion.2 ⟨n, ha.2.1, hn.le⟩)
  calc ∫⁻ u in A, f u ≤ ∫⁻ u in (⋃ n, Ioc 0 (s n)) ∪ {sSup A}, f u := lintegral_mono_set hsub
    _ ≤ (∫⁻ u in ⋃ n, Ioc 0 (s n), f u) + ∫⁻ u in ({sSup A} : Set ℝ), f u :=
        lintegral_union_le _ _ _
    _ = ⨆ n, F (s n) := by
        rw [Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure,
          add_zero]
        exact setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun _ _ h =>
          Ioc_subset_Ioc_right (hsm h))
    _ ≤ c := iSup_le fun n => (hsA n).1

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {e : ℝ} {G : Set Ω} {θ : ℝ≥0 → Ω → ℝ}

theorem sq_eCut_le (t : ℝ≥0) (ω : Ω) :
    ENNReal.ofReal (eCut e G θ t ω ^ 2) ≤
      if eAcc θ t ω ≤ ENNReal.ofReal e then ENNReal.ofReal (θ t ω ^ 2) else 0 := by
  unfold eCut
  by_cases h1 : ω ∈ G <;> by_cases h2 : eAcc θ t ω ≤ ENNReal.ofReal e <;> simp [h1, h2]

/-- **The energy of the cut drift is at most `e` on every path.** -/
theorem lintegral_eCut_le (ht : ∀ ω, Measurable fun u : ℝ => θ u.toNNReal ω) (ω : Ω) (t : ℝ) :
    ∫⁻ u in Ioc (0 : ℝ) t, ENNReal.ofReal (eCut e G θ u.toNNReal ω ^ 2) ≤ ENNReal.ofReal e := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioc fun u hu => sq_eCut_le u.toNNReal ω) ?_
  have e1 : ∀ u ∈ Ioc (0 : ℝ) t, (if eAcc θ u.toNNReal ω ≤ ENNReal.ofReal e then
      ENNReal.ofReal (θ u.toNNReal ω ^ 2) else 0) =
      (if ∫⁻ r in Ioc (0 : ℝ) u, ENNReal.ofReal (θ r.toNNReal ω ^ 2) ≤ ENNReal.ofReal e then
        ENNReal.ofReal (θ u.toNNReal ω ^ 2) else 0) := fun u hu => by
    rw [eAcc, Real.coe_toNNReal _ hu.1.le]
  rw [setLIntegral_congr_fun measurableSet_Ioc e1]
  exact lintegral_cut_le (ENNReal.measurable_ofReal.comp ((ht ω).pow_const 2)) _ t

theorem intervalIntegrable_eCut (ht : ∀ ω, Measurable fun u : ℝ => θ u.toNNReal ω)
    (ω : Ω) (t : ℝ) :
    IntervalIntegrable (fun u : ℝ => eCut e G θ u.toNNReal ω ^ 2) volume 0 t := by
  have hm : ∀ ω, Measurable fun u : ℝ => eCut e G θ u.toNNReal ω := by
    intro ω
    unfold eCut
    by_cases h1 : ω ∈ G
    · have hE : Measurable fun u : ℝ => eAcc θ u.toNNReal ω :=
        (eAcc_mono θ ω).measurable.comp measurable_real_toNNReal
      simp only [h1, true_and]
      exact Measurable.ite (measurableSet_le hE measurable_const) (ht ω) measurable_const
    · simp only [h1, false_and, ↓reduceIte]; exact measurable_const
  have hfin : ∀ a b : ℝ, 0 ≤ a → ∫⁻ u in Ioc a b, ENNReal.ofReal (eCut e G θ u.toNNReal ω ^ 2) < ⊤ := by
    intro a b ha
    refine lt_of_le_of_lt (lintegral_mono_set (Ioc_subset_Ioc_left ha)) ?_
    exact lt_of_le_of_lt (lintegral_eCut_le ht ω b) ENNReal.ofReal_lt_top
  have hint : ∀ a b : ℝ, 0 ≤ a → IntegrableOn (fun u : ℝ => eCut e G θ u.toNNReal ω ^ 2) (Ioc a b) := by
    intro a b ha
    refine ⟨((hm ω).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u => sq_nonneg _)]
    exact hfin a b ha
  rcases le_total 0 t with h | h
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).2 (hint 0 t le_rfl)
  · refine (intervalIntegrable_iff_integrableOn_Ioc_of_le h).2 ?_ |>.symm
    have e2 : ∀ u ∈ Ioc t 0, eCut e G θ u.toNNReal ω ^ 2 = eCut e G θ 0 ω ^ 2 := fun u hu => by
      rw [Real.toNNReal_of_nonpos hu.2]
    refine (integrableOn_const (C := eCut e G θ 0 ω ^ 2) (by simp)).congr_fun
      (fun u hu => (e2 u hu).symm) measurableSet_Ioc

theorem quadInt_eCut_le (ht : ∀ ω, Measurable fun u : ℝ => θ u.toNNReal ω) (he : 0 ≤ e)
    (ω : Ω) (t : ℝ≥0) : quadInt (eCut e G θ) t ω ≤ e := by
  unfold quadInt
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).1
    (intervalIntegrable_eCut (G := G) (e := e) ht ω t)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun u => sq_nonneg _)
    hint.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal he ?_
  exact lintegral_eCut_le ht ω t

/-! ### Left-continuity of the cut drift -/

/-- A down-closed set of times: its indicator is locally constant off its supremum. -/
theorem eventually_downSet {S : Set ℝ≥0} (hS : ∀ a b, a ≤ b → b ∈ S → a ∈ S) {x : ℝ≥0}
    (hx : BddAbove S → x ≠ sSup S) :
    (∀ᶠ y in 𝓝 x, y ∈ S) ∨ ∀ᶠ y in 𝓝 x, y ∉ S := by
  by_cases hb : BddAbove S
  · rcases lt_or_gt_of_ne (hx hb) with h | h
    · have hne : S.Nonempty := by
        by_contra hS0
        rw [not_nonempty_iff_eq_empty] at hS0
        rw [hS0, csSup_empty] at h
        exact (not_lt_zero h).elim
      obtain ⟨s, hs, hxs⟩ := exists_lt_of_lt_csSup hne h
      exact Or.inl (Filter.mem_of_superset (Iio_mem_nhds hxs) fun y hy => hS y s (le_of_lt hy) hs)
    · exact Or.inr (Filter.mem_of_superset (Ioi_mem_nhds h) fun y hy hyS =>
        not_le.2 hy (le_csSup hb hyS))
  · left
    refine Filter.Eventually.of_forall fun y => ?_
    rw [not_bddAbove_iff] at hb
    obtain ⟨s, hs, hys⟩ := hb y
    exact hS y s hys.le hs

theorem continuousAt_eCut {ω : Ω} {x : ℝ≥0} (hθ : ContinuousAt (fun s => θ s ω) x)
    (hx : BddAbove {s | eAcc θ s ω ≤ ENNReal.ofReal e} →
      x ≠ sSup {s | eAcc θ s ω ≤ ENNReal.ofReal e}) :
    ContinuousAt (fun s => eCut e G θ s ω) x := by
  by_cases hG : ω ∈ G
  · rcases eventually_downSet (S := {s | eAcc θ s ω ≤ ENNReal.ofReal e})
      (fun a b hab hb => le_trans (eAcc_mono θ ω hab) hb) hx with h | h
    · refine hθ.congr_of_eventuallyEq ?_
      filter_upwards [h] with y hy
      simp only [eCut, hG, true_and, show eAcc θ y ω ≤ ENNReal.ofReal e from hy, ↓reduceIte]
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 => (0 : ℝ)) x).congr_of_eventuallyEq ?_
      filter_upwards [h] with y hy
      simp only [eCut, hG, true_and, show ¬ eAcc θ y ω ≤ ENNReal.ofReal e from hy, ↓reduceIte]
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ≥0 => (0 : ℝ)) x).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun y => by simp only [eCut, hG, false_and, ↓reduceIte]

/-- **The cut drift is left-continuous almost everywhere.** -/
theorem isRiemannRegular_eCut
    (h : ∀ᵐ ω ∂P, ∀ᵐ u : ℝ, 0 < u → ContinuousAt (fun s => θ s ω) u.toNNReal) :
    IsRiemannRegular P (eCut e G θ) := by
  filter_upwards [h] with ω hω
  set S := {s | eAcc θ s ω ≤ ENNReal.ofReal e}
  filter_upwards [hω, ae_ne_real ((sSup S : ℝ≥0) : ℝ)] with u hu hne
  rcases le_or_gt u 0 with h0 | h0
  · have hI : Iic u.toNNReal = {u.toNNReal} := by
      ext r
      simp only [mem_Iic, mem_singleton_iff, Real.toNNReal_of_nonpos h0, nonpos_iff_eq_zero]
    rw [hI]
    exact continuousWithinAt_singleton
  · refine (continuousAt_eCut (hu h0) fun _ he => hne ?_).continuousWithinAt
    rw [← he, Real.coe_toNNReal _ h0.le]

/-- The cut drift is the drift before the cut. -/
theorem eCut_eq {ω : Ω} (hG : ω ∈ G) {t s : ℝ≥0} (ht : eAcc θ t ω ≤ ENNReal.ofReal e)
    (hs : s ≤ t) : eCut e G θ s ω = θ s ω := by
  simp only [eCut, hG, true_and, le_trans (eAcc_mono θ ω hs) ht, ↓reduceIte]

end Energy

end IGBlueprint.Lib.N6_1
