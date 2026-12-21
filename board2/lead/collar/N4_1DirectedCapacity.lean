import IGBlueprint.Lib.N4_5CapacityRead

/-! The directed curve determines the capacity parameter even when
the trace revisits points. A complete prefix cannot match a strictly
earlier live prefix, since the filled hull has strictly increasing
capacity along the live driver. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE
namespace IGBlueprint.Lib.N4_1
open IGBlueprint.Lib.N4_5ZF IGBlueprint.Lib.PathMeasurable

private theorem par_le_par {s t : ℝ≥0} (h : s ≤ t) : par s ≤ par t := by
  by_contra hn
  have hlt : par t < par s := lt_of_not_ge hn
  have h' := tm_strictMonoOn ⟨(par t).2.1, par_lt t⟩ ⟨(par s).2.1, par_lt s⟩ hlt
  rw [tm_par, tm_par] at h'
  exact h'.not_ge h

private theorem raw_prefix {a : Stage} (ha : a.generated) (s : ℝ≥0) :
    raw a '' Iic (par s) = pt '' a.track s := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' := lt_of_le_of_lt hu (par_lt s)
    have hle := tm_strictMonoOn.monotoneOn ⟨u.2.1, hu'⟩ ⟨(par s).2.1, par_lt s⟩ hu
    rw [tm_par] at hle
    exact ⟨a.η (tm u), ⟨tm u, ⟨zero_le, hle⟩, rfl⟩, (raw_lt ha hu').symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨par t, par_le_par ht.2, raw_par ha t⟩

private theorem par_tm {u : unitInterval} (hu : (u : ℝ) < 1) : par (tm u) = u :=
  Subtype.ext (tm_injOn ⟨(par (tm u)).2.1, par_lt _⟩ ⟨u.2.1, hu⟩ (tm_par _))

private theorem capacity_eq_of_track_eq {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hW : Continuous a.W) (hV : Continuous b.W) (hW0 : a.W 0 = 0) (hV0 : b.W 0 = 0)
    {s t : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) (ht : (t : ℝ≥0∞) < b.life)
    (he : a.track s = b.track t) : s = t := by
  let W := fun u : ℝ => a.W u.toNNReal
  let V := fun u : ℝ => b.W u.toNNReal
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hVc : Continuous V := hV.comp continuous_real_toNNReal
  have hW0' : W 0 = 0 := by simpa only [W, Real.toNNReal_zero] using hW0
  have hV0' : V 0 = 0 := by simpa only [V, Real.toNNReal_zero] using hV0
  have hA := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace ha.1 hs
  have hB := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hb.1 ht
  have he' : (⟨QuantumZipper.fwdHull W s, isHPHull_fwdHull hWc s.coe_nonneg⟩ : HPHull) =
      ⟨QuantumZipper.fwdHull V t, isHPHull_fwdHull hVc t.coe_nonneg⟩ := by
    apply Subtype.ext
    change QuantumZipper.fwdHull W s = QuantumZipper.fwdHull V t
    rw [hA, hB]
    exact congrArg fillH he
  have hcap := congrArg HPHull.hcap he'
  rw [hcap_fwdHull hWc hW0' s.coe_nonneg, hcap_fwdHull hVc hV0' t.coe_nonneg] at hcap
  exact Subtype.ext (show (s : ℝ) = t by linarith only [hcap])

private theorem trace_subset_prefix_of_not_alive {a : Stage} (ha : a.generated)
    {u : unitInterval} (hu : ¬ Alive a u) : a.path.trace ⊆ raw a '' Iic u := by
  rw [path_eq_raw (good_of_generated ha), N4_7Dim.trace_ofRaw]
  rintro _ ⟨v, rfl⟩
  by_cases hv : v ≤ u
  · exact ⟨v, hv, rfl⟩
  have huv := lt_of_not_ge hv
  have hu1 : (u : ℝ) < 1 := lt_of_lt_of_le huv v.2.2
  have huk : a.life ≤ (tm u : ℝ≥0∞) := le_of_not_gt fun h => hu ⟨hu1, h⟩
  have hfin : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top huk
  refine ⟨u, mem_Iic.2 le_rfl, ?_⟩
  rw [raw_lt ha hu1, ha.2.2.1 (tm u) huk]
  by_cases hv1 : (v : ℝ) < 1
  · have hle := tm_strictMonoOn.monotoneOn ⟨u.2.1, hu1⟩ ⟨v.2.1, hv1⟩ huv.le
    rw [raw_lt ha hv1, ha.2.2.1 (tm v) (huk.trans (ENNReal.coe_le_coe.2 hle))]
  · rw [raw_apply, ite_eq_left (good_of_generated ha)]
    simp only [Stage.fromTime, hv1, Stage.endPoint, hfin, ite_false]

/-- Every strictly pre-lifetime prefix matches at the same pre-lifetime capacity time. -/
theorem directed_eta_eq_before_end {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hW : Continuous a.W) (hV : Continuous b.W) (hW0 : a.W 0 = 0) (hV0 : b.W 0 = 0)
    (he : a.path = b.path)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) :
    (s : ℝ≥0∞) < b.life ∧ a.η s = b.η s := by
  have hraw : Curve.ofRaw (raw a) = Curve.ofRaw (raw b) := by
    rw [← path_eq_raw (good_of_generated ha), ← path_eq_raw (good_of_generated hb), he]
  obtain ⟨v, hv, hprefix⟩ := N24_5.exists_match (matchCost_eq_zero_of_ofRaw_eq hraw) (par s)
  have halive : Alive b v := by
    by_contra hdead
    obtain ⟨R, hRs, hRa⟩ := exists_between hs
    have hRtop : R ≠ ⊤ := ne_top_of_lt hRa
    let t := R.toNNReal
    have htR : (t : ℝ≥0∞) = R := ENNReal.coe_toNNReal hRtop
    have hts : s < t := ENNReal.coe_lt_coe.1 (by rwa [htR])
    have hta : (t : ℝ≥0∞) < a.life := by rwa [htR]
    have hsub : a.track t ⊆ a.track s := by
      intro z hz
      obtain ⟨u,hu,heu⟩ := hz
      have hzTrace : pt z ∈ a.path.trace := by
        rw [path_eq_raw (good_of_generated ha), N4_7Dim.trace_ofRaw]
        exact ⟨par u,(raw_par ha u).trans (congrArg pt heu)⟩
      rw [he] at hzTrace
      have hm := trace_subset_prefix_of_not_alive hb hdead hzTrace
      rw [← hprefix, raw_prefix ha s] at hm
      obtain ⟨y,hy,hey⟩ := hm
      exact (OnePoint.coe_injective hey) ▸ hy
    have hts' : a.track s = a.track t := by
      refine Subset.antisymm ?_ hsub
      exact image_mono (Icc_subset_Icc_right hts.le)
    exact hts.ne (capacity_eq_of_track_eq ha ha hW hW hW0 hW0 hs hta hts')
  have hprefix' := hprefix
  rw [← par_tm halive.1, raw_prefix ha s, raw_prefix hb (tm v)] at hprefix'
  have he' := capacity_eq_of_track_eq ha hb hW hV hW0 hV0 hs halive.2
    (OnePoint.coe_injective.image_injective hprefix')
  rw [raw_lt hb halive.1, raw_par ha, ← he'] at hv
  refine ⟨?_, (OnePoint.coe_injective hv).symm⟩
  rw [he']
  exact halive.2

/-- Equal directed curves of generated stages determine their lifetime and the trace in
the original capacity clock before that lifetime. -/
theorem directed_life_eta_eq_of_path_eq {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hW : Continuous a.W) (hV : Continuous b.W) (hW0 : a.W 0 = 0) (hV0 : b.W 0 = 0)
    (he : a.path = b.path) :
    a.life = b.life ∧ EqOn a.η b.η {s : ℝ≥0 | (s : ℝ≥0∞) < a.life} := by
  have hab {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) :=
    directed_eta_eq_before_end ha hb hW hV hW0 hV0 he hs
  have hba {s : ℝ≥0} (hs : (s : ℝ≥0∞) < b.life) :=
    directed_eta_eq_before_end hb ha hV hW hV0 hW0 he.symm hs
  refine ⟨le_antisymm ?_ ?_, fun _ hs => (hab hs).2⟩
  · by_contra hn
    have hl := lt_of_not_ge hn
    have ht := ENNReal.coe_toNNReal (ne_top_of_lt hl)
    have hf := (hab (s := b.life.toNNReal) (by rwa [ht])).1
    exact (lt_irrefl b.life) (ht ▸ hf)
  · by_contra hn
    have hl := lt_of_not_ge hn
    have ht := ENNReal.coe_toNNReal (ne_top_of_lt hl)
    have hf := (hba (s := a.life.toNNReal) (by rwa [ht])).1
    exact (lt_irrefl a.life) (ht ▸ hf)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.directed_life_eta_eq_of_path_eq
