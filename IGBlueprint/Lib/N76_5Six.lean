import IGBlueprint.Lib.N76_5Earlier
import IGBlueprint.Lib.N76_5Beadwindow
import IGBlueprint.Lib.N76_4BridgeExists

/-! Step (6): the marked prefix converges in total variation to the diagonal bridge. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.N765

open IGBlueprint.Lib.N76_4Poisson (Wedge part config_part totals_part measurable_part
  measurable_beadMeasure)

/-- The beads of a point measure before time `t`, as a function of both. -/
theorem measurable_window :
    Measurable fun p : ℝ × Measure (ℝ × Fld quantumStrip) =>
      p.2.restrict (Ioo 0 p.1 ×ˢ univ) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  set S : ℚ → Set (ℝ × Fld quantumStrip) := fun a => B ∩ (Ioo 0 (a : ℝ) ×ˢ univ) with hS
  have hSm : ∀ a, MeasurableSet (S a) := fun a =>
    hB.inter (measurableSet_Ioo.prod MeasurableSet.univ)
  have e : ∀ p : ℝ × Measure (ℝ × Fld quantumStrip),
      p.2.restrict (Ioo 0 p.1 ×ˢ univ) B =
        ⨆ a : ℚ, if (a : ℝ) < p.1 then p.2 (S a) else 0 := by
    intro p
    set U : ℚ → Set (ℝ × Fld quantumStrip) := fun a => if (a : ℝ) < p.1 then S a else ∅ with hU
    have hmono : ∀ a b : ℚ, a ≤ b → (b : ℝ) < p.1 → U a ⊆ U b := by
      intro a b hab hb
      have ha : (a : ℝ) < p.1 := lt_of_le_of_lt (by exact_mod_cast hab) hb
      simp only [hU, if_pos ha, if_pos hb, hS]
      exact inter_subset_inter_right _ (prod_mono (Ioo_subset_Ioo_right (by exact_mod_cast hab))
        Subset.rfl)
    have hdir : Directed (· ⊆ ·) U := by
      intro a b
      by_cases ha : (a : ℝ) < p.1
      · by_cases hb : (b : ℝ) < p.1
        · have hm : ((max a b : ℚ) : ℝ) < p.1 := by
            rw [Rat.cast_max]; exact max_lt ha hb
          exact ⟨max a b, hmono _ _ (le_max_left _ _) hm, hmono _ _ (le_max_right _ _) hm⟩
        · refine ⟨a, Subset.rfl, ?_⟩
          simp only [hU, if_neg hb]; exact empty_subset _
      · refine ⟨b, ?_, Subset.rfl⟩
        simp only [hU, if_neg ha]; exact empty_subset _
    have hun : B ∩ (Ioo 0 p.1 ×ˢ univ) = ⋃ a, U a := by
      ext x
      constructor
      · rintro ⟨hxB, hx, -⟩
        obtain ⟨a, h1, h2⟩ := exists_rat_btwn hx.2
        refine mem_iUnion.2 ⟨a, ?_⟩
        simp only [hU, if_pos h2, hS]
        exact ⟨hxB, ⟨hx.1, h1⟩, mem_univ _⟩
      · intro h
        obtain ⟨a, ha⟩ := mem_iUnion.1 h
        simp only [hU] at ha
        split_ifs at ha with h1
        · exact ⟨ha.1, ⟨ha.2.1.1, ha.2.1.2.trans h1⟩, mem_univ _⟩
        · exact ha.elim
    rw [Measure.restrict_apply hB, hun, hdir.measure_iUnion]
    refine iSup_congr fun a => ?_
    simp only [hU]
    split_ifs
    · rfl
    · exact measure_empty
  simp only [e]
  refine Measurable.iSup fun a => ?_
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    ((Measure.measurable_coe (hSm a)).comp measurable_snd) measurable_const

theorem window_bridge (E : BeadSequence) {s t : ℝ} (hst : s ≤ t) :
    (bridgeConfiguration t E).restrict (Ioo 0 s ×ˢ univ) = bridgeConfiguration s E := by
  rw [config_part, config_part]
  unfold part
  rw [Measure.restrict_restrict (measurableSet_Ioo.prod MeasurableSet.univ), prod_inter_prod,
    inter_eq_left.2 (Ioo_subset_Ioo_right hst), univ_inter]

/-- **Independent increment.** The totals at time `t` are the totals at time `s` plus an
independent amount with the density of the wedge at time `t - s`. -/
theorem increment {γ : ℝ} {P : Measure BeadSequence} {N : Measure (Fld quantumStrip)}
    {q : ℝ → ℝ × ℝ → ℝ} (hw : Wedge γ P N q) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {F : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞} (hF : Measurable F)
    {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ D, F (bridgeConfiguration s D) * G (beadTotals γ D (Ioo 0 t)) ∂P =
      ∫⁻ D, F (bridgeConfiguration s D) *
        (∫⁻ y : ℝ × ℝ, ENNReal.ofReal (q (t - s) y) * G (beadTotals γ D (Ioo 0 s) + y)) ∂P := by
  have := hw.prob
  set S : Set ℝ := Ioo 0 s with hS
  set K : Set ℝ := Ico s t with hK
  have hSm : MeasurableSet S := measurableSet_Ioo
  have hKm : MeasurableSet K := measurableSet_Ico
  have hd : Disjoint S K := disjoint_left.2 fun x h1 h2 => h1.2.not_ge h2.1
  have hun : S ∪ K = Ioo 0 t := Ioo_union_Ico_eq_Ioo hs hst.le
  set G' : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞ := fun M =>
    F (M.restrict (S ×ˢ univ)) * G (IGBlueprint.Lib.N76_4Poisson.totals γ M) with hG'
  have hG'm : Measurable G' :=
    (hF.comp (IGBlueprint.Lib.N76_4Poisson.measurable_restrict
      (hSm.prod MeasurableSet.univ))).mul
      (hG.comp (IGBlueprint.Lib.N76_4Poisson.measurable_totals γ))
  have h1 : ∫⁻ D, F (bridgeConfiguration s D) * G (beadTotals γ D (Ioo 0 t)) ∂P =
      ∫⁻ D, G' (part (S ∪ K) D) ∂P := by
    refine lintegral_congr fun D => ?_
    rw [hun, hG']
    simp only
    rw [totals_part γ D measurableSet_Ioo, ← config_part, window_bridge D hst.le]
  rw [h1, hw.merge hSm hKm hd hG'm]
  have hSS : ∀ D, (part S D).restrict (S ×ˢ univ) = bridgeConfiguration s D := by
    intro D
    rw [← config_part, window_bridge D le_rfl]
  have hKS : ∀ D, (part K D).restrict (S ×ˢ univ) = 0 := by
    intro D
    unfold part
    rw [Measure.restrict_restrict (hSm.prod MeasurableSet.univ), prod_inter_prod,
      hd.inter_eq, empty_prod, Measure.restrict_empty]
  have hfinS : ∀ᵐ D ∂P, ∀ σ, IGBlueprint.Lib.N76_4Poisson.mass γ σ (part S D) ≠ ⊤ :=
    hw.ae_mass_Ioo hs
  have hfinK : ∀ᵐ D ∂P, ∀ σ, IGBlueprint.Lib.N76_4Poisson.mass γ σ (part K D) ≠ ⊤ := by
    filter_upwards [hw.ae_mass_Ioo (hs.trans hst)] with D h σ
    refine ne_top_of_le_ne_top (h σ) (lintegral_mono' ?_ le_rfl)
    exact Measure.restrict_mono (prod_mono (hun ▸ subset_union_right) Subset.rfl) le_rfl
  have hts : 0 < t - s := sub_pos.2 hst
  have hlaw := hw.law_totals (J := K) hKm (fun x hx => hs.trans_le hx.1) hs.le hts
    (by rw [add_sub_cancel]; exact Ioo_ae_eq_Ico.symm)
  refine lintegral_congr_ae ?_
  filter_upwards [hfinS] with D1 h1
  have h2 : ∫⁻ D2, G' (part S D1 + part K D2) ∂P =
      ∫⁻ D2, F (bridgeConfiguration s D1) * G (beadTotals γ D1 (Ioo 0 s) +
        IGBlueprint.Lib.N76_4Poisson.totals γ (part K D2)) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hfinK] with D2 h2
    simp only [hG']
    rw [Measure.restrict_add, hSS, hKS, add_zero,
      IGBlueprint.Lib.N76_4Poisson.totals_add γ h1 h2, totals_part γ D1 hSm]
  have hm : Measurable fun y => G (beadTotals γ D1 (Ioo 0 s) + y) :=
    hG.comp (measurable_const_add _)
  have hmK : Measurable fun D2 => IGBlueprint.Lib.N76_4Poisson.totals γ (part K D2) :=
    (IGBlueprint.Lib.N76_4Poisson.measurable_totals γ).comp (measurable_part hKm)
  have h3 := lintegral_map (μ := P) hm hmK
  rw [hlaw, lintegral_withDensity_eq_lintegral_mul _ (hw.measurable_ofReal hts) hm] at h3
  rw [h2, lintegral_const_mul (F (bridgeConfiguration s D1))
    (show Measurable fun D2 => G (beadTotals γ D1 (Ioo 0 s) +
      IGBlueprint.Lib.N76_4Poisson.totals γ (part K D2)) from hm.comp hmK), ← h3]
  rfl

/-- The density, set to zero at times which are not positive. -/
def dens (q : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (y : ℝ × ℝ) : ℝ := if 0 < t then q t y else 0

theorem dens_eq {q : ℝ → ℝ × ℝ → ℝ} {t : ℝ} (ht : 0 < t) (y : ℝ × ℝ) : dens q t y = q t y :=
  if_pos ht

theorem measurable_dens {q : ℝ → ℝ × ℝ → ℝ}
    (hc : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => q x.1 x.2) (Ioi 0 ×ˢ univ)) :
    Measurable fun x : ℝ × (ℝ × ℝ) => dens q x.1 x.2 := by
  have h := ContinuousOn.measurable_piecewise (g := fun _ : ℝ × (ℝ × ℝ) => (0 : ℝ))
    hc continuousOn_const (measurableSet_Ioi.prod MeasurableSet.univ)
  refine (show (fun x : ℝ × (ℝ × ℝ) => dens q x.1 x.2) = _ from funext fun x => ?_) ▸ h
  by_cases hx : 0 < x.1
  · rw [piecewise_eq_of_mem _ _ _ (show x ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hx, mem_univ _⟩), dens_eq hx]
  · rw [piecewise_eq_of_notMem _ _ _ (show x ∉ Ioi (0 : ℝ) ×ˢ univ from fun h => hx h.1)]
    exact if_neg hx

theorem measurable_beadTotals_time (γ : ℝ) :
    Measurable fun p : ℝ × BeadSequence => beadTotals γ p.2 (Ioo 0 p.1) :=
  ((measurable_totals γ).fst.ennreal_toReal).prodMk (measurable_totals γ).snd.ennreal_toReal

/-- The average over the boxes next to `(ℓ,ℓ)` of a function which tends to zero there. -/
theorem average_box_tendsto {f : ℝ × ℝ → ℝ≥0∞} {ℓ : ℝ} (hf : Tendsto f (𝓝 (ℓ, ℓ)) (𝓝 0))
    {δ : ℝ → ℝ} (hδ : ∀ r, 0 < δ r) (h0 : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun r => (∫⁻ w in markBox (δ r) ℓ, f w) / ENNReal.ofReal (δ r ^ 2 / 2)) atTop
      (𝓝 0) := by
  have hvol : ∀ r, volume (markBox (δ r) ℓ) = ENNReal.ofReal (δ r ^ 2 / 2) := by
    intro r
    have := hδ r
    rw [markBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have h1 := ENNReal.tendsto_nhds_zero.1 hf ε hε
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 h1
  have h2 : ∀ᶠ r in atTop, δ r < ρ / 4 := h0.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [h2] with r hr
  have hd := hδ r
  have h3 : ∫⁻ w in markBox (δ r) ℓ, f w ≤ ε * ENNReal.ofReal (δ r ^ 2 / 2) := by
    rw [← hvol r, ← setLIntegral_const]
    refine lintegral_mono_ae ((ae_restrict_mem
      (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun w hw => hball ?_)
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hw
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  exact ENNReal.div_le_of_le_mul h3

/-- Two ratios whose numerators and denominators are close. -/
theorem ratio_close {α A β Z e : ℝ} (hA : 0 < A) (hZ : 0 < Z) (hβ : 0 ≤ β) (hβZ : β ≤ Z)
    (h1 : |α - β| ≤ e) (h2 : |A - Z| ≤ e) : |α / A - β / Z| ≤ 2 * e / A := by
  have e1 : α / A - β / Z = (α - β) / A + (β / Z) * ((Z - A) / A) := by
    field_simp; ring
  have h3 : |β / Z| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hβ hZ.le), div_le_one hZ]; exact hβZ
  have h4 : |(α - β) / A| ≤ e / A := by
    rw [abs_div, abs_of_pos hA]; gcongr
  have h5 : |(Z - A) / A| ≤ e / A := by
    rw [abs_div, abs_of_pos hA, abs_sub_comm]; gcongr
  rw [e1]
  calc |(α - β) / A + β / Z * ((Z - A) / A)|
      ≤ |(α - β) / A| + |β / Z| * |(Z - A) / A| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ e / A + 1 * (e / A) := add_le_add h4 (mul_le_mul h3 h5 (abs_nonneg _) zero_le_one)
    _ = 2 * e / A := by ring

theorem toReal_close {a b e : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (he : e ≠ ⊤) (h1 : a ≤ b + e)
    (h2 : b ≤ a + e) : |a.toReal - b.toReal| ≤ e.toReal := by
  have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, he⟩) h1
  have h4 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, he⟩) h2
  rw [ENNReal.toReal_add hb he] at h3
  rw [ENNReal.toReal_add ha he] at h4
  rw [abs_le]; constructor <;> linarith

attribute [local irreducible] bridgeConfiguration in
set_option maxHeartbeats 2000000 in
/-- **Step (6).** -/
theorem markedPrefixLimit_of
    (hdisk : ∀ γ W : ℝ, γ ∈ Ioo 0 2 → W ∈ Ioo 0 (γ ^ 2 / 2) → DiskReadings γ W)
    (hLib : LibraryPoisson) : MarkedPrefixLimit := by
  intro γ W P D q K S hPC κ hκ
  set R := (zipperOrientedLaw γ W).prod P with hR
  set M := R.map D with hM
  have hwedge : quantumWedge γ W M := S.hLaw
  have hMp : IsProbabilityMeasure M := hwedge.1
  have hD := hdisk γ W S.hγ S.hW
  -- the wedge with densities
  obtain ⟨N', hN', hcounts'⟩ := IGBlueprint.Lib.N76_4Poisson.poisson_of_wedge γ W M hwedge
  have hw : Wedge γ M N' q := ⟨hMp, (hD.2.2.2 N' hN').1, hcounts', S.hq⟩
  -- the compensation identity and the bead window
  obtain ⟨N, hN, hcnt, hcomp⟩ :=
    bead_compensation_prefix hwedge (fun N hN => (hD.2.2.2 N hN).1) hLib
  have hsN : SigmaFinite N := (hD.2.2.2 N hN).1
  obtain ⟨c, hc, hwin⟩ := beadWindow_of S.hγ.1 hD N hN
    (fun s ε hε => long_shore_lt_top hcnt S.hq s hε)
  have hqc := S.hq.1
  have hqpos := S.hq.2.2.2
  set Q : ℝ → ℝ × ℝ → ℝ := dens q with hQ
  have hQm : Measurable fun x : ℝ × (ℝ × ℝ) => Q x.1 x.2 := measurable_dens hqc
  have hfinR : IsFiniteMeasure R := by
    refine ⟨?_⟩
    have h1 := measure_univ (μ := M)
    rw [hM, Measure.map_apply_of_aemeasurable S.hD .univ, preimage_univ] at h1
    rw [h1]; exact ENNReal.one_lt_top
  set U := volume.restrict (Icc (1 : ℝ) 2) with hU
  have hU1 : U univ = 1 := by
    rw [hU, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have hUp : IsProbabilityMeasure U := ⟨hU1⟩
  have hUn : normalize U = U := by unfold normalize; rw [hU1, inv_one, one_smul]
  have hUmem : ∀ᵐ t ∂U, t ∈ Icc (1 : ℝ) 2 := ae_restrict_mem measurableSet_Icc
  set D' := S.hD.mk D with hD'
  have hD'm : Measurable D' := S.hD.measurable_mk
  have hMD : M = R.map D' := Measure.map_congr S.hD.ae_eq_mk
  have hmk : marked γ W P = R.prod U := by unfold marked; rw [← hR, hUn]
  have hmarked : IsFiniteMeasure (marked γ W P) := by rw [hmk]; infer_instance
  have hinj : ∀ᵐ E ∂M, InjOn (fun n => (E n).1) univ := by
    obtain ⟨_, _, _, h, -⟩ := hwedge
    filter_upwards [h] with E hE
    exact hE.1.injOn
  have hκ0 := hκ.1
  have hκ1 := hκ.2
  -- the density against the prefix
  set H : Set ((ℝ × ℝ) × Measure (ℝ × Fld quantumStrip)) → ℝ → ℝ → ℝ × ℝ → ℝ≥0∞ :=
    fun B t ℓ w => ∫⁻ E, B.indicator 1 ((t, ℓ), bridgeConfiguration (κ * t) E) *
      ENNReal.ofReal (Q (t - κ * t) (w - beadTotals γ E (Ioo 0 (κ * t)))) ∂M with hH
  have hzm : Measurable fun p : ℝ × BeadSequence => beadTotals γ p.2 (Ioo 0 (κ * p.1)) :=
    (measurable_beadTotals_time γ).comp ((measurable_fst.const_mul κ).prodMk measurable_snd)
  have hbrm : Measurable fun p : ℝ × BeadSequence => bridgeConfiguration (κ * p.1) p.2 :=
    measurable_bridge measurable_snd (measurable_fst.const_mul κ)
  have hHm : ∀ B, MeasurableSet B → Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      H B p.1.1 p.1.2 p.2 := by
    intro B hB
    have h1 : Measurable fun y : ((ℝ × ℝ) × (ℝ × ℝ)) × BeadSequence =>
        (y.1.1.1, y.2) := (measurable_fst.fst.fst).prodMk measurable_snd
    have h2 : Measurable fun y : ((ℝ × ℝ) × (ℝ × ℝ)) × BeadSequence =>
        B.indicator (1 : (ℝ × ℝ) × Measure (ℝ × Fld quantumStrip) → ℝ≥0∞)
          ((y.1.1.1, y.1.1.2), bridgeConfiguration (κ * y.1.1.1) y.2) :=
      (measurable_const.indicator hB).comp
        ((measurable_fst.fst.fst.prodMk measurable_fst.fst.snd).prodMk (hbrm.comp h1))
    have h3 : Measurable fun y : ((ℝ × ℝ) × (ℝ × ℝ)) × BeadSequence =>
        ENNReal.ofReal (Q (y.1.1.1 - κ * y.1.1.1)
          (y.1.2 - beadTotals γ y.2 (Ioo 0 (κ * y.1.1.1)))) :=
      (hQm.comp ((measurable_fst.fst.fst.sub (measurable_fst.fst.fst.const_mul κ)).prodMk
        (measurable_fst.snd.sub (hzm.comp h1)))).ennreal_ofReal
    exact (h2.mul h3).lintegral_prod_right'
  have hstep : ∀ t ℓ : ℝ, 0 < t → ∀ w, H univ t ℓ w = ENNReal.ofReal (q t w) := by
    intro t ℓ ht w
    have hκt : 0 < κ * t := mul_pos hκ0 ht
    have hτ : 0 < t - κ * t := by nlinarith
    have h1 := hw.step (K := Ioo 0 (κ * t)) measurableSet_Ioo Ioo_subset_Ioi_self (a := 0)
      (d := κ * t) (τ := t - κ * t) le_rfl hκt (by rw [zero_add]) hτ w
    rw [add_sub_cancel] at h1
    rw [← h1]
    refine lintegral_congr fun E => ?_
    rw [indicator_of_mem (mem_univ _), Pi.one_apply, one_mul, hQ, dens_eq hτ,
      totals_part γ E measurableSet_Ioo]
  have hHle : ∀ B t ℓ, 0 < t → ∀ w, H B t ℓ w ≤ ENNReal.ofReal (q t w) := by
    intro B t ℓ ht w
    rw [← hstep t ℓ ht w]
    refine lintegral_mono fun E => mul_le_mul_left ?_ _
    exact indicator_le_indicator_of_subset (subset_univ _) (fun _ => zero_le) _
  -- the two masses
  set J : ℝ → Set ((ℝ × ℝ) × Measure (ℝ × Fld quantumStrip)) → ℝ≥0∞ :=
    fun δ B => ∫⁻ ℓ, ∫⁻ t, (∫⁻ w in markBox δ ℓ, H B t ℓ w) ∂U ∂U with hJ
  set J0 : Set ((ℝ × ℝ) × Measure (ℝ × Fld quantumStrip)) → ℝ≥0∞ :=
    fun B => ∫⁻ ℓ, ∫⁻ t, H B t ℓ (ℓ, ℓ) ∂U ∂U with hJ0
  set δf : ℝ → ℝ := fun r => Real.exp (-γ * r / 2) with hδf
  have hδpos : ∀ r, 0 < δf r := fun r => Real.exp_pos _
  have hδ0 : Tendsto δf atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 : Tendsto (fun r : ℝ => r * (γ / 2)) atTop atTop :=
      tendsto_id.atTop_mul_const (half_pos S.hγ.1)
    exact (tendsto_neg_atTop_atBot.comp h1).congr fun r => by simp only [Function.comp]; ring
  -- the law of the marked prefix on the event
  set mp : ℝ → MarkedConeSample → (ℝ × ℝ) × Measure (ℝ × Fld quantumStrip) :=
    fun r => markedPrefix γ r κ D with hmp
  have key : ∀ r, NullMeasurableSet (event γ r D) (marked γ W P) ∧
      AEMeasurable (mp r) ((marked γ W P).restrict (event γ r D)) ∧
      ∀ B, MeasurableSet B → (marked γ W P).restrict (event γ r D) (mp r ⁻¹' B) =
        N (beadWindow γ (δf r)) * J (δf r) B := by
    intro r
    set δ := δf r with hd
    have hδ : 0 < δ := hδpos r
    have hδe : Real.exp (-γ * r / 2) = δ := rfl
    set A : Set (ℝ × Fld quantumStrip) := Icc (1 : ℝ) 2 ×ˢ beadWindow γ δ with hAdef
    have hA : MeasurableSet A := measurableSet_Icc.prod (measurableSet_beadWindow γ δ)
    have hA0 : A ⊆ Ioi 0 ×ˢ univ := fun x hx =>
      ⟨show (0 : ℝ) < x.1 from lt_of_lt_of_le one_pos hx.1.1, mem_univ _⟩
    have hbm : ∀ ℓ, MeasurableSet (markBox δ ℓ) := fun ℓ =>
      measurableSet_Ioo.prod measurableSet_Ioo
    set T : BeadSequence → ℕ → Set ℝ := fun E n =>
      {ℓ | beadPoint E n ∈ A ∧ beadTotals γ E (Ioo 0 (E n).1) ∈ markBox δ ℓ} with hT
    have hbt : ∀ n, Measurable fun E : BeadSequence => beadTotals γ E (Ioo 0 (E n).1) := fun n =>
      (measurable_beadTotals_time γ).comp ((measurable_beadPoint n).fst.prodMk measurable_id)
    have hTm : ∀ n, MeasurableSet {p : BeadSequence × ℝ | p.2 ∈ T p.1 n} := by
      intro n
      have h1 : Measurable fun p : BeadSequence × ℝ => beadPoint p.1 n :=
        (measurable_beadPoint n).comp measurable_fst
      have h2 : Measurable fun p : BeadSequence × ℝ =>
          (beadTotals γ p.1 (Ioo 0 (p.1 n).1), p.2) :=
        ((hbt n).comp measurable_fst).prodMk measurable_snd
      exact (h1 hA).inter (h2 (measurableSet_markBox δ))
    have hat : ∀ (E : BeadSequence) (ℓ : ℝ) (n : ℕ), beadAt γ r E ℓ n ↔ ℓ ∈ T E n := by
      intro E ℓ n
      rw [beadAt_iff, hδe]
      exact Iff.rfl
    -- the sets over the bead sequence and the mark
    set V : Set ((ℝ × ℝ) × Measure (ℝ × Fld quantumStrip)) → ℕ → Set (BeadSequence × ℝ) :=
      fun B n => {p | p.2 ∈ T p.1 n} ∩
        (fun p => (((p.1 n).1, p.2), bridgeConfiguration (κ * (p.1 n).1) p.1)) ⁻¹' B with hV
    have hVm : ∀ B, MeasurableSet B → ∀ n, MeasurableSet (V B n) := by
      intro B hB n
      have ht : Measurable fun p : BeadSequence × ℝ => (p.1 n).1 :=
        ((measurable_beadPoint n).comp measurable_fst).fst
      exact (hTm n).inter ((((ht.prodMk measurable_snd).prodMk
        (measurable_bridge measurable_fst (ht.const_mul κ)))) hB)
    set g : MarkedConeSample → ℝ := fun x => (∑' n, {p : BeadSequence × ℝ | p.2 ∈ T p.1 n}.indicator
      (fun p => ENNReal.ofReal (p.1 n).1) (D' x.1, x.2)).toReal with hg
    have hgm : Measurable g := by
      refine Measurable.ennreal_toReal (Measurable.tsum fun n => ?_)
      have h1 : Measurable fun x : MarkedConeSample => (D' x.1, x.2) :=
        (hD'm.comp measurable_fst).prodMk measurable_snd
      exact (((measurable_beadPoint n).comp measurable_fst).fst.ennreal_ofReal.indicator
        (hTm n)).comp h1
    have hgood : ∀ᵐ x ∂marked γ W P, D x.1 = D' x.1 ∧ InjOn (fun n => (D' x.1 n).1) univ ∧
        x.2 ∈ Icc (1 : ℝ) 2 := by
      rw [hmk]
      have h1 : ∀ᵐ y ∂(R), D y = D' y ∧ InjOn (fun n => (D' y n).1) univ := by
        rw [hMD] at hinj
        exact S.hD.ae_eq_mk.and (ae_of_ae_map hD'm.aemeasurable hinj)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
        Measure.quasiMeasurePreserving_snd.ae hUmem] with x h2 h3
      exact ⟨h2.1, h2.2, h3⟩
    have hev : ∀ᵐ x ∂marked γ W P, x ∈ event γ r D ↔ (D' x.1, x.2) ∈ ⋃ n, V univ n := by
      filter_upwards [hgood] with x hx
      change smallBead γ r (D x.1) x.2 ↔ _
      rw [hx.1, mem_iUnion]
      refine exists_congr fun n => (hat _ _ n).trans ?_
      simp only [hV, preimage_univ, inter_univ, mem_setOf_eq]
    have hpre : Measurable fun x : MarkedConeSample => (D' x.1, x.2) :=
      (hD'm.comp measurable_fst).prodMk measurable_snd
    have hevm : NullMeasurableSet (event γ r D) (marked γ W P) := by
      refine NullMeasurableSet.congr (μ := marked γ W P)
        (s := (fun x : MarkedConeSample => (D' x.1, x.2)) ⁻¹' ⋃ n, V univ n)
        (hpre (MeasurableSet.iUnion fun n => hVm _ MeasurableSet.univ n)).nullMeasurableSet ?_
      filter_upwards [hev] with x hx
      exact propext hx.symm
    set F : MarkedConeSample → (ℝ × ℝ) × Measure (ℝ × Fld quantumStrip) := fun x =>
      ((g x, x.2), bridgeConfiguration (κ * g x) (D' x.1)) with hF
    have hFm : Measurable F := (hgm.prodMk measurable_snd).prodMk
      (measurable_bridge (hD'm.comp measurable_fst) (hgm.const_mul κ))
    have hsel : ∀ᵐ x ∂marked γ W P, x ∈ event γ r D → ∀ n, x.2 ∈ T (D' x.1) n →
        mp r x = F x ∧ F x = (((D' x.1 n).1, x.2),
          bridgeConfiguration (κ * (D' x.1 n).1) (D' x.1)) := by
      filter_upwards [hgood] with x hx _ n hn
      have h0 : (0 : ℝ) ≤ x.2 := zero_le_one.trans hx.2.2.1
      have huniq : ∀ k, x.2 ∈ T (D' x.1) k → k = n := fun k hk =>
        beadAt_unique h0 (injOn_univ.1 hx.2.1) ((hat _ _ k).2 hk) ((hat _ _ n).2 hn)
      have ht1 : (1 : ℝ) ≤ (D' x.1 n).1 := hn.1.1.1
      have hgx : g x = (D' x.1 n).1 := by
        simp only [hg]
        rw [tsum_eq_single n]
        · rw [indicator_of_mem (show (D' x.1, x.2) ∈ {p : BeadSequence × ℝ | p.2 ∈ T p.1 n}
            from hn), ENNReal.toReal_ofReal (zero_le_one.trans ht1)]
        · intro k hk
          exact indicator_of_notMem (show (D' x.1, x.2) ∉
            {p : BeadSequence × ℝ | p.2 ∈ T p.1 k} from fun h => hk (huniq k h)) _
      have hbt' : beadTime γ r (D' x.1) x.2 = (D' x.1 n).1 := by
        unfold beadTime
        have h1 : beadAt γ r (D' x.1) x.2 (Classical.epsilon (beadAt γ r (D' x.1) x.2)) :=
          Classical.epsilon_spec ⟨n, (hat _ _ n).2 hn⟩
        rw [huniq _ ((hat _ _ _).1 h1)]
      have hFx : F x = (((D' x.1 n).1, x.2),
          bridgeConfiguration (κ * (D' x.1 n).1) (D' x.1)) := by
        simp only [hF, hgx]
      refine ⟨?_, hFx⟩
      rw [hFx]
      simp only [hmp, markedPrefix, hx.1, hbt']
    have hae : mp r =ᵐ[(marked γ W P).restrict (event γ r D)] F := by
      refine (ae_restrict_iff'₀ hevm).2 ?_
      filter_upwards [hsel, hev] with x h1 h2 h3
      obtain ⟨n, hn⟩ := mem_iUnion.1 (h2.1 h3)
      exact (h1 h3 n hn.1).1
    have hmpm : AEMeasurable (mp r) ((marked γ W P).restrict (event γ r D)) :=
      ⟨F, hFm, hae⟩
    refine ⟨hevm, hmpm, fun B hB => ?_⟩
    -- the preimage as a set over the bead sequence and the mark
    have h1 : (marked γ W P).restrict (event γ r D) (mp r ⁻¹' B) =
        (M.prod U) (⋃ n, V B n) := by
      have hVu : MeasurableSet (⋃ n, V B n) := MeasurableSet.iUnion fun n => hVm B hB n
      rw [Measure.restrict_apply₀ (hmpm.nullMeasurableSet_preimage hB)]
      have h2 : marked γ W P (mp r ⁻¹' B ∩ event γ r D) =
          marked γ W P ((fun x : MarkedConeSample => (D' x.1, x.2)) ⁻¹' ⋃ n, V B n) := by
        refine measure_congr ?_
        filter_upwards [hsel, hev] with x h1 h2
        refine propext ?_
        change (mp r x ∈ B ∧ x ∈ event γ r D) ↔ (D' x.1, x.2) ∈ ⋃ n, V B n
        rw [mem_iUnion]
        constructor
        · rintro ⟨h3, h4⟩
          obtain ⟨n, hn⟩ := mem_iUnion.1 (h2.1 h4)
          obtain ⟨e1, e2⟩ := h1 h4 n hn.1
          refine ⟨n, hn.1, ?_⟩
          rw [e1, e2] at h3
          exact h3
        · rintro ⟨n, hn, h3⟩
          have h4 : x ∈ event γ r D :=
            h2.2 (mem_iUnion.2 ⟨n, hn, mem_univ _⟩)
          obtain ⟨e1, e2⟩ := h1 h4 n hn
          refine ⟨?_, h4⟩
          rw [e1, e2]
          exact h3
      rw [h2, hmk, show (fun x : MarkedConeSample => (D' x.1, x.2)) = Prod.map D' id from rfl,
        ← Measure.map_apply (hD'm.prodMap measurable_id) hVu,
        ← Measure.map_prod_map R U hD'm measurable_id, Measure.map_id, ← hMD]
    set φ : (ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip) → ℝ≥0∞ := fun y =>
      ∫⁻ ℓ, (markBox δ ℓ).indicator 1 (IGBlueprint.Lib.N76_4Poisson.totals γ y.2) *
        B.indicator 1 ((y.1.1, ℓ), y.2.restrict (Ioo 0 (κ * y.1.1) ×ˢ univ)) ∂U with hφd
    have hφm : ∀ y : ((ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip)) × ℝ → ℝ≥0∞,
        y = (fun z => (markBox δ z.2).indicator 1 (IGBlueprint.Lib.N76_4Poisson.totals γ z.1.2) *
          B.indicator 1 ((z.1.1.1, z.2), z.1.2.restrict (Ioo 0 (κ * z.1.1.1) ×ˢ univ))) →
        Measurable y := by
      rintro y rfl
      have h1 : Measurable fun z : ((ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip)) × ℝ =>
          (IGBlueprint.Lib.N76_4Poisson.totals γ z.1.2, z.2) :=
        ((IGBlueprint.Lib.N76_4Poisson.measurable_totals γ).comp measurable_fst.snd).prodMk
          measurable_snd
      have h2 : Measurable fun z : ((ℝ × Fld quantumStrip) × Measure (ℝ × Fld quantumStrip)) × ℝ =>
          z.1.2.restrict (Ioo 0 (κ * z.1.1.1) ×ˢ univ) :=
        measurable_window.comp ((measurable_fst.fst.fst.const_mul κ).prodMk measurable_fst.snd)
      exact ((measurable_const (a := (1 : ℝ≥0∞))).indicator (h1 (measurableSet_markBox δ))).mul
        ((measurable_const.indicator hB).comp
          ((measurable_fst.fst.fst.prodMk measurable_snd).prodMk h2))
    have hφ : Measurable φ := (hφm _ rfl).lintegral_prod_right'
    have h2 : (M.prod U) (⋃ n, V B n) = ∫⁻ E, ∑' n, A.indicator
        (fun x => φ (x, bridgeConfiguration x.1 E)) (beadPoint E n) ∂M := by
      rw [Measure.prod_apply (MeasurableSet.iUnion fun n => hVm B hB n)]
      refine lintegral_congr_ae ?_
      filter_upwards [hinj] with E hE
      have hm : ∀ n, MeasurableSet (Prod.mk E ⁻¹' V B n) := fun n =>
        measurable_prodMk_left (hVm B hB n)
      have e1 : Prod.mk E ⁻¹' (⋃ n, V B n) = ⋃ n, Prod.mk E ⁻¹' V B n := preimage_iUnion
      have hdj : Pairwise (Function.onFun Disjoint fun n => Prod.mk E ⁻¹' V B n ∩ Icc (1 : ℝ) 2) := by
        intro n k hnk
        refine disjoint_left.2 fun ℓ h1 h2 => hnk ?_
        exact beadAt_unique (zero_le_one.trans h1.2.1) (injOn_univ.1 hE) ((hat E ℓ n).2 h1.1.1)
          ((hat E ℓ k).2 h2.1.1)
      rw [e1, hU, Measure.restrict_apply (MeasurableSet.iUnion hm), iUnion_inter,
        measure_iUnion hdj fun n => (hm n).inter measurableSet_Icc]
      refine tsum_congr fun n => ?_
      rw [← Measure.restrict_apply (hm n), ← hU]
      by_cases h1 : beadPoint E n ∈ A
      · rw [indicator_of_mem h1]
        have ht1 : (1 : ℝ) ≤ (E n).1 := h1.1.1
        have hκt : κ * (E n).1 ≤ (E n).1 := by nlinarith
        rw [← lintegral_indicator_one (hm n)]
        refine lintegral_congr fun ℓ => ?_
        have e2 : IGBlueprint.Lib.N76_4Poisson.totals γ
            (bridgeConfiguration (beadPoint E n).1 E) = beadTotals γ E (Ioo 0 (E n).1) := by
          rw [config_part, totals_part γ E measurableSet_Ioo]
          rfl
        have e3 : (bridgeConfiguration (beadPoint E n).1 E).restrict
            (Ioo 0 (κ * (beadPoint E n).1) ×ˢ univ) = bridgeConfiguration (κ * (E n).1) E :=
          window_bridge E hκt
        rw [e2, e3]
        have e4 : (beadPoint E n).1 = (E n).1 := rfl
        rw [e4]
        by_cases h3 : beadTotals γ E (Ioo 0 (E n).1) ∈ markBox δ ℓ
        · rw [indicator_of_mem h3, Pi.one_apply, one_mul]
          by_cases h4 : (((E n).1, ℓ), bridgeConfiguration (κ * (E n).1) E) ∈ B
          · rw [indicator_of_mem h4, indicator_of_mem (show ℓ ∈ Prod.mk E ⁻¹' V B n from
              ⟨⟨h1, h3⟩, h4⟩)]
            rfl
          · rw [indicator_of_notMem h4, indicator_of_notMem
              (show ℓ ∉ Prod.mk E ⁻¹' V B n from fun h => h4 h.2)]
        · rw [indicator_of_notMem h3, zero_mul, indicator_of_notMem
            (show ℓ ∉ Prod.mk E ⁻¹' V B n from fun h => h3 h.1.2)]
      · rw [indicator_of_notMem h1]
        have : Prod.mk E ⁻¹' V B n = ∅ := by
          refine eq_empty_of_forall_notMem fun ℓ h => h1 h.1.1
        rw [this, measure_empty]
    -- the compensation identity, and integration over the window
    set f : ℝ → ℝ≥0∞ := fun t => ∫⁻ E, φ ((t, 0), bridgeConfiguration t E) ∂M with hf
    have hfm : Measurable f := by
      have h3 : Measurable fun p : ℝ × BeadSequence =>
          φ ((p.1, 0), bridgeConfiguration p.1 p.2) :=
        hφ.comp ((measurable_fst.prodMk measurable_const).prodMk
          (measurable_bridge measurable_snd measurable_fst))
      exact h3.lintegral_prod_right'
    have h3 : ∫⁻ x in A, ∫⁻ E, φ (x, bridgeConfiguration x.1 E) ∂M
        ∂(volume.restrict (Ioi 0)).prod N = N (beadWindow γ δ) * ∫⁻ t, f t ∂U := by
      have e1 : ∀ x : ℝ × Fld quantumStrip,
          ∫⁻ E, φ (x, bridgeConfiguration x.1 E) ∂M = f x.1 := fun x => rfl
      simp_rw [e1]
      have e2 : ((volume.restrict (Ioi (0 : ℝ))).prod N).restrict A =
          U.prod (N.restrict (beadWindow γ δ)) := by
        rw [hAdef, ← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Icc,
          show Icc (1 : ℝ) 2 ∩ Ioi 0 = Icc (1 : ℝ) 2 from inter_eq_left.2
            (fun t (ht : t ∈ Icc (1 : ℝ) 2) => show (0 : ℝ) < t from
              lt_of_lt_of_le one_pos ht.1)]
      rw [e2, lintegral_prod (fun x : ℝ × Fld quantumStrip => f x.1)
        (hfm.comp measurable_fst).aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ]
      rw [lintegral_mul_const _ hfm, mul_comm]
    -- the independent increment
    have h4 : ∀ t ∈ Icc (1 : ℝ) 2, f t =
        ∫⁻ ℓ, (∫⁻ w in markBox δ ℓ, H B t ℓ w) ∂U := by
      intro t ht
      have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht.1
      have hκt : 0 < κ * t := mul_pos hκ0 ht0
      have hlt : κ * t < t := by nlinarith
      have hτ : 0 < t - κ * t := sub_pos.2 hlt
      have e1 : f t = ∫⁻ E, ∫⁻ ℓ, B.indicator 1 ((t, ℓ), bridgeConfiguration (κ * t) E) *
          (markBox δ ℓ).indicator 1 (beadTotals γ E (Ioo 0 t)) ∂U ∂M := by
        refine lintegral_congr fun E => lintegral_congr fun ℓ => ?_
        have e2 : IGBlueprint.Lib.N76_4Poisson.totals γ (bridgeConfiguration t E) =
            beadTotals γ E (Ioo 0 t) := by
          rw [config_part, totals_part γ E measurableSet_Ioo]
        simp only [e2, window_bridge E hlt.le]
        rw [mul_comm]
      have hm1 : Measurable fun p : BeadSequence × ℝ =>
          B.indicator (1 : (ℝ × ℝ) × Measure (ℝ × Fld quantumStrip) → ℝ≥0∞)
            ((t, p.2), bridgeConfiguration (κ * t) p.1) *
          (markBox δ p.2).indicator 1 (beadTotals γ p.1 (Ioo 0 t)) := by
        have h5 : Measurable fun p : BeadSequence × ℝ => (beadTotals γ p.1 (Ioo 0 t), p.2) :=
          (((measurable_beadTotals_time γ).comp
            (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
        exact ((measurable_const.indicator hB).comp ((measurable_const.prodMk
          measurable_snd).prodMk (measurable_bridge measurable_fst measurable_const))).mul
          ((measurable_const (a := (1 : ℝ≥0∞))).indicator (h5 (measurableSet_markBox δ)))
      rw [e1, lintegral_lintegral_swap hm1.aemeasurable]
      refine lintegral_congr fun ℓ => ?_
      set Fp : Measure (ℝ × Fld quantumStrip) → ℝ≥0∞ := fun m => B.indicator 1 ((t, ℓ), m)
        with hFp
      have hFpm : Measurable Fp :=
        (measurable_const.indicator hB).comp (measurable_const.prodMk measurable_id)
      have hGm : Measurable ((markBox δ ℓ).indicator (1 : ℝ × ℝ → ℝ≥0∞)) :=
        measurable_const.indicator (hbm ℓ)
      rw [increment hw hκt hlt hFpm hGm]
      have e3 : ∀ z : ℝ × ℝ, ∫⁻ y, ENNReal.ofReal (q (t - κ * t) y) *
          (markBox δ ℓ).indicator 1 (z + y) =
          ∫⁻ w in markBox δ ℓ, ENNReal.ofReal (Q (t - κ * t) (w - z)) := by
        intro z
        rw [← lintegral_indicator (hbm ℓ),
          ← lintegral_add_left_eq_self ((markBox δ ℓ).indicator
            fun w => ENNReal.ofReal (Q (t - κ * t) (w - z))) z]
        refine lintegral_congr fun y => ?_
        by_cases h6 : z + y ∈ markBox δ ℓ
        · rw [indicator_of_mem h6, indicator_of_mem h6, Pi.one_apply, mul_one, hQ, dens_eq hτ,
            add_sub_cancel_left]
        · rw [indicator_of_notMem h6, indicator_of_notMem h6, mul_zero]
      simp_rw [e3]
      have hm2 : Measurable fun p : BeadSequence × (ℝ × ℝ) =>
          Fp (bridgeConfiguration (κ * t) p.1) *
          ENNReal.ofReal (Q (t - κ * t) (p.2 - beadTotals γ p.1 (Ioo 0 (κ * t)))) := by
        refine (hFpm.comp (measurable_bridge measurable_fst measurable_const)).mul
          (hQm.comp (measurable_const.prodMk (measurable_snd.sub
            ((measurable_beadTotals_time γ).comp
              (measurable_const.prodMk measurable_fst))))).ennreal_ofReal
      have e4 : ∀ E : BeadSequence, Fp (bridgeConfiguration (κ * t) E) *
          ∫⁻ w in markBox δ ℓ, ENNReal.ofReal
            (Q (t - κ * t) (w - beadTotals γ E (Ioo 0 (κ * t)))) =
          ∫⁻ w in markBox δ ℓ, Fp (bridgeConfiguration (κ * t) E) * ENNReal.ofReal
            (Q (t - κ * t) (w - beadTotals γ E (Ioo 0 (κ * t)))) := by
        intro E
        refine (lintegral_const_mul _ ?_).symm
        exact (hQm.comp (measurable_const.prodMk (measurable_id.sub_const _))).ennreal_ofReal
      simp_rw [e4]
      exact lintegral_lintegral_swap (μ := M) (ν := volume.restrict (markBox δ ℓ))
        hm2.aemeasurable
    have h5 : ∫⁻ t, f t ∂U = J δ B := by
      rw [lintegral_congr_ae (hUmem.mono h4)]
      refine lintegral_lintegral_swap ?_
      have h6 : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => H B p.1.1 p.1.2 p.2 := hHm B hB
      have h7 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.2 ∈ markBox δ p.1.2} :=
        (show Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.2, p.1.2) from
          measurable_snd.prodMk measurable_fst.snd) (measurableSet_markBox δ)
      have h8 : Measurable fun p : ℝ × ℝ => ∫⁻ w in markBox δ p.2, H B p.1 p.2 w := by
        have h9 := (h6.indicator h7).lintegral_prod_right' (ν := volume)
        refine (show (fun p : ℝ × ℝ => ∫⁻ w in markBox δ p.2, H B p.1 p.2 w) = _ from
          funext fun p => ?_) ▸ h9
        rw [← lintegral_indicator (hbm p.2)]
        rfl
      exact h8.aemeasurable
    rw [h1, h2, hcomp A hA hA0 φ hφ, h3, h5]
  -- the errors
  set Δ : ℝ → ℝ → ℝ × ℝ → ℝ≥0∞ := fun t ℓ w => ∫⁻ E, ENNReal.ofReal
    |Q (t - κ * t) (w - beadTotals γ E (Ioo 0 (κ * t))) -
      Q (t - κ * t) ((ℓ, ℓ) - beadTotals γ E (Ioo 0 (κ * t)))| ∂M with hΔ
  have hΔm : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => Δ p.1.1 p.1.2 p.2 := by
    have h1 : Measurable fun y : ((ℝ × ℝ) × (ℝ × ℝ)) × BeadSequence =>
        beadTotals γ y.2 (Ioo 0 (κ * y.1.1.1)) :=
      hzm.comp ((measurable_fst.fst.fst).prodMk measurable_snd)
    have h2 : Measurable fun y : ((ℝ × ℝ) × (ℝ × ℝ)) × BeadSequence =>
        y.1.1.1 - κ * y.1.1.1 := measurable_fst.fst.fst.sub (measurable_fst.fst.fst.const_mul κ)
    have h3 : Measurable fun y : ((ℝ × ℝ) × (ℝ × ℝ)) × BeadSequence => ENNReal.ofReal
        |Q (y.1.1.1 - κ * y.1.1.1) (y.1.2 - beadTotals γ y.2 (Ioo 0 (κ * y.1.1.1))) -
          Q (y.1.1.1 - κ * y.1.1.1)
            ((y.1.1.2, y.1.1.2) - beadTotals γ y.2 (Ioo 0 (κ * y.1.1.1)))| :=
      ((hQm.comp (h2.prodMk (measurable_fst.snd.sub h1))).sub (hQm.comp (h2.prodMk
        ((measurable_fst.fst.snd.prodMk measurable_fst.fst.snd).sub h1)))).abs.ennreal_ofReal
    exact h3.lintegral_prod_right'
  have hHΔ : ∀ B t ℓ w, H B t ℓ w ≤ H B t ℓ (ℓ, ℓ) + Δ t ℓ w ∧
      H B t ℓ (ℓ, ℓ) ≤ H B t ℓ w + Δ t ℓ w := by
    intro B t ℓ w
    have hpt : ∀ (a b : ℝ) (i : ℝ≥0∞), i ≤ 1 →
        i * ENNReal.ofReal a ≤ i * ENNReal.ofReal b + ENNReal.ofReal |a - b| := by
      intro a b i hi
      have h1 : ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal |a - b| := by
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
        linarith [le_abs_self (a - b)]
      calc i * ENNReal.ofReal a ≤ i * (ENNReal.ofReal b + ENNReal.ofReal |a - b|) :=
            mul_le_mul_right h1 _
        _ = i * ENNReal.ofReal b + i * ENNReal.ofReal |a - b| := mul_add _ _ _
        _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left zero_le hi)
    have hi : ∀ y : (ℝ × ℝ) × Measure (ℝ × Fld quantumStrip),
        B.indicator (1 : (ℝ × ℝ) × Measure (ℝ × Fld quantumStrip) → ℝ≥0∞) y ≤ 1 := fun y =>
      indicator_le_self B (1 : (ℝ × ℝ) × Measure (ℝ × Fld quantumStrip) → ℝ≥0∞) y
    have hzs : Measurable fun E : BeadSequence => beadTotals γ E (Ioo 0 (κ * t)) :=
      (measurable_beadTotals_time γ).comp (measurable_const.prodMk measurable_id)
    have hQz : ∀ v : ℝ × ℝ, Measurable fun E : BeadSequence =>
        Q (t - κ * t) (v - beadTotals γ E (Ioo 0 (κ * t))) := fun v =>
      hQm.comp (measurable_const.prodMk (measurable_const.sub hzs))
    have hmd : Measurable fun E : BeadSequence => ENNReal.ofReal
        |Q (t - κ * t) (w - beadTotals γ E (Ioo 0 (κ * t))) -
          Q (t - κ * t) ((ℓ, ℓ) - beadTotals γ E (Ioo 0 (κ * t)))| :=
      ((hQz w).sub (hQz (ℓ, ℓ))).abs.ennreal_ofReal
    constructor
    · simp only [hH, hΔ]
      rw [← lintegral_add_right _ hmd]
      exact lintegral_mono fun E => hpt _ _ _ (hi _)
    · simp only [hH, hΔ]
      rw [← lintegral_add_right _ hmd]
      refine lintegral_mono fun E => ?_
      rw [abs_sub_comm]
      exact hpt _ _ _ (hi _)
  -- the bound for the density on a compact set
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
      ∀ w ∈ Icc (1 / 2 : ℝ) 3 ×ˢ Icc (1 / 2 : ℝ) 3, q t w ≤ C := by
    have hK : IsCompact (Icc (1 : ℝ) 2 ×ˢ (Icc (1 / 2 : ℝ) 3 ×ˢ Icc (1 / 2 : ℝ) 3)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (hqc.mono fun x hx => ⟨lt_of_lt_of_le one_pos hx.1.1, mem_univ _⟩)
    refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun t ht w hw => ?_⟩
    exact le_trans (le_trans (le_abs_self _) (hC (t, w) ⟨ht, hw⟩)) (le_max_left _ _)
  have hbox : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∀ ℓ ∈ Icc (1 : ℝ) 2,
      markBox δ ℓ ⊆ Icc (1 / 2 : ℝ) 3 ×ˢ Icc (1 / 2 : ℝ) 3 := by
    intro δ h0 h4 ℓ hℓ z hz
    obtain ⟨⟨h1, h2⟩, h3, h5⟩ := hz
    have := hℓ.1
    have := hℓ.2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hb0 : ∀ ℓ ∈ Icc (1 : ℝ) 2,
      (ℓ, ℓ) ∈ Icc (1 / 2 : ℝ) 3 ×ˢ Icc (1 / 2 : ℝ) 3 := by
    intro ℓ hℓ
    have := hℓ.1
    have := hℓ.2
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  -- the difference of the densities tends to zero
  have hΔ0 : ∀ t ∈ Icc (1 : ℝ) 2, ∀ ℓ ∈ Icc (1 : ℝ) 2,
      Tendsto (Δ t ℓ) (𝓝 (ℓ, ℓ)) (𝓝 0) := by
    intro t ht ℓ hℓ
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht.1
    have hℓ0 : (0 : ℝ) < ℓ := lt_of_lt_of_le one_pos hℓ.1
    have hκt : 0 < κ * t := mul_pos hκ0 ht0
    have hlt : κ * t < t := by nlinarith
    have hτ : 0 < t - κ * t := sub_pos.2 hlt
    obtain ⟨-, hL⟩ := hPC γ W t (κ * t) S.hγ S.hW ht0 ⟨hκt, hlt⟩ M q hwedge S.hq (ℓ, ℓ) hℓ0 hℓ0
    have hqt : Continuous (q t) :=
      hqc.comp_continuous (continuous_const.prodMk continuous_id) fun z => ⟨ht0, mem_univ _⟩
    have hb : 0 < q t (ℓ, ℓ) := hqpos t ℓ ℓ ht0 hℓ0 hℓ0
    have hbound : ∀ᶠ w in 𝓝 (ℓ, ℓ), Δ t ℓ w ≤
        ENNReal.ofReal (q t w) * (∫⁻ E, ENNReal.ofReal
          |prefixDensity γ q t (κ * t) w E - prefixDensity γ q t (κ * t) (ℓ, ℓ) E| ∂M) +
        ENNReal.ofReal |q t w - q t (ℓ, ℓ)| := by
      have hpos : ∀ᶠ w in 𝓝 (ℓ, ℓ), 0 < q t w :=
        hqt.continuousAt.eventually (lt_mem_nhds hb)
      filter_upwards [hpos] with w hw0
      set z : BeadSequence → ℝ × ℝ := fun E => beadTotals γ E (Ioo 0 (κ * t)) with hz
      have hzs : Measurable z :=
        (measurable_beadTotals_time γ).comp (measurable_const.prodMk measurable_id)
      set ρ : ℝ × ℝ → BeadSequence → ℝ := fun v E => prefixDensity γ q t (κ * t) v E with hρ
      have eρ : ∀ v, 0 < q t v → ∀ E, Q (t - κ * t) (v - z E) = q t v * ρ v E := by
        intro v hv E
        simp only [hρ, prefixDensity, hQ, dens_eq hτ, hz]
        field_simp
      have hρm : ∀ v, 0 < q t v → Measurable (ρ v) := by
        intro v hv
        have e : ρ v = fun E => Q (t - κ * t) (v - z E) / q t v := by
          funext E
          rw [eρ v hv E]; field_simp
        rw [e]
        exact (hQm.comp (measurable_const.prodMk (measurable_const.sub hzs))).div_const _
      have hρ0 : ∀ E, 0 ≤ ρ (ℓ, ℓ) E := fun E => by
        refine div_nonneg ?_ hb.le
        exact hw.nonneg hτ _
      have hρ1 : ∫⁻ E, ENNReal.ofReal (ρ (ℓ, ℓ) E) ∂M = 1 := by
        have h1 := hstep t ℓ ht0 (ℓ, ℓ)
        have h2 : H univ t ℓ (ℓ, ℓ) = ENNReal.ofReal (q t (ℓ, ℓ)) *
            ∫⁻ E, ENNReal.ofReal (ρ (ℓ, ℓ) E) ∂M := by
          rw [← lintegral_const_mul _ (hρm _ hb).ennreal_ofReal]
          refine lintegral_congr fun E => ?_
          rw [indicator_of_mem (mem_univ _), Pi.one_apply, one_mul, ← ENNReal.ofReal_mul hb.le,
            ← eρ _ hb E]
        rw [h2] at h1
        have h3 : ENNReal.ofReal (q t (ℓ, ℓ)) ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
        refine (ENNReal.mul_right_inj h3 ENNReal.ofReal_ne_top).1 ?_
        rw [mul_one]; exact h1
      have hpt : ∀ E, ENNReal.ofReal |Q (t - κ * t) (w - z E) - Q (t - κ * t) ((ℓ, ℓ) - z E)| ≤
          ENNReal.ofReal (q t w) * ENNReal.ofReal |ρ w E - ρ (ℓ, ℓ) E| +
          ENNReal.ofReal |q t w - q t (ℓ, ℓ)| * ENNReal.ofReal (ρ (ℓ, ℓ) E) := by
        intro E
        rw [← ENNReal.ofReal_mul hw0.le, ← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_add (mul_nonneg hw0.le (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (hρ0 E))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [eρ w hw0, eρ _ hb]
        have e : q t w * ρ w E - q t (ℓ, ℓ) * ρ (ℓ, ℓ) E =
            q t w * (ρ w E - ρ (ℓ, ℓ) E) + (q t w - q t (ℓ, ℓ)) * ρ (ℓ, ℓ) E := by ring
        rw [e]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos hw0, abs_of_nonneg (hρ0 E)]
      have hm1 : Measurable fun E => ENNReal.ofReal |ρ w E - ρ (ℓ, ℓ) E| :=
        ((hρm w hw0).sub (hρm _ hb)).abs.ennreal_ofReal
      have h4 : Δ t ℓ w ≤ ∫⁻ E, (ENNReal.ofReal (q t w) * ENNReal.ofReal |ρ w E - ρ (ℓ, ℓ) E| +
          ENNReal.ofReal |q t w - q t (ℓ, ℓ)| * ENNReal.ofReal (ρ (ℓ, ℓ) E)) ∂M :=
        lintegral_mono hpt
      refine h4.trans_eq ?_
      rw [lintegral_add_left (hm1.const_mul _), lintegral_const_mul _ hm1,
        lintegral_const_mul _ (hρm _ hb).ennreal_ofReal, hρ1, mul_one]
    have hlim : Tendsto (fun w => ENNReal.ofReal (q t w) * (∫⁻ E, ENNReal.ofReal
          |prefixDensity γ q t (κ * t) w E - prefixDensity γ q t (κ * t) (ℓ, ℓ) E| ∂M) +
        ENNReal.ofReal |q t w - q t (ℓ, ℓ)|) (𝓝 (ℓ, ℓ)) (𝓝 0) := by
      have h1 : Tendsto (fun w => ENNReal.ofReal (q t w)) (𝓝 (ℓ, ℓ))
          (𝓝 (ENNReal.ofReal (q t (ℓ, ℓ)))) := ENNReal.tendsto_ofReal (hqt.tendsto _)
      have h2 := ENNReal.Tendsto.mul h1 (Or.inr ENNReal.zero_ne_top) hL
        (Or.inr ENNReal.ofReal_ne_top)
      have h3 : Tendsto (fun w => ENNReal.ofReal |q t w - q t (ℓ, ℓ)|) (𝓝 (ℓ, ℓ)) (𝓝 0) := by
        have h4 := ENNReal.tendsto_ofReal
          (((hqt.tendsto (ℓ, ℓ)).sub_const (q t (ℓ, ℓ))).abs)
        simpa using h4
      have := h2.add h3
      rwa [mul_zero, add_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) hbound
  set v : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (δf r ^ 2 / 2) with hv
  have hv0 : ∀ r, v r ≠ 0 := fun r => by
    have := hδpos r
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hvt : ∀ r, v r ≠ ⊤ := fun r => ENNReal.ofReal_ne_top
  have hvol : ∀ r ℓ, volume (markBox (δf r) ℓ) = v r := by
    intro r ℓ
    have := hδpos r
    rw [markBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      hv, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  set e : ℝ → ℝ≥0∞ := fun r =>
    ∫⁻ ℓ, ∫⁻ t, (∫⁻ w in markBox (δf r) ℓ, Δ t ℓ w) / v r ∂U ∂U with he
  have hem : ∀ δ : ℝ, Measurable fun p : ℝ × ℝ => ∫⁻ w in markBox δ p.2, Δ p.1 p.2 w := by
    intro δ
    have h7 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.2 ∈ markBox δ p.1.2} :=
      (show Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.2, p.1.2) from
        measurable_snd.prodMk measurable_fst.snd) (measurableSet_markBox δ)
    have h9 := (hΔm.indicator h7).lintegral_prod_right' (ν := volume)
    refine (show (fun p : ℝ × ℝ => ∫⁻ w in markBox δ p.2, Δ p.1 p.2 w) = _ from
      funext fun p => ?_) ▸ h9
    rw [← lintegral_indicator (show MeasurableSet (markBox δ p.2) from
      measurableSet_Ioo.prod measurableSet_Ioo)]
    rfl
  have hsmall : ∀ᶠ r in atTop, δf r ≤ 1 / 4 :=
    hδ0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hΔle : ∀ t ∈ Icc (1 : ℝ) 2, ∀ ℓ ∈ Icc (1 : ℝ) 2,
      ∀ w ∈ Icc (1 / 2 : ℝ) 3 ×ˢ Icc (1 / 2 : ℝ) 3, Δ t ℓ w ≤ ENNReal.ofReal (2 * C) := by
    intro t ht ℓ hℓ w hw'
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht.1
    have hτ : 0 < t - κ * t := by nlinarith
    have hzs : Measurable fun E : BeadSequence => beadTotals γ E (Ioo 0 (κ * t)) :=
      (measurable_beadTotals_time γ).comp (measurable_const.prodMk measurable_id)
    have hQz : ∀ u : ℝ × ℝ, Measurable fun E : BeadSequence =>
        ENNReal.ofReal (Q (t - κ * t) (u - beadTotals γ E (Ioo 0 (κ * t)))) := fun u =>
      (hQm.comp (measurable_const.prodMk (measurable_const.sub hzs))).ennreal_ofReal
    have h1 : Δ t ℓ w ≤ H univ t ℓ w + H univ t ℓ (ℓ, ℓ) := by
      simp only [hH, hΔ, indicator_univ, Pi.one_apply, one_mul]
      rw [← lintegral_add_left (hQz w)]
      refine lintegral_mono fun E => ?_
      have hnn : ∀ y, 0 ≤ Q (t - κ * t) y := fun y => by
        rw [hQ, dens_eq hτ]; exact hw.nonneg hτ _
      rw [← ENNReal.ofReal_add (hnn _) (hnn _)]
      refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩)
      · linarith [hnn (w - beadTotals γ E (Ioo 0 (κ * t)))]
      · linarith [hnn ((ℓ, ℓ) - beadTotals γ E (Ioo 0 (κ * t)))]
    refine h1.trans ?_
    rw [hstep t ℓ ht0, hstep t ℓ ht0, two_mul, ENNReal.ofReal_add hC0.le hC0.le]
    exact add_le_add (ENNReal.ofReal_le_ofReal (hC t ht w hw'))
      (ENNReal.ofReal_le_ofReal (hC t ht _ (hb0 ℓ hℓ)))
  have he0 : Tendsto e atTop (𝓝 0) := by
    have hbd : ∀ᶠ r in atTop, ∀ t ∈ Icc (1 : ℝ) 2, ∀ ℓ ∈ Icc (1 : ℝ) 2,
        (∫⁻ w in markBox (δf r) ℓ, Δ t ℓ w) / v r ≤ ENNReal.ofReal (2 * C) := by
      filter_upwards [hsmall] with r hr t ht ℓ hℓ
      refine ENNReal.div_le_of_le_mul ?_
      rw [← hvol r ℓ, ← setLIntegral_const]
      refine lintegral_mono_ae ((ae_restrict_mem (show MeasurableSet (markBox (δf r) ℓ) from
        measurableSet_Ioo.prod measurableSet_Ioo)).mono fun w hw' => ?_)
      exact hΔle t ht ℓ hℓ w (hbox _ (hδpos r) hr ℓ hℓ hw')
    have hm1 : ∀ r, Measurable fun p : ℝ × ℝ =>
        (∫⁻ w in markBox (δf r) p.2, Δ p.1 p.2 w) / v r := fun r => (hem (δf r)).div_const _
    have hin : ∀ ℓ ∈ Icc (1 : ℝ) 2, Tendsto
        (fun r => ∫⁻ t, (∫⁻ w in markBox (δf r) ℓ, Δ t ℓ w) / v r ∂U) atTop (𝓝 0) := by
      intro ℓ hℓ
      have h1 := tendsto_lintegral_filter_of_dominated_convergence (μ := U)
        (F := fun r t => (∫⁻ w in markBox (δf r) ℓ, Δ t ℓ w) / v r) (f := fun _ => 0)
        (l := atTop) (fun _ => ENNReal.ofReal (2 * C))
        (Eventually.of_forall fun r => (hm1 r).comp (measurable_id.prodMk measurable_const))
        (by
          filter_upwards [hbd] with r hr
          filter_upwards [hUmem] with t ht
          exact hr t ht ℓ hℓ)
        (by rw [lintegral_const, hU1, mul_one]; exact ENNReal.ofReal_ne_top)
        (by
          filter_upwards [hUmem] with t ht
          exact average_box_tendsto (hΔ0 t ht ℓ hℓ) hδpos hδ0)
      simpa using h1
    have h1 := tendsto_lintegral_filter_of_dominated_convergence (μ := U)
      (F := fun r ℓ => ∫⁻ t, (∫⁻ w in markBox (δf r) ℓ, Δ t ℓ w) / v r ∂U) (f := fun _ => 0)
      (l := atTop) (fun _ => ENNReal.ofReal (2 * C))
      (Eventually.of_forall fun r => (hm1 r).lintegral_prod_left')
      (by
        filter_upwards [hbd] with r hr
        filter_upwards [hUmem] with ℓ hℓ
        refine (lintegral_mono_ae (hUmem.mono fun t ht => hr t ht ℓ hℓ)).trans ?_
        rw [lintegral_const, hU1, mul_one])
      (by rw [lintegral_const, hU1, mul_one]; exact ENNReal.ofReal_ne_top)
      (by
        filter_upwards [hUmem] with ℓ hℓ
        exact hin ℓ hℓ)
    simp at h1; exact h1
  -- the two masses are close
  have hclose : ∀ r B, MeasurableSet B → J (δf r) B / v r ≤ J0 B + e r ∧
      J0 B ≤ J (δf r) B / v r + e r := by
    intro r B hB
    have hbm : ∀ ℓ, MeasurableSet (markBox (δf r) ℓ) := fun ℓ =>
      measurableSet_Ioo.prod measurableSet_Ioo
    have hHw : ∀ t ℓ, Measurable fun w => H B t ℓ w := fun t ℓ =>
      (hHm B hB).comp (measurable_prodMk_left (x := (t, ℓ)))
    have hΔw : ∀ t ℓ, Measurable fun w => Δ t ℓ w := fun t ℓ =>
      hΔm.comp (measurable_prodMk_left (x := (t, ℓ)))
    have hpt : ∀ t ℓ, (∫⁻ w in markBox (δf r) ℓ, H B t ℓ w) / v r ≤
          H B t ℓ (ℓ, ℓ) + (∫⁻ w in markBox (δf r) ℓ, Δ t ℓ w) / v r ∧
        H B t ℓ (ℓ, ℓ) ≤ (∫⁻ w in markBox (δf r) ℓ, H B t ℓ w) / v r +
          (∫⁻ w in markBox (δf r) ℓ, Δ t ℓ w) / v r := by
      intro t ℓ
      have hcst : (∫⁻ _ in markBox (δf r) ℓ, H B t ℓ (ℓ, ℓ)) / v r = H B t ℓ (ℓ, ℓ) := by
        rw [setLIntegral_const, hvol, ENNReal.mul_div_cancel_right (hv0 r) (hvt r)]
      constructor
      · conv_rhs => rw [← hcst]
        rw [← ENNReal.add_div, ← lintegral_add_left measurable_const]
        exact ENNReal.div_le_div_right (lintegral_mono fun w => (hHΔ B t ℓ w).1) _
      · conv_lhs => rw [← hcst]
        rw [← ENNReal.add_div, ← lintegral_add_left (hHw t ℓ)]
        exact ENNReal.div_le_div_right (lintegral_mono fun w => (hHΔ B t ℓ w).2) _
    have hbox' : Measurable fun p : ℝ × ℝ => ∫⁻ w in markBox (δf r) p.2, H B p.1 p.2 w := by
      have h7 : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.2 ∈ markBox (δf r) p.1.2} :=
        (show Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => (p.2, p.1.2) from
          measurable_snd.prodMk measurable_fst.snd) (measurableSet_markBox (δf r))
      have h9 := ((hHm B hB).indicator h7).lintegral_prod_right' (ν := volume)
      refine (show (fun p : ℝ × ℝ => ∫⁻ w in markBox (δf r) p.2, H B p.1 p.2 w) = _ from
        funext fun p => ?_) ▸ h9
      rw [← lintegral_indicator (hbm p.2)]
      rfl
    have h0m : Measurable fun p : ℝ × ℝ => H B p.1 p.2 (p.2, p.2) :=
      (hHm B hB).comp (measurable_id.prodMk (measurable_snd.prodMk measurable_snd))
    have hJd : J (δf r) B / v r =
        ∫⁻ ℓ, ∫⁻ t, (∫⁻ w in markBox (δf r) ℓ, H B t ℓ w) / v r ∂U ∂U := by
      have h1 : Measurable fun ℓ => ∫⁻ t, (∫⁻ w in markBox (δf r) ℓ, H B t ℓ w) ∂U :=
        hbox'.lintegral_prod_left'
      simp only [hJ, div_eq_mul_inv]
      rw [← lintegral_mul_const _ h1]
      refine lintegral_congr fun ℓ => ?_
      exact (lintegral_mul_const _ (show Measurable fun t => ∫⁻ w in markBox (δf r) ℓ, H B t ℓ w
        from hbox'.comp (measurable_id.prodMk measurable_const))).symm
    have hm0 : ∀ ℓ, Measurable fun t => H B t ℓ (ℓ, ℓ) := fun ℓ =>
      h0m.comp (measurable_id.prodMk measurable_const)
    have hm1 : ∀ ℓ, Measurable fun t => (∫⁻ w in markBox (δf r) ℓ, H B t ℓ w) / v r := fun ℓ =>
      (hbox'.comp (measurable_id.prodMk measurable_const)).div_const _
    have hm2 : ∀ ℓ, Measurable fun t => (∫⁻ w in markBox (δf r) ℓ, Δ t ℓ w) / v r := fun ℓ =>
      ((hem (δf r)).comp (measurable_id.prodMk measurable_const)).div_const _
    have hM0 : Measurable fun ℓ => ∫⁻ t, H B t ℓ (ℓ, ℓ) ∂U := h0m.lintegral_prod_left'
    have hM1 : Measurable fun ℓ => ∫⁻ t, (∫⁻ w in markBox (δf r) ℓ, H B t ℓ w) / v r ∂U :=
      (hbox'.div_const _).lintegral_prod_left'
    constructor
    · rw [hJd]
      simp only [hJ0, he]
      rw [← lintegral_add_left hM0]
      refine lintegral_mono fun ℓ => ?_
      rw [← lintegral_add_left (hm0 ℓ)]
      exact lintegral_mono fun t => (hpt t ℓ).1
    · rw [hJd]
      simp only [hJ0, he]
      rw [← lintegral_add_left hM1]
      refine lintegral_mono fun ℓ => ?_
      rw [← lintegral_add_left (hm1 ℓ)]
      exact lintegral_mono fun t => (hpt t ℓ).2
  -- the diagonal side
  set Z : ℝ≥0∞ := J0 univ with hZ
  have hZe : Z = ∫⁻ ℓ, ∫⁻ t, ENNReal.ofReal (q t (ℓ, ℓ)) ∂U ∂U := by
    refine lintegral_congr fun ℓ => lintegral_congr_ae (hUmem.mono fun t ht => ?_)
    exact hstep t ℓ (lt_of_lt_of_le one_pos ht.1) _
  have hZtop : Z ≠ ⊤ := by
    have h1 : Z ≤ ∫⁻ _ℓ, ∫⁻ _t, ENNReal.ofReal C ∂U ∂U := by
      rw [hZe]
      refine lintegral_mono_ae (hUmem.mono fun ℓ hℓ => ?_)
      exact lintegral_mono_ae (hUmem.mono fun t ht =>
        ENNReal.ofReal_le_ofReal (hC t ht _ (hb0 ℓ hℓ)))
    simp only [lintegral_const, hU1, mul_one] at h1
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  set qs : ℝ × ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Q u.1 (u.2, u.2)) with hqs
  have hqsm : Measurable qs :=
    (hQm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd))).ennreal_ofReal
  have hsq : volume.restrict square = U.prod U := by
    rw [hU, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hsqm : ∀ᵐ u ∂U.prod U, u.1 ∈ Icc (1 : ℝ) 2 ∧ u.2 ∈ Icc (1 : ℝ) 2 := by
    rw [← hsq]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hZq : ∫⁻ u, qs u ∂U.prod U = Z := by
    rw [lintegral_prod_symm _ hqsm.aemeasurable, hZe]
    refine lintegral_congr fun ℓ => lintegral_congr_ae (hUmem.mono fun t ht => ?_)
    simp only [hqs, hQ, dens_eq (lt_of_lt_of_le one_pos ht.1)]
  have hZ0 : Z ≠ 0 := by
    intro h
    rw [← hZq, lintegral_eq_zero_iff hqsm] at h
    have h1 : ∀ᵐ u ∂U.prod U, False := by
      filter_upwards [h, hsqm] with u h2 h3
      have ht : (0 : ℝ) < u.1 := lt_of_lt_of_le one_pos h3.1.1
      have hl : (0 : ℝ) < u.2 := lt_of_lt_of_le one_pos h3.2.1
      simp only [hqs, hQ, dens_eq ht, Pi.zero_apply, ENNReal.ofReal_eq_zero] at h2
      exact absurd h2 (not_le.2 (hqpos _ _ _ ht hl hl))
    have h4 : (U.prod U) univ = 0 := by
      rw [ae_iff] at h1
      simpa using h1
    rw [← univ_prod_univ, Measure.prod_prod, hU1, mul_one] at h4
    exact one_ne_zero h4
  have hmix : mixing q = Z⁻¹ • (U.prod U).withDensity qs := by
    have h1 : weight (volume.restrict square) (fun u => q u.1 (u.2, u.2)) =
        (U.prod U).withDensity qs := by
      unfold weight
      rw [hsq]
      refine withDensity_congr_ae (hsqm.mono fun u hu => ?_)
      simp only [hqs, hQ, dens_eq (lt_of_lt_of_le one_pos hu.1.1)]
    unfold mixing normalize
    rw [h1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hZq]
  -- the diagonal prefix is measurable on the square
  set ρ : ℝ × ℝ → BeadSequence → ℝ≥0∞ := fun p E =>
    ENNReal.ofReal (prefixDensity γ q p.1 (κ * p.1) (p.2, p.2) E) with hρ
  set dp : ℝ × ℝ → Measure ((ℝ × ℝ) × Measure (ℝ × Fld quantumStrip)) :=
    diagonalPrefix γ κ M q with hdp
  have hzs : ∀ t : ℝ, Measurable fun E : BeadSequence => beadTotals γ E (Ioo 0 (κ * t)) :=
    fun t => (measurable_beadTotals_time γ).comp (measurable_const.prodMk measurable_id)
  have hbrs : ∀ t : ℝ, Measurable fun E : BeadSequence => bridgeConfiguration (κ * t) E :=
    fun t => measurable_bridge measurable_id measurable_const
  have hρe : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → ρ p = fun E =>
      (ENNReal.ofReal (q p.1 (p.2, p.2)))⁻¹ * ENNReal.ofReal
        (Q (p.1 - κ * p.1) ((p.2, p.2) - beadTotals γ E (Ioo 0 (κ * p.1)))) := by
    intro p hp1 hp2
    have hτ : 0 < p.1 - κ * p.1 := by nlinarith
    have hb := hqpos _ _ _ hp1 hp2 hp2
    funext E
    simp only [hρ, prefixDensity, hQ, dens_eq hτ]
    rw [ENNReal.ofReal_div_of_pos hb, div_eq_mul_inv, mul_comm]
  have hdpB : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → ∀ B, MeasurableSet B →
      dp p B = (ENNReal.ofReal (q p.1 (p.2, p.2)))⁻¹ * H B p.1 p.2 (p.2, p.2) := by
    intro p hp1 hp2 B hB
    have hρm : Measurable (ρ p) := by
      rw [hρe p hp1 hp2]
      exact ((hQm.comp (measurable_const.prodMk (measurable_const.sub (hzs p.1)))).ennreal_ofReal
        ).const_mul _
    have hPm : Measurable fun E => (p, bridgeConfiguration (κ * p.1) E) :=
      measurable_const.prodMk (hbrs p.1)
    have h1 : dp p = (M.withDensity (ρ p)).map (fun E => (p, bridgeConfiguration (κ * p.1) E)) := by
      simp only [hdp, diagonalPrefix, weight]
      rw [Measure.map_map measurable_prodMk_left (hbrs p.1)]
      rfl
    rw [h1, Measure.map_apply hPm hB, withDensity_apply _ (hPm hB), ← lintegral_indicator (hPm hB)]
    simp only [hH]
    rw [← lintegral_const_mul]
    · refine lintegral_congr fun E => ?_
      have h2 := congrFun (hρe p hp1 hp2) E
      by_cases h3 : (p, bridgeConfiguration (κ * p.1) E) ∈ B
      · rw [indicator_of_mem (show E ∈ (fun E => (p, bridgeConfiguration (κ * p.1) E)) ⁻¹' B
          from h3), indicator_of_mem (show ((p.1, p.2), bridgeConfiguration (κ * p.1) E) ∈ B
          from h3), Pi.one_apply, one_mul, h2]
      · rw [indicator_of_notMem (show E ∉ (fun E => (p, bridgeConfiguration (κ * p.1) E)) ⁻¹' B
          from h3), indicator_of_notMem (show ((p.1, p.2), bridgeConfiguration (κ * p.1) E) ∉ B
          from h3), zero_mul, mul_zero]
    · exact ((measurable_const.indicator hB).comp ((measurable_const.prodMk
        measurable_const).prodMk (hbrs p.1))).mul
        (hQm.comp (measurable_const.prodMk (measurable_const.sub (hzs p.1)))).ennreal_ofReal
  have hdpm : AEMeasurable dp ((U.prod U).withDensity qs) := by
    have hsm : MeasurableSet (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2) :=
      measurableSet_Icc.prod measurableSet_Icc
    refine ⟨(Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2).piecewise dp (fun _ => 0), ?_, ?_⟩
    · refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
      have h1 : Measurable fun p : ℝ × ℝ => H B p.1 p.2 (p.2, p.2) :=
        (hHm B hB).comp (measurable_id.prodMk (measurable_snd.prodMk measurable_snd))
      have e1 : (fun p => (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2).piecewise dp (fun _ => 0) p B) =
          (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2).indicator
            (fun p => (qs p)⁻¹ * H B p.1 p.2 (p.2, p.2)) := by
        funext p
        by_cases hp : p ∈ Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2
        · have hp1 : (0 : ℝ) < p.1 := lt_of_lt_of_le one_pos hp.1.1
          have hp2 : (0 : ℝ) < p.2 := lt_of_lt_of_le one_pos hp.2.1
          rw [piecewise_eq_of_mem _ _ _ hp, indicator_of_mem hp, hdpB p hp1 hp2 B hB]
          simp only [hqs, hQ, dens_eq hp1]
        · rw [piecewise_eq_of_notMem _ _ _ hp, indicator_of_notMem hp]
          rfl
      rw [e1]
      exact (hqsm.inv.mul h1).indicator hsm
    · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      filter_upwards [hsqm] with u hu
      exact (piecewise_eq_of_mem _ _ _ (show u ∈ Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2 from hu)).symm
  have hdpm' : AEMeasurable dp (mixing q) := by
    rw [hmix]
    exact hdpm.smul_measure _
  have hν : ∀ B, MeasurableSet B → Measure.bind (mixing q) dp B = Z⁻¹ * J0 B := by
    intro B hB
    have h1 : Measurable fun p : ℝ × ℝ => H B p.1 p.2 (p.2, p.2) :=
      (hHm B hB).comp (measurable_id.prodMk (measurable_snd.prodMk measurable_snd))
    have h2 : AEMeasurable (fun p => dp p B) ((U.prod U).withDensity qs) :=
      (Measure.measurable_coe hB).comp_aemeasurable hdpm
    have h3 : AEMeasurable (fun p => dp p B) (U.prod U) := by
      refine h2.mono_ac (withDensity_absolutelyContinuous' hqsm.aemeasurable ?_)
      filter_upwards [hsqm] with u hu
      have ht : (0 : ℝ) < u.1 := lt_of_lt_of_le one_pos hu.1.1
      have hl : (0 : ℝ) < u.2 := lt_of_lt_of_le one_pos hu.2.1
      simp only [hqs, hQ, dens_eq ht]
      exact (ENNReal.ofReal_pos.2 (hqpos _ _ _ ht hl hl)).ne'
    have h4 : ∫⁻ p, dp p B ∂(U.prod U).withDensity qs = ∫⁻ p, qs p * dp p B ∂U.prod U :=
      lintegral_withDensity_eq_lintegral_mul₀ hqsm.aemeasurable h3
    rw [Measure.bind_apply hB hdpm', hmix, lintegral_smul_measure, smul_eq_mul, h4]
    congr 1
    simp only [hJ0]
    rw [← lintegral_prod_symm _ h1.aemeasurable]
    refine lintegral_congr_ae (hsqm.mono fun u hu => ?_)
    have ht : (0 : ℝ) < u.1 := lt_of_lt_of_le one_pos hu.1.1
    have hl : (0 : ℝ) < u.2 := lt_of_lt_of_le one_pos hu.2.1
    have hb := hqpos _ _ _ ht hl hl
    change qs u * dp u B = _
    rw [hdpB u ht hl B hB]
    simp only [hqs, hQ, dens_eq ht]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hb).ne' ENNReal.ofReal_ne_top,
      one_mul]
  -- the conclusion
  have hwin' : ∀ r, N (beadWindow γ (δf r)) ≠ 0 ∧ N (beadWindow γ (δf r)) ≠ ⊤ := by
    intro r
    rw [hwin _ (hδpos r)]
    exact ⟨(ENNReal.ofReal_pos.2 (mul_pos (Real.rpow_pos_of_pos (hδpos r) _) hc)).ne',
      ENNReal.ofReal_ne_top⟩
  have hev0 : ∀ r, marked γ W P (event γ r D) =
      N (beadWindow γ (δf r)) * J (δf r) univ := by
    intro r
    have h1 := (key r).2.2 univ MeasurableSet.univ
    rwa [preimage_univ, Measure.restrict_apply_univ] at h1
  have hcond : ∀ r, conditioned γ W P D r =
      (marked γ W P (event γ r D))⁻¹ • (marked γ W P).restrict (event γ r D) := by
    intro r
    unfold conditioned normalize
    rw [Measure.restrict_apply_univ]
  have hmpc : ∀ r, AEMeasurable (mp r) (conditioned γ W P D r) := by
    intro r
    rw [hcond]
    exact (key r).2.1.smul_measure _
  refine ⟨Eventually.of_forall hmpc, hdpm', ?_⟩
  have hZr : 0 < Z.toReal := ENNReal.toReal_pos hZ0 hZtop
  have hbound : ∀ᶠ r in atTop, tv ((conditioned γ W P D r).map (mp r))
      (Measure.bind (mixing q) dp) ≤ 2 * (e r).toReal / (Z.toReal - (e r).toReal) := by
    have h1 : ∀ᶠ r in atTop, e r < min 1 (ENNReal.ofReal (Z.toReal / 2)) :=
      he0.eventually (Iio_mem_nhds (lt_min one_pos (ENNReal.ofReal_pos.2 (half_pos hZr))))
    filter_upwards [h1] with r hr
    have het : e r ≠ ⊤ := ne_top_of_lt (hr.trans_le (min_le_left _ _))
    have heZ : (e r).toReal < Z.toReal / 2 := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hr.trans_le (min_le_right _ _))
      rwa [ENNReal.toReal_ofReal (half_pos hZr).le] at this
    have he0' : 0 ≤ (e r).toReal := ENNReal.toReal_nonneg
    refine Real.sSup_le ?_ (div_nonneg (by linarith) (by linarith))
    rintro x ⟨B, hB, rfl⟩
    set a : ℝ≥0∞ := J (δf r) B / v r with ha
    set b : ℝ≥0∞ := J (δf r) univ / v r with hb
    have hbZ := hclose r univ MeasurableSet.univ
    have haB := hclose r B hB
    have hbt : b ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hZtop, het⟩) hbZ.1
    have hab : a ≤ b := by
      refine ENNReal.div_le_div_right ?_ _
      refine lintegral_mono fun ℓ => lintegral_mono fun t => lintegral_mono fun w => ?_
      refine lintegral_mono fun E => mul_le_mul_left ?_ _
      exact indicator_le_indicator_of_subset (subset_univ _) (fun _ => zero_le) _
    have hat : a ≠ ⊤ := ne_top_of_le_ne_top hbt hab
    have hJ0B : J0 B ≤ Z := by
      refine lintegral_mono fun ℓ => lintegral_mono fun t => ?_
      refine lintegral_mono fun E => mul_le_mul_left ?_ _
      exact indicator_le_indicator_of_subset (subset_univ _) (fun _ => zero_le) _
    have hJ0t : J0 B ≠ ⊤ := ne_top_of_le_ne_top hZtop hJ0B
    have h2 := toReal_close hbt hZtop het hbZ.1 hbZ.2
    have h3 := toReal_close hat hJ0t het haB.1 haB.2
    have h4 := abs_le.1 h2
    have hb0' : 0 < b.toReal := by linarith [h4.1]
    have hbne : b ≠ 0 := fun h => by rw [h] at hb0'; simp at hb0'
    have hμ : (conditioned γ W P D r).map (mp r) B = a / b := by
      rw [Measure.map_apply_of_aemeasurable (hmpc r) hB, hcond, Measure.smul_apply,
        (key r).2.2 B hB, hev0, smul_eq_mul, mul_comm, ← div_eq_mul_inv,
        ENNReal.mul_div_mul_left _ _ (hwin' r).1 (hwin' r).2]
      rw [ha, hb, div_eq_mul_inv (J (δf r) B) (v r), div_eq_mul_inv (J (δf r) univ) (v r),
        ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.2 (hvt r))
          (ENNReal.inv_ne_top.2 (hv0 r))]
    have hν' : (Measure.bind (mixing q) dp B).toReal = (J0 B).toReal / Z.toReal := by
      rw [hν B hB, mul_comm, ← div_eq_mul_inv, ENNReal.toReal_div]
    rw [hμ, ENNReal.toReal_div, hν']
    have h5 := ratio_close hb0' hZr ENNReal.toReal_nonneg (ENNReal.toReal_mono hZtop hJ0B) h3 h2
    refine h5.trans ?_
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith [h4.1])
  have hlim : Tendsto (fun r => 2 * (e r).toReal / (Z.toReal - (e r).toReal)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r => (e r).toReal) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he0
      simpa [Function.comp_def] using this
    have h2 : Tendsto (fun r => 2 * (e r).toReal / (Z.toReal - (e r).toReal)) atTop
        (𝓝 (2 * 0 / (Z.toReal - 0))) :=
      (h1.const_mul 2).div (h1.const_sub Z.toReal) (by rw [sub_zero]; exact hZr.ne')
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun r => ?_) hbound
  unfold tv
  refine Real.sSup_nonneg ?_
  rintro x ⟨B, -, rfl⟩
  exact abs_nonneg _

end IGBlueprint.N765
