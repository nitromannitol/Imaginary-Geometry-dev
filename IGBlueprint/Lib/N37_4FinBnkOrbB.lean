import IGBlueprint.Lib.N37_4FinBnkOrbA
import IGBlueprint.Lib.N37_4FinLawOrb
import IGBlueprint.Lib.N37_4FinGrpCam
import IGBlueprint.Lib.N31_1FinC3
import IGBlueprint.Lib.N40_2RepThetaB
import IGBlueprint.Lib.N40_4FinLsr

/-!
# Node 37.4, `OrbitStep`: the group of the plane acts on the disc field

The disc field with the mean of the ray `e` at the time `s` gives the plane field off the past. A smooth function of the plane with support
off the past gives the shift `regular dWin (lft e s f)` of the disc field. `orb_quasi`: these shifts keep the null sets. `orb_full`: an event
of positive probability is reached almost surely by some member of the group.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N22_1Fin (dirFld dirFld_apply)
open IGBlueprint.Lib.N21_2Fin (planeField)
open IGBlueprint.Lib.N40_2Rep (lft lft_eq Fills Filled fill_eq fills_regular exists_filled_set restrict_add' contOn_harmonic punctured_le)

variable {e : PlaneRay} {p : Seed} {s : ℝ}

/-- The exterior of the past as a window. -/
abbrev extW (e : PlaneRay) (s : ℝ) : Window := win (e.exterior s)

/-- The way back from the exterior to the punctured disc. -/
def bkD (p : Seed) (e : PlaneRay) (s : ℝ) (T : Fld (extW e s)) : Fld punctured :=
  pullAdd punctured (localCoord (e.inv s)) (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) T

theorem bkD_maps (he : e.generated) (s : ℝ) : MapsTo (localCoord (e.inv s)) (points punctured) (points (extW e s)) := by
  rw [N31_1Fin.points_win_ext he s]; exact (N21_2Fin.chart_conf he s).2.2

theorem measurable_bkD (he : e.generated) : Measurable (bkD p e s) := by
  obtain ⟨hd, hi, -⟩ := N21_2Fin.chart_conf he s
  obtain ⟨P, -, hP, -, -⟩ := N4_6FieldCompose.pullAdd_rule hd hi (bkD_maps he s) (N21_2Fin.contOn_chart_back he p s)
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  have e1 : (fun T => bkD p e s T φ) = fun T => T (P φ) + ∫ z, -e.chartTerm p s (localCoord (e.inv s) z) * φ z :=
    funext fun T => hP T φ
  rw [e1]
  exact (N25_2.measurable_eval _).add_const _

theorem bkD_plane (he : e.generated) (b : DiskField) :
    bkD p e s (planeField (extW e s) e p s b) = restrictField punctured b := by
  have hE := (N31_1Fin.points_win_ext he s).subset
  obtain ⟨hd, -, -⟩ := N21_2Fin.chart_conf he s
  exact N27_3Fin.pull_back punctured_le (N21_2Fin.jd he hE) (N21_2Fin.ji he hE) (N21_2Fin.jm he hE)
    (N21_2Fin.contOn_chartTerm he p hE) hd (bkD_maps he s)
    (fun z hz => N21_3.jCoord_chart (N21_2Fin.rd he s) (by rwa [PlaneTurn.points_punctured] at hz)) b

theorem bkD_add (he : e.generated) {f : ℂ → ℝ} (hf : Continuous f) {C : ℝ} (hb : ∀ z, |f z| ≤ C) (T : Fld (extW e s)) :
    bkD p e s (T + regular _ f) = bkD p e s T + restrictField punctured (regular dWin (lft e s f)) := by
  obtain ⟨hd, hi, -⟩ := N21_2Fin.chart_conf he s
  have hc := N21_2Fin.contOn_chart_back he p s
  have hP : points punctured = (N21_3.puncDisc : Set ℂ) := PlaneTurn.points_punctured
  have hlc : ContinuousOn (fun w => f (localCoord (e.inv s) w)) (points punctured) := hf.comp_continuousOn hd.continuousOn
  have hm' : MapsTo (localCoord (e.inv s)) (points punctured) (points (extW e s)) := bkD_maps he s
  have h0 : T = T + regular (extW e s) (fun _ => 0) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [_root_.add_apply, N25_2.regular_apply (continuous_const.locallyIntegrable.locallyIntegrableOn _)]
    simp
  let S₀ : Fld punctured := pullAdd punctured (localCoord (e.inv s)) (fun _ => 0) T
  have hS (φ : Test punctured) : S₀ φ = T (N31_1Fin.psh (extW e s) hd hi φ) := by
    have h1 := N31_1Fin.pull_psh (A := punctured) (L := fun _ => (0:ℝ)) hd hi hm' le_rfl continuousOn_const T φ
    show pullAdd _ _ _ T φ = _
    rw [h1]
    simp only [zero_mul, integral_zero, add_zero]
    congr 2
    ext z; exact congrFun (InteractingSLE.GFF.coe_testIncl le_rfl φ) z
  have k1 := N31_1Fin.pull_mean hd hi hm' (A := punctured) le_rfl (L := fun z => -e.chartTerm p s (localCoord (e.inv s) z))
    (M := f) hc hf.continuousOn T hS
  have k2 := N31_1Fin.pull_mean hd hi hm' (A := punctured) le_rfl (L := fun z => -e.chartTerm p s (localCoord (e.inv s) z))
    (M := fun _ => (0:ℝ)) hc continuousOn_const T hS
  rw [← h0] at k2
  show pullAdd punctured (localCoord (e.inv s)) (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) (T + regular (extW e s) f) =
    pullAdd punctured (localCoord (e.inv s)) (fun z => -e.chartTerm p s (localCoord (e.inv s) z)) T + _
  have hli : LocallyIntegrable (lft e s f) := by
    classical
    have hm1 : Measurable (lft e s f) := by
      rw [hP] at hlc
      exact hlc.measurable_piecewise (g := fun _ => (0:ℝ)) continuousOn_const N21_3.puncDisc.isOpen.measurableSet
    refine (locallyIntegrable_const C).mono hm1.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    refine le_trans ?_ (le_abs_self C)
    show |if _ then _ else _| ≤ C
    split_ifs
    · exact hb _
    · simpa using (abs_nonneg _).trans (hb 0)
  have e1 : regular punctured (lft e s f) = regular punctured fun w => f (localCoord (e.inv s) w) :=
    N29_12Fin.regular_congr fun w hw => lft_eq (hP ▸ hw)
  rw [k1, k2, N4_1.restrictField_regular punctured_le (hli.locallyIntegrableOn _), e1, N31_1Fin.reg_add hlc hc]
  simp only [zero_add]
  abel

/-- The support of a member of the group is off the past. -/
theorem ixIn_supp {O : Set ℂ} {c : Ix →₀ ℤ} (hc : c ∈ ixIn O) : tsupport (sm c).1 ⊆ O :=
  (supp_sm c).trans (iUnion₂_subset fun j hj => (supp_fam j).trans (hc j hj))

theorem sm_bdd (c : Ix →₀ ℤ) : ∃ C : ℝ, ∀ z, |(sm c).1 z| ≤ C := by
  obtain ⟨C, hC⟩ := (sm c).2.2.1.exists_bound_of_continuous (sm c).2.1.continuous
  exact ⟨C, fun z => hC z⟩

/-- The shift of the disc field. -/
abbrev thD (e : PlaneRay) (s : ℝ) (c : Ix →₀ ℤ) : DiskField := regular dWin (lft e s (sm c).1)

theorem fills_thD (he : e.generated) {c : Ix →₀ ℤ} (hc : c ∈ ixIn (e.exterior s)) : Fills (thD e s c) := by
  have hd : Disjoint (tsupport (sm c).1) (e.trace s) := by
    refine disjoint_left.2 fun z hz ht => ?_
    exact N21_3.exterior_subset_outside (N21_2Fin.rd he s) (ixIn_supp hc hz) ht
  exact fills_regular (N40_2Rep.lifted_mem he (sm c).2.1 (sm c).2.2.1 hd).1.continuous.continuousOn

/-- The law of the disc field at the time `s`. -/
abbrev lawD (p : Seed) (e : PlaneRay) (s : ℝ) : Measure DiskField := gffLaw dWin ((e.lifted p.ρ s).harmonic p.q p.C)

theorem gau_ext (he : e.generated) (p : Seed) (s : ℝ) : IsProbabilityMeasure (gffLaw (extW e s) (e.extMean p s)) ∧
    Gau (extW e s) (gffLaw (extW e s) (e.extMean p s)) (fun T => T) (regular (extW e s) (e.extMean p s)) := by
  have hE := N31_1Fin.points_win_ext he s
  have hloc : LocallyIntegrableOn (e.extMean p s) (points (extW e s)) :=
    (N21_2Fin.contOn_extMean he p hE.subset).locallyIntegrableOn (extW e s).isOpen.measurableSet
  have hG := N25_2.gff_gffLaw (N31_1Fin.adm_exterior he s) hloc
  have := hG.1
  refine ⟨hG.1, fun φ => ?_⟩
  rw [N25_2.regular_apply hloc]
  exact N26_1Fin.gff_char (N31_1Fin.adm_exterior he s) hG φ

/-- The shifts of the group keep the null sets of the field off the past. -/
theorem ext_quasi (he : e.generated) {q : Fld (extW e s) → Prop} (h : ∀ᵐ T ∂gffLaw (extW e s) (e.extMean p s), q T) :
    ∀ᵐ T ∂gffLaw (extW e s) (e.extMean p s), ∀ c ∈ ixIn (e.exterior s), q (T + dirFld (extW e s) (sm c) 1) := by
  obtain ⟨hP, hG⟩ := gau_ext he p s
  have hE := N31_1Fin.points_win_ext he s
  refine ae_all_iff.2 fun c => ?_
  by_cases hc : c ∈ ixIn (e.exterior s)
  · filter_upwards [ae_shift (N31_1Fin.adm_exterior he s) le_rfl hG (sm c) ((ixIn_supp hc).trans hE.superset) 1 h] with T hT _ using hT
  · exact ae_of_all _ fun T h => absurd h hc

theorem dir_one {V : Window} (θ : zsSub ((⊤ : Opens ℂ) : Set ℂ)) : dirFld V θ 1 = regular V θ.1 := by
  unfold dirFld; exact one_smul _ _

/-- **The disc field is read from the plane field off the past**, also after a shift. -/
theorem orb_key (he : e.generated) (p : Seed) (s : ℝ) : ∃ Ψ : Fld (extW e s) → DiskField, Measurable Ψ ∧
    ∀ᵐ b ∂lawD p e s, ∀ c ∈ ixIn (e.exterior s), Ψ (planeField (extW e s) e p s b + dirFld (extW e s) (sm c) 1) = b + thD e s c := by
  obtain ⟨E, R, mR, hE, hER, hRf⟩ := exists_filled_set
  have hm := contOn_harmonic (e.lifted p.ρ s) p.q p.C
  let mn : DiskField := regular dWin ((e.lifted p.ρ s).harmonic p.q p.C)
  let rd : Fld (extW e s) → Fld punctured := fun T => bkD p e s T - restrictField punctured mn
  have hrd : Measurable rd := (N25_2.measurable_sub_fld _).comp (measurable_bkD he)
  have hpl := N31_1Fin.measurable_plane he p (W := extW e s) (N31_1Fin.points_win_ext he s).subset
  refine ⟨fun T => N40_4Fin.fil R (rd T) + mn, (N25_2.measurable_add_fld mn).comp ((N40_4Fin.measurable_fil mR hRf).comp hrd), ?_⟩
  have hrs (b : DiskField) : restrictField punctured b - restrictField punctured mn = restrictField punctured (b - mn) := by
    have := restrict_add' (b - mn) mn
    rw [sub_add_cancel] at this
    rw [this]; exact add_sub_cancel_right _ _
  have h0 : ∀ᵐ b ∂lawD p e s, b - mn ∈ E := by
    have h1 : lawD p e s = _ := N21_1Pair.diskGffLaw_eq_map_add (hm.locallyIntegrableOn dWin.isOpen.measurableSet)
    obtain ⟨T, h6, h7, h8⟩ := exists_measurable_superset_of_null (ae_iff.1 hE)
    have h9 : ∀ᵐ b ∂lawD p e s, b - mn ∈ Tᶜ := by
      rw [h1]
      refine (ae_map_iff (N25_2.measurable_add_fld _).aemeasurable ((N25_2.measurable_sub_fld mn) h7.compl)).2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h8] with g hg
      show g + mn - mn ∈ Tᶜ
      rwa [add_sub_cancel_right]
    filter_upwards [h9] with b hb
    by_contra h; exact hb (h6 h)
  -- the shifted field is good
  have h2 : ∀ᵐ T ∂gffLaw (extW e s) (e.extMean p s), rd T ∈ R := by
    rw [← N31_1Fin.fieldLaw_full he p s]
    refine (ae_map_iff hpl.aemeasurable (hrd mR)).2 ?_
    filter_upwards [h0] with b hb
    show bkD p e s (planeField _ e p s b) - _ ∈ R
    rw [bkD_plane he, hrs]; exact hER _ hb
  have h3 := ext_quasi he h2
  rw [← N31_1Fin.fieldLaw_full he p s] at h3
  have h4 : ∀ᵐ b ∂lawD p e s, Fills b := N40_2Rep.ae_fills p (e.lifted p.ρ s)
  filter_upwards [ae_of_ae_map hpl.aemeasurable h3, h4] with b hb hfb c hc
  have e1 (c : Ix →₀ ℤ) : rd (planeField (extW e s) e p s b + dirFld (extW e s) (sm c) 1) = restrictField punctured (b + thD e s c - mn) := by
    obtain ⟨C, hC⟩ := sm_bdd c
    show bkD p e s _ - _ = _
    rw [dir_one, bkD_add he (sm c).2.1.continuous hC, bkD_plane he, ← restrict_add', hrs]
  have e2 := hb c hc
  rw [e1] at e2
  have e3 : Fills (b + thD e s c - mn) := (hfb.add (fills_thD he hc)).sub (fills_regular hm)
  show N40_4Fin.fil R (rd _) + mn = _
  rw [e1]
  unfold N40_4Fin.fil
  rw [ite_eq_left e2, fill_eq e3, sub_add_cancel]

theorem thD_zero (e : PlaneRay) (s : ℝ) : thD e s 0 = 0 := by
  have h : lft e s (sm 0).1 = fun _ => 0 := by
    funext w
    have : (sm 0).1 = fun _ : ℂ => (0 : ℝ) := by rw [_root_.map_zero]; rfl
    unfold lft; rw [this]; split_ifs <;> rfl
  show regular dWin _ = 0
  rw [h]
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2.regular_apply (continuous_const.locallyIntegrable.locallyIntegrableOn _)]
  simp

/-- **The shifts keep the null sets of the disc field.** -/
theorem orb_quasi (he : e.generated) {N : Set DiskField} (hN : MeasurableSet N) (h : ∀ᵐ b ∂lawD p e s, b ∈ N) :
    ∀ᵐ b ∂lawD p e s, ∀ c ∈ ixIn (e.exterior s), b + thD e s c ∈ N := by
  obtain ⟨Ψ, hΨ, hk⟩ := orb_key he p s
  have hpl := N31_1Fin.measurable_plane he p (W := extW e s) (N31_1Fin.points_win_ext he s).subset
  have h2 : ∀ᵐ T ∂gffLaw (extW e s) (e.extMean p s), Ψ T ∈ N := by
    rw [← N31_1Fin.fieldLaw_full he p s]
    refine (ae_map_iff hpl.aemeasurable (hΨ hN)).2 ?_
    filter_upwards [h, hk] with b hb hkb
    have h3 := hkb 0 (ixIn _).zero_mem
    have h4 := dir_sm_add (U := extW e s) 0 0
    rw [add_zero] at h4
    rw [left_eq_add.1 h4, add_zero, thD_zero, add_zero] at h3
    show Ψ _ ∈ N
    rw [h3]; exact hb
  have h3 := ext_quasi he h2
  rw [← N31_1Fin.fieldLaw_full he p s] at h3
  filter_upwards [ae_of_ae_map hpl.aemeasurable h3, hk] with b hb hkb c hc
  rw [← hkb c hc]; exact hb c hc

/-- **The orbit of an event of the disc field has full measure.** -/
theorem orb_full (he : e.generated) {N : Set DiskField} (hN : MeasurableSet N) (h : lawD p e s N ≠ 0) :
    ∀ᵐ b ∂lawD p e s, ∃ c ∈ ixIn (e.exterior s), b + thD e s c ∈ N := by
  obtain ⟨Ψ, hΨ, hk⟩ := orb_key he p s
  obtain ⟨hP, hG⟩ := gau_ext he p s
  have hE := N31_1Fin.points_win_ext he s
  have hpl := N31_1Fin.measurable_plane he p (W := extW e s) hE.subset
  have h2 : gffLaw (extW e s) (e.extMean p s) (Ψ ⁻¹' N) ≠ 0 := by
    rw [← N31_1Fin.fieldLaw_full he p s, Measure.map_apply hpl (hΨ hN)]
    refine fun h0 => h ?_
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hk] with b hb hkb hbN
    have h3 := hkb 0 (ixIn _).zero_mem
    have h4 := dir_sm_add (U := extW e s) 0 0
    rw [add_zero] at h4
    rw [left_eq_add.1 h4, add_zero, thD_zero, add_zero] at h3
    refine hb ?_
    show Ψ _ ∈ N
    rw [h3]; exact hbN
  have h3 := full_orbit (N31_1Fin.adm_exterior he s) hG (hΨ hN) h2
  rw [← N31_1Fin.fieldLaw_full he p s] at h3
  filter_upwards [ae_of_ae_map hpl.aemeasurable h3, hk] with b ⟨c, hc, hb⟩ hkb
  have hc' : c ∈ ixIn (e.exterior s) := by rwa [hE] at hc
  refine ⟨c, hc', ?_⟩
  rw [← hkb c hc']; exact hb

end IGBlueprint.Lib.N37_4Fin
