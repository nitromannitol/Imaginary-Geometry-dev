import IGBlueprint.Lib.N37_4FinLawLcl
import IGBlueprint.Lib.N37_4FinLawClr
import IGBlueprint.Lib.N37_4FinCrdRec
import IGBlueprint.Lib.N37_4FinGrpTl
import IGBlueprint.Lib.N29_9FinKer

/-!
# Node 37.4, SealStep: some smooth change of the field makes the chord avoid a compact set

`full_orbit`: an event of positive probability of a free field with mean on the half-plane is reached almost surely by some member of the
countable group of smooth functions. `cone_avoid`: for the field of the cone, a compact `K` and an open `W ⊇ K` with compact closure in the
half-plane there is an event `Γ` of the field off `K` which says that the path avoids `W`, and almost surely some member of the group brings
the field into `Γ`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N22_1Fin (dirFld dirFld_apply)
open InteractingSLE.GFF (testIncl coe_testIncl)

/-- **The orbit of an event has full measure.** -/
theorem full_orbit {U : Window} (hU : ZBAdmissible U) {ν : Measure (Fld U)} [IsProbabilityMeasure ν] {M : Fld U} (hc : Gau U ν (fun T => T) M)
    {E : Set (Fld U)} (hE : MeasurableSet E) (h0 : ν E ≠ 0) :
    ∀ᵐ T ∂ν, ∃ c ∈ ixIn (points U), T + dirFld U (sm c) 1 ∈ E := by
  let N : Window := ⊥
  have hN : points N = ∅ := rfl
  have hNU : N ≤ U := bot_le
  have hsp : IsOpen (points U \ points N) := by rw [hN, sdiff_empty]; exact U.isOpen
  let F : Set (Fld U) := {T | ∃ c ∈ ixIn (points U), T + dirFld U (sm c) 1 ∈ E}
  have hF : MeasurableSet F := by
    have : F = ⋃ c : ixIn (points U), (fun T : Fld U => T + dirFld U (sm c.1) 1) ⁻¹' E := by
      ext T; simp only [F, mem_ofPred_eq, mem_iUnion, mem_preimage, Subtype.exists, exists_prop]
    rw [this]
    exact MeasurableSet.iUnion fun c => (N25_2.measurable_add_fld _) hE
  have hEF : E ⊆ F := fun T hT => ⟨0, (ixIn (points U)).zero_mem, by
    have h4 := dir_sm_add (U := U) 0 0
    rw [add_zero] at h4
    rw [left_eq_add.1 h4, add_zero]; exact hT⟩
  have hinv : ∀ c ∈ ixIn (points U), ∀ T, T + dirFld U (sm c) 1 ∈ F ↔ T ∈ F := fun c hc T => by
    constructor
    · rintro ⟨d, hd, h⟩
      refine ⟨c + d, (ixIn (points U)).add_mem hc hd, ?_⟩
      rw [dir_sm_add, ← add_assoc]; exact h
    · rintro ⟨d, hd, h⟩
      refine ⟨-c + d, (ixIn (points U)).add_mem ((ixIn (points U)).neg_mem hc) hd, ?_⟩
      rw [add_assoc, ← dir_sm_add, ← add_assoc, add_neg_cancel, zero_add]; exact h
  set a := ν.real F
  let Z : Fld U → ℝ := fun T => F.indicator (fun _ => 1) T - a
  have hZ : Measurable Z := (measurable_const.indicator hF).sub_const _
  have ha : a ≤ 1 ∧ 0 ≤ a := ⟨measureReal_le_one, measureReal_nonneg⟩
  have hB : ∀ T, |Z T| ≤ 2 := fun T => by
    have h1 : 0 ≤ F.indicator (fun _ => (1 : ℝ)) T := indicator_nonneg (fun _ _ => zero_le_one) _
    have h2 : F.indicator (fun _ => (1 : ℝ)) T ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) _
    exact abs_le.2 ⟨by show -2 ≤ _ - a; linarith [ha.1], by show _ - a ≤ 2; linarith [ha.2]⟩
  have hZ0 := zero_of_inv hU le_rfl hc hNU hsp hZ hB (fun c hc T => by
      have h1 : c ∈ ixIn (points U) := fun j hj => (hc j hj).trans sdiff_subset
      show F.indicator _ _ - a = F.indicator _ _ - a
      congr 1
      by_cases h2 : T ∈ F
      · rw [indicator_of_mem h2, indicator_of_mem ((hinv c h1 T).2 h2)]
      · rw [indicator_of_notMem h2, indicator_of_notMem (mt (hinv c h1 T).1 h2)]) fun χ => by
    have h1 : testIncl N U χ = 0 := DFunLike.ext _ _ fun z => by
      rw [coe_testIncl hNU]
      exact image_eq_zero_of_notMem_tsupport fun h => (χ.tsupport_subset h : z ∈ (∅ : Set ℂ))
    have h2 : ∀ T : Fld U, (Z T : ℂ) * cis (T (testIncl N U χ)) = Z T := fun T => by
      rw [h1, _root_.map_zero]; unfold cis; simp
    simp only [h2]
    rw [integral_complex_ofReal, integral_sub ((integrable_const _).indicator hF) (integrable_const _), integral_indicator_const _ hF]
    simp [a]
  have h1 : a ≠ 0 := fun h => h0 (measure_mono_null hEF ((measureReal_eq_zero_iff).1 h))
  filter_upwards [hZ0] with T hT
  by_contra h2
  have h3 : T ∉ F := h2
  have h4 : F.indicator (fun _ => (1 : ℝ)) T - a = 0 := hT
  rw [indicator_of_notMem h3, zero_sub, neg_eq_zero] at h4
  exact h1 h4

/-- **The path of the cone avoids `W` after a smooth change of the field.** -/
theorem cone_avoid {p : Seed} (hp : p.good) (hk : p.q < 4) {d : ℝ} (hd : d ∈ Ioo 0 p.r) (hr : d / lam p.q - 2 < avoid p.q)
    {K W : Set ℂ} (hK : IsCompact K) (hW : IsOpen W) (hWc : IsCompact (closure W)) (hWH : closure W ⊆ H) (hKW : K ⊆ W)
    {O : Window} (hO : points O = H \ K) : ∃ Γ : Set (Fld O), MeasurableSet Γ ∧
      (∀ᵐ f ∂(coneHeights p d).law, restrictField O f ∈ Γ ↔ Disjoint (graphPath p.q (coneWord p d) f).finiteTrace W) ∧
      ∀ᵐ f ∂(coneHeights p d).law, ∃ c ∈ ixIn H, restrictField O (f + dirFld hWin (sm c) 1) ∈ Γ := by
  set w := coneWord p d with hwdef
  have hw : w.ready := N5_2.ready_of_legal (N29_9Fin.cone_legal hp hd.1 hd.2)
  have hord : ordinary p.q := ⟨hp.1, hk.le⟩
  have hlam : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1)
  have hOH : O ≤ hWin := fun z hz => (hO ▸ hz : z ∈ H \ K).1
  have hres : Measurable fun g : HField => restrictField O g := N2_3R.measurable_restrictField hOH
  obtain ⟨Γ, hΓ, h1⟩ := chord_local hord hw hK hW (subset_closure.trans hWH) hKW hO
  have hf := N29_8Fin.cone_field hp d
  have hpe := N29_8Fin.paired_eq hp.1 hw.1
  have hGm : Measurable (graphPath p.q w) := (N15_6.fieldGraph_graphPath hp.1 hw.1).1
  have hpm : Measurable fun f : HField => (graphPath p.q w f, f) := hGm.prodMk measurable_id
  have h2 : ∀ᵐ f ∂(coneHeights p d).law, restrictField O f ∈ Γ ↔ Disjoint (graphPath p.q w f).finiteTrace W := by
    rw [hpe, hf] at h1
    exact ae_of_ae_map hpm.aemeasurable h1
  refine ⟨Γ, hΓ, h2, ?_⟩
  -- the event has positive probability
  have h3 : (coneHeights p d).law ((fun f : HField => restrictField O f) ⁻¹' Γ) ≠ 0 := fun h0 => by
    refine chord_clear (k := p.q) (l := (p.r - d) / lam p.q - 2) (r := d / lam p.q - 2) ⟨hp.1, hk⟩
      (by have : 0 < (p.r - d) / lam p.q := div_pos (by linarith [hd.2]) hlam; linarith)
      (by have : 0 < d / lam p.q := div_pos hd.1 hlam; linarith) hr hWc hWH ?_
    have h4 : ∀ᵐ f ∂(coneHeights p d).law, ¬ Disjoint (graphPath p.q w f).finiteTrace W := by
      filter_upwards [h2, measure_eq_zero_iff_ae_notMem.1 h0] with f h5 h6 h7 using h6 (h5.2 h7)
    have h5 : ∀ᵐ c ∂adjLaw p.q ((p.r - d) / lam p.q - 2) (d / lam p.q - 2), ¬ Disjoint c.finiteTrace W := by
      have h6 : (paired p.q w).map Prod.fst = chordal p.q w := N4_5ZT.paired_fst hp.1 hw.1
      show ∀ᵐ c ∂chordal p.q w, _
      rw [← h6, hpe, hf, Measure.map_map measurable_fst hpm]
      have h7 : MeasurableSet {c : Curve | ¬ Disjoint c.finiteTrace W} := by
        have h8 := N4_5ZR.measurableSet_meet hW
        convert h8 using 1
        ext c; exact not_disjoint_iff_nonempty_inter
      exact (ae_map_iff (measurable_fst.comp hpm).aemeasurable h7).2 h4
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h5] with c h8 h9
    refine h8 (disjoint_left.2 fun z hz hzW => disjoint_left.1 (h9 : Disjoint c.trace (pt '' closure W)) hz ⟨z, subset_closure hzW, rfl⟩)
  have hprob : IsProbabilityMeasure (coneHeights p d).law := N29_9Fin.cone_prob hp d
  have hgau : Gau hWin (coneHeights p d).law (fun T => T) (regular hWin (w.mean p.q)) := by
    rw [← hf]
    exact gau_free (N2_2Integrand.mean_ext w p.q).1
  exact full_orbit N7_1F.hWin_adm hgau (hres hΓ) h3

end IGBlueprint.Lib.N37_4Fin
