import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N4_7Reg
import IGBlueprint.Lib.N4_5M
import IGBlueprint.Lib.N5_2T
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N25_1FinLocP
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N28_4FinTrace
import IGBlueprint.Lib.N30_2AmbientMean
import IGBlueprint.Lib.N43_1Fin
import IGBlueprint.S37Two

/-!
# Lines are thin, and the mean is determined off them

The boundary line up to any time, and an interior flow line up to any time, have dimension at most
`1 + κ/8` inside the half plane. The conditional mean given by a Green law is locally `H^{-1/8}`.
So two such distributions which agree on the tests off the two lines are equal.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Metric InnerProductSpace
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.P4R1D

open IGBlueprint IGBlueprint.Lib

section Lines

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ### The boundary line -/

theorem image_sub_inter_H (η : ℝ≥0 → ℂ) (x : ℝ) (S : Set ℝ≥0) :
    η '' S ∩ QuantumZipper.H =
      (fun w : ℂ => w + x) '' ((fun t => η t - x) '' S ∩ QuantumZipper.H) := by
  ext w
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hw⟩
    refine ⟨η t - x, ⟨⟨t, ht, rfl⟩, ?_⟩, sub_add_cancel _ _⟩
    show 0 < (η t - x).im
    have hw' : 0 < (η t).im := hw
    simpa using hw'
  · rintro ⟨y, ⟨⟨t, ht, rfl⟩, hy⟩, rfl⟩
    have e : η t - x + x = η t := sub_add_cancel _ _
    refine ⟨⟨t, ht, e.symm⟩, ?_⟩
    show 0 < (η t - x + x).im
    have hy' : 0 < (η t - x).im := hy
    simpa using hy'

/-- A path which is continuous up to its lifetime, and goes to infinity if the lifetime is
infinite, has a closed image up to every earlier time. -/
theorem isClosed_image_upTo {η : ℝ≥0 → ℂ} {ζ σ : ℝ≥0∞} (hσ : σ ≤ ζ)
    (hc : ContinuousOn η {t | (t : ℝ≥0∞) ≤ ζ})
    (htr : ζ = ⊤ → Tendsto (pt ∘ η) atTop (𝓝 pole)) :
    IsClosed (η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ}) := by
  by_cases hσt : σ = ⊤
  · have hζ : ζ = ⊤ := top_le_iff.1 (hσt ▸ hσ)
    have hS : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ} = univ := by
      ext t
      simp [hσt]
    have hη : Continuous η := by
      rw [← continuousOn_univ]
      refine hc.mono fun t _ => ?_
      show (t : ℝ≥0∞) ≤ ζ
      rw [hζ]
      exact le_top
    have h2 : Tendsto η atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 OnePoint.infty)) :=
      tendsto_comap_iff.2 (htr hζ)
    rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
    have hpr : IsProperMap η :=
      isProperMap_iff_tendsto_cocompact.2 ⟨hη, by rwa [cocompact_eq_atTop]⟩
    rw [hS]
    exact hpr.isClosedMap _ isClosed_univ
  · have hS : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ} = Iic σ.toNNReal := by
      ext t
      show (t : ℝ≥0∞) ≤ σ ↔ t ≤ σ.toNNReal
      conv_lhs => rw [← ENNReal.coe_toNNReal hσt]
      exact ENNReal.coe_le_coe
    rw [hS]
    have hI : Iic σ.toNNReal = Icc 0 σ.toNNReal := by
      ext t
      simp
    refine IsCompact.isClosed (IsCompact.image_of_continuousOn (hI ▸ isCompact_Icc)
      (hc.mono fun t ht => ?_))
    have h1 : (t : ℝ≥0∞) ≤ σ := by
      have h2 : t ∈ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ} := by rw [hS]; exact ht
      exact h2
    exact h1.trans hσ

/-- **The boundary line is thin** inside the half plane, up to every time of its life. -/
theorem ae_line_dim [IsProbabilityMeasure P] {k x φ : ℝ} (hk : 0 < k) (hk8 : k < 8) {b : Steps}
    {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ) :
    ∀ᵐ ω ∂P, ∀ σ : ℝ≥0∞, σ ≤ ζ ω →
      dimH (closure (η ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ}) ∩ QuantumZipper.H) ≤
        ENNReal.ofReal (1 + k / 8) := by
  have htr := N5_2.ae_transient hk (N5_2.word_ordered b k x φ) hF
  obtain ⟨h', 𝓕, W, VL, VR, B, -, hC, hgen⟩ := hF
  filter_upwards [htr, hgen, N4_7Dim.ae_dimH_le hk hk8 hC.1] with ω htr hgen hdim σ hσ
  have hsub : Continuous fun w : ℂ => w + (x : ℂ) := continuous_id.add continuous_const
  have hc : ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω} := by
    have h1 := hsub.comp_continuousOn hgen.2.1
    refine h1.congr fun t _ => ?_
    exact (sub_add_cancel (η ω t) (x : ℂ)).symm
  rw [(isClosed_image_upTo hσ hc htr).closure_eq]
  refine le_trans (dimH_mono (inter_subset_inter_left _
    (image_mono (show {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ} ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} from
      fun _ ht => le_trans ht hσ)))) ?_
  rw [image_sub_inter_H (η ω) x]
  have he : (fun w : ℂ => w + (x : ℂ)) = IsometryEquiv.addRight (x : ℂ) := rfl
  rw [he, (IsometryEquiv.addRight (x : ℂ)).dimH_image]
  exact hdim _ hgen

/-! ### The interior line -/

/-- A ray which leaves compact sets in the translated window leaves them in the window. -/
theorem escapes_of_translated {U : Window} {z : ℂ} {g : Ray} (h : Ray.escapes (around U z) 0 g) :
    Ray.escapes U z g := by
  intro L hL hc
  have hc' : IsCompact ((fun w => w - z) '' L) := hc.image (continuous_id.sub continuous_const)
  have hL' : (fun w => w - z) '' L ⊆ points (around U z) := by
    rintro w ⟨y, hy, rfl⟩
    refine (N28_2Fin.points_around' U z).2 ?_
    rw [sub_add_cancel]
    exact hL hy
  obtain ⟨i, hi⟩ := h _ hL' hc'
  refine ⟨i, fun t ht hlt hmem => ?_⟩
  have h1 := hi t (by rw [N25_6Fin.around_zero]; exact ht) (by rw [N25_6Fin.around_zero]; exact hlt)
  refine h1 ⟨_, hmem, ?_⟩
  show Ray.atPoint U z g t - z = Ray.atPoint (around U z) 0 g t
  unfold Ray.atPoint
  rw [N25_6Fin.around_zero, add_sub_cancel_right, add_zero]

/-- **An interior line is thin** inside the half plane, up to every time. -/
theorem ae_ray_dim [IsProbabilityMeasure P] {k θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {h : Ω → HField} {z : ℂ} {γ : Ω → Ray}
    (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, ∀ τ : ℝ,
      dimH (closure ((Passage.ray hWin z (γ ω) k θ).pos ''
          ((Passage.ray hWin z (γ ω) k θ).I ∩ Iic τ)) ∩ QuantumZipper.H) ≤
        ENNReal.ofReal (1 + k / 8) := by
  have hfit : (Background.proper hWin b.mean).fits (.flow k 0 0) := N43_1Fin.half_fits hb
  have hp : (Seed.flow k 0 0).good := N28_4Fin.good hk
  have hq : (Seed.flow k 0 0).q < 4 := hk.2
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hthin := N28_4Fin.ae_thin_sample (v := z + 1) hp hq hfit hγ (by simp)
  have hfine := N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hq hfit hγ
  obtain ⟨hz, -, hs⟩ := hγ
  have hs' : HasLawOn P
      (fun ω => (γ ω, moveField (around hWin z) z (θ * (Seed.flow k 0 0).σ) (h ω)))
      (maximal (Seed.flow k 0 0) (around hWin z)
        fun w => b.mean (w + z) + θ * (Seed.flow k 0 0).σ) := by
    have h1 := (ite_eq_right hHt ▸ hs : HasLawOn P _ _)
    exact h1
  have hV := N30_2Around.properData_around (θ * (Seed.flow k 0 0).σ) hHG hHt hHc
    (N25_6Fin.mean_spec hb).1 hz
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hV
  have hrg := N25_1Fin.rg_proper hE hs'
  have hesc : ∀ᵐ ω ∂P, Ray.escapes (around hWin z) 0 (γ ω) := by
    have h1 := IGBlueprint.n37_1 (Seed.flow k 0 0) (around hWin z) _ hk hp hV
    rw [← hs'.2] at h1
    exact ae_of_ae_map hs'.1 h1
  filter_upwards [hthin, hfine, hrg, hesc] with ω hthin hfine hrg hesc τ
  have hdim : dimH (Ray.rangeAt hWin z (γ ω)) ≤ ENNReal.ofReal (1 + k / 8) := by
    rw [Ray.rangeAt, dimH_iUnion]
    exact iSup_le fun n => (hthin n).1
  have hsub : (Passage.ray hWin z (γ ω) k θ).pos ''
      ((Passage.ray hWin z (γ ω) k θ).I ∩ Iic τ) ⊆ Ray.rangeAt hWin z (γ ω) := by
    rintro y ⟨t, ⟨ht, -⟩, rfl⟩
    have htA : t ∈ N25_6Fin.Alive (around hWin z) (γ ω) := ht
    have e : (Passage.ray hWin z (γ ω) k θ).pos t =
        N25_6Fin.posAt (around hWin z) (γ ω) t + z := hfine.pos_eq htA
    rw [e]
    have hw := N28_2Fin.walks_of_rg hrg
    have hex : ∃ n, t ≤ Ray.endTime (around hWin z) (γ ω) n := ht
    obtain ⟨n, hn⟩ := hex
    refine mem_iUnion.2 ⟨n, ?_⟩
    rw [hrg.geometry_trace]
    refine ⟨(γ ω n).η t, Or.inr ⟨t, hn, rfl⟩, ?_⟩
    rw [(hw.read hn).2]
  have hcl := N30_5Fin.range_closed (U := hWin) (z := z) (g := γ ω)
    fun L hL hc => N30_5Fin.range_local hrg (escapes_of_translated hesc) hL hc
  refine le_trans (dimH_mono fun y hy => ?_) hdim
  exact hcl ⟨hy.2, closure_mono hsub hy.1⟩

end Lines

/-! ### The conditional mean -/

/-- The free field behind a Green law: a measurable version of `h`, and `M` its conditional mean. -/
theorem exists_gff_mean {Ω : Type} {G mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hlaw : HasLawOn P h b.law) {M : Ω → HField}
    {A : Ω → Set ℂ} (hM : GreenGiven P G h M A)
    (hA : ∀ᵐ ω ∂P, IsOpen (A ω) ∧ A ω ⊆ QuantumZipper.H) :
    ∃ h' : Ω → HField, GFF P h' b.mean ∧
      ∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P] condExp G P (fun ω => h' ω φ) := by
  have hmean := (N25_6Fin.mean_spec hb).1
  have hcont : ContinuousOn b.mean (points hWin) := fun w hw =>
    (hmean w hw).1.continuousAt.continuousWithinAt
  have hml : LocallyIntegrableOn b.mean (points hWin) :=
    hcont.locallyIntegrableOn hWin.isOpen.measurableSet
  set h' : Ω → HField := hlaw.1.mk h with hh'
  have he : h =ᵐ[P] h' := hlaw.1.ae_eq_mk
  have hm' : Measurable h' := hlaw.1.measurable_mk
  have hJ : P.map h' = b.law := by rw [← Measure.map_congr he]; exact hlaw.2
  have hgff : GFF P h' b.mean := by
    refine (N25_2.gff_iff hml).2 ⟨inferInstance, hm', ?_⟩
    have hlawZ : LQGMetric.IsZeroBoundaryGFF hWin
        (fun T : HField => T - regular hWin b.mean) b.law :=
      N25_2.isZeroBoundaryGFF_gffLaw N7_1F.hWin_adm hml
    refine InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq hlawZ
      ((N25_2.measurable_sub_fld _).comp hm') ?_
    rw [← hJ, Measure.map_map (N25_2.measurable_sub_fld _) hm']
    rfl
  refine ⟨h', hgff, fun φ => ?_⟩
  have hae : (fun ω => h ω φ) =ᵐ[P] fun ω => h' ω φ := he.mono fun ω e => by dsimp only; rw [e]
  have hint : Integrable (fun ω => h ω φ) P :=
    (N26_1Fin.gff_integrable hgff φ).congr hae.symm
  exact (N4_5M.condExp_of_greenGiven hM hA φ hint).symm.trans (condExp_congr_ae hae)

/-- **The mean of a Green law is locally `H^{-1/8}`.** -/
theorem ae_negSob_mean {Ω : Type} {G mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hlaw : HasLawOn P h b.law) (hG : G ≤ mΩ) {M : Ω → HField}
    {A : Ω → Set ℂ} (hM : GreenGiven P G h M A)
    (hA : ∀ᵐ ω ∂P, IsOpen (A ω) ∧ A ω ⊆ QuantumZipper.H) :
    ∀ᵐ ω ∂P, N4_7.NegSob (1 / 8) (M ω) := by
  obtain ⟨h', hgff, hcond⟩ := exists_gff_mean hb hlaw hM hA
  obtain ⟨ζ, hζ⟩ := N4_7Reg.exists_cutoffs hWin
  have hreg : ∀ᵐ ω ∂P, ∀ n, InteractingSLE.Sobolev.negSobolevSq (1 / 8) (M ω) (ζ n) < ⊤ :=
    ae_all_iff.2 fun n => N30_2AmbientMean.condMean_regular hgff N7_1F.hWin_adm
      (N25_6Fin.mean_spec hb).1 hG hcond (by norm_num) (by norm_num) (ζ n)
  filter_upwards [hreg] with ω hω
  exact N4_7Reg.negSob_of_cutoffs (by norm_num) hζ hω

/-- **Agreement off two thin sets is agreement.** -/
theorem eq_off_thin {E F : Set ℂ} (hE : IsClosed E) (hF : IsClosed F) {d : ℝ} (hd : d < 7 / 4)
    (hEd : dimH (E ∩ QuantumZipper.H) ≤ ENNReal.ofReal d)
    (hFd : dimH (F ∩ QuantumZipper.H) ≤ ENNReal.ofReal d) {S T : HField}
    (hS : N4_7.NegSob (1 / 8) S) (hT : N4_7.NegSob (1 / 8) T)
    (hST : ∀ φ : HTest, tsupport φ ⊆ QuantumZipper.H \ (E ∪ F) → S φ = T φ) : S = T := by
  set K : Set ℂ := (E ∪ F) ∩ QuantumZipper.H with hK
  have hKc : closure K ∩ points hWin ⊆ K := fun w hw =>
    ⟨(hE.union hF).closure_subset_iff.2 inter_subset_left hw.1, hw.2⟩
  have hdim : dimH K < ENNReal.ofReal (2 - 2 * (1 / 8)) := by
    have h1 : dimH K ≤ ENNReal.ofReal d := by
      rw [hK, union_inter_distrib_right, dimH_union]
      exact max_le hEd hFd
    refine h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 ?_)
    linarith
  refine N4_7.eq_of_dimH_lt (s := 1 / 8) (by norm_num) (by norm_num) hKc hdim hS hT fun φ hφ => ?_
  refine hST φ fun w hw => ?_
  have hwH : w ∈ QuantumZipper.H := φ.tsupport_subset hw
  exact ⟨hwH, fun hwEF => hφ.le_bot ⟨hw, hwEF, hwH⟩⟩

end IGBlueprint.Lib.P4R1D
