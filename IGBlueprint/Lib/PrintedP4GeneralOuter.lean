import IGBlueprint.Lib.N37_4FinGrpTl
import IGBlueprint.Lib.N4_1Germ
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N2_3Patch
import InteractingSLE.GFF.LocalSets.Characterization

/-!
# A function of the field which is unchanged by shifts away from a compact set

If a bounded function of a zero-boundary free field on the half plane is unchanged by the shifts of a
countable group with supports off a compact set, then it is read from the field on any
neighbourhood of that set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal RealInnerProductSpace

namespace IGBlueprint.PrintedIV.GeneralOuter

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.GFF InteractingSLE.LocalSets LQGMetric
open IGBlueprint.Lib.N22_1Fin (dirFld dirFld_apply)
open IGBlueprint.Lib.N37_4Fin (Gau tail ixIn sm)

theorem adm_win : ZBAdmissible hWin := zbAdmissible_of_subset_H subset_rfl

theorem fld_empty (T T' : Fld (⊥ : Window)) : T = T' := by
  refine DFunLike.ext _ _ fun φ => ?_
  have h0 : φ = 0 := TestFunction.ext fun z => by
    show φ z = 0
    exact image_eq_zero_of_notMem_tsupport fun h => (Set.notMem_empty z (φ.tsupport_subset h)).elim
  rw [h0, map_zero, map_zero]

/-- The characters of the law of a zero-boundary field on a part, extended by zero. -/
theorem gau_zb_ext {P : Measure HField} [IsProbabilityMeasure P] {W : Window} (hW : W ≤ hWin)
    {X : HField → HField} (hX : IsZBGFFExtOn W hWin X P) :
    Gau W (P.map X) (fun T => T) (0 : HField) := by
  intro φ
  have hXm := hX.measurable
  have hfm : AEMeasurable (fun ω => X ω φ) P := ((measurable_distOn_apply φ).comp hXm).aemeasurable
  have hg : HasGaussianLaw (fun ω => X ω φ) P := hX.gaussian.hasGaussianLaw_eval φ
  have hv : Var[fun ω => X ω φ; P] = greenCov (points W) φ φ := by
    rw [← covariance_self hfm, hX.covariance_eq' φ φ,
      N30_2AmbientCov.ambient_cov_eq_inner adm_win hW, N26_1Fin.greenCov_eq adm_win hW]
  have hm : ∫ ω, X ω φ ∂P = 0 := hX.centered φ
  have h0 : 0 ≤ greenCov (points W) φ φ := hv ▸ variance_nonneg _ _
  rw [integral_map hXm.aemeasurable (N22_1Kern.measurable_cisp φ).aestronglyMeasurable]
  have h1 : IsGaussian (P.map fun ω => X ω φ) := hg.isGaussian_map
  have h3 : ∫ ω, cis (X ω φ) ∂P = charFun (P.map fun ω => X ω φ) 1 := by
    rw [charFun_apply_real, integral_map hfm (by fun_prop)]
    exact integral_congr_ae (ae_of_all _ fun ω => by simp [cis])
  rw [h3, IsGaussian.eq_gaussianReal (P.map fun ω => X ω φ), charFun_gaussianReal,
    integral_map hfm aestronglyMeasurable_id, variance_id_map hfm]
  simp only [id_eq, hm, hv, charGaussian]
  congr 1
  simp [Real.coe_toNNReal _ h0, zero_apply]
  all_goals exact h1

/-- **An invariant function is a function of the harmonic part.** -/
theorem outer_of_inv {P : Measure HField} [IsProbabilityMeasure P] {c0 : HField → HField}
    (hc0 : IsZeroBoundaryGFF hWin c0 P) {W : Window} (hW : W ≤ hWin)
    {G : HField → HField} (hG : Measurable G)
    (hd : IsMarkovDecomposition W hWin c0 (fun ω => G (c0 ω)) P)
    {r : HField → ℝ≥0∞} (hr : Measurable r) (hr1 : ∀ T, r T ≤ 1)
    (hinv : ∀ c ∈ ixIn (points W), ∀ᵐ ω ∂P, r (c0 ω + dirFld hWin (sm c) 1) = r (c0 ω)) :
    ∃ g : HField → ℝ≥0∞, Measurable g ∧ ∀ᵐ ω ∂P, r (c0 ω) = g (markovCompl G (c0 ω)) := by
  set X : HField → HField := fun ω => G (c0 ω) with hXdef
  set Y : HField → HField := fun ω => markovCompl G (c0 ω) with hYdef
  have hXm : Measurable X := hG.comp hc0.measurable
  have hYm : Measurable Y := measurable_distOn_iff.2 fun φ =>
    ((measurable_distOn_apply φ).comp hc0.measurable).sub ((measurable_distOn_apply φ).comp hXm)
  have hXY : ∀ ω, X ω + Y ω = c0 ω := fun ω => add_sub_cancel _ _
  set νX := P.map X with hνX
  set νY := P.map Y with hνY
  have hPX : IsProbabilityMeasure νX := (Measure.isProbabilityMeasure_map_iff hXm.aemeasurable).2 inferInstance
  have hPY : IsProbabilityMeasure νY := (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  have hmap : P.map (fun ω => (X ω, Y ω)) = νX.prod νY :=
    (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable).1 hd.indepFun
  have hadd : Measurable fun p : HField × HField => p.1 + p.2 := measurable_distOn_iff.2 fun φ =>
    ((measurable_distOn_apply φ).comp measurable_fst).add
      ((measurable_distOn_apply φ).comp measurable_snd)
  have h2 : ∀ᵐ y ∂νY, ∀ c : N37_4Fin.Ix →₀ ℤ, c ∈ ixIn (points W) →
      ∀ᵐ x ∂νX, r (x + y + dirFld hWin (sm c) 1) = r (x + y) := by
    refine ae_all_iff.2 fun c => ?_
    by_cases hc : c ∈ ixIn (points W)
    · have hs : MeasurableSet {p : HField × HField |
          r (p.1 + p.2 + dirFld hWin (sm c) 1) = r (p.1 + p.2)} :=
        measurableSet_eq_fun (hr.comp ((N25_2.measurable_add_fld _).comp hadd)) (hr.comp hadd)
      have h1 : ∀ᵐ p ∂(νX.prod νY), r (p.1 + p.2 + dirFld hWin (sm c) 1) = r (p.1 + p.2) := by
        rw [← hmap, ae_map_iff (hXm.prodMk hYm).aemeasurable hs]
        filter_upwards [hinv c hc] with ω h
        show r (X ω + Y ω + dirFld hWin (sm c) 1) = r (X ω + Y ω)
        rwa [hXY]
      filter_upwards [(Measure.ae_ae_comm (p := fun x y : HField =>
        r (x + y + dirFld hWin (sm c) 1) = r (x + y)) hs).1 (Measure.ae_ae_of_ae_prod h1)]
        with y h _ using h
    · exact ae_of_all _ fun y h => absurd h hc
  set g : HField → ℝ≥0∞ := fun y => ∫⁻ x, r (x + y) ∂νX with hgdef
  have hg : Measurable g := Measurable.lintegral_prod_left' (f := fun p : HField × HField => r (p.1 + p.2))
    (hr.comp hadd)
  have h3 : ∀ᵐ y ∂νY, ∀ᵐ x ∂νX, r (x + y) = g y := by
    filter_upwards [h2] with y hy
    have he : points W \ points (⊥ : Window) = points W := by simp [points]
    obtain ⟨G0, -, hG0⟩ := tail (U := hWin) (A := W) (C := ⊥) (ν := νX) (M := 0) adm_win hW
      (gau_zb_ext hW hd.isZBGFFExtOn) bot_le (by rw [he]; exact W.isOpen)
      (r := fun x => r (x + y)) (hr.comp (N25_2.measurable_add_fld y)) (fun x => hr1 _)
      (E := univ) MeasurableSet.univ (fun c hc => by
        rw [he] at hc
        filter_upwards [hy c hc] with x hx _ _
        show r (x + dirFld hWin (sm c) 1 + y) = r (x + y)
        rw [add_right_comm]; exact hx)
    have h4 : ∀ᵐ x ∂νX, r (x + y) = G0 0 := by
      filter_upwards [hG0] with x hx
      rw [hx (mem_univ x), fld_empty (restrictField ⊥ x) 0]
    have h5 : g y = G0 0 := by
      show ∫⁻ x, r (x + y) ∂νX = G0 0
      rw [lintegral_congr_ae h4, lintegral_const, measure_univ, mul_one]
    filter_upwards [h4] with x hx
    rw [hx, h5]
  have hs' : MeasurableSet {p : HField × HField | r (p.1 + p.2) = g p.2} :=
    measurableSet_eq_fun (hr.comp hadd) (hg.comp measurable_snd)
  have h6 : ∀ᵐ p ∂(νX.prod νY), r (p.1 + p.2) = g p.2 :=
    (Measure.ae_prod_iff_ae_ae hs').2
      ((Measure.ae_ae_comm (p := fun x y : HField => r (x + y) = g y) hs').2 h3)
  rw [← hmap, ae_map_iff (hXm.prodMk hYm).aemeasurable hs'] at h6
  refine ⟨g, hg, h6.mono fun ω h => ?_⟩
  have h' : r (X ω + Y ω) = g (Y ω) := h
  rwa [hXY] at h'

/-- The harmonic part off a compact set is read from the field on a neighbourhood of the set. -/
theorem germ_read {P : Measure HField} [IsProbabilityMeasure P] {c0 : HField → HField}
    (hc0 : IsZeroBoundaryGFF hWin c0 P) {W : Window} (hW : (W : Set ℂ) ⊆ QuantumZipper.H)
    {G : HField → HField} (hd : IsMarkovDecomposition W hWin c0 (fun ω => G (c0 ω)) P)
    {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hWK : QuantumZipper.H \ K ⊆ W) (Φ : TestOn hWin) :
    ∃ Z : HField → ℝ, Measurable[fieldSigmaOn c0 V] Z ∧
      (fun ω => markovCompl G (c0 ω) Φ) =ᵐ[P] Z := by
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between hK hV hKV
  obtain ⟨V1, hV1, hLV1, hV1V, hV1c⟩ := exists_open_between_and_isCompact_closure hL hV hLV
  obtain ⟨β, hβs, hβr, hβsupp, hβ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV1 hL.isClosed hLV1
  have e : (fun z => 1 - (1 - β z)) = β := funext fun z => sub_sub_cancel 1 (β z)
  refine N4_1Germ.exists_measurable_markovCompl_germ' hc0 hW hd (O := V) (χ := fun z => 1 - β z)
    (contDiff_const.sub hβs)
    (fun z => ⟨sub_nonneg.2 (hβr (mem_range_self z)).2, sub_le_self _ (hβr (mem_range_self z)).1⟩)
    (by rw [e, HasCompactSupport, tsupport, hβsupp]; exact hV1c) ?_ ?_ Φ
  · rintro z ⟨hz, hzH⟩
    refine hWK ⟨hzH, fun hzK => ?_⟩
    have h1 : tsupport (fun z => 1 - β z) ⊆ (interior L)ᶜ := closure_minimal (fun y hy hy' =>
      hy (by show 1 - β y = 0; rw [(hβ1 y).1 (interior_subset hy'), sub_self]))
      isOpen_interior.isClosed_compl
    exact h1 hz (hKL hzK)
  · rintro z ⟨hz, -⟩
    rw [e, tsupport, hβsupp] at hz
    exact hV1V hz

/-- **A function unchanged by the shifts off a compact set is read from the field near the set.** -/
theorem reader_of_inv {P : Measure HField} [IsProbabilityMeasure P] {c0 : HField → HField}
    (hc0 : IsZeroBoundaryGFF hWin c0 P) {K V : Set ℂ} (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {π : HField → C}
    (hπ : Measurable π) (hσ : fieldSigmaOn c0 V ≤ MeasurableSpace.comap π inferInstance)
    {r : HField → ℝ≥0∞} (hr : Measurable r) (hr1 : ∀ T, r T ≤ 1)
    (hinv : ∀ c ∈ ixIn (QuantumZipper.H \ K), ∀ᵐ ω ∂P,
      r (c0 ω + dirFld hWin (sm c) 1) = r (c0 ω)) :
    ∃ F : C → ℝ≥0∞, Measurable F ∧ ∀ᵐ ω ∂P, r (c0 ω) = F (π ω) := by
  classical
  let W : Window := ⟨QuantumZipper.H \ K, QuantumZipper.isOpen_H.sdiff hK.isClosed⟩
  have hW : (W : Set ℂ) ⊆ QuantumZipper.H := sdiff_subset
  obtain ⟨G, hG, hGd⟩ := LocalSets.exists_markovMap W hW
  have hd := hGd hc0
  obtain ⟨g, hg, h1⟩ := outer_of_inv hc0 (W := W) hW hG hd hr hr1 hinv
  have h2 : ∀ j : ℕ × ℕ, ∃ z : C → ℝ, Measurable z ∧
      ∀ᵐ ω ∂P, markovCompl G (c0 ω) (distGen hWin j) = z (π ω) := fun j => by
    obtain ⟨Z, hZ, hZe⟩ := germ_read hc0 hW hd hK hV hKV subset_rfl (distGen hWin j)
    obtain ⟨z, hz, e⟩ := (hZ.mono hσ le_rfl).exists_eq_measurable_comp
    exact ⟨z, hz, hZe.trans (ae_of_all _ fun ω => congrFun e ω)⟩
  choose z hz hze using h2
  have h3 := ae_all_iff.2 hze
  let good : HField → Prop := fun ω => r (c0 ω) = g (markovCompl G (c0 ω)) ∧
    ∀ j, markovCompl G (c0 ω) (distGen hWin j) = z j (π ω)
  let ψ : C → ℝ≥0∞ := fun x => if h : ∃ ω, good ω ∧ π ω = x then r (c0 h.choose) else 0
  have h4 : ∀ᵐ ω ∂P, r (c0 ω) = ψ (π ω) := by
    filter_upwards [h1, h3] with ω a b
    have hex : ∃ ω', good ω' ∧ π ω' = π ω := ⟨ω, ⟨a, b⟩, rfl⟩
    have h5 := hex.choose_spec
    have e : markovCompl G (c0 hex.choose) = markovCompl G (c0 ω) :=
      injective_distOn_pairings hWin (funext fun j => by
        show markovCompl G (c0 hex.choose) (distGen hWin j) = markovCompl G (c0 ω) (distGen hWin j)
        rw [h5.1.2 j, h5.2, b j])
    simp only [ψ, dif_pos hex]
    rw [a, h5.1.1, e]
  have : StandardBorelSpace HField := standardBorelSpace_distOn hWin
  obtain ⟨F, hF, -, h6⟩ := AeFactor.ae_factor (P := P) hπ (hr.comp hc0.measurable) h4
  exact ⟨F, hF, h6⟩

end IGBlueprint.PrintedIV.GeneralOuter
