import IGBlueprint.Lib.N21_1RestartMeanShift
import IGBlueprint.Lib.N21_1RestartMeanTests
import IGBlueprint.Lib.N21_1PartsEnd

/-!
# Node 21.1, Fact 6: the terminal integral is continuous in the test

* `terminal_tendsto`: along converging tests the terminal integrals of a live word converge in
  measure.
* `exists_terminal`: the terminal integral exists for every live word and every test.
* `measurableSet_recharted`: comparing a recharted field with a Borel reading is a Borel event.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1RestartMean

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N21_1Parts
open IGBlueprint.Lib.RMk (Rec)
open IGBlueprint.Lib.RadSew (contW radialDomain_subset_D)

variable {q b : ℝ} {a : CircleWord}

theorem exists_terminal (hq : 0 < q) (ha : a.ordered) (hk : ¬a.killed) (φ : DiskTest) :
    ∃ J, TerminalRead q b a φ J := by
  obtain ⟨Q, hQ⟩ := exists_diskTerminal (b := b) (C := 0) hq ha hk
  obtain ⟨J, hJ, -⟩ := hQ.2 φ
  exact ⟨J, hJ⟩

/-- Along converging tests the terminal integrals converge in measure. -/
theorem terminal_tendsto (hq : 0 < q) (ha : a.ordered) (hk : ¬a.killed) {φ : DiskTest}
    {ψ : ℕ → DiskTest} (hψ : Tendsto ψ atTop (𝓝 φ)) {J : Radial → ℝ} (hJ : TerminalRead q b a φ J)
    {I : ℕ → Radial → ℝ} (hI : ∀ j, TerminalRead q b a (ψ j) (I j)) :
    TendstoInMeasure (radial q (b/Real.sqrt q) a) I atTop J := by
  obtain ⟨P, hP, F, X, hs, hc, hL⟩ := exists_radialCode_experiment (μ := b/Real.sqrt q) hq ha hk
  have hτ : IsStoppingTime (filt F P) (fun ω => (X ω).life) :=
    fun t => Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  obtain ⟨K, hK⟩ := exists_diskIlim hq ha hs hL hc continuous_codeNoise hτ
  have hInt (ω : _) (θ : DiskTest) := (isIntegrand_radial hq ha hs hL hc θ).memLp ω
  have hg : ∀ᵐ ω ∂P, radialValidityEvent a.data.length (X ω) :=
    ae_of_ae_map hs.2.1.aemeasurable (hL.symm ▸ ae_radialValidityEvent hq ha)
  have hread {θ : DiskTest} {L : Radial → ℝ} (h : TerminalRead q b a θ L) : K θ =ᵐ[P] fun ω => L (X ω) := by
    refine tendstoInMeasure_ae_unique (hK θ).2.2
      ((tendstoInMeasure_comp hs.2.1.aemeasurable (hL.symm ▸ h.2)).congr_left fun n => ?_)
    filter_upwards [hg, hs.2.2.2.2] with ω hgω hsω
    exact radSum_eq_predSum hq (hc ω).1 hgω hsω (τ₂ := fun ω => (X ω).life) rfl le_rfl θ n
  have hd : Tendsto (fun k => greenCov D (ψ k-φ : DiskTest) (ψ k-φ : DiskTest)) atTop (𝓝 0) := by
    have h0 : greenCov D (0:DiskTest) (0:DiskTest) = 0 := by
      simpa using disk_greenCov_smul_left RadGen.isOpen_D subset_rfl 0 (0:DiskTest) (0:DiskTest)
    have ht := hψ.sub_const φ
    rw [sub_self] at ht
    simpa only [h0] using tendsto_disk_greenCov ht
  have hlim : Tendsto (fun k => eLpNorm (K (ψ k) - K φ) 2 P) atTop (𝓝 0) := by
    have hb (k : ℕ) : eLpNorm (K (ψ k) - K φ) 2 P ≤
        ENNReal.ofReal (Real.sqrt (greenCov D (ψ k-φ : DiskTest) (ψ k-φ : DiskTest))) := by
      have hh := ae_diskIlim_add hc hInt (fun θ => (hK θ).2.2) (ψ k-φ) φ
      rw [sub_add_cancel] at hh
      have he : K (ψ k) - K φ =ᵐ[P] K (ψ k-φ) := by
        filter_upwards [hh] with ω hω
        simp only [Pi.sub_apply, hω, Pi.add_apply]
        ring
      rw [eLpNorm_congr_ae he]
      exact diskIlim_eLpNorm_le hq ha hs hL hc continuous_codeNoise hτ _ (hK _).2.2
    have ht := (ENNReal.continuous_ofReal.tendsto _).comp hd.sqrt
    rw [Real.sqrt_zero, ENNReal.ofReal_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) hb
  have hM : TendstoInMeasure P (fun k => K (ψ k)) atTop (K φ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun k => (hK (ψ k)).1.aestronglyMeasurable)
      (hK φ).1.aestronglyMeasurable hlim
  rw [← hL]
  exact (tendstoInMeasure_map_iff hs.2.1.aemeasurable (fun j => (hI j).1.aemeasurable)
    hJ.1.aemeasurable).2 (hM.congr (fun j => hread (hI j)) (hread hJ))

/-- A limit in measure and an almost sure limit along a subsequence agree. -/
theorem ae_eq_of_subseq {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {f : ℕ → Y → ℝ} {g h : Y → ℝ}
    (hg : TendstoInMeasure μ f atTop g) {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    (hh : ∀ᵐ y ∂μ, Tendsto (fun k => f (ns k) y) atTop (𝓝 (h y))) : g =ᵐ[μ] h := by
  obtain ⟨m, hm, h'⟩ := (hg.comp hns).exists_seq_tendsto_ae
  filter_upwards [h', hh] with y h1 h2
  exact tendsto_nhds_unique h1 (h2.comp hm.tendsto_atTop)

/-- Comparing a recharted random field with a Borel reading is a Borel event. -/
theorem measurableSet_recharted {Δ : Rec × Radial → DiskField} (hΔ : Measurable Δ) (φ : DiskTest)
    {J : Rec × Radial → ℝ} (hJ : Measurable J) :
    MeasurableSet {p | pullAdd dWin (radialInv (recW p.1) p.1.1) (fun _ => 0) (Δ p) φ = J p} := by
  have hD : points dWin = D := points_diskWin
  have hW (z : Rec) := contW (continuous_recW z) z.1
  have hbij (z : Rec) := RadGen.bijOn_radialInv (hW z)
  have h := IGBlueprint.Lib.N4_6FieldRandom.measurable_pullAdd_family (Ω := Rec) (U := dWin) (V := dWin)
    (F := fun z => radialInv (recW z) z.1)
    (G := fun z w => diskMapRead (InteractingSLE.Sec2.Assembly.enc z.2.1.1, z.1, w)) (b := fun _ _ => 0)
    (fun z => hD ▸ radialInv_differentiableOn (hW z)) (fun z => hD ▸ (hbij z).injOn)
    (fun z => hD ▸ fun w hw => radialDomain_subset_D ((hbij z).mapsTo hw)) (fun z => continuousOn_const)
    (fun z w hw => ?_) (fun w => ?_) (fun w => ?_) measurable_const
  · have h' := h.comp ((measurable_fst : Measurable fun p : Rec × Radial => p.1).prodMk hΔ)
    exact measurableSet_eq_fun ((LQGMetric.measurable_distOn_apply φ).comp h') hJ
  · rw [hD] at hw
    exact (ite_eq_left (show radialInv (recW z) z.1 w ∈ radialDomain (recW z) z.1 from
      (hbij z).mapsTo hw)).trans ((RadGen.invOn_radial (hW z)).1 hw)
  · have he : {z : Rec | w ∈ radialInv (recW z) z.1 '' points dWin} =
        (fun z : Rec => (z, w)) ⁻¹' {x : Rec × ℂ | x.2 ∈ radialDomain (recW x.1) x.1.1} := by
      ext z
      rw [mem_ofPred_eq, hD, (hbij z).image_eq]
      rfl
    rw [he]
    exact (measurable_id.prodMk measurable_const) measurableSet_recDom
  · exact measurable_diskMapRead.comp (measurable_recInput.comp (measurable_id.prodMk measurable_const))

/-- The inverse map of the record is the one of the path. -/
theorem recInv_record {r : Radial} (hc : Continuous r.W) (a : CircleWord) (s : ℝ≥0) :
    radialInv (recW (r.record a s)) (r.record a s).1 = r.inv s := by
  have hpast : Continuous (r.past s).1 := hc.comp (continuous_const.min continuous_id)
  have hW : recW (r.record a s) = (r.past s).1 := decodeAngle_enc hpast
  have hE : EqOn (r.past s).1 r.W (Iic s) := fun v hv => congrArg r.W (min_eq_right hv)
  have hsol (w : ℂ) : DiskSol (recW (r.record a s)) s w = DiskSol r.W s w := by
    rw [hW]
    exact funext fun y => propext (diskSol_congr_driver hE)
  have hdom : radialDomain (recW (r.record a s)) s = radialDomain r.W s := by
    ext w
    change (∃ y, DiskSol (recW (r.record a s)) s w y) ↔ ∃ y, DiskSol r.W s w y
    rw [hsol]
  have hmap : radialMap (recW (r.record a s)) s = radialMap r.W s := by
    funext w
    change (Classical.epsilon (DiskSol (recW (r.record a s)) s w)) s = (Classical.epsilon (DiskSol r.W s w)) s
    rw [hsol]
  change radialInv (recW (r.record a s)) s = radialInv r.W s
  unfold radialInv
  rw [hdom, hmap]

end IGBlueprint.Lib.N21_1RestartMean
