import MoT.S10BrG

/-!
# S10, the bridge between our fields and the samples of the zipper library

`smp : HField → QuantumZipper.FieldSample` (file S10BrE) reads a distribution at measures.
* `smp_free`: if `G` is free on `ℍ` modulo constants (`S03F1.IsFree hWin kerH`) and measurable, then
  `ω ↦ smp (G ω)` satisfies `QuantumZipper.IsFreeGFFModConstH`.
* `smp_pairRaw`: for every test `φ`, almost surely `pairRaw (smp (G ω)) φ = G ω φ`.
* `measurable_smp`: every value is a measurable function of the distribution.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov kernelCov2 FieldSample IsFreeGFFModConstH pairRaw)
open MoT.S03F1 (kerH pair IsFree neutral Gau isFree_iff_gau ker_kerH form form_apply mem_neutral)
open scoped NNReal ENNReal Real

namespace MoT.S10

/-- The combination `1·μ`. -/
def pt1 (μ : AdM) : AdM →₀ ℝ := Finsupp.single μ 1

theorem val_pt1 (x : FieldSample) (μ : AdM) : val x (pt1 μ) = x μ.1 := by simp [val, pt1]
theorem mss_pt1 (μ : AdM) : mss (pt1 μ) = (μ.1 univ).toReal := by simp [mss, pt1]
theorem bK_pt1 (μ ν : AdM) : bK (pt1 μ) (pt1 ν) = kernelCov neumannH μ.1 ν.1 := by simp [bK, pt1]

theorem cov_lin {μ ν σ : Measure ℂ} (hμ : IsAdmissibleH μ) (hν : IsAdmissibleH ν) (hσ : IsAdmissibleH σ)
    (a b : ℝ≥0) : kernelCov neumannH (a • μ + b • ν) σ =
      a * kernelCov neumannH μ σ + b * kernelCov neumannH ν σ := by
  have := hμ.1; have := hν.1; have := hσ.1
  have h1 := (QuantumZipper.integrable_neumannH_prod hμ hσ).integral_prod_left
  have h2 := (QuantumZipper.integrable_neumannH_prod hν hσ).integral_prod_left
  unfold kernelCov
  rw [integral_add_measure (h1.smul_measure_nnreal) (h2.smul_measure_nnreal), integral_smul_nnreal_measure,
    integral_smul_nnreal_measure]
  rfl

theorem adm_lin {μ ν : Measure ℂ} (hμ : IsAdmissibleH μ) (hν : IsAdmissibleH ν) (a b : ℝ≥0) :
    IsAdmissibleH (a • μ + b • ν) :=
  QuantumZipper.isAdmissibleH_add
    (QuantumZipper.isAdmissibleH_smul (c := (a : ℝ≥0∞)) hμ ENNReal.coe_lt_top)
    (QuantumZipper.isAdmissibleH_smul (c := (b : ℝ≥0∞)) hν ENNReal.coe_lt_top)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}

theorem sub_mem_neu {μ ν : AdM} (h : μ.1 univ = ν.1 univ) : pt1 μ - pt1 ν ∈ neu := by
  rw [neu, LinearMap.mem_ker, map_sub, mss_pt1, mss_pt1, h, sub_self]

/-- **The sample of a free field is a free field of the zipper library.** -/
theorem smp_free (hG : IsFree hWin kerH P G) (hm : Measurable G) :
    IsFreeGFFModConstH (fun ω => smp (G ω)) P := by
  have H := gauL_smp hG
  have e : ∀ (μ ν : AdM) (ω : Ω), smp (G ω) μ.1 - smp (G ω) ν.1 = val (smp (G ω)) (pt1 μ - pt1 ν) :=
    fun μ ν ω => by rw [map_sub, val_pt1, val_pt1]
  refine ⟨fun μ => (measurable_smp μ).comp hm, ?_, fun μ ν hμ hν h => ?_, fun p q h1 h2 h3 h4 h5 h6 => ?_,
    fun μ ν hμ hν a b => ?_⟩
  · have h := H.gaussian (fun p : {p : Measure ℂ × Measure ℂ //
      IsAdmissibleH p.1 ∧ IsAdmissibleH p.2 ∧ p.1 univ = p.2 univ} =>
      pt1 ⟨p.1.1, p.2.1⟩ - pt1 ⟨p.1.2, p.2.2.1⟩) (fun p => sub_mem_neu p.2.2.2)
    have e2 : (fun (p : {p : Measure ℂ × Measure ℂ // IsAdmissibleH p.1 ∧ IsAdmissibleH p.2 ∧
        p.1 univ = p.2 univ}) (ω : Ω) => smp (G ω) p.1.1 - smp (G ω) p.1.2) =
        fun p ω => val (smp (G ω)) (pt1 ⟨p.1.1, p.2.1⟩ - pt1 ⟨p.1.2, p.2.2.1⟩) := by
      funext p ω
      exact e ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2.1⟩ ω
    rw [e2]; exact h
  · have h7 := H.mean (sub_mem_neu (μ := ⟨μ, hμ⟩) (ν := ⟨ν, hν⟩) h)
    rw [← h7]
    exact integral_congr_ae (Eventually.of_forall fun ω => e ⟨μ, hμ⟩ ⟨ν, hν⟩ ω)
  · have h7 := H.cov (sub_mem_neu (μ := ⟨p.1, h1⟩) (ν := ⟨p.2, h2⟩) h3)
      (sub_mem_neu (μ := ⟨q.1, h4⟩) (ν := ⟨q.2, h5⟩) h6)
    have e3 : (fun ω => smp (G ω) p.1 - smp (G ω) p.2) =
        fun ω => val (smp (G ω)) (pt1 ⟨p.1, h1⟩ - pt1 ⟨p.2, h2⟩) := funext fun ω => e ⟨p.1, h1⟩ ⟨p.2, h2⟩ ω
    have e4 : (fun ω => smp (G ω) q.1 - smp (G ω) q.2) =
        fun ω => val (smp (G ω)) (pt1 ⟨q.1, h4⟩ - pt1 ⟨q.2, h5⟩) := funext fun ω => e ⟨q.1, h4⟩ ⟨q.2, h5⟩ ω
    rw [e3, e4, h7]
    simp only [map_sub, LinearMap.sub_apply, bK_pt1, kernelCov2]
    ring
  · set m : AdM := ⟨μ, hμ⟩
    set n : AdM := ⟨ν, hν⟩
    set r : AdM := ⟨a • μ + b • ν, adm_lin hμ hν a b⟩
    have := hμ.1; have := hν.1
    have hmass : ((a • μ + b • ν) univ).toReal = a * (μ univ).toReal + b * (ν univ).toReal := by
      have h1 : ∀ (c : ℝ≥0) (σ : Measure ℂ), ((c • σ) univ).toReal = c * (σ univ).toReal := fun c σ => by
        have h2 : (c • σ) univ = (c : ℝ≥0∞) * σ univ := rfl
        rw [h2, ENNReal.toReal_mul, ENNReal.coe_toReal]
      rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), h1, h1]
    have hc : pt1 r - ((a : ℝ) • pt1 m + (b : ℝ) • pt1 n) ∈ neu := by
      rw [neu, LinearMap.mem_ker]
      simp only [map_sub, map_add, map_smul, mss_pt1, smul_eq_mul]
      rw [hmass]; ring
    have l1 : ∀ σ : AdM, kernelCov neumannH r.1 σ.1 =
        a * kernelCov neumannH m.1 σ.1 + b * kernelCov neumannH n.1 σ.1 := fun σ => cov_lin hμ hν σ.2 a b
    have l2 : ∀ σ : AdM, kernelCov neumannH σ.1 r.1 =
        a * kernelCov neumannH σ.1 m.1 + b * kernelCov neumannH σ.1 n.1 := fun σ => by
      have h1 := bK_symm (pt1 σ) (pt1 r)
      have h2 := bK_symm (pt1 σ) (pt1 m)
      have h3 := bK_symm (pt1 σ) (pt1 n)
      rw [bK_pt1, bK_pt1] at h1 h2 h3
      rw [h1, h2, h3, l1]
    have h0 : bK (pt1 r - ((a : ℝ) • pt1 m + (b : ℝ) • pt1 n)) (pt1 r - ((a : ℝ) • pt1 m + (b : ℝ) • pt1 n)) = 0 := by
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, bK_pt1]
      rw [l1 r, l2 m, l2 n, l1 m, l1 n]; ring
    filter_upwards [H.ae_zero hc h0] with ω hω
    simp only [map_sub, map_add, map_smul, val_pt1, smul_eq_mul] at hω
    show smp (G ω) r.1 = _
    linarith

/-! ## The link on tests -/

theorem dens_max (φ : ℂ → ℝ) : dens (fun z => max (φ z) 0) = dens φ := by
  unfold dens
  congr 1
  funext z
  show ENNReal.ofReal (max (φ z) 0) = _
  rw [max_comm, ofReal_max0]

theorem abs_max0_le (x : ℝ) : |max x 0| ≤ |x| := by
  rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)

theorem adm_dens (φ : HTest) : IsAdmissibleH (dens φ) := by
  obtain ⟨M, -, hM⟩ := S03F1.exists_bdd φ
  refine QuantumZipper.isAdmissibleH_withDensity (M := ENNReal.ofReal M)
    (ENNReal.measurable_ofReal.comp φ.continuous.measurable) ENNReal.ofReal_lt_top
    (fun x => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM x))) φ.hasCompactSupport.isCompact
    (fun z hz => ?_) (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, ENNReal.ofReal_zero])
  have h : 0 < z.im := φ.tsupport_subset hz
  exact h.le

/-- The energy of two tests, by positive and negative parts. -/
theorem pair_split (φ ψ : HTest) : pair kerH φ ψ =
    kernelCov neumannH (dens φ) (dens ψ) - kernelCov neumannH (dens φ) (dens (-ψ : HTest)) -
      kernelCov neumannH (dens (-φ : HTest)) (dens ψ) +
        kernelCov neumannH (dens (-φ : HTest)) (dens (-ψ : HTest)) := by
  have hK := ker_kerH hWin
  have key : ∀ a b : HTest, (∀ z, |a z| ≤ |φ z|) → (∀ z, |b z| ≤ |ψ z|) →
      Integrable (fun p : ℂ × ℂ => kerH p.1 p.2 * max (a p.1) 0 * max (b p.2) 0) (volume.prod volume) ∧
      ∫ p : ℂ × ℂ, kerH p.1 p.2 * max (a p.1) 0 * max (b p.2) 0 ∂(volume.prod volume) =
        kernelCov neumannH (dens a) (dens b) := by
    intro a b ha hb
    have hma : Measurable fun z => max (a z) 0 := a.continuous.measurable.max measurable_const
    have hmb : Measurable fun z => max (b z) 0 := b.continuous.measurable.max measurable_const
    have hmk : Measurable fun p : ℂ × ℂ => kerH p.1 p.2 := QuantumZipper.measurable_neumannH
    have hi : Integrable (fun p : ℂ × ℂ => kerH p.1 p.2 * max (a p.1) 0 * max (b p.2) 0)
        (volume.prod volume) := by
      refine (hK.int φ ψ).mono ((hmk.mul (hma.comp measurable_fst)).mul
        (hmb.comp measurable_snd)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      simp only [norm_mul, Real.norm_eq_abs]
      have h1 : |max (a p.1) 0| ≤ |φ p.1| := (abs_max0_le (a p.1)).trans (ha _)
      have h2 : |max (b p.2) 0| ≤ |ψ p.2| := (abs_max0_le (b p.2)).trans (hb _)
      gcongr
    refine ⟨hi, ?_⟩
    rw [integral_prod _ hi, ← dens_max a, ← dens_max b,
      ← pair_eq_cov hma hmb (fun _ => le_max_right _ _) (fun _ => le_max_right _ _)]
    rfl
  have n1 : ∀ z, |(-φ : HTest) z| ≤ |φ z| := fun z => by
    show |-(φ z)| ≤ _; rw [abs_neg]
  have n2 : ∀ z, |(-ψ : HTest) z| ≤ |ψ z| := fun z => by
    show |-(ψ z)| ≤ _; rw [abs_neg]
  obtain ⟨i1, e1⟩ := key φ ψ (fun _ => le_rfl) (fun _ => le_rfl)
  obtain ⟨i2, e2⟩ := key φ (-ψ) (fun _ => le_rfl) n2
  obtain ⟨i3, e3⟩ := key (-φ) ψ n1 (fun _ => le_rfl)
  obtain ⟨i4, e4⟩ := key (-φ) (-ψ) n1 n2
  have h12 := integral_sub i1 i2
  have h3 := integral_sub (i1.sub i2) i3
  have h4 := integral_add ((i1.sub i2).sub i3) i4
  simp only [Pi.sub_apply] at h3 h4
  rw [S03F1.pair_prod hK, ← e1, ← e2, ← e3, ← e4, ← h12, ← h3, ← h4]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have hφ : φ p.1 = max (φ p.1) 0 - max ((-φ : HTest) p.1) 0 := by
    show φ p.1 = max (φ p.1) 0 - max (-(φ p.1)) 0
    exact (max_zero_sub_max_neg_zero_eq_self _).symm
  have hψ : ψ p.2 = max (ψ p.2) 0 - max ((-ψ : HTest) p.2) 0 := by
    show ψ p.2 = max (ψ p.2) 0 - max (-(ψ p.2)) 0
    exact (max_zero_sub_max_neg_zero_eq_self _).symm
  show kerH p.1 p.2 * φ p.1 * ψ p.2 = _
  conv_lhs => rw [hφ, hψ]
  ring

theorem dens_neg {a : HTest} (ha : ∀ z, 0 ≤ a z) : dens (-a : HTest) = 0 := by
  have : (fun z => ENNReal.ofReal ((-a : HTest) z)) = fun _ => 0 := by
    funext z
    show ENNReal.ofReal (-(a z)) = 0
    exact ENNReal.ofReal_of_nonpos (neg_nonpos.2 (ha z))
  unfold dens
  rw [this, withDensity_const]; simp

theorem pair_nonneg_left {a : HTest} (ha : ∀ z, 0 ≤ a z) (φ : HTest) : pair kerH a φ =
    kernelCov neumannH (dens a) (dens φ) - kernelCov neumannH (dens a) (dens (-φ : HTest)) := by
  rw [pair_split, dens_neg ha]; simp [kernelCov]

theorem dens_mass (φ : HTest) : ∫ z, φ z =
    (dens φ univ).toReal - (dens (-φ : HTest) univ).toReal := by
  have h : ∀ ψ : HTest, (dens ψ univ).toReal = ∫ z, max (ψ z) 0 := fun ψ => by
    have h0 : 0 ≤ᵐ[volume] fun z => max (ψ z) 0 := ae_of_all _ fun z => le_max_right _ _
    rw [← dens_max, integral_eq_lintegral_of_nonneg_ae h0
      (ψ.continuous.measurable.max measurable_const).aestronglyMeasurable, dens,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : ∀ ψ : HTest, Integrable fun z => max (ψ z) 0 := fun ψ => (S03F1.integrable_test ψ).pos_part
  rw [h, h, ← integral_sub (hi _) (hi _)]
  exact integral_congr_ae (ae_of_all _ fun z => (max_zero_sub_max_neg_zero_eq_self (φ z)).symm)

/-- **The link on tests**: the sample gives back the value of the distribution. -/
theorem smp_pairRaw (hG : IsFree hWin kerH P G) (φ : HTest) :
    ∀ᵐ ω ∂P, pairRaw (smp (G ω)) φ = G ω φ := by
  have := hG.prob
  have hK := ker_kerH hWin
  have H := isFree_iff_gau.1 hG
  have hp := adm_dens φ
  have hq := adm_dens (-φ : HTest)
  set p := dens φ with hpdef
  set q := dens (-φ : HTest) with hqdef
  have hpf := hp.1; have hqf := hq.1
  let a : ℕ → HTest := fun n => molT p (ep p n)
  let b : ℕ → HTest := fun n => molT q (ep q n)
  have p1 := fun n => ((ep_spec hp).1 n).1
  have q1 := fun n => ((ep_spec hq).1 n).1
  have a0 : ∀ n z, 0 ≤ a n z := fun n => molT_nonneg hp (p1 n)
  have b0 : ∀ n z, 0 ≤ b n z := fun n => molT_nonneg hq (q1 n)
  have da : ∀ n, dens (a n) = mol p (ep p n) := fun n => dens_molT hp (p1 n)
  have db : ∀ n, dens (b n) = mol q (ep q n) := fun n => dens_molT hq (q1 n)
  let ψ : ℕ → HTest := fun n => a n - b n - φ
  have hn : ∀ n, ψ n ∈ neutral hWin := fun n => by
    rw [mem_neutral]
    show ∫ z, ((a n z - b n z) - φ z) = 0
    have ia := S03F1.integrable_test (a n)
    have ib := S03F1.integrable_test (b n)
    have h := integral_sub (ia.sub ib) (S03F1.integrable_test φ)
    simp only [Pi.sub_apply] at h
    rw [h, integral_sub ia ib, dens_mass φ,
      integral_molT hp (p1 n), integral_molT hq (q1 n), sub_self]
  have hv : ∀ n, pair kerH (ψ n) (ψ n) =
      kernelCov neumannH (mol p (ep p n)) (mol p (ep p n)) -
        2 * kernelCov neumannH (mol p (ep p n)) (mol q (ep q n)) +
        kernelCov neumannH (mol q (ep q n)) (mol q (ep q n)) -
      2 * ((kernelCov neumannH (mol p (ep p n)) p - kernelCov neumannH (mol p (ep p n)) q) -
        (kernelCov neumannH (mol q (ep q n)) p - kernelCov neumannH (mol q (ep q n)) q)) +
      (kernelCov neumannH p p - kernelCov neumannH p q - kernelCov neumannH q p + kernelCov neumannH q q) :=
    fun n => by
    have e1 : pair kerH (a n - b n : HTest) φ = pair kerH (a n) φ - pair kerH (b n) φ := by
      simp only [← form_apply hK, map_sub, LinearMap.sub_apply]
    show pair kerH ((a n - b n) - φ : HTest) ((a n - b n) - φ : HTest) = _
    rw [S03F1.pair_sub_sub hK, e1, S03F1.pair_sub_sub hK, pair_split φ φ, pair_nonneg_left (a0 n) φ,
      pair_nonneg_left (b0 n) φ, pair_mol hp hp (p1 n) (p1 n), pair_mol hp hq (p1 n) (q1 n),
      pair_mol hq hq (q1 n) (q1 n), da, db]
  have l0 : ∀ {μ ν : Measure ℂ}, IsAdmissibleH μ → IsAdmissibleH ν →
      Tendsto (fun n => kernelCov neumannH (mol μ (ep μ n)) (mol ν (ep ν n))) atTop
        (𝓝 (kernelCov neumannH μ ν)) := fun hμ hν => by
    have h := (tendsto_cov hμ hν).comp (tendsto_ep hμ hν)
    exact h
  have l1 : ∀ {μ ν : Measure ℂ}, IsAdmissibleH μ → IsAdmissibleH ν →
      Tendsto (fun n => kernelCov neumannH (mol μ (ep μ n)) ν) atTop
        (𝓝 (kernelCov neumannH μ ν)) := fun {μ ν} hμ hν => by
    have := hν.1
    have h1 : Tendsto (fun n => (ep μ n, (0 : ℝ))) atTop sq0 := by
      unfold sq0
      refine tendsto_nhdsWithin_iff.2 ⟨(ep_spec hμ).2.1.prodMk_nhds tendsto_const_nhds, ?_⟩
      exact Eventually.of_forall fun n => ⟨⟨((ep_spec hμ).1 n).1.le, ((ep_spec hμ).1 n).2⟩,
        ⟨le_rfl, zero_le_one⟩⟩
    have h := (tendsto_cov hμ hν).comp h1
    refine h.congr fun n => ?_
    show kernelCov neumannH (mol μ (ep μ n)) (mol ν 0) = _
    rw [mol_zero]
  have hv0 : Tendsto (fun n => pair kerH (ψ n) (ψ n)) atTop (𝓝 0) := by
    have h := ((((l0 hp hp).sub ((l0 hp hq).const_mul 2)).add (l0 hq hq)).sub
      ((((l1 hp hp).sub (l1 hp hq)).sub ((l1 hq hp).sub (l1 hq hq))).const_mul 2)).add
      (tendsto_const_nhds (x := kernelCov neumannH p p - kernelCov neumannH p q - kernelCov neumannH q p +
        kernelCov neumannH q q))
    have e : kernelCov neumannH q p = kernelCov neumannH p q :=
      QuantumZipper.CoordChange.kernelCov_comm_of_admissible hq hp
    refine (h.congr fun n => (hv n).symm).trans (le_of_eq ?_)
    rw [e]; congr 1; ring
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => G ω (ψ n)) atTop
      (𝓝 (smp (G ω) p - smp (G ω) q - G ω φ)) := by
    filter_upwards [ae_tendsto_smp hG hp, ae_tendsto_smp hG hq] with ω h1 h2
    refine ((h1.sub h2).sub_const (G ω φ)).congr fun n => ?_
    simp only [ψ, a, b, map_sub]
  have hYm : AEMeasurable (fun ω => smp (G ω) p - smp (G ω) q - G ω φ) P :=
    (((measurable_smp p).comp_aemeasurable hG.meas).sub
      ((measurable_smp q).comp_aemeasurable hG.meas)).sub (H.aem φ)
  have hlaw := S03F1.law_of_char (P := P) hYm (V := 0) fun t => by
    rw [mul_zero]
    refine char_lim (Z := fun n ω => G ω (t • ψ n)) (fun n => H.aem _)
      (fun n => H.char _ ((neutral hWin).smul_mem t (hn n))) ?_ ?_
    · simp_rw [S03F1.pair_smul_smul hK]
      simpa using hv0.const_mul (t ^ 2)
    · filter_upwards [hlim] with ω hω
      simp only [map_smul, smul_eq_mul]
      exact hω.const_mul t
  obtain ⟨m1, -, m3⟩ := S03F1.moments_of_law hYm le_rfl hlaw.2
  have h2 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) m1.integrable_sq).1 m3
  filter_upwards [h2] with ω hω
  have h3 : smp (G ω) p - smp (G ω) q - G ω φ = 0 := by simpa using hω
  show smp (G ω) p - smp (G ω) q = _
  linarith

end MoT.S10
