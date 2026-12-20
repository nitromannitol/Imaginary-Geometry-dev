import IGBlueprint.Lib.N21_1DiskMonotoneCut
import IGBlueprint.Lib.N21_1DiskWindowBorel

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- An exact supported-test covariance bracket for a nonnegative
jointly Borel kernel extends to every ambient disk test if the supported
positive tests have finite extended square integrals. The latter
hypothesis prevents treating nonintegrable spatial sections as zero. -/
theorem disk_bracket_extend {U : Window} (hUD : (U:Set ℂ)⊆D) {O : Set ℂ} (hO : IsOpen O) (hOU : O⊆U)
    (μ : Measure ℝ) (K : ℝ × ℂ → ℝ) (hKm : Measurable K) (hK0 : ∀ p,0≤K p) (hKz : ∀ p,p.2∉U → K p=0)
    (hSupported : ∀ φ ψ : DiskTest,tsupport φ⊆U → tsupport ψ⊆U →
      Integrable (fun v => against (fun z => K (v,z)) φ*against (fun z => K (v,z)) ψ) μ ∧
      ∫ v,against (fun z => K (v,z)) φ*against (fun z => K (v,z)) ψ ∂μ = greenCov (U:Set ℂ) φ ψ-greenCov O φ ψ)
    (hFinite : ∀ φ : DiskTest,tsupport φ⊆U → (∀ z,0≤φ z) →
      ∫⁻ v,(∫⁻ z,ENNReal.ofReal (K (v,z)*φ z))^2 ∂μ < ⊤) (φ ψ : DiskTest) :
    Integrable (fun v => against (fun z => K (v,z)) φ*against (fun z => K (v,z)) ψ) μ ∧
      ∫ v,against (fun z => K (v,z)) φ*against (fun z => K (v,z)) ψ ∂μ = greenCov (U:Set ℂ) φ ψ-greenCov O φ ψ := by
  obtain ⟨χ,hχ,hχmono,hχK⟩ := exists_monotone_disk_cutoffs U
  have hχone (z : ℂ) (hz : z∈U) : ∀ᶠ n in atTop,χ n z=1 :=
    (hχK {z} isCompact_singleton (singleton_subset_iff.2 hz)).mono fun n hn => hn (mem_singleton z)
  let cut (f : DiskTest) (n : ℕ) := diskCutTestAmbient hUD (χ n) f
  have hcut (f : DiskTest) (n : ℕ) (z : ℂ) : cut f n z=χ n z*f z := rfl
  have hcuts (f : DiskTest) (n : ℕ) : tsupport (cut f n)⊆U := (diskCutTest (χ n) f).tsupport_subset
  let A (f : DiskTest) (v : ℝ) := against (fun z => K (v,z)) f
  let E (f : DiskTest) (v : ℝ) := ∫⁻ z,ENNReal.ofReal (K (v,z)*f z)
  have hAm (f : DiskTest) : StronglyMeasurable (A f) :=
    (hKm.mul (f.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
  have hEm (f : DiskTest) : Measurable (E f) :=
    (ENNReal.measurable_ofReal.comp (hKm.mul (f.continuous.measurable.comp measurable_snd))).lintegral_prod_right'
  have hKfm (f : DiskTest) (v : ℝ) : Measurable fun z => K (v,z)*f z :=
    (hKm.comp (measurable_const.prodMk measurable_id)).mul f.continuous.measurable
  have hCov (f g : DiskTest) : Tendsto (fun n => greenCov (U:Set ℂ) (cut f n) (cut g n)-greenCov O (cut f n) (cut g n)) atTop
      (𝓝 (greenCov (U:Set ℂ) f g-greenCov O f g)) :=
    (disk_covariance_cutoff_tendsto hUD U.isOpen subset_rfl χ hχ hχone f g).sub
      (disk_covariance_cutoff_tendsto hUD hO hOU χ hχ hχone f g)
  obtain ⟨eφ,heφ⟩ := exists_disk_test_envelope φ
  obtain ⟨eψ,heψ⟩ := exists_disk_test_envelope ψ
  let e : DiskTest := ⟨fun z => eφ z+eψ z,eφ.contDiff.add eψ.contDiff,eφ.hasCompactSupport.add eψ.hasCompactSupport,
    (tsupport_add _ _).trans (union_subset eφ.tsupport_subset eψ.tsupport_subset)⟩
  have he0 (z : ℂ) : 0≤e z := add_nonneg ((abs_nonneg _).trans (heφ z)) ((abs_nonneg _).trans (heψ z))
  have hφe (z : ℂ) : |φ z|≤e z := (heφ z).trans (le_add_of_nonneg_right ((abs_nonneg _).trans (heψ z)))
  have hψe (z : ℂ) : |ψ z|≤e z := (heψ z).trans (le_add_of_nonneg_left ((abs_nonneg _).trans (heφ z)))
  have hecut (n : ℕ) (z : ℂ) : 0≤cut e n z := by rw [hcut];exact mul_nonneg (hχ n z).1 (he0 z)
  have hEmono (v : ℝ) : Monotone fun n => E (cut e n) v := fun n m hnm =>
    lintegral_mono fun z => ENNReal.ofReal_le_ofReal (by
      rw [hcut,hcut]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hχmono z hnm) (he0 z)) (hK0 _))
  have hElim (v : ℝ) : Tendsto (fun n => E (cut e n) v) atTop (𝓝 (E e v)) := by
    unfold E
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => (ENNReal.measurable_ofReal.comp (hKfm (cut e n) v)).aemeasurable) ?_ ?_
    · exact ae_of_all _ fun z n m hnm => ENNReal.ofReal_le_ofReal (by
        rw [hcut,hcut]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hχmono z hnm) (he0 z)) (hK0 _))
    · refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
      by_cases hz : z∈U
      · filter_upwards [hχone z hz] with n hn
        rw [hcut,hn,one_mul]
      · exact Eventually.of_forall fun n => by simp [hKz (v,z) hz]
  have hEsq : Tendsto (fun n => ∫⁻ v,(E (cut e n) v)^2 ∂μ) atTop (𝓝 (∫⁻ v,(E e v)^2 ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n => ((hEm (cut e n)).pow_const _).aemeasurable)
      (ae_of_all _ fun v n m hnm => pow_le_pow_left' (hEmono v hnm) 2)
      (ae_of_all _ fun v => ((ENNReal.continuous_pow 2).tendsto (E e v)).comp (hElim v))
  have hInt (f : DiskTest) (hf : ∀ z,0≤f z) (v : ℝ) (hfin : E f v≠⊤) : Integrable (fun z => K (v,z)*f z) :=
    (lintegral_ofReal_ne_top_iff_integrable (hKfm f v).aestronglyMeasurable
      (ae_of_all _ fun z => mul_nonneg (hK0 _) (hf z))).1 hfin
  have hEA (f : DiskTest) (hf : ∀ z,0≤f z) (v : ℝ) (hfin : E f v≠⊤) : E f v=ENNReal.ofReal (A f v) :=
    (ofReal_integral_eq_lintegral_ofReal (hInt f hf v hfin) (ae_of_all _ fun z => mul_nonneg (hK0 _) (hf z))).symm
  have hA0 (f : DiskTest) (hf : ∀ z,0≤f z) (v : ℝ) : 0≤A f v := integral_nonneg fun z => mul_nonneg (hK0 _) (hf z)
  have hAE (f : DiskTest) (hfin : ∫⁻ v,(E f v)^2 ∂μ<⊤) : ∀ᵐ v ∂μ,E f v≠⊤ := by
    filter_upwards [ae_lt_top ((hEm f).pow_const 2) hfin.ne] with v hv
    intro he
    rw [he] at hv
    simp at hv
  have hefin (n : ℕ) : ∫⁻ v,(E (cut e n) v)^2 ∂μ<⊤ := hFinite (cut e n) (hcuts e n) (hecut n)
  have hEven (n : ℕ) : (∫⁻ v,(E (cut e n) v)^2 ∂μ)=ENNReal.ofReal (greenCov (U:Set ℂ) (cut e n) (cut e n)-greenCov O (cut e n) (cut e n)) := by
    obtain ⟨hi,hval⟩ := hSupported (cut e n) (cut e n) (hcuts e n) (hcuts e n)
    change Integrable (fun v => A (cut e n) v*A (cut e n) v) μ at hi
    change (∫ v,A (cut e n) v*A (cut e n) v ∂μ)=_ at hval
    rw [← hval,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun v => mul_self_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [hAE _ (hefin n)] with v hv
    rw [hEA _ (hecut n) v hv,← ENNReal.ofReal_pow (hA0 _ (hecut n) _),pow_two]
  have hEfin : ∫⁻ v,(E e v)^2 ∂μ<⊤ := by
    have hl := ENNReal.tendsto_ofReal (hCov e e)
    have hl' := hEsq.congr hEven
    rw [tendsto_nhds_unique hl' hl]
    exact ENNReal.ofReal_lt_top
  have hEreal : Integrable (fun v => (A e v)^2) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable ((hAm e).pow 2).aestronglyMeasurable
      (ae_of_all _ fun v => sq_nonneg _)).1
    have heq : (∫⁻ v,ENNReal.ofReal ((A e v)^2) ∂μ)=∫⁻ v,(E e v)^2 ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hAE e hEfin] with v hv
      rw [hEA e he0 v hv,ENNReal.ofReal_pow (hA0 e he0 v)]
    change (∫⁻ v,ENNReal.ofReal ((A e v)^2) ∂μ)≠⊤
    rw [heq]
    exact hEfin.ne
  have hRead (f : DiskTest) (hf : ∀ z,|f z|≤e z) (v : ℝ) (hv : E e v≠⊤) :
      |A f v|≤A e v ∧ ∀ n,|A (cut f n) v|≤A e v := by
    have hi := hInt e he0 v hv
    have hdom (g : DiskTest) (hg : ∀ z,|g z|≤e z) : |A g v|≤A e v := by
      have hb (z : ℂ) : ‖K (v,z)*g z‖≤K (v,z)*e z := by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hK0 _)]
        exact mul_le_mul_of_nonneg_left (hg z) (hK0 _)
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono (hi.mono' (hKfm g v).aestronglyMeasurable (ae_of_all _ hb)).norm hi hb)
    refine ⟨hdom f hf,fun n => hdom (cut f n) fun z => ?_⟩
    rw [hcut,abs_mul,abs_of_nonneg (hχ n z).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ n z).2).trans (hf z)
  have hReadLim (f : DiskTest) (hf : ∀ z,|f z|≤e z) (v : ℝ) (hv : E e v≠⊤) :
      Tendsto (fun n => A (cut f n) v) atTop (𝓝 (A f v)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => K (v,z)*e z)
      (fun n => (hKfm (cut f n) v).aestronglyMeasurable) (hInt e he0 v hv)
    · refine fun n => ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hK0 _),hcut,abs_mul,abs_of_nonneg (hχ n z).1]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) (hχ n z).2).trans (hf z)) (hK0 _)
    · refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
      by_cases hz : z∈U
      · filter_upwards [hχone z hz] with n hn
        rw [hcut,hn,one_mul]
      · exact Eventually.of_forall fun n => by simp [hKz (v,z) hz]
  have hProd (f g : DiskTest) (hf : ∀ z,|f z|≤e z) (hg : ∀ z,|g z|≤e z) :
      Integrable (fun v => A f v*A g v) μ := by
    refine hEreal.mono' ((hAm f).mul (hAm g)).aestronglyMeasurable ?_
    filter_upwards [hAE e hEfin] with v hv
    rw [Real.norm_eq_abs,abs_mul,pow_two]
    exact mul_le_mul (hRead f hf v hv).1 (hRead g hg v hv).1 (abs_nonneg _) (hA0 e he0 v)
  have hlim : Tendsto (fun n => ∫ v,A (cut φ n) v*A (cut ψ n) v ∂μ) atTop
      (𝓝 (∫ v,A φ v*A ψ v ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun v => (A e v)^2)
      (fun n => ((hAm (cut φ n)).mul (hAm (cut ψ n))).aestronglyMeasurable) hEreal
    · intro n
      filter_upwards [hAE e hEfin] with v hv
      change ‖A (cut φ n) v*A (cut ψ n) v‖≤(A e v)^2
      rw [Real.norm_eq_abs,abs_mul,pow_two]
      exact mul_le_mul ((hRead φ hφe v hv).2 n) ((hRead ψ hψe v hv).2 n) (abs_nonneg _) (hA0 e he0 v)
    · filter_upwards [hAE e hEfin] with v hv
      exact (hReadLim φ hφe v hv).mul (hReadLim ψ hψe v hv)
  refine ⟨hProd φ ψ hφe hψe,?_⟩
  have hh := hlim.congr fun n => (hSupported (cut φ n) (cut ψ n) (hcuts φ n) (hcuts ψ n)).2
  exact tendsto_nhds_unique (hCov φ ψ) hh |>.symm

end IGBlueprint.Lib.N21_1Pair
