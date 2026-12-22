import IGBlueprint.Lib.N21_1PartsRead
import IGBlueprint.Lib.N21_1PartsLive
import IGBlueprint.Lib.N21_1PartsGiven
import InteractingSLE.Spec.Exist.Param12LimitGiry
import InteractingSLE.GFF.PushforwardLaw

/-!
# Node 21.1: the joint law is a Borel function of the word

* `exists_wordRead`: from a Borel radial kernel, one reading of the terminal stochastic integral
  which is jointly Borel in the word and the path.
* `exists_disk_kernel`: the joint law with the terminal characters is a Borel function of the
  ordered live word (Lusin–Souslin on the standard Borel space of laws).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Parts

open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.RMk (Rec)

/-- The terminal stochastic integral, jointly Borel in the word and the path. -/
theorem exists_wordRead {q b : ℝ} (hq : 0 < q) {K : CircleWord → Measure Radial}
    (hK : Measurable K) (hKe : EqOn K (radial q (b/Real.sqrt q)) {a | a.ordered}) (φ : DiskTest) :
    ∃ J : CircleWord × Radial → ℝ, Measurable J ∧ ∀ a : CircleWord, a.ordered → ¬a.killed →
      TerminalRead q b a φ (fun r => J (a,r)) := by
  let K₁ (a : CircleWord) : Measure Radial := if a.ordered then K a else Measure.dirac default
  have hK₁ : Measurable K₁ := Measurable.ite measurableSet_ordered hK measurable_const
  let κ : Kernel CircleWord Radial := ⟨K₁, hK₁⟩
  have hκ (a : CircleWord) (ha : a.ordered) : κ a = radial q (b/Real.sqrt q) a := by
    change K₁ a = _
    simp only [K₁, ite_eq_left ha]
    exact hKe ha
  have : IsMarkovKernel κ := ⟨fun a => by
    by_cases ha : a.ordered
    · rw [hκ a ha]; exact isProbabilityMeasure_radial hq ha
    · change IsProbabilityMeasure (K₁ a)
      simp only [K₁, ite_eq_right ha]
      infer_instance⟩
  obtain ⟨J, hJ, hJl⟩ := exists_kernel_limit κ (measurable_sumRead q b φ)
  refine ⟨J, hJ, fun a ha hk => ⟨hJ.comp measurable_prodMk_left, ?_⟩⟩
  have hc : ∀ᵐ r ∂κ a, r ∈ IGBlueprint.Lib.RadTransfer.Cont := by
    rw [hκ a ha]; exact (ae_cont_termRead hq ha φ).mono fun _ h => h.1
  have he (n : ℕ) : (fun r => sumRead q b φ n (a,r)) =ᵐ[κ a] radSum q b a Radial.life φ n :=
    hc.mono fun r hr => sumRead_eq q b φ n a hr
  obtain ⟨P, hP⟩ := exists_diskTerminal (b := b) (C := 0) hq ha hk
  obtain ⟨I, hI, -⟩ := hP.2 φ
  have h := hJl a ⟨I, by
    have hI' : TendstoInMeasure (κ a) (radSum q b a Radial.life φ) atTop I := by
      rw [hκ a ha]; exact hI.2
    exact hI'.congr_left fun n => (he n).symm⟩
  have h' : TendstoInMeasure (κ a) (radSum q b a Radial.life φ) atTop (fun r => J (a,r)) :=
    h.congr_left he
  rwa [hκ a ha] at h'

/-- A family of laws of distributions is Borel as soon as its characters are. -/
theorem measurable_fieldLaw {X : Type} [MeasurableSpace X] {ν : X → Measure DiskField}
    (hν : ∀ x, IsProbabilityMeasure (ν x))
    (h : ∀ φ : DiskTest, Measurable fun x => ∫ g, cis (g φ) ∂ν x) : Measurable ν := by
  let ι := Σ s : Finset (ℕ × ℕ), (s → ℚ)
  let ψ (i : ι) : DiskTest := ∑ j : i.1, (i.2 j : ℝ) • LQGMetric.distGen dWin j
  let ν' (x : X) : ProbabilityMeasure DiskField := ⟨ν x, hν x⟩
  let Θ (m : ProbabilityMeasure DiskField) (i : ι) : ℂ := ∫ g, cis (g (ψ i)) ∂(m : Measure DiskField)
  have hΘ : Measurable Θ := by
    refine measurable_pi_iff.2 fun i => ?_
    let κ : Kernel (ProbabilityMeasure DiskField) DiskField := ⟨fun m => m, measurable_subtype_coe⟩
    have : IsMarkovKernel κ := ⟨fun m => m.2⟩
    have hs : StronglyMeasurable fun p : ProbabilityMeasure DiskField × DiskField => cis (p.2 (ψ i)) :=
      ((measurable_cis_apply (ψ i)).comp measurable_snd).stronglyMeasurable
    exact (hs.integral_kernel_prod_right' (κ := κ)).measurable
  have hinj : Function.Injective Θ := by
    intro m m' he
    have : IsProbabilityMeasure (m : Measure DiskField) := m.2
    have : IsProbabilityMeasure (m' : Measure DiskField) := m'.2
    have h' : (m : Measure DiskField) = (m' : Measure DiskField) := by
      refine InteractingSLE.RandomTest.ext_of_integral_cexp_rat (V := dWin) fun s q => ?_
      have := congrFun he ⟨s, q⟩
      simpa only [Θ, ψ, cis_eq] using this
    exact Subtype.ext h'
  have hemb := hΘ.measurableEmbedding hinj
  have hν' : Measurable ν' := hemb.measurable_comp_iff.1
    (measurable_pi_iff.2 fun i => h (ψ i))
  exact measurable_subtype_coe.comp hν'

/-- The conditional character at a word, bounded by one everywhere. -/
def wordChar (q C : ℝ) (φ : DiskTest) (J : CircleWord × Radial → ℝ) (p : CircleWord × Radial) : ℂ :=
  charGaussian (against (p.1.harmonic q C) φ - J p) (max (termRead φ p.2) 0)

theorem measurable_wordChar (q C : ℝ) (φ : DiskTest) {J : CircleWord × Radial → ℝ}
    (hJ : Measurable J) : Measurable (wordChar q C φ J) := by
  have hh : Measurable fun a : CircleWord => against (a.harmonic q C) φ :=
    ((measurable_wordHarmonic q C).mul
      (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hc : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
  exact hc.measurable.comp (((hh.comp measurable_fst).sub hJ).prodMk
    (((measurable_termRead φ).comp measurable_snd).max measurable_const))

/-- **The joint law is a Borel function of the ordered live word.** -/
theorem exists_disk_kernel {q b C : ℝ} (hq : 0 < q) (h₁ : RadialKernelBorel q (b/Real.sqrt q))
    {L : CircleWord → Measure DiskPair}
    (hL : ∀ a : CircleWord, a.ordered → ¬a.killed → DiskTerminal q b C a (L a)) :
    ∃ L' : CircleWord → Measure DiskPair, Measurable L' ∧
      ∀ a : CircleWord, a.ordered → ¬a.killed → L' a = L a := by
  obtain ⟨K, hK, hKe⟩ := h₁
  let E : Set CircleWord := {a | a.ordered ∧ ¬a.killed}
  have hE : MeasurableSet E := measurableSet_ordered.inter measurableSet_killed.compl
  let κ : Kernel E Radial := ⟨fun x => K x, hK.comp measurable_subtype_coe⟩
  have hκ (x : E) : κ x = radial q (b/Real.sqrt q) x := hKe x.2.1
  have : IsMarkovKernel κ := ⟨fun x => by rw [hκ x]; exact isProbabilityMeasure_radial hq x.2.1⟩
  have hLp (x : E) : IsProbabilityMeasure (L x) := (hL x x.2.1 x.2.2).isProbabilityMeasure hq x.2.1
  have hfst (x : E) (A : Set Radial) (hA : MeasurableSet A) : L x (Prod.fst ⁻¹' A) = κ x A := by
    rw [← Measure.map_apply measurable_fst hA, (hL x x.2.1 x.2.2).1, hκ x]
  -- the field read on an event of the path
  let G (A : Set Radial) (y : DiskPair) : DiskField := if y.1 ∈ A then y.2 else 0
  have hG (A : Set Radial) (hA : MeasurableSet A) : Measurable (G A) :=
    Measurable.ite (measurable_fst hA) measurable_snd measurable_const
  have hGm (A : Set Radial) (hA : MeasurableSet A) : Measurable fun x : E => (L x).map (G A) := by
    refine measurable_fieldLaw
      (fun x => (Measure.isProbabilityMeasure_map_iff (hG A hA).aemeasurable).2 (hLp x)) fun φ => ?_
    obtain ⟨J, hJ, hJr⟩ := exists_wordRead hq hK hKe φ
    have hΨ := measurable_wordChar q C φ hJ
    have hs : StronglyMeasurable fun p : E × Radial =>
        A.indicator (fun r => wordChar q C φ J (p.1,r)) p.2 := by
      have h0 : Measurable fun p : E × Radial => wordChar q C φ J (p.1,p.2) :=
        hΨ.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
      exact (h0.indicator (measurable_snd hA)).stronglyMeasurable
    have h1 := (hs.integral_kernel_prod_right' (κ := κ)).measurable
    have h2 : Measurable fun x : E => (((κ x) Aᶜ).toReal : ℂ) :=
      Complex.measurable_ofReal.comp (ENNReal.measurable_toReal.comp (κ.measurable_coe hA.compl))
    have he : (fun x : E => ∫ g, cis (g φ) ∂(L x).map (G A)) = fun x : E =>
        (∫ r, A.indicator (fun r => wordChar q C φ J (x,r)) r ∂κ x) + (((κ x) Aᶜ).toReal : ℂ) := by
      funext x
      have := hLp x
      rw [integral_map (hG A hA).aemeasurable (measurable_cis_apply φ).aestronglyMeasurable]
      have hm : Measurable fun y : DiskPair => cis (G A y φ) := (measurable_cis_apply φ).comp (hG A hA)
      have hi : Integrable (fun y : DiskPair => cis (G A y φ)) (L x) :=
        (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun y => (norm_cis _).le)
      rw [← integral_add_compl (measurable_fst hA) hi]
      congr 1
      · obtain ⟨J₀, hJ₀, e₀⟩ := (hL x x.2.1 x.2.2).2 φ
        have hJJ := tendstoInMeasure_ae_unique hJ₀.2 (hJr x x.2.1 x.2.2).2
        rw [integral_indicator hA, hκ x]
        refine Eq.trans ?_ ((e₀ A hA).trans ?_)
        · refine setIntegral_congr_fun (measurable_fst hA) fun y hy => ?_
          have hy' : y.1 ∈ A := hy
          simp only [G, ite_eq_left hy']
        · refine integral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [hJJ, ae_cont_termRead (μ := b/Real.sqrt q) hq x.2.1 φ] with r hr hc
          unfold wordChar
          rw [max_eq_left hc.2, termRead_eq hc.1.1, hr]
      · rw [← preimage_compl]
        have : ∫ y in Prod.fst ⁻¹' Aᶜ, cis (G A y φ) ∂L x = ∫ y in Prod.fst ⁻¹' Aᶜ, (1 : ℂ) ∂L x := by
          refine setIntegral_congr_fun (measurable_fst hA.compl) fun y hy => ?_
          have hy' : y.1 ∉ A := hy
          simp only [G, ite_eq_right hy']
          simp [cis]
        rw [this, setIntegral_const, Measure.real, hfst x _ hA.compl]
        simp
    rw [he]
    exact h1.add h2
  have hLE : Measurable fun x : E => L x := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_prod.symm
      isPiSystem_prod ?_
    rintro _ ⟨A, hA, B, hB, rfl⟩
    have hA : MeasurableSet A := hA
    have hB : MeasurableSet B := hB
    have he : (fun x : E => L x (A ×ˢ B)) = fun x : E =>
        (L x).map (G A) B - (if (0 : DiskField) ∈ B then κ x Aᶜ else 0) := by
      funext x
      have := hLp x
      have hd : G A ⁻¹' B = A ×ˢ B ∪ (if (0 : DiskField) ∈ B then Prod.fst ⁻¹' Aᶜ else ∅) := by
        ext y
        by_cases hy : y.1 ∈ A <;> by_cases h0 : (0 : DiskField) ∈ B <;> simp [G, hy, h0]
      rw [Measure.map_apply (hG A hA) hB, hd]
      by_cases h0 : (0 : DiskField) ∈ B
      · simp only [ite_eq_left h0]
        rw [measure_union ?_ (measurable_fst hA.compl), hfst x _ hA.compl,
          ENNReal.add_sub_cancel_right (measure_ne_top _ _)]
        exact disjoint_left.2 fun y hy hy' => hy' hy.1
      · simp only [ite_eq_right h0, union_empty, tsub_zero]
    rw [he]
    refine ((Measure.measurable_coe hB).comp (hGm A hA)).sub ?_
    by_cases h0 : (0 : DiskField) ∈ B
    · simp only [ite_eq_left h0]; exact κ.measurable_coe hA.compl
    · simp only [ite_eq_right h0]; exact measurable_const
  refine ⟨E.indicator L, ?_, fun a ha hk => indicator_of_mem (show a ∈ E from ⟨ha, hk⟩) L⟩
  refine measurable_of_restrict_of_restrict_compl hE ?_ ?_
  · convert hLE using 2 with x
    exact indicator_of_mem x.2 L
  · convert (measurable_const : Measurable fun _ : (Eᶜ : Set CircleWord) => (0 : Measure DiskPair)) using 2 with x
    exact indicator_of_notMem x.2 L

end IGBlueprint.Lib.N21_1Parts
