import IGBlueprint.Lib.RepDiskRadial
import IGBlueprint.Lib.N21_1PartsKernel
import IGBlueprint.Lib.N21_1DiskKilledKernel

/-!
# The joint law of path and field is Borel in all parameters: live words

The argument of `N21_1Parts.exists_disk_kernel` with the three numbers `(q, b, C)` as parameters.
The readings for `(q, b, C)` are affine in those for `(1, 0, 0)` and `(1, 1, 0)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.RepDisk

open IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N21_1Parts
open IGBlueprint.Lib.N21_1KernelBorel

/-- A word with the three numbers `(q, b, C)`. -/
abbrev Par := CircleWord × (ℝ × ℝ × ℝ)

/-- The parameters with positive variance and an ordered live word. -/
def livePar : Set Par := {x | 0 < x.2.1 ∧ live x.1}

theorem measurableSet_livePar : MeasurableSet livePar :=
  (measurableSet_lt measurable_const measurable_snd.fst).inter (measurable_fst measurableSet_live)

/-- The radial law at a parameter. -/
def radialPar (x : Par) : Measure Radial := radial x.2.1 (x.2.2.1/Real.sqrt x.2.1) x.1

theorem measurable_radialPar :
    Measurable fun x : Par => if x ∈ livePar then radialPar x else 0 := by
  have h : Measurable fun x : Par => (x.1, (x.2.1, x.2.2.1/Real.sqrt x.2.1)) :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk
      (measurable_snd.snd.fst.div (Real.continuous_sqrt.measurable.comp measurable_snd.fst)))
  exact measurable_radial.comp h

theorem sumRead_affine (q b : ℝ) (φ : DiskTest) (n : ℕ) (p : CircleWord × Radial) :
    sumRead q b φ n p = (Real.sqrt q)⁻¹ * sumRead 1 0 φ n p +
      b * (sumRead 1 1 φ n p - sumRead 1 0 φ n p) := by
  have hi (y : CircleWord × (RadialCode × ℝ≥0)) : wordInnovation q b y =
      (Real.sqrt q)⁻¹ * wordInnovation 1 0 y + b * (wordInnovation 1 1 y - wordInnovation 1 0 y) := by
    unfold wordInnovation Radial.innovation
    rw [Real.sqrt_one]; ring
  unfold sumRead sumReadCode predictableSum
  simp only [hi]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem measurable_sumPar (φ : DiskTest) (n : ℕ) :
    Measurable fun p : Par × Radial => sumRead p.1.2.1 p.1.2.2.1 φ n (p.1.1, p.2) := by
  have hp : Measurable fun p : Par × Radial => (p.1.1, p.2) := measurable_fst.fst.prodMk measurable_snd
  have h0 := (measurable_sumRead 1 0 φ n).comp hp
  have h1 := (measurable_sumRead 1 1 φ n).comp hp
  rw [funext fun p : Par × Radial => sumRead_affine p.1.2.1 p.1.2.2.1 φ n (p.1.1, p.2)]
  exact ((Real.continuous_sqrt.measurable.comp measurable_fst.snd.fst).inv.mul h0).add
    (measurable_fst.snd.snd.fst.mul (h1.sub h0))

theorem harmonic_affine (a : CircleWord) (q C : ℝ) (z : ℂ) :
    a.harmonic q C z = C + (Real.sqrt q)⁻¹ * a.harmonic 1 0 z := by
  unfold CircleWord.harmonic
  have h : ∑ i, a.ρ i/Real.sqrt q * (1-z*cis (-a.v i)).arg =
      (Real.sqrt q)⁻¹ * ∑ i, a.ρ i/Real.sqrt 1 * (1-z*cis (-a.v i)).arg := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.sqrt_one]; ring
  rw [h, Real.sqrt_one]; ring

theorem measurable_harmonicPar :
    Measurable fun p : Par × ℂ => p.1.1.harmonic p.1.2.1 p.1.2.2.2 p.2 := by
  have hp : Measurable fun p : Par × ℂ => (p.1.1, p.2) := measurable_fst.fst.prodMk measurable_snd
  have h := (measurable_wordHarmonic 1 0).comp hp
  have hC : Measurable fun p : Par × ℂ => p.1.2.2.2 := measurable_fst.snd.snd.snd
  have hq : Measurable fun p : Par × ℂ => p.1.2.1 := measurable_fst.snd.fst
  have hs : Measurable fun p : Par × ℂ => (Real.sqrt p.1.2.1)⁻¹ :=
    (Real.continuous_sqrt.measurable.comp hq).inv
  have e : (fun p : Par × ℂ => p.1.1.harmonic p.1.2.1 p.1.2.2.2 p.2) = fun p =>
      p.1.2.2.2 + (Real.sqrt p.1.2.1)⁻¹ * p.1.1.harmonic 1 0 p.2 :=
    funext fun p => harmonic_affine p.1.1 p.1.2.1 p.1.2.2.2 p.2
  rw [e]
  exact hC.add (hs.mul h)

theorem measurable_againstPar (φ : DiskTest) :
    Measurable fun x : Par => against (x.1.harmonic x.2.1 x.2.2.2) φ :=
  (measurable_harmonicPar.mul
    (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

/-- The terminal stochastic integral, jointly Borel in the parameter and the path. -/
theorem exists_readPar (φ : DiskTest) : ∃ J : Par × Radial → ℝ, Measurable J ∧
    ∀ x ∈ livePar, TerminalRead x.2.1 x.2.2.1 x.1 φ (fun r => J (x,r)) := by
  let K₁ (x : Par) : Measure Radial := if x ∈ livePar then radialPar x else Measure.dirac default
  have hK₁ : Measurable K₁ := by
    have e : K₁ = fun x => if x ∈ livePar then (if x ∈ livePar then radialPar x else 0)
        else Measure.dirac default := by
      funext x; by_cases hx : x ∈ livePar <;> simp [K₁, hx]
    rw [e]
    exact Measurable.ite measurableSet_livePar measurable_radialPar measurable_const
  let κ : Kernel Par Radial := ⟨K₁, hK₁⟩
  have hκ (x : Par) (hx : x ∈ livePar) : κ x = radialPar x := ite_eq_left hx
  have : IsMarkovKernel κ := ⟨fun x => by
    by_cases hx : x ∈ livePar
    · rw [hκ x hx]; exact isProbabilityMeasure_radial hx.1 hx.2.1
    · change IsProbabilityMeasure (K₁ x)
      simp only [K₁, ite_eq_right hx]
      infer_instance⟩
  obtain ⟨J, hJ, hJl⟩ := exists_kernel_limit κ (measurable_sumPar φ)
  refine ⟨J, hJ, fun x hx => ⟨hJ.comp measurable_prodMk_left, ?_⟩⟩
  have hc : ∀ᵐ r ∂κ x, r ∈ IGBlueprint.Lib.RadTransfer.Cont := by
    rw [hκ x hx]; exact (ae_cont_termRead hx.1 hx.2.1 φ).mono fun _ h => h.1
  have he (n : ℕ) : (fun r => sumRead x.2.1 x.2.2.1 φ n (x.1,r)) =ᵐ[κ x]
      radSum x.2.1 x.2.2.1 x.1 Radial.life φ n :=
    hc.mono fun r hr => sumRead_eq _ _ φ n _ hr
  obtain ⟨P, hP⟩ := exists_diskTerminal (b := x.2.2.1) (C := 0) hx.1 hx.2.1 hx.2.2
  obtain ⟨I, hI, -⟩ := hP.2 φ
  have h := hJl x ⟨I, by
    have hI' : TendstoInMeasure (κ x) (radSum x.2.1 x.2.2.1 x.1 Radial.life φ) atTop I := by
      rw [hκ x hx]; exact hI.2
    exact hI'.congr_left fun n => (he n).symm⟩
  have h' : TendstoInMeasure (κ x) (radSum x.2.1 x.2.2.1 x.1 Radial.life φ) atTop
      (fun r => J (x,r)) := h.congr_left he
  rwa [hκ x hx] at h'

/-- The conditional character at a parameter, bounded by one everywhere. -/
def charPar (φ : DiskTest) (J : Par × Radial → ℝ) (p : Par × Radial) : ℂ :=
  charGaussian (against (p.1.1.harmonic p.1.2.1 p.1.2.2.2) φ - J p) (max (termRead φ p.2) 0)

theorem measurable_charPar (φ : DiskTest) {J : Par × Radial → ℝ} (hJ : Measurable J) :
    Measurable (charPar φ J) := by
  have hc : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
  exact hc.measurable.comp ((((measurable_againstPar φ).comp measurable_fst).sub hJ).prodMk
    (((measurable_termRead φ).comp measurable_snd).max measurable_const))

/-- The joint law with the terminal characters, chosen at each live parameter. -/
theorem exists_diskPar : ∃ L : Par → Measure DiskPair, Measurable L ∧
    ∀ x ∈ livePar, DiskTerminal x.2.1 x.2.2.1 x.2.2.2 x.1 (L x) := by
  have hex (x : livePar) : ∃ P, DiskTerminal x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.1.1 P :=
    exists_diskTerminal x.2.1 x.2.2.1 x.2.2.2
  choose L hL using hex
  let κ : Kernel livePar Radial := ⟨fun x => if (x : Par) ∈ livePar then radialPar x else 0,
    measurable_radialPar.comp measurable_subtype_coe⟩
  have hκ (x : livePar) : κ x = radialPar x := ite_eq_left x.2
  have : IsMarkovKernel κ := ⟨fun x => by rw [hκ x]; exact isProbabilityMeasure_radial x.2.1 x.2.2.1⟩
  have hLp (x : livePar) : IsProbabilityMeasure (L x) := (hL x).isProbabilityMeasure x.2.1 x.2.2.1
  have hfst (x : livePar) (A : Set Radial) (hA : MeasurableSet A) : L x (Prod.fst ⁻¹' A) = κ x A := by
    rw [← Measure.map_apply measurable_fst hA, (hL x).1, hκ x]; rfl
  let G (A : Set Radial) (y : DiskPair) : DiskField := if y.1 ∈ A then y.2 else 0
  have hG (A : Set Radial) (hA : MeasurableSet A) : Measurable (G A) :=
    Measurable.ite (measurable_fst hA) measurable_snd measurable_const
  have hGm (A : Set Radial) (hA : MeasurableSet A) : Measurable fun x : livePar => (L x).map (G A) := by
    refine measurable_fieldLaw
      (fun x => (Measure.isProbabilityMeasure_map_iff (hG A hA).aemeasurable).2 (hLp x)) fun φ => ?_
    obtain ⟨J, hJ, hJr⟩ := exists_readPar φ
    have hs : StronglyMeasurable fun p : livePar × Radial =>
        A.indicator (fun r => charPar φ J (p.1,r)) p.2 := by
      have h0 : Measurable fun p : livePar × Radial => charPar φ J (p.1,p.2) :=
        (measurable_charPar φ hJ).comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
      exact (h0.indicator (measurable_snd hA)).stronglyMeasurable
    have h1 := (hs.integral_kernel_prod_right' (κ := κ)).measurable
    have h2 : Measurable fun x : livePar => (((κ x) Aᶜ).toReal : ℂ) :=
      Complex.measurable_ofReal.comp (ENNReal.measurable_toReal.comp (κ.measurable_coe hA.compl))
    have he : (fun x : livePar => ∫ g, cis (g φ) ∂(L x).map (G A)) = fun x : livePar =>
        (∫ r, A.indicator (fun r => charPar φ J (x,r)) r ∂κ x) + (((κ x) Aᶜ).toReal : ℂ) := by
      funext x
      have := hLp x
      rw [integral_map (hG A hA).aemeasurable (measurable_cis_apply φ).aestronglyMeasurable]
      have hm : Measurable fun y : DiskPair => cis (G A y φ) := (measurable_cis_apply φ).comp (hG A hA)
      have hi : Integrable (fun y : DiskPair => cis (G A y φ)) (L x) :=
        (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun y => (norm_cis _).le)
      rw [← integral_add_compl (measurable_fst hA) hi]
      congr 1
      · obtain ⟨J₀, hJ₀, e₀⟩ := (hL x).2 φ
        have hJJ := tendstoInMeasure_ae_unique hJ₀.2 (hJr x x.2).2
        rw [integral_indicator hA, hκ x]
        refine Eq.trans ?_ ((e₀ A hA).trans ?_)
        · refine setIntegral_congr_fun (measurable_fst hA) fun y hy => ?_
          have hy' : y.1 ∈ A := hy
          simp only [G, ite_eq_left hy']
        · refine integral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [hJJ, ae_cont_termRead (μ := x.1.2.2.1/Real.sqrt x.1.2.1) x.2.1 x.2.2.1 φ]
            with r hr hc
          unfold charPar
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
  have hLE : Measurable fun x : livePar => L x := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_prod.symm
      isPiSystem_prod ?_
    rintro _ ⟨A, hA, B, hB, rfl⟩
    have hA : MeasurableSet A := hA
    have hB : MeasurableSet B := hB
    have he : (fun x : livePar => L x (A ×ˢ B)) = fun x : livePar =>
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
  refine ⟨fun x => if h : x ∈ livePar then L ⟨x, h⟩ else 0,
    Measurable.dite hLE measurable_const measurableSet_livePar, fun x hx => ?_⟩
  simpa only [dite_eq_left hx] using hL ⟨x, hx⟩

end IGBlueprint.Lib.RepDisk
