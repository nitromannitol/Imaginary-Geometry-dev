import IGBlueprint.Lib.N21_1DiskUniform
import IGBlueprint.Lib.N21_1DiskPredRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The scalar stochastic mean admits one jointly Borel reading from
the radial path and time. It has continuous paths on a single full
measure event, and agrees with the integral limit at every augmented finite
stopping time, clipped to the lifetime. -/
theorem exists_diskUniformRead (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) (φ : DiskTest) :
    ∃ J : Radial × ℝ≥0 → ℝ,Measurable J ∧
      (∀ᵐ ω ∂P,Continuous fun t => J (X ω,t)) ∧
      (∀ t : ℝ≥0,∃ j : Ω → ℝ,Measurable[filt F P t] j ∧ (fun ω => J (X ω,t))=ᵐ[P] j) ∧
      ∀ (T : Ω → ℝ≥0),IsStoppingTime (filt F P) (fun ω => (T ω:WithTop ℝ≥0)) →
        TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (T ω:ℝ≥0∞) (X ω).life))
          (diskIntegrand a.data.length X φ)) atTop (fun ω => J (X ω,T ω)) := by
  letI : IsProbabilityMeasure P := hs.1
  let τ : Ω → ℝ≥0∞ := fun ω => (X ω).life
  let g := diskIntegrand a.data.length X φ
  have hτ : IsStoppingTime (filt F P) τ := fun t => Ito.le_usualAugmentation F P t _ (isStoppingTime_radial_life hs.2.2.2.1 t)
  have hg := isIntegrand_radial hq ha hs hLaw hc φ
  have hX := isSqMart_radial_stopped hs hBc hτ
  let S := diskPredProcess B τ g
  let Y (n : ℕ) := predSum (stoppedProcess B τ) g n
  let T (n : ℕ) := gridT n ((n+1)^2)
  obtain ⟨f,hf,hlim⟩ := exists_uniform_martingale_subseq S Y T
    (fun n => martingale_diskPredProcess hX.mart hBc hg n)
    (fun n t ht => diskPredProcess_terminal B τ g n ht)
    (fun n => hX.memLp_elemSum (hg.adapted n) (hg.abs_coef_le n))
    (hX.tendsto_integral_sq_predSum_sub hτ.measurable' hg)
  let A (n : ℕ) (p : Radial × ℝ≥0) := diskPredReadAt a q b φ (f n) (encodeRadial p.1,min (p.2:ℝ≥0∞) p.1.life)
  let J (p : Radial × ℝ≥0) := limUnder atTop fun n => A n p
  have hA (n : ℕ) : Measurable (A n) := (measurable_diskPredReadAt a q b φ (f n)).comp
    ((measurable_encodeRadial.comp measurable_fst).prodMk ((measurable_coe_nnreal_ennreal.comp measurable_snd).min
      (IGBlueprint.Lib.OneUnique.measurable_life.comp measurable_fst)))
  have hJ : Measurable J := (StronglyMeasurable.limUnder (l := atTop) fun n => (hA n).stronglyMeasurable).measurable
  have hgood := ae_of_ae_map hs.2.1.aemeasurable (hLaw.symm ▸ ae_radialValidityEvent hq ha)
  have hEq : ∀ᵐ ω ∂P,∀ n t,A n (X ω,t)=S (f n) t ω := by
    filter_upwards [hs.2.2.2.2,hgood] with ω hsol hg n t
    let U (r : Radial) := min (t:ℝ≥0∞) r.life
    have h := radial_predictableSum_eq (G := univ) (mem_univ ω) (hc ω).1 hg hq hsol (U ∘ X) (min_le_right _ _) φ (f n)
    have he : WholeField.noiseOn B univ=B := by funext t ω; simp [WholeField.noiseOn]
    rw [he] at h
    have hr := diskPredRead_encode a q b U φ (f n) (hc ω)
    change A n (X ω,t)=_ at ⊢
    have hA' : A n (X ω,t)=diskPredRead a q b U φ (f n) (encodeRadial (X ω)) := by
      unfold A diskPredRead
      rw [decodeRadial_encode (hc ω)]
    rw [hA',hr]
    exact h
  have hAll : ∀ᵐ ω ∂P, (Continuous fun t => J (X ω,t)) ∧
      ∀ t,Tendsto (fun n => S (f n) t ω) atTop (𝓝 (J (X ω,t))) := by
    filter_upwards [hlim,hEq] with ω hw he
    have ht : (fun t => J (X ω,t))=fun t => limUnder atTop fun n => S (f n) t ω := by
      funext t
      simp only [J,he]
    refine ⟨ht.symm ▸ hw.1,fun t => ?_⟩
    rw [congrFun ht t]
    exact hw.2.tendsto_at t
  refine ⟨J,hJ,hAll.mono fun ω hω => hω.1,?_,fun U hU => ?_⟩
  · intro t
    let j (ω : Ω) := limUnder atTop fun n => S (f n) t ω
    have hSm (n : ℕ) : StronglyMeasurable[filt F P t] (S (f n) t) := (martingale_diskPredProcess hX.mart hBc hg (f n)).1.stronglyAdapted t
    have hj : Measurable[filt F P t] j := by
      letI : MeasurableSpace Ω := filt F P t
      exact (StronglyMeasurable.limUnder (l := atTop) hSm).measurable
    refine ⟨j,hj,?_⟩
    filter_upwards [hAll] with ω hw
    exact (hw.2 t).limUnder_eq.symm
  have hU' := hU.min hτ
  obtain ⟨I,hI,_,hconv⟩ := exists_radial_predSum_limit hq ha hs hLaw hc hBc hU' φ
  have hUm : Measurable U := by
    have hh := hU.measurable'
    exact measurable_coe_nnreal_ennreal_iff.1 hh
  have hJm : Measurable (fun ω => J (X ω,U ω)) := hJ.comp (hs.2.1.prodMk hUm)
  have hsub : TendstoInMeasure P (fun n ω => S (f n) (U ω) ω) atTop (fun ω => J (X ω,U ω)) := by
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      exact ((isSqMart_radial_stopped hs hBc hU').memLp_elemSum (hg.adapted (f n)) (hg.abs_coef_le (f n))).1
    · exact hAll.mono fun ω hw => hw.2 (U ω)
  have hsub' := hconv.comp hf.tendsto_atTop
  have hE := tendstoInMeasure_ae_unique hsub' hsub
  exact hconv.congr_right hE

end IGBlueprint.Lib.N21_1Pair
