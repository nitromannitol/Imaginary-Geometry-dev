import MoT.S04B3BE
import MoT.S04B3BF
import MoT.S04B2
import MoT.S04B4E

/-!
# B3b, part G: the excursion law seen from a first hit

`exc_law`: under `excLaw`, restricted to the excursions which reach `r = e^{γl/2}`, the path from the first hit of `r` on has the law
`exp (-2cl/v)` times the law of the killed Bessel path from `r`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B3B

open S04B1 S04B2 S04B4 Anc

/-- The law on `ℝ≥0 → ℝ` gives the law on `C(ℝ≥0, ℝ)`. -/
theorem map_toC_of {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {ν : Measure Ω'} {X : Ω → ℝ≥0 → ℝ} {Y : Ω' → ℝ≥0 → ℝ}
    (m1 : AEMeasurable X P) (m2 : AEMeasurable Y ν) (c1 : ∀ᵐ ω ∂P, Continuous (X ω)) (c2 : ∀ᵐ ω ∂ν, Continuous (Y ω)) (h : P.map X = ν.map Y) :
    P.map (fun ω => Lev.toC (X ω)) = ν.map fun ω => Lev.toC (Y ω) := by
  have hp : Measurable fun f : ℝ≥0 → ℝ => ((0 : ℝ≥0), f) := measurable_prodMk_left
  have t1 : AEMeasurable (fun ω => Lev.toC (X ω)) P := aemeasurable_toC' (X := fun t ω => X ω t) m1 c1
  have t2 : AEMeasurable (fun ω => Lev.toC (Y ω)) ν := aemeasurable_toC' (X := fun t ω => Y ω t) m2 c2
  have h' := map_toC_congr (X := fun t ω => X ω t) (Y := fun t ω => Y ω t) (S := fun _ : Ω => 0) (T := fun _ : Ω' => 0) (hp.comp_aemeasurable m1)
    (hp.comp_aemeasurable m2) c1 c2 (by
      have h1 := AEMeasurable.map_map_of_aemeasurable (hp.aemeasurable (μ := P.map X)) m1
      have h2 := AEMeasurable.map_map_of_aemeasurable (hp.aemeasurable (μ := ν.map Y)) m2
      rw [h] at h1
      exact h1.symm.trans h2)
  have h3 := congrArg (Measure.map Prod.snd) h'
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (aemeasurable_const.prodMk t1),
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (aemeasurable_const.prodMk t2)] at h3
  exact h3

variable {γ v c l r : ℝ}

/-- The law of the path after the first hit of `l`. -/
theorem map_dn (hv : 0 < v) (hc : 0 < c) (l : ℝ) : ((excM v c).restrict {q | l ≤ q.2}).map (dn v c l) =
    ENNReal.ofReal (Real.exp (-(2 * c * l / v))) • wiener.map (downPath v c l) := by
  have h1 : (fun b => toR (firstDown v c l b)) =ᵐ[twoSided] fun b => two l (fd v c b) := by
    filter_upwards [ae_twoSided hv hc] with b hb using toR_firstDown l hb.1 hb.2.2.1
  have m1 : AEMeasurable (fun b => toR (firstDown v c l b)) twoSided :=
    ((continuous_two l).measurable.comp (mp_fd v c).measurable).aemeasurable.congr h1.symm
  have mneg : MeasurePreserving (fun b : TwoSided => -b.1) twoSided wiener := by
    have h := mp_neg
    rw [← S04L1.wiener_eq] at h
    exact h.comp measurePreserving_fst₁
  have h2 : (fun b => hf (toR (firstDown v c l b))) =ᵐ[twoSided] fun b => downPath v c l (-b.1) := by
    filter_upwards [ae_twoSided hv hc] with b hb
    rw [toR_firstDown l hb.1 hb.2.2.1]
    ext t
    show l - S04L1.lin v c 0 (-b.1) (t : ℝ).toNNReal - cp v c b.2.1 (-(t : ℝ)).toNNReal = l - S04L1.lin v c 0 (-b.1) t
    rw [Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.2 t.coe_nonneg), hb.2.2.1, sub_zero]
  have e1 : dn v c l = hf ∘ ch v c l := rfl
  rw [e1, ← Measure.map_map measurable_hf (measurable_ch v c l), map_ch hv hc, Measure.map_smul (hf := measurable_hf.aemeasurable),
    AEMeasurable.map_map_of_aemeasurable measurable_hf.aemeasurable m1]
  congr 1
  rw [← mneg.map_eq, Measure.map_map (measurable_downPath v c l) mneg.measurable]
  exact Measure.map_congr h2

/-- **`excLaw` seen from the first hit of `r = e^{γl/2}`.** -/
theorem exc_law (hγ : 0 < γ) (hv : 0 < v) (hc : 0 < c) (hr : Real.exp (γ / 2 * l) = r) :
    ((Sk04.excLaw γ v c).restrict (Prod.fst ⁻¹' Hit r)).map (fun q => sh1 r q.1) = ENNReal.ofReal (Real.exp (-(2 * c * l / v))) • killed γ v c l ∧
      Sk04.excLaw γ v c (Prod.fst ⁻¹' Hit r) = ENNReal.ofReal (Real.exp (-(2 * c * l / v))) := by
  have hE := aemeasurable_EC hγ hv hc
  have hH := ae_hit hγ hv hc hr
  have hS : MeasurableSet (Prod.fst ⁻¹' Hit r : Set (HalfPath × ℝ≥0)) := measurable_fst (measurableSet_hit r)
  have hg : Measurable fun q : HalfPath × ℝ≥0 => sh1 r q.1 := (measurable_sh1 r).comp measurable_fst
  have hlaw : Sk04.excLaw γ v c = (excM v c).map (EC γ v c) := rfl
  have hset : (EC γ v c ⁻¹' (Prod.fst ⁻¹' Hit r) : Set (TwoSided × ℝ)) =ᵐ[excM v c] {q | l ≤ q.2} := by
    filter_upwards [hH] with q hq using propext hq.1
  set ρ := ENNReal.ofReal (Real.exp (-(2 * c * l / v)))
  set M := (excM v c).restrict {q | l ≤ q.2} with hM
  have hML : MeasurableSet {q : TwoSided × ℝ | l ≤ q.2} := measurable_snd measurableSet_Ici
  have hH' : ∀ᵐ q ∂M, (∀ u, sh1 r (EC γ v c q).1 u = inClock γ v (Ici 0) (ext (dn v c l q)) u) ∧
      Continuous (inClock γ v (Ici 0) (ext (dn v c l q))) :=
    (ae_restrict_iff' hML).2 (hH.mono fun q hq => hq.2)
  constructor
  · rw [hlaw, Measure.restrict_map_of_aemeasurable hE hS, Measure.restrict_congr_set hset,
      AEMeasurable.map_map_of_aemeasurable hg.aemeasurable (hE.mono_measure Measure.restrict_le_self)]
    let Φ : HalfPath → ℝ≥0 → ℝ := fun z => (read γ v z).2
    have hΦ : Measurable Φ := measurable_snd.comp (measurable_read hγ hv)
    have e1 : ((fun q : HalfPath × ℝ≥0 => sh1 r q.1) ∘ EC γ v c) =ᵐ[M] fun q => Lev.toC (Φ (dn v c l q)) := by
      filter_upwards [hH'] with q hq
      ext u
      exact (hq.1 u).trans (S04L2.toC_apply hq.2 u).symm
    rw [Measure.map_congr e1, killed, ← Measure.map_smul (hf := aemeasurable_killed hγ hv hc)]
    obtain ⟨β, -, -, -, h4⟩ := exists_down' (l := l) hγ hv hc hr
    have h4' : ∀ᵐ p ∂wiener.prod wiener, Continuous (rd γ v c l p.1) := h4.mono fun _ h => h.1
    have mr : Measurable fun p : HalfPath × HalfPath => rd γ v c l p.1 := (measurable_rd hγ hv).comp measurable_fst
    have md : Measurable fun q => Φ (dn v c l q) := hΦ.comp (measurable_dn v c l)
    refine map_toC_of md.aemeasurable mr.aemeasurable (hH'.mono fun _ h => h.2) (Measure.ae_smul_measure h4' ρ) ?_
    have e2 : (fun q => Φ (dn v c l q)) = Φ ∘ dn v c l := rfl
    have e3 : (fun p : HalfPath × HalfPath => rd γ v c l p.1) = (Φ ∘ downPath v c l) ∘ Prod.fst := rfl
    rw [e2, ← Measure.map_map hΦ (measurable_dn v c l), hM, map_dn hv hc, Measure.map_smul (hf := hΦ.aemeasurable),
      Measure.map_smul (hf := mr.aemeasurable), e3,
      ← Measure.map_map (hΦ.comp (measurable_downPath v c l)) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_map hΦ (measurable_downPath v c l)]
  · rw [hlaw, Measure.map_apply_of_aemeasurable hE hS, measure_congr hset, excM]
    have e4 : {q : TwoSided × ℝ | l ≤ q.2} = univ ×ˢ Ici l := by ext q; simp
    rw [e4, Measure.prod_prod, measure_univ, one_mul, mass_ge hv hc]

/-- Almost every pair of `excLaw` is a limit of what is seen from small levels. -/
theorem exc_D (hγ : 0 < γ) (hv : 0 < v) (hc : 0 < c) : ∀ᵐ q ∂Sk04.excLaw γ v c, q ∈ D := by
  have hE := aemeasurable_EC hγ hv hc
  have hlaw : Sk04.excLaw γ v c = (excM v c).map (EC γ v c) := rfl
  rw [hlaw, ae_map_iff (p := fun q => q ∈ D) hE measurableSet_D]
  exact (ae_exc hγ hv hc).mono fun q hq => (hq.good hγ hv).mem_D

end MoT.S04B3B
