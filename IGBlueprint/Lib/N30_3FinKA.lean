import IGBlueprint.Lib.N30_3FinLapR
import IGBlueprint.Lib.N30_3FinShAll

/-!
# Node 30.3: the kernel exists

`kern_all`: the statement `KernAll`, from `ExtBack`, `HitRead` and `GreenDist`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2FinG
  LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB QuantumZipper.K3 LQGMetric.MarkovGerm
  LQGMetric.MarkovAsm LQGMetric.MarkovExt

/-! ### Green forms -/

theorem extC_line {U : Window} (φ ψ : Test U) (s : ℝ) :
    extC U (φ + s • ψ) = extC U φ + s • extC U ψ := by
  ext z
  have h : ∀ χ : Test U, extC U χ z = χ z := fun χ => congrFun (coe_extC χ) z
  show extC U (φ + s • ψ) z = extC U φ z + s * extC U ψ z
  rw [h, h, h]; rfl

theorem green_line {U A : Window} (hA : ZBAdmissible A) (φ ψ : Test U) (s : ℝ) :
    greenCov (points A) (φ + s • ψ : Test U) (φ + s • ψ : Test U) = greenCov (points A) φ φ +
      2 * s * greenCov (points A) ψ φ + s ^ 2 * greenCov (points A) ψ ψ := by
  rw [green_ext hA, green_ext hA, green_ext hA, green_ext hA, extC_line, rv_add hA, rv_smul hA,
    inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_comm (rv A (extC U φ)) (rv A (extC U ψ))]
  ring

theorem green_scale {U A : Window} (hA : ZBAdmissible A) (ψ : Test U) (s : ℝ) :
    greenCov (points A) (s • ψ : Test U) (s • ψ : Test U) = s ^ 2 * greenCov (points A) ψ ψ :=
  N30_3FinGl.cov_smul hA ψ s

variable {n m m' : ℕ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {d : Survey n}

/-- The constant of the density. -/
def cst (d : Survey n) (v : zsSub (d.b.U : Set ℂ)) (t : ℝ) : ℝ :=
  -(t * ∫ z, d.b.m z * cmTestOn v z) - t ^ 2 * energy (points d.b.U) v.1 / 2

theorem mass_cm {U : Window} (v : zsSub (U : Set ℂ)) : ∫ z, cmTestOn v z = 0 := by
  have h := mass_lap v
  rw [← h]
  rfl

omit mΩ in
theorem dens_field (r : SurveyRun d m Ω) (v : zsSub (d.b.U : Set ℂ)) (t : ℝ) (x : Ω) :
    ENNReal.ofReal (N26_1Fin.dens d.b.m v t (r.h x)) = ex (t * r.field x (cmTestOn v) + cst d v t) := by
  have h : r.field x (cmTestOn v) = r.h x (cmTestOn v) := by
    show shift (r.h x) _ (cmTestOn v) = _
    rw [N25_2Pin.shift_apply, show mass (cmTestOn v) = 0 from mass_cm v]; ring
  rw [h]; rfl

omit mΩ in
/-- The exponent through the variance read from the record. -/
theorem expo_eq (r' : SurveyRun d m' Ω) {x : Ω} {A : Window}
    (hG : ∀ φ ψ : Test d.b.U, greenCov (points d.b.U \ hole r' x) φ ψ = greenCov (points A) φ ψ)
    (v : zsSub (d.b.U : Set ℂ)) (t : ℝ) (M : Fld d.b.U) :
    expo d r' x v t M = t * M (cmTestOn v) + cst d v t +
      t ^ 2 * greenCov (points A) (cmTestOn v) (cmTestOn v) / 2 := by
  have h : plateQ d.b.U (hole r' x) v.1 =
      energy (points d.b.U) v.1 - greenCov (points A) (cmTestOn v) (cmTestOn v) := by
    rw [← hG, N26_1Fin.coe_cmTestOn]; rfl
  unfold expo cst
  rw [h]; ring

omit mΩ in
/-- The change of the integers of a prolongation. -/
theorem chg_ext {r : SurveyRun d m Ω} {r' : SurveyRun d m' Ω} {ι : Fin m → Fin m'} {x : Ω}
    (h : ∀ i, r'.s x (ι i) = r.s x i) (v : ℂ → ℝ) (i : Fin m) : chg r' v x (ι i) = chg r v x i := by
  unfold chg SurveyRun.active
  rw [h i]

/-- The translation identity for the record of `r'`, the integers of `r` and the field. -/
theorem shift_ext (hB : ExtBack) (r : SurveyRun d m Ω) (r' : SurveyRun d m' Ω)
    (hs : d.samples P r.h r.γ) (hpos : ∀ᵐ x ∂P, x ∈ r.positive) (hE : Ext P r r')
    (v : zsSub (d.b.U : Set ℂ)) (hz : ∀ l, d.z l ∈ Flat v.1) {a : Charges m} {H : Set (Reports n)}
    (hH : MeasurableSet H) (hHx : ∀ᵐ x ∂P, r'.Z x ∈ H ↔ x ∈ Hit r r' v.1 a) (χ : Test d.b.U)
    (F : Reports n → Charges m → ℝ≥0∞) (hF : ∀ k, Measurable fun z => F z k) :
    ∫⁻ x, H.indicator 1 (r'.Z x) * (F (r'.Z x) (r.J x) * ex (r'.field x χ)) ∂P =
      ∫⁻ x, H.indicator 1 (r'.Z x) * (ex (-d.p.r * r'.field x (cmTestOn v) + cst d v (-d.p.r)) *
        (F (r'.Z x) (r.J x + a) * ex (r'.field x χ + d.p.r * ∫ z, v.1 z * χ z))) ∂P := by
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  have hs' : d.samples P r'.h r'.γ := by rw [hE.h, hE.γ]; exact hs
  obtain ⟨hb, ⟨ι, hι⟩, -⟩ := hB P r r' hs hpos hE
  have hn : Nonempty (Fin n) := by
    obtain ⟨x, i, -⟩ := hpos.exists
    exact ⟨(r.s x i).label⟩
  obtain ⟨hGd, hS⟩ := shift_run N30_3FinSh.one_shift r' hs' hE.geo hE.cpt (hb.mono fun x hx => hx.1)
    v hz hn
  let F' : Reports n × (Fin m' → ℤ) × Fld d.b.U → ℝ≥0∞ := fun q =>
    H.indicator 1 q.1 * (F q.1 (fun i => q.2.1 (ι i)) * ex (q.2.2 χ))
  have hF2 : Measurable fun q : Reports n × Charges m => F q.1 q.2 :=
    measurable_from_prod_countable_left fun k => hF k
  have hF' : Measurable F' := by
    refine ((measurable_one.indicator hH).comp measurable_fst).mul (Measurable.mul ?_ ?_)
    · exact hF2.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun i =>
        (measurable_pi_apply (ι i)).comp (measurable_fst.comp measurable_snd)))
    · exact measurable_ex.comp ((N30_2Ker.measurable_eval_fld χ).comp
        (measurable_snd.comp measurable_snd))
  have key := hS hF'
  rw [← lintegral_indicator₀ hGd, ← lintegral_indicator₀ hGd] at key
  refine Eq.trans (lintegral_congr_ae ?_) (key.trans (lintegral_congr_ae ?_))
  · filter_upwards [hHx, hι] with x h1 h2
    have h3 : (fun i => r'.J x (ι i)) = r.J x := funext fun i => (h2 i).2
    by_cases hx : r'.Z x ∈ H
    · rw [indicator_of_mem (h1.1 hx).1]
      show _ = H.indicator 1 (r'.Z x) * (F (r'.Z x) (fun i => r'.J x (ι i)) * ex (r'.field x χ))
      rw [h3]
    · have h4 : (Gd r' v.1).indicator (fun x => F' (r'.Z x, r'.J x, r'.field x)) x = 0 := by
        by_cases hg : x ∈ Gd r' v.1
        · rw [indicator_of_mem hg]
          show H.indicator 1 (r'.Z x) * _ = 0
          rw [indicator_of_notMem hx, zero_mul]
        · exact indicator_of_notMem hg _
      rw [h4, indicator_of_notMem hx, zero_mul]
  · filter_upwards [hHx, hι] with x h1 h2
    have h3 : r'.Z x ∈ H → (fun i => r'.J x (ι i) + chg r' v.1 x (ι i)) = r.J x + a := fun hx =>
      funext fun i => by
        rw [(h2 i).2, chg_ext (fun i => (h2 i).1) v.1 i, (h1.1 hx).2]; rfl
    by_cases hx : r'.Z x ∈ H
    · rw [indicator_of_mem (h1.1 hx).1]
      show wgt d.b d.p.r v (r'.h x) * (H.indicator 1 (r'.Z x) *
        (F (r'.Z x) (fun i => r'.J x (ι i) + chg r' v.1 x (ι i)) *
          ex ((r'.field x + d.p.r • regular d.b.U v.1) χ))) = _
      have h5 : (r'.field x + d.p.r • regular d.b.U v.1) χ =
          r'.field x χ + d.p.r * ∫ z, v.1 z * χ z := by
        rw [fld_add_apply, fld_smul_apply, N26_1Fin.regular_zs v.2.1.continuous]
      rw [h3 hx, h5, show wgt d.b d.p.r v (r'.h x) = _ from dens_field r' v (-d.p.r) x]
      ring
    · have h4 : (Gd r' v.1).indicator (fun x => wgt d.b d.p.r v (r'.h x) * F' (r'.Z x,
          fun i => r'.J x i + chg r' v.1 x i, r'.field x + d.p.r • regular d.b.U v.1)) x = 0 := by
        by_cases hg : x ∈ Gd r' v.1
        · rw [indicator_of_mem hg]
          show _ * (H.indicator 1 (r'.Z x) * _) = 0
          rw [indicator_of_notMem hx, zero_mul, mul_zero]
        · exact indicator_of_notMem hg _
      rw [h4, indicator_of_notMem hx, zero_mul]

end IGBlueprint.Lib.N30_3Fin
