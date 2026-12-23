import IGBlueprint.Lib.N22_1FinPost
import IGBlueprint.Lib.N22_1FinCongr
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.RayFamilies

/-!
# Node 26.1: one more turn of the driver

Adding `n` whole turns to the driver of a ray keeps its trace, charts, exit times and coherence
(`geometricTo_addIndex`, `coherentTo_addIndex`, `passiveTo_addIndex`), adds `n` to its index
(`index_addIndex`), and adds `n r` to its mean off the trace (`mean_addIndex`). A grounded field
gains `n r u`, where `u` is the grounded plateau (`grounded_addIndex`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N26_1Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin QuantumZipper LQGMetric

theorem cis_add_turns (u : ℝ) (n : ℤ) : cis (u + n * fullTurn) = cis u := by
  unfold cis fullTurn
  push_cast
  rw [show ((u : ℂ) + n * (2 * π)) * Complex.I = u * Complex.I + n * (2 * π * Complex.I) by ring]
  exact Complex.exp_periodic.int_mul n _

theorem fracTurn_add_turns (u : ℝ) (n : ℤ) : fracTurn (u + n * fullTurn) = fracTurn u := by
  unfold fracTurn; rw [cis_add_turns]

variable (e : PlaneRay) (n : ℤ) (p : Seed)

theorem w_addIndex (t : ℝ) : (e.addIndex n).w t = e.w t := by
  show -fracTurn (e.U t + n * fullTurn) = -fracTurn (e.U t)
  rw [fracTurn_add_turns]

theorem inward_addIndex (s : ℝ) : (e.addIndex n).inward s = e.inward s := by
  have h : ∀ t : ℝ≥0, (e.addIndex n).w s - ((e.addIndex n).U (s + t) - (e.addIndex n).U s) =
      e.w s - (e.U (s + t) - e.U s) := fun t => by
    rw [w_addIndex]
    show e.w s - (e.U (s + t) + n * fullTurn - (e.U s + n * fullTurn)) = _
    ring
  unfold PlaneRay.inward
  simp only [h]
  rfl

theorem step_addIndex {s : ℝ} {t : ℝ≥0} (h : e.step s t) : (e.addIndex n).step s t := by
  unfold PlaneRay.step
  rw [inward_addIndex]
  exact h

theorem geometricTo_addIndex {T : ℝ} (h : e.geometricTo T) : (e.addIndex n).geometricTo T := by
  refine ⟨h.1, h.2.1.add continuousOn_const, h.2.2.1, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.2.2.2 s hs
  refine ⟨h1, ⟨h2.1, ?_⟩, ?_, fun t ht => step_addIndex e n (h4 t ht)⟩
  · rw [w_addIndex]; exact h2.2
  · rw [inward_addIndex]; exact h3

theorem oldPoint_addIndex {s t x y : ℝ} : (e.addIndex n).oldPoint s t x y ↔ e.oldPoint s t x y := by
  constructor
  · rintro ⟨g, h1, h2, h3⟩
    have hg : ∀ u, g u + n * fullTurn + e.U u = g u + (e.addIndex n).U u := fun u => by
      show _ = g u + (e.U u + n * fullTurn); ring
    refine ⟨fun u => g u + n * fullTurn, by rw [hg]; exact h1, by rw [hg]; exact h2,
      fun u hu => ?_⟩
    simp only [hg]
    exact ⟨(h3 u hu).1, (h3 u hu).2.add_const _⟩
  · rintro ⟨g, h1, h2, h3⟩
    have hg : ∀ u, g u - n * fullTurn + (e.addIndex n).U u = g u + e.U u := fun u => by
      show g u - n * fullTurn + (e.U u + n * fullTurn) = _; ring
    refine ⟨fun u => g u - n * fullTurn, by rw [hg]; exact h1, by rw [hg]; exact h2,
      fun u hu => ?_⟩
    simp only [hg]
    exact ⟨(h3 u hu).1, (h3 u hu).2.sub_const _⟩

theorem coherentTo_addIndex {T : ℝ} (h : e.coherentTo T) : (e.addIndex n).coherentTo T :=
  fun s t hst ht x y ho => h s t hst ht x y ((oldPoint_addIndex e n).1 ho)

theorem passiveTo_addIndex {T : ℝ} (h : e.passiveTo T) : (e.addIndex n).passiveTo T := by
  refine ⟨coherentTo_addIndex e n h.1, fun s t hst ht => ?_⟩
  have := h.2 s t hst ht
  simp only [oldPoint_addIndex]
  exact this

theorem index_addIndex (t : ℝ) : (e.addIndex n).index t = e.index t + n := by
  have h := turn_spec (e.U t)
  rw [index_eq, index_eq]
  refine (turn_eq_iff _ _).2 ?_
  show e.U t + n * fullTurn = fracTurn (e.U t + n * fullTurn) + _
  rw [fracTurn_add_turns]
  push_cast
  linarith

theorem unmarked_addIndex (t : ℝ) : (e.addIndex n).unmarked t = e.unmarked t := by
  funext s
  show (cis (e.U (min s t) + n * fullTurn), _) = (cis (e.U (min s t)), _)
  rw [cis_add_turns]
  rfl

theorem addIndex_neg_cancel : (e.addIndex n).addIndex (-n) = e := by
  cases e
  simp only [PlaneRay.addIndex, PlaneRay.mk.injEq, and_true]
  funext s; push_cast; ring

/-! ## The mean -/

theorem harmonic_reciprocal (w v ρ q C : ℝ) (z : ℂ) :
    (CircleWord.reciprocal w v ρ).harmonic q C z = C - (w + (ρ * v) / 2) / Real.sqrt q -
      2 / Real.sqrt q * (1 - z * cis (-w)).arg - ρ / Real.sqrt q * (1 - z * cis (-v)).arg := by
  have h : ∀ f : (CircleWord.reciprocal w v ρ).Idx → ℝ, ∑ i, f i = f ⟨0, Nat.one_pos⟩ :=
    fun f => Fin.sum_univ_one f
  unfold CircleWord.harmonic
  rw [h, h]
  rfl

theorem extMean_addIndex (hq : 0 < p.q) (s : ℝ) (z : ℂ) :
    (e.addIndex n).extMean p s z = e.extMean p s z + n * p.r := by
  have h : ((e.addIndex n).lifted p.ρ s).harmonic p.q p.C (e.jCoord s z) =
      (e.lifted p.ρ s).harmonic p.q p.C (e.jCoord s z) + n * p.r := by
    have hc : ∀ x : ℝ, cis (-(-(x + n * fullTurn))) = cis (- -x) := fun x => by
      rw [neg_neg, neg_neg, cis_add_turns]
    have hV : (e.addIndex n).V s = e.V s + n * fullTurn := by
      show e.U s + n * fullTurn + e.X s = e.U s + e.X s + n * fullTurn; ring
    unfold PlaneRay.lifted
    rw [harmonic_reciprocal, harmonic_reciprocal, hV,
      show (e.addIndex n).U s = e.U s + n * fullTurn from rfl, hc, hc]
    have hs : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    unfold Seed.r lam InteractingSLE.sleLambda fullTurn
    field_simp
    ring
  show ((e.addIndex n).lifted p.ρ s).harmonic p.q p.C (e.jCoord s z) + e.chartTerm p s z = _
  rw [h]
  unfold PlaneRay.extMean
  ring

theorem mean_addIndex (hq : 0 < p.q) {s : ℝ} (hb : e.hasBanks p s) {z : ℂ}
    (hz : z ∈ e.outside s) : (e.addIndex n).mean p s z = e.mean p s z + n * p.r := by
  by_cases hzs : z ∈ e.exterior s
  · have h1 : (e.addIndex n).mean p s z = (e.addIndex n).extMean p s z := ite_eq_left hzs
    have h2 : e.mean p s z = e.extMean p s z := ite_eq_left hzs
    rw [h1, h2, extMean_addIndex e n p hq]
  · have h1 : (e.addIndex n).mean p s z =
        limUnder (𝓝[<] (e.loss z)) (fun t => (e.addIndex n).extMean p t z) := ite_eq_right hzs
    rw [h1]
    refine Tendsto.limUnder_eq ?_
    simp only [extMean_addIndex e n p hq]
    exact (hb.2 z ⟨hz, hzs⟩).add_const _

theorem hasBanks_addIndex (hq : 0 < p.q) {s : ℝ} (hb : e.hasBanks p s)
    (ho : IsOpen (e.outside s)) : (e.addIndex n).hasBanks p s := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hz' : z ∈ e.outside s := hz
    refine (InnerProductSpace.harmonicAt_congr_nhds (f₁ := fun z => e.mean p s z + n * p.r)
      (eventually_of_mem (ho.mem_nhds hz') fun w hw => (mean_addIndex e n p hq hb hw).symm)).1 ?_
    exact (hb.1 z hz').add (InnerProductSpace.harmonicOnNhd_const (n * p.r) z (mem_univ z))
  · have hz' : z ∈ e.outside s \ e.exterior s := hz
    rw [mean_addIndex e n p hq hb hz'.1]
    simp only [extMean_addIndex e n p hq]
    exact (hb.2 z hz').add_const _

/-! ## The source -/

theorem contDiffAt_negLap {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (negLap f) z := by
  have h1 : ∀ v : ℂ, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (d2 f v) z := fun v => by
    have a : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => fderiv ℝ f w v) z :=
      (hf.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiffAt_const
    exact (a.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiffAt_const
  exact (((h1 1).add (h1 Complex.I)).neg).div_const _

theorem negLap_add_smul {f g : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (c : ℝ) : negLap (fun w => f w + c * g w) z = negLap f z + c * negLap g z := by
  have h1 : ∀ v : ℂ, d2 (fun w => f w + c * g w) v z = d2 f v z + c * d2 g v z := fun v => by
    have hf1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f w := by
      filter_upwards [hf.eventually (by simp)] with w hw using hw.differentiableAt (by simp)
    have hg1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ g w := by
      filter_upwards [hg.eventually (by simp)] with w hw using hw.differentiableAt (by simp)
    have e1 : (fun w => fderiv ℝ (fun w => f w + c * g w) w v) =ᶠ[𝓝 z]
        fun w => fderiv ℝ f w v + c * fderiv ℝ g w v := by
      filter_upwards [hf1, hg1] with w h1 h2
      rw [fderiv_fun_add h1 (h2.const_mul c), fderiv_const_mul h2]
      rfl
    have hf2 : DifferentiableAt ℝ (fun w => fderiv ℝ f w v) z :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const v)
    have hg2 : DifferentiableAt ℝ (fun w => fderiv ℝ g w v) z :=
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const v)
    unfold d2
    rw [e1.fderiv_eq, fderiv_fun_add hf2 (hg2.const_mul c), fderiv_const_mul hg2]
    rfl
  unfold negLap
  rw [h1, h1]
  ring

theorem negLap_harmonic {f : ℂ → ℝ} {z : ℂ} (h : InnerProductSpace.HarmonicAt f z) :
    negLap f z = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : ∀ v : ℂ, d2 f v z = iteratedFDeriv ℝ 2 f z ![v, v] := fun v => by
    rw [iteratedFDeriv_two_apply]
    unfold d2
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have h2 := h.2.eq_of_nhds
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at h2
  unfold negLap
  rw [h1, h1]
  have : iteratedFDeriv ℝ 2 f z ![1, 1] + iteratedFDeriv ℝ 2 f z ![Complex.I, Complex.I] = 0 := h2
  rw [this]
  simp

theorem integrable_mul_test {U : Window} {f : ℂ → ℝ} (φ : Test U)
    (hf : ∀ z ∈ tsupport φ, ContinuousAt f z) : Integrable fun z => f z * φ z := by
  have hc : Continuous fun z => f z * φ z := continuous_of_tsupport fun x hx =>
    (hf x (tsupport_mul_subset_right hx)).mul φ.continuous.continuousAt
  exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

section Source

variable {e p} {U : Window} {m : ℂ → ℝ} {s : ℝ} (hK : IsClosed (e.trace s))
  (hm : Harmonic (points U) m) (hb : Harmonic (e.outside s) (e.mean p s))
include hK hm hb

omit hK in
theorem contDiffAt_prod {ψ : ℂ → ℝ} (hψ : plateau (e.trace s) U ψ 1) {z : ℂ}
    (hz : z ∈ e.outside s) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ * (e.mean p s - m)) z := by
  by_cases hzU : z ∈ points U
  · exact hψ.1.contDiffAt.mul
      (((HarmonicAt.analyticAt (hb z hz)).contDiffAt).sub
        ((HarmonicAt.analyticAt (hm z hzU)).contDiffAt))
  · have h0 : ψ * (e.mean p s - m) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hzU (hψ.2.2.1 h)] with w hw
      show ψ w * _ = 0
      rw [hw]; exact zero_mul _
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- The source is a test function of the window. -/
theorem exists_source {ψ : ℂ → ℝ} (hψ : plateau (e.trace s) U ψ 1) :
    ∃ S : Test U, ∀ z, S z = e.sourceTerm p s m ψ z := by
  have ho : IsOpen (e.outside s) := hK.isOpen_compl
  obtain ⟨V, hV, hKV, hV1⟩ := hψ.2.2.2
  have hVU : V ⊆ points U := fun z hz => hψ.2.2.1 (subset_tsupport _ (by
    rw [Function.mem_support, hV1 hz]; exact one_ne_zero))
  have hz0 : ∀ z ∈ V, e.sourceTerm p s m ψ z = 0 := fun z hz => by
    unfold PlaneRay.sourceTerm
    by_cases hzo : z ∈ e.outside s
    · rw [indicator_of_mem hzo, neg_eq_zero]
      have h1 : ψ * (e.mean p s - m) =ᶠ[𝓝 z] e.mean p s - m := by
        filter_upwards [hV.mem_nhds hz] with w hw
        show ψ w * _ = _
        rw [hV1 hw, one_mul]
      rw [negLap_congr h1]
      exact negLap_harmonic ((hb z hzo).sub (hm z (hVU hz)))
    · exact indicator_of_notMem hzo _
  have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (e.sourceTerm p s m ψ) := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ V
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (eventually_of_mem (hV.mem_nhds hz) hz0)
    · have hzo : z ∈ e.outside s := fun h => hz (hKV h)
      refine (contDiffAt_negLap (contDiffAt_prod hm hb hψ hzo)).neg.congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds hzo] with w hw
      exact indicator_of_mem hw _
  have hsupp : tsupport (e.sourceTerm p s m ψ) ⊆ tsupport ψ := by
    refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _)
    by_contra h
    refine hz ?_
    unfold PlaneRay.sourceTerm
    by_cases hzo : z ∈ e.outside s
    · rw [indicator_of_mem hzo, neg_eq_zero]
      have h0 : ψ * (e.mean p s - m) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with w hw
        show ψ w * _ = 0
        rw [hw]; exact zero_mul _
      rw [negLap_congr h0]
      exact negLap_harmonic (InnerProductSpace.harmonicOnNhd_const (0 : ℝ) z (mem_univ z))
    · exact indicator_of_notMem hzo _
  exact ⟨⟨_, hsm, HasCompactSupport.intro hψ.2.1 fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hsupp h), hsupp.trans hψ.2.2.1⟩, fun _ => rfl⟩

/-- **A grounded field gains `n r u`.** -/
theorem grounded_addIndex (hq : 0 < p.q) (hU : ZBAdmissible U) (hUne : (U : Set ℂ).Nonempty)
    {g : ℂ → ℝ} (hg : plateau (e.trace s) U g 1) {M : Fld U} (hM : e.grounded p m s M) (n : ℤ) :
    (e.addIndex n).grounded p m s (M + (n * p.r) • plateU U (e.trace s) g) := by
  have ho : IsOpen (e.outside s) := hK.isOpen_compl
  refine ⟨hasBanks_addIndex e n p hq hM.1 ho, fun ψ hψ φ hφ => ?_⟩
  change plateau (e.trace s) U ψ 1 at hψ
  change tsupport φ ⊆ points U \ e.trace s at hφ
  have h1 := hM.2 ψ hψ φ hφ
  have h2 := plateU_off hU hUne hK hg hψ φ
  have hmean : ∀ z ∈ e.outside s, (e.addIndex n).mean p s z = e.mean p s z + n * p.r :=
    fun z hz => mean_addIndex e n p hq hM.1 hz
  obtain ⟨S, hS⟩ := exists_source hK hm hb hψ
  set Ψ : Test U := MarkovHarm.cmTestOn (⟨ψ, zs_plateau hψ⟩ : MarkovZB.zsSub (U : Set ℂ)) with hΨ
  have hΨz : (Ψ : ℂ → ℝ) = negLap ψ := coe_cmTestOn _
  -- the shifted source
  have h3 : (e.addIndex n).sourceTerm p s m ψ = (((-(n * p.r)) • Ψ + S : Test U) : ℂ → ℝ) := by
    funext z
    show _ = -(n * p.r) * Ψ z + S z
    rw [hΨz, hS]
    unfold PlaneRay.sourceTerm
    change (e.outside s).indicator _ z = _
    by_cases hz : z ∈ e.outside s
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have h4 : ψ * ((e.addIndex n).mean p s - m) =ᶠ[𝓝 z]
          fun w => (ψ * (e.mean p s - m)) w + (n * p.r) * ψ w := by
        filter_upwards [ho.mem_nhds hz] with w hw
        show ψ w * ((e.addIndex n).mean p s w - m w) = ψ w * (e.mean p s w - m w) + _
        rw [hmean w hw]; ring
      rw [negLap_congr h4, negLap_add_smul ((contDiffAt_prod hm hb hψ hz).of_le (by simp))
        (hψ.1.contDiffAt.of_le (by simp))]
      ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
      obtain ⟨V, hV, hKV, hV1⟩ := hψ.2.2.2
      have hzV : z ∈ V := hKV (not_not.1 hz)
      have h5 : ψ =ᶠ[𝓝 z] fun _ => 1 := eventually_of_mem (hV.mem_nhds hzV) hV1
      rw [negLap_congr h5, negLap_harmonic
        (InnerProductSpace.harmonicOnNhd_const (1 : ℝ) z (mem_univ z))]
      ring
  show M φ + (n * p.r) * plateU U (e.trace s) g φ = _
  change _ = against (m + ψ * ((e.addIndex n).mean p s - m)) φ +
    greenCov (points (sv U _ hK)) ((e.addIndex n).sourceTerm p s m ψ) φ
  have h6 : greenCov (points U \ e.trace s) (e.sourceTerm p s m ψ) φ =
      greenCov (points (sv U _ hK)) S φ := by
    rw [show (S : ℂ → ℝ) = e.sourceTerm p s m ψ from funext hS]; rfl
  rw [h3, greenCov_add_left hU (sv_le hK), greenCov_smul_left hU (sv_le hK), h1, h2, h6, ← hΨz]
  have h7 : against (m + ψ * ((e.addIndex n).mean p s - m)) φ =
      against (m + ψ * (e.mean p s - m)) φ + (n * p.r) * ∫ z, ψ z * φ z := by
    have i1 : Integrable fun z => (m + ψ * (e.mean p s - m)) z * φ z :=
      integrable_mul_test φ fun z hz =>
        (HarmonicAt.analyticAt (hm z (hφ hz).1)).continuousAt.add
          (contDiffAt_prod hm hb hψ (hφ hz).2).continuousAt
    unfold against
    rw [← integral_const_mul, ← integral_add i1 ((integrable_mul φ hψ.1.continuous).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · show (m z + ψ z * ((e.addIndex n).mean p s z - m z)) * φ z =
        (m z + ψ z * (e.mean p s z - m z)) * φ z + _
      rw [hmean z (hφ hz).2]
      ring
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero, add_zero]
  rw [h7]
  change _ + _ * (_ - greenCov (points (sv U _ hK)) _ _) = _
  ring

end Source

end IGBlueprint.Lib.N26_1Fin
