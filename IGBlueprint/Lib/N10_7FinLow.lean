import IGBlueprint.Lib.N10_7FinZp

/-!
# Node 10.7: a piece is exponentially unlikely to come low

`test_on`: a strip test for the part of the low set of a chart inside a region `W` of the source whose
relative boundary is high. `low_bound`: the resulting exponential estimate for one chord.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin

/-- The closed disk of radius `r` about the origin, on the sphere. -/
def lowC (r : ℝ) : Set Sph := pt '' closedBall (0 : ℂ) r

theorem isClosed_lowC (r : ℝ) : IsClosed (lowC r) :=
  ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

theorem lowC_mono {r t : ℝ} (h : r ≤ t) : lowC r ⊆ lowC t := image_mono (closedBall_subset_closedBall h)

theorem mem_lowC {z : ℂ} {r : ℝ} : pt z ∈ lowC r ↔ ‖z‖ ≤ r := by
  constructor
  · rintro ⟨w, hw, e⟩
    rw [← OnePoint.coe_injective e]
    simpa using hw
  · intro h
    exact ⟨z, by simpa using h, rfl⟩

theorem pole_lowC (r : ℝ) : pole ∉ lowC r := by
  rintro ⟨w, -, e⟩
  exact OnePoint.coe_ne_infty w e

/-- The energy constant of the cutoffs. -/
def eA : ℝ := 2 * Real.pi * QuantumZipper.K3.logCutoffConst ^ 2 + 1

theorem eA_pos : 0 < eA := by unfold eA; positivity

/-- **The logarithmic cutoff with its rate.** -/
theorem exists_cutL {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    ∃ u : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u ∧ HasCompactSupport u ∧
      (∀ z, 0 ≤ u z ∧ u z ≤ 1) ∧ (∀ z, ‖z‖ ≤ Real.exp (-L) * R → u z = 1) ∧
      (∀ z, R ≤ ‖z‖ → u z = 0) ∧ ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ eA / L := by
  set r := Real.exp (-L) * R / 2 with hr
  have hr0 : 0 < r := by positivity
  have h2r : 2 * r = Real.exp (-L) * R := by rw [hr]; ring
  have hrR : 2 * r < R := by
    rw [h2r]
    have : Real.exp (-L) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    nlinarith
  refine ⟨LQGMetric.MarkovGermVer.logInf r R, LQGMetric.MarkovGermVer.contDiff_logInf hr0 hrR,
    LQGMetric.MarkovGermVer.hasCompactSupport_logInf hr0 hrR,
    fun z => LQGMetric.MarkovGermVer.logInf_mem_Icc r R z,
    fun z hz => LQGMetric.MarkovGermVer.logInf_eq_one hr0 hrR (by rwa [h2r]),
    fun z hz => LQGMetric.MarkovGermVer.logInf_eq_zero hr0 hrR hz, ?_⟩
  refine (LQGMetric.MarkovGermVer.integral_norm_fderiv_logInf_sq_le hr0 hrR).trans ?_
  have h1 : R / (2 * r) = Real.exp L := by
    rw [h2r, Real.exp_neg]
    field_simp
  rw [h1, Real.log_exp]
  unfold eA
  gcongr
  linarith

/-- The energy of a cutoff read in a chart, as a lower integral over the strip. -/
theorem lint_energy {Φ : SphereMap} (hΦ : Zp Φ) {u : ℂ → ℝ}
    (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (hc : HasCompactSupport u) {E : ℝ}
    (hE : ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ E) :
    ContDiffOn ℝ 1 (u ∘ (localCoord Φ ∘ Complex.exp)) Sopen ∧
    ∫⁻ z in Sopen, ENNReal.ofReal (‖fderiv ℝ (u ∘ (localCoord Φ ∘ Complex.exp)) z‖ ^ 2) ≤
      ENNReal.ofReal E := by
  set G := localCoord Φ ∘ Complex.exp with hGd
  have hG : DifferentiableOn ℂ G Sopen :=
    hΦ.diff.comp Complex.differentiable_exp.differentiableOn fun z hz => logPoint_half hz
  have hi : InjOn G Sopen := hΦ.injH.comp exp_inj fun z hz => logPoint_half hz
  have hconf : QuantumZipper.K3.IsConformalOnto G Sopen (G '' Sopen) :=
    ⟨isOpen_Sopen, hG, hi, rfl, fun z hz =>
      QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_Sopen hG hi hz⟩
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast le_top)
  have huc : Continuous fun z => ‖fderiv ℝ u z‖ ^ 2 :=
    (hu1.continuous_fderiv one_ne_zero).norm.pow 2
  have hui : Integrable fun z => ‖fderiv ℝ u z‖ ^ 2 :=
    huc.integrable_of_hasCompactSupport (PlaneCover.hasCompactSupport_of_le (hc.fderiv (𝕜 := ℝ))
      fun z hz => by simp [hz])
  refine ⟨(hu.comp_contDiffOn hconf.contDiffOn).of_le (by exact_mod_cast le_top), ?_⟩
  calc _ = ∫⁻ w in G '' Sopen, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) :=
        QuantumZipper.K3.lintegral_norm_fderiv_sq_comp hconf hu
    _ ≤ ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ w, ‖fderiv ℝ u w‖ ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hui (.of_forall fun _ => sq_nonneg _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hE

/-- A function on the strip with bounded gradient integral has bounded cutoff energy. -/
theorem energy_of_le {f : ℂ → ℝ} (hfs : ContDiffOn ℝ 1 f Sopen) {E : ℝ} (hE0 : 0 ≤ E)
    (h1 : ∫⁻ z in Sopen, ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) ≤ ENNReal.ofReal E) :
    CutoffEnergy SWin f E := by
  have hm : Measurable fun z => ‖fderiv ℝ f z‖ ^ 2 := (measurable_fderiv ℝ f).norm.pow_const 2
  have hfi : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) Sopen := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  have hsq : ∀ z, ‖fderiv ℝ f z‖ ^ 2 = (fderiv ℝ f z 1) ^ 2 + (fderiv ℝ f z Complex.I) ^ 2 :=
    fun z => QuantumZipper.K3.norm_sq_clm_complex _
  have hpi : ∀ v : ℂ, (∀ z, (fderiv ℝ f z v) ^ 2 ≤ ‖fderiv ℝ f z‖ ^ 2) →
      IntegrableOn (fun z => (fderiv ℝ f z v) ^ 2) Sopen := fun v hv => by
    refine hfi.mono' ((measurable_fderiv_apply_const ℝ f v).pow_const 2).aestronglyMeasurable
      (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hv z
  have hp := points_SWin
  refine ⟨fun z => fderiv ℝ f z 1, fun z => fderiv ℝ f z Complex.I,
    weak_of_contDiffOn (by rw [hp]; exact hfs) 1 (by
      rw [hp]; exact hpi 1 fun z => by rw [hsq]; nlinarith [sq_nonneg (fderiv ℝ f z Complex.I)]),
    weak_of_contDiffOn (by rw [hp]; exact hfs) Complex.I (by
      rw [hp]; exact hpi Complex.I fun z => by rw [hsq]; nlinarith [sq_nonneg (fderiv ℝ f z 1)]), ?_⟩
  rw [hp]
  simp only [← hsq]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hE0 h1

/-- A region of the closed half-plane whose relative boundary, and whose part on the side `s`, is
mapped by `Φ` off the closed disk of radius `r`. -/
structure Reg (Φ : SphereMap) (s : Side) (W : Set Sph) (r : ℝ) : Prop where
  isOpen : ∃ O, IsOpen O ∧ W = O ∩ closure half
  zero : pt 0 ∉ W
  pole : pole ∉ W
  high : ∀ p ∈ closure half, p ∈ closure W → (p ∉ W ∨ p ∈ s.physicalRay) → Φ p ∉ lowC r

namespace Reg

variable {Φ : SphereMap} {s : Side} {W : Set Sph} {r : ℝ}

theorem sub (h : Reg Φ s W r) : W ⊆ closure half := by
  obtain ⟨O, -, e⟩ := h.isOpen
  rw [e]; exact inter_subset_right

/-- The low part of the region, in the logarithmic coordinate. -/
def area (Φ : SphereMap) (W : Set Sph) (v : ℝ) : Set ℂ :=
  {z ∈ Sclosed | logPoint z ∈ W ∧ Φ (logPoint z) ∈ lowC v}

theorem isClosed_area (h : Reg Φ s W r) (hΦ : Zp Φ) {v : ℝ} (hv : v ≤ r) :
    IsClosed (area Φ W v) := by
  have e : area Φ W v = Sclosed ∩ (fun z => (logPoint z, Φ (logPoint z))) ⁻¹' (closure W ×ˢ lowC v) := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, subset_closure h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, h3⟩
      by_contra hn
      exact h.high _ (logPoint_mem h1) h2 (Or.inl hn) (lowC_mono hv h3)
  rw [e]
  exact (continuous_logPoint.continuousOn.prodMk (hΦ.cont.comp
    continuous_logPoint.continuousOn fun _ hz => logPoint_mem hz)).preimage_isClosed_of_isClosed
    isClosed_Sclosed (isClosed_closure.prod (isClosed_lowC v))

/-- **The joining clause inside a region.** -/
theorem joining (h : Reg Φ s W r) (hΦ : Zp Φ) {v : ℝ} (hv : v ≤ r) :
    ∀ z ∈ area Φ W v, ∃ y ∈ area Φ W v, y.im = bankCoord s.opp ∧
      y ∈ connectedComponentIn (area Φ W v) z := by
  rintro z ⟨hzS, hzW, hz⟩
  by_cases hb : z.im = bankCoord s
  · exact (h.high _ (logPoint_mem hzS) (subset_closure hzW) (Or.inr (logPoint_bank hb))
      (lowC_mono hv hz)).elim
  by_cases hb' : z.im = bankCoord s.opp
  · exact ⟨z, ⟨hzS, hzW, hz⟩, hb', mem_connectedComponentIn ⟨hzS, hzW, hz⟩⟩
  have hzo : z ∈ Sopen := by
    have h0 : z.im ≠ 0 ∧ z.im ≠ π := by
      cases s <;> simp only [bankCoord, Side.select, Side.opp, reduceCtorEq, ite_true, ite_false] at hb hb'
      · exact ⟨hb', hb⟩
      · exact ⟨hb, hb'⟩
    exact ⟨lt_of_le_of_ne hzS.1 h0.1.symm, lt_of_le_of_ne hzS.2 h0.2⟩
  obtain ⟨ζ, hζ, hζe⟩ := hz
  have hph : logPoint z ∈ half := ⟨_, logPoint_half hzo, rfl⟩
  set γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * ζ with hγ
  have hγc : Continuous γ := by fun_prop
  have hγb : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (0 : ℂ) v := fun t ht => by
    rw [mem_closedBall_zero_iff] at hζ ⊢
    simp only [hγ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
    nlinarith [norm_nonneg ζ, ht.1, ht.2]
  set V := Φ '' half with hV
  set A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | pt (γ t) ∉ V} with hA
  have hAc : IsClosed A := by
    have h1 : IsClosed {t | pt (γ t) ∉ V} :=
      (hΦ.isOpen_image.isClosed_compl).preimage (OnePoint.continuous_coe.comp hγc)
    exact isClosed_Icc.inter h1
  have hA1 : (1 : ℝ) ∈ A := by
    refine ⟨⟨zero_le_one, le_rfl⟩, fun hm => ?_⟩
    have e : γ 1 = ((0 : ℝ) : ℂ) := by simp [hγ]
    rw [e] at hm
    obtain ⟨q, hq, hqe⟩ := hm
    have := hΦ.up hq
    rw [hqe] at this
    exact realPt_not_half 0 this
  have hAb : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
  set T := sInf A with hT
  have hTA : T ∈ A := hAc.csInf_mem ⟨1, hA1⟩ hAb
  have hlt : ∀ t ∈ Ico 0 T, pt (γ t) ∈ V := fun t ht => by
    by_contra hn
    exact absurd (csInf_le hAb (show t ∈ A from ⟨⟨ht.1, ht.2.le.trans hTA.1.2⟩, hn⟩))
      (not_le.2 ht.2)
  have e0 : γ 0 = ζ := by simp [hγ]
  have h0V : pt (γ 0) ∈ V := by
    rw [e0, show pt ζ = Φ (logPoint z) from hζe]
    exact ⟨_, hph, rfl⟩
  have hT0 : 0 < T := lt_of_le_of_ne hTA.1.1 fun e => hTA.2 (e ▸ h0V)
  obtain ⟨β, hβc, hβs, hβh⟩ := hΦ.lift hT0 (γ := fun t => pt (γ t))
    (OnePoint.continuous_coe.comp hγc).continuousOn fun t ht => hlt t ⟨ht.1.le, ht.2⟩
  have hbb : ∀ t ∈ Icc 0 T, Φ (β t) ∈ lowC v := fun t ht => by
    rw [(hβs t ht).2]
    exact ⟨_, hγb t ⟨ht.1, ht.2.trans hTA.1.2⟩, rfl⟩
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0.le⟩
  have hTT : T ∈ Icc 0 T := ⟨hT0.le, le_rfl⟩
  have hβ0 : β 0 = logPoint z := by
    refine hΦ.uni _ (hβs 0 h0T).1 _ hph ?_
    rw [(hβs 0 h0T).2, ← hζe, e0]
  have hβW : ∀ t ∈ Icc 0 T, β t ∈ W := by
    obtain ⟨O, hO, hOW⟩ := h.isOpen
    have h1 : IsPreconnected (β '' Icc 0 T) := isPreconnected_Icc.image _ hβc
    have h2 : β '' Icc 0 T ⊆ O ∪ (closure W)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      by_cases hc : β t ∈ closure W
      · left
        by_contra hn
        exact h.high _ (hβs t ht).1 hc (Or.inl fun hm => hn (by rw [hOW] at hm; exact hm.1))
          (lowC_mono hv (hbb t ht))
      · exact Or.inr hc
    have h3 : β '' Icc 0 T ∩ (O ∩ (closure W)ᶜ) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro _ ⟨⟨t, ht, rfl⟩, h4, h5⟩
      exact h5 (subset_closure (by rw [hOW]; exact ⟨h4, (hβs t ht).1⟩))
    rcases isPreconnected_iff_subset_of_disjoint.1 h1 O (closure W)ᶜ hO
      isClosed_closure.isOpen_compl h2 h3 with h4 | h4
    · intro t ht
      rw [hOW]
      exact ⟨h4 ⟨t, ht, rfl⟩, (hβs t ht).1⟩
    · exact absurd (subset_closure (by rw [hβ0]; exact hzW)) (h4 ⟨0, h0T, rfl⟩)
  have hne : ∀ t ∈ Icc 0 T, β t ≠ pt 0 ∧ β t ≠ IGBlueprint.pole := fun t ht =>
    ⟨fun e => h.zero (e ▸ hβW t ht), fun e => h.pole (e ▸ hβW t ht)⟩
  have hlgs : ∀ t ∈ Icc 0 T, lg (β t) ∈ Sclosed ∧ logPoint (lg (β t)) = β t := fun t ht =>
    lg_spec (hβs t ht).1 (hne t ht).1 (hne t ht).2
  have hZc : ContinuousOn (fun t => lg (β t)) (Icc 0 T) :=
    continuousOn_lg.comp hβc fun t ht => ⟨(hβs t ht).1, by
      rintro (e | e)
      · exact (hne t ht).1 e
      · exact (hne t ht).2 e⟩
  have hZp : IsPreconnected ((fun t => lg (β t)) '' Icc 0 T) := isPreconnected_Icc.image _ hZc
  have hZs : (fun t => lg (β t)) '' Icc 0 T ⊆ area Φ W v := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨(hlgs t ht).1, ?_, ?_⟩
    · show logPoint (lg (β t)) ∈ W
      rw [(hlgs t ht).2]
      exact hβW t ht
    · show Φ (logPoint (lg (β t))) ∈ _
      rw [(hlgs t ht).2]
      exact hbb t ht
  refine ⟨lg (β T), hZs ⟨T, hTT, rfl⟩, ?_, ?_⟩
  · have h1 : β T ∉ half := fun hm => hTA.2 (by rw [← (hβs T hTT).2]; exact ⟨_, hm, rfl⟩)
    rcases closed_cases (hβs T hTT).1 with h2 | h2 | ⟨t, h2⟩
    · exact absurd h2 h1
    · exact absurd h2 (hne T hTT).2
    · rw [h2]
      refine lg_bank ?_
      have h3 : t ≠ 0 := fun e => (hne T hTT).1 (by rw [h2, e, realPt_zero])
      rw [sign_opp, neg_mul, neg_pos]
      refine lt_of_le_of_ne (not_lt.1 fun h4 => ?_) (mul_ne_zero (by cases s <;> norm_num [Side.sign]) h3)
      exact h.high _ (hβs T hTT).1 (subset_closure (hβW T hTT)) (Or.inr (h2 ▸ ⟨t, h4, rfl⟩))
        (lowC_mono hv (hbb T hTT))
  · exact hZp.subset_connectedComponentIn ⟨0, h0T, by
      show lg (β 0) = z
      rw [hβ0, lg_logPoint hzS]⟩ hZs ⟨T, hTT, rfl⟩

/-- **The test of a region.** -/
theorem exists_test (h : Reg Φ s W r) (hΦ : Zp Φ) (hr : 0 < r) {L : ℝ} (hL : 0 < L) :
    ∃ R : StripTest, R.valid ∧ R.atBank = s.opp ∧ R.cost = eA / L ∧
      R.area = area Φ W (Real.exp (-L) * r) := by
  obtain ⟨u, us, uc, -, u1, u0, uE⟩ := exists_cutL hL hr
  have hv : Real.exp (-L) * r ≤ r := by
    have : Real.exp (-L) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    nlinarith
  have h00 : ∀ p : Sph, p ∉ lowC r → ext u p = 0 := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => rfl
    | coe z => exact u0 z (le_of_not_ge fun h => hp (mem_lowC.2 h))
  set g : Sph → ℝ := fun p => if p ∈ W then ext u (Φ p) else 0 with hg
  have near : ∀ p ∈ closure half, p ∉ W → ∀ᶠ q in 𝓝[closure half] p, g q = 0 := by
    intro p hp hpW
    by_cases hc : p ∈ closure W
    · have h2 := (hΦ.cont p hp).eventually ((isClosed_lowC r).isOpen_compl.mem_nhds
        (h.high p hp hc (Or.inl hpW)))
      filter_upwards [h2] with q hq
      simp only [hg]
      split_ifs
      · exact h00 _ hq
      · rfl
    · have h2 : ∀ᶠ q in 𝓝[closure half] p, q ∈ (closure W)ᶜ :=
        mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hc)
      filter_upwards [h2] with q hq
      exact ite_eq_right fun hm => hq (subset_closure hm)
  have same : ∀ p ∈ W, g =ᶠ[𝓝[closure half] p] fun q => ext u (Φ q) := by
    intro p hp
    obtain ⟨O, hO, hOW⟩ := h.isOpen
    have h1 : p ∈ O := by rw [hOW] at hp; exact hp.1
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds h1), self_mem_nhdsWithin] with q h2 h3
    exact ite_eq_left (by rw [hOW]; exact ⟨h2, h3⟩)
  have hgc : ContinuousOn g (closure half) := by
    intro p hp
    by_cases hpW : p ∈ W
    · exact (((continuous_ext us.continuous uc).comp_continuousOn hΦ.cont) p hp).congr_of_eventuallyEq
        (same p hpW) (ite_eq_left hpW)
    · exact (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq (near p hp hpW)
        (ite_eq_right hpW)
  have hfc : ContinuousOn (fun z => g (logPoint z)) Sclosed :=
    hgc.comp continuous_logPoint.continuousOn fun _ hz => logPoint_mem hz
  obtain ⟨hs, hE⟩ := lint_energy hΦ us uc uE
  set F := u ∘ (localCoord Φ ∘ Complex.exp) with hF
  have hloc : ∀ z ∈ Sopen, (fun z => g (logPoint z)) =ᶠ[𝓝 z] F ∨
      (fun z => g (logPoint z)) =ᶠ[𝓝 z] fun _ => 0 := by
    intro z hz
    have hzc : z ∈ Sclosed := ⟨hz.1.le, hz.2.le⟩
    have ht : Tendsto logPoint (𝓝 z) (𝓝[closure half] (logPoint z)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨continuous_logPoint.continuousAt, ?_⟩
      filter_upwards [isOpen_Sopen.mem_nhds hz] with w hw
      exact logPoint_mem ⟨hw.1.le, hw.2.le⟩
    by_cases hW : logPoint z ∈ W
    · left
      filter_upwards [ht.eventually (same _ hW), isOpen_Sopen.mem_nhds hz] with w hw hwS
      rw [hw]
      show ext u (Φ (pt (Complex.exp w))) = u (localCoord Φ (Complex.exp w))
      rw [hΦ.pt_eq (logPoint_half hwS)]
      rfl
    · exact Or.inr (ht.eventually (near _ (logPoint_mem hzc) hW))
  refine ⟨⟨area Φ W (Real.exp (-L) * r), univ, fun z => g (logPoint z), eA / L, s.opp⟩,
    ⟨isOpen_univ, fun z hz => hz.1, h.isClosed_area hΦ hv, hfc, ?_, ?_,
      fun z _ hz => absurd (mem_univ z) hz, ?_, h.joining hΦ hv, (div_pos eA_pos hL).le, ?_⟩,
      rfl, rfl, rfl⟩
  · rintro z ⟨-, hzW, ζ, hζ, e⟩
    show (if logPoint z ∈ W then ext u (Φ (logPoint z)) else 0) = 1
    rw [ite_eq_left hzW, ← e]
    exact u1 ζ (by simpa using hζ)
  · intro z hz hzb
    rw [opp_opp] at hzb
    show (if logPoint z ∈ W then ext u (Φ (logPoint z)) else 0) = 0
    split_ifs with hzW
    · exact h00 _ (h.high _ (logPoint_mem hz) (subset_closure hzW) (Or.inr (logPoint_bank hzb)))
    · rfl
  · have n0 := near _ N17_2Chart.pt_zero_mem h.zero
    have n1 := near _ N17_2Chart.pole_mem h.pole
    obtain ⟨O0, hO0, hO0'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 n0
    obtain ⟨O1, hO1, hO1'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 n1
    have t0 : Tendsto (fun a : ℝ => Real.exp a) atBot (𝓝 0) := Real.tendsto_exp_atBot
    have g0 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ z : ℂ, ‖z‖ = ρ → pt z ∈ O0 := by
      obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1
        (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (x := (0 : ℂ)) hO0)
      filter_upwards [gt_mem_nhds hδ] with ρ hρ z hz
      exact h2 (by rwa [mem_ball_zero_iff, hz])
    have g1 : ∀ᶠ ρ in atTop, ∀ z : ℂ, ‖z‖ = ρ → pt z ∈ O1 := by
      have h2 := (N9_3Fin.tendsto_pt_pole_norm).eventually hO1
      rw [eventually_comap] at h2
      filter_upwards [h2] with ρ hρ z hz using hρ z hz
    obtain ⟨b0, hb0⟩ := eventually_atBot.1 (t0.eventually g0)
    obtain ⟨b1, hb1⟩ := eventually_atTop.1 (Real.tendsto_exp_atTop.eventually g1)
    refine ⟨max |b0| |b1|, fun z hz hzB => ?_⟩
    have hzc := logPoint_mem hz
    rcases le_total 0 z.re with h2 | h2
    · rw [abs_of_nonneg h2] at hzB
      have h3 : b1 ≤ z.re := ((le_abs_self _).trans (le_max_right _ _)).trans hzB.le
      exact hO1' ⟨hb1 _ h3 _ (Complex.norm_exp z), hzc⟩
    · rw [abs_of_nonpos h2] at hzB
      have h3 : z.re ≤ b0 := by
        have := (neg_abs_le b0)
        have := (le_max_left |b0| |b1|)
        linarith
      exact hO0' ⟨hb0 _ h3 _ (Complex.norm_exp z), hzc⟩
  · refine energy_of_le (fun z hz => ?_) (div_pos eA_pos hL).le (le_trans ?_ hE)
    · rcases hloc z hz with h1 | h1
      · exact ((hs z hz).congr_of_eventuallyEq (h1.filter_mono nhdsWithin_le_nhds) h1.self_of_nhds)
      · exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (h1.filter_mono nhdsWithin_le_nhds) h1.self_of_nhds
    · refine setLIntegral_mono' isOpen_Sopen.measurableSet fun z hz => ENNReal.ofReal_le_ofReal ?_
      rcases hloc z hz with h1 | h1
      · rw [h1.fderiv_eq]
      · rw [h1.fderiv_eq]
        simp

end Reg

/-- **One chord is exponentially unlikely to come low in a region**, from the estimate for small disks
at the bank. -/
theorem low_of_disk (a C : ℝ) (ha : 0 < a) (hC : 0 < C) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ {k : ℝ} {w : Word} {s : Side} {Φ : SphereMap} {W : Set Sph} {r L : ℝ},
      ordinary k → w.ready → Zp Φ → 0 < r → 0 ≤ L → Reg Φ s W r →
      (∀ x ∈ Sclosed, x.im = bankCoord s.opp → logPoint x ∈ W → Φ (logPoint x) ∈ lowC r →
        ∀ h ∈ Ioo (0 : ℝ) 1, (chordal k w).real {c | enters c (ball x h)} ≤ C * h ^ a) →
      (chordal k w).real {c | ∃ p ∈ c.trace, p ∈ W ∧ Φ p ∈ lowC (Real.exp (-L) * r)} ≤
        K * Real.exp (-c * L) := by
  obtain ⟨C₀, hC₀, hext⟩ := N10_2Ext.exists_ext
  obtain ⟨K, c, hK, hc, hest⟩ := N10_2.n10_2_of_ext hC₀ hext C a hC ha
  have hA := eA_pos
  refine ⟨K + Real.exp c, c / eA, by positivity, by positivity,
    fun {k w s Φ W r L} hk hw hΦ hr hL hreg hdisk => ?_⟩
  have hP := prob_chordal hk hw
  by_cases hLA : L ≤ eA
  · refine measureReal_le_one.trans ?_
    have h1 : 1 ≤ Real.exp c * Real.exp (-(c / eA) * L) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have : c / eA * L ≤ c := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hA]
        gcongr
      linarith
    have := Real.exp_pos (-(c / eA) * L)
    nlinarith
  have hL0 : 0 < L := hA.trans (not_le.1 hLA)
  obtain ⟨R, hR, hb, hcost, harea⟩ := hreg.exists_test hΦ hr hL0
  have hE0 : 0 < eA / L := div_pos hA hL0
  have hv : Real.exp (-L) * r ≤ r := by
    have : Real.exp (-L) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    nlinarith
  have h2 := (hest k w hk hw (ι := Unit) (fun _ => R) (eA / L) hE0.le
    ((div_le_one hL0).2 (not_le.1 hLA).le) (fun _ => ⟨hR, ?_⟩)
    (fun i j h => absurd rfl h) (fun F => ?_)).2 hE0
  · have e1 : -c / (eA / L) = -(c / eA) * L := by field_simp
    rw [e1] at h2
    have h3 : (chordal k w).real {c | ∃ p ∈ c.trace, p ∈ W ∧ Φ p ∈ lowC (Real.exp (-L) * r)} ≤
        (chordal k w).real {γ | ∃ i : Unit, enters γ R.area} := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [N3_2.ae_trace hk.1 hw.1] with c hc
      rintro ⟨p, hp, hpW, hpx⟩
      obtain ⟨h4, h5⟩ := lg_spec (hc hp) (fun e => hreg.zero (e ▸ hpW)) (fun e => hreg.pole (e ▸ hpW))
      refine ⟨(), lg p, ⟨h4, by show logPoint (lg p) ∈ c.trace; rwa [h5]⟩, ?_⟩
      rw [harea]
      exact ⟨h4, by rwa [h5], by rwa [h5]⟩
    refine (h3.trans h2).trans ?_
    gcongr
    linarith [Real.exp_pos c]
  · intro y hy hyb
    rw [hb] at hyb
    rw [harea] at hy
    exact hdisk y hy.1 hyb hy.2.1 (lowC_mono hv hy.2.2)
  · calc ∑ i ∈ F, R.cost ≤ ∑ i : Unit, R.cost :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by
            rw [hcost]; exact hE0.le
      _ = eA / L := by simp [hcost]

/-- **One chord is exponentially unlikely to come low in a region** next to the protected bank. -/
theorem low_bound {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ {w : Word} {s : Side} {Φ : SphereMap} {W : Set Sph} {r L : ℝ},
      w.ready → (∀ z, 0 ≤ z → w.cum s z ≤ B) → (∀ z, 0 ≤ z → avoid k ≤ w.cum s.opp z) → Zp Φ →
      0 < r → 0 ≤ L → Reg Φ s W r →
      (chordal k w).real {c | ∃ p ∈ c.trace, p ∈ W ∧ Φ p ∈ lowC (Real.exp (-L) * r)} ≤
        K * Real.exp (-c * L) := by
  obtain ⟨a, C, ha, hC, hdisk⟩ := disk_side hk hB
  obtain ⟨K, c, hK, hc, h⟩ := low_of_disk a C ha hC
  exact ⟨K, c, hK, hc, fun hw hout hin hΦ hr hL hreg => h hk hw hΦ hr hL hreg
    fun x _ hx _ _ => hdisk _ _ hw hout hin x hx⟩

end IGBlueprint.Lib.N10_7Fin
