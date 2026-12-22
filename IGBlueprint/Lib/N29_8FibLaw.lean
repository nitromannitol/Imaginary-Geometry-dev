import IGBlueprint.Lib.N29_8FibObs
import IGBlueprint.Lib.N29_7FinLaw
import IGBlueprint.Lib.N29_8FinGoal

/-!
# Node 29.8, one fibre: the conditional law in the chart of the lens

`Runs.region`: a point of the half plane is off the past of the path when its projection is off the past of the ray.
`energy`: the Green forms agree. `fib_law`: the clause `Fib.law`: given the past of the ray and the mean, the field
in the lens is Gaussian, with the pulled mean and the Green form off the past of the path.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N29_8Fib
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Geo
  IGBlueprint.Lib.N21_2Fin

variable {p : Seed} {θ φ : ℝ} {l : Lens} {a e : PlaneRay} {t : ℝ}

/-- The clock time. -/
def cks (l : Lens) (e : PlaneRay) (t : ℝ) : ℝ≥0 := (ck (timesIn l e) (posIn l e) t).toNNReal

/-- The half path in the chart. -/
def hp (l : Lens) (e : PlaneRay) : HalfPath := runPath (timesIn l e) (posIn l e)

theorem cks_pos (hR : N29_8Geo.Runs p φ e l (timesIn l e) (posIn l e)) (ht : t ∈ timesIn l e) : 0 < cks l e t :=
  Real.toNNReal_pos.2 (ck_pos hR.run ht)

/-- **The region off the pasts.** -/
theorem region (hR : N29_8Geo.Runs p φ e l (timesIn l e) (posIn l e)) (ht : t ∈ timesIn l e) {z : ℂ} (hz : z ∈ H) :
    l.project z ∈ e.trace t ↔ z ∈ (hp l e).track (cks l e t) := by
  have hf := hR.cross.fine
  constructor
  · rintro (h0 | ⟨c, hc, he⟩)
    · exact absurd h0 (Complex.exp_ne_zero _)
    have h1 : Complex.exp (l.liftMap z) = Complex.exp (e.tipLog c) := by rw [hf.exp]; exact he.symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have hk0 : k = 0 := by
      by_contra hk0
      exact hR.cross.sep z hz c k hk0 (by rw [hk]; ring)
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
    have hcI : c ∈ timesIn l e := ⟨z, H_sub_dom hz, hk⟩
    obtain ⟨h2, h3⟩ := Trip.pos_spec hcI
    have h4 : posIn l e c = z := hR.cross.injL h2 (H_sub_dom hz) (h3.trans hk.symm)
    refine ⟨(ck (timesIn l e) (posIn l e) c).toNNReal, ⟨zero_le, Real.toNNReal_le_toNNReal
      ((ck_mono hR.run).monotoneOn hcI ht hc)⟩, ?_⟩
    show (hp l e).η _ = z
    unfold hp
    rw [run_ck hR.run hcI, h4]
  · rintro ⟨u, hu, he⟩
    have he : (hp l e).η u = z := he
    have hu0 : 0 < u := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      rw [h0, show (hp l e).η 0 = 0 from run_zero] at he
      rw [← he] at hz; exact lt_irrefl _ (show 0 < (0 : ℂ).im from hz)
    have h1 := hR.cross.on u hu0
    refine Or.inr ⟨kp (timesIn l e) (posIn l e) u, ?_, ?_⟩
    · show kp _ _ u ≤ t
      rw [kp_le hR.run hu0 ht, ← Real.coe_toNNReal _ (ck_pos hR.run ht).le]
      exact_mod_cast hu.2
    · rw [← hf.exp, ← h1]
      show Complex.exp (l.liftMap ((hp l e).η u)) = _
      rw [he]; rfl

theorem region_off (ha : Clean a) (hb : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    (hR : N29_8Geo.Runs p φ e l (timesIn l e) (posIn l e)) (ht : t ∈ timesIn l e) {z : ℂ} (hz : z ∈ H) :
    l.project z ∈ off a e t ↔ z ∉ (hp l e).track (cks l e t) := by
  obtain ⟨-, h1, h2, -⟩ := ha.chart hb
  unfold off
  rw [Set.mem_sdiff, region hR ht hz]
  exact ⟨fun h => h.2, fun h => ⟨h2 (h1.mapsTo hz), h⟩⟩

theorem trace_closed (hf : Fine e) (t : ℝ) : IsClosed (e.trace t) :=
  N21_3.isClosed_trace e t (hf.gen t).1 (hf.gen t).2.2.1

theorem track_closed (hR : N29_8Geo.Runs p φ e l (timesIn l e) (posIn l e)) (s : ℝ≥0) : IsClosed ((hp l e).track s) :=
  (N29_3.isCompact_image (run_valid hR.run).1 s).isClosed

/-- **The Green form off both pasts, in the chart.** -/
theorem energy (ha : Clean a) (hb : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    (hR : N29_8Geo.Runs p φ e l (timesIn l e) (posIn l e)) (ht : t ∈ timesIn l e) {ψ : HTest} {χ : LQGMetric.TestC}
    (hP : IsPush l.project hWin ψ χ) (hχ : tsupport (χ : ℂ → ℝ) ⊆ l.physical) :
    greenCov (off a e t) χ χ = greenCov (H \ (hp l e).track (cks l e t)) ψ ψ := by
  obtain ⟨hd, hbj, hsub, ho⟩ := ha.chart hb
  have hf := hR.cross.fine
  have hcl := trace_closed hf t
  have hSo : IsOpen (slit a) := (slit_compl_closed ha.nice ha.fine).isOpen_compl
  let U : Window := ⟨l.physical, ho⟩
  obtain ⟨χ', hχ', -⟩ := exists_push (U := U) (V := hWin) hd hbj.injOn hbj.mapsTo ψ
  have h1 : (χ : ℂ → ℝ) = χ' := hP.unique hd hbj.injOn hχ'
  have h2 := N24_3Fin.green_push (U := U) (V := hWin) (g := l.project) hd hbj hcl (track_closed hR (cks l e t))
    (fun z hz => region hR ht hz) hχ' hχ'
  rw [← h1] at h2
  refine Eq.trans ?_ h2
  have h3 : off a e t \ (l.physical \ e.trace t) = (slit a \ l.physical) \ e.trace t := by
    ext z
    show (z ∈ slit a ∧ z ∉ e.trace t) ∧ ¬ (z ∈ l.physical ∧ z ∉ e.trace t) ↔ (z ∈ slit a ∧ z ∉ l.physical) ∧ z ∉ e.trace t
    tauto
  have hsub' : l.physical \ e.trace t ⊆ off a e t := sdiff_subset_sdiff_left hsub
  have hop : IsOpen (off a e t \ (l.physical \ e.trace t)) := by
    rw [h3]; exact (N4_5J.isOpen_diff_comp hSo (ha.comp hb)).sdiff hcl
  have h0 : ∀ x ∈ off a e t \ (l.physical \ e.trace t), χ x = 0 := fun x hx => by
    rw [h3] at hx
    exact image_eq_zero_of_notMem_tsupport fun h => hx.1.2 (hχ h)
  exact LQGMetric.GM.zeroGFFTestCov_union_eq_left (union_sdiff_cancel hsub').symm (ho.sdiff hcl) hop
    disjoint_sdiff_right h0 h0

/-! ### The conditional law -/

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {κ : Measure Ω}

/-- A field with a known mean and a residual with a conditional character. -/
theorem law_step [IsProbabilityMeasure κ] {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {m W v : Ω → ℝ}
    (hm : AEStronglyMeasurable[G] m κ) (hWm : AEMeasurable W κ)
    (hW : condExp G κ (fun x => cis (W x)) =ᵐ[κ] fun x => charGaussian 0 (v x)) :
    condExp G κ (fun x => cis (m x + W x)) =ᵐ[κ] fun x => charGaussian (m x) (v x) := by
  have hcis : Continuous cis := N21_2.continuous_cis
  have hum : AEStronglyMeasurable[G] (fun x => cis (m x)) κ := hcis.comp_aestronglyMeasurable hm
  have hn : ∀ y : ℝ, ‖cis y‖ = 1 := N29_8Fin.norm_cis
  have hWi : Integrable (fun x => cis (W x)) κ :=
    Integrable.of_bound (hcis.measurable.comp_aemeasurable hWm).aestronglyMeasurable 1 (ae_of_all _ fun x => (hn _).le)
  have hprod : Integrable (fun x => ContinuousLinearMap.mul ℝ ℂ (cis (m x)) (cis (W x))) κ := by
    refine Integrable.of_bound ((hum.mono hG).mul hWi.1) 1 (Eventually.of_forall fun x => ?_)
    show ‖cis _ * cis _‖ ≤ 1
    rw [norm_mul, hn, hn, mul_one]
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hum hprod hWi
  have e1 : (fun x => cis (m x + W x)) = fun x => ContinuousLinearMap.mul ℝ ℂ (cis (m x)) (cis (W x)) := by
    funext x
    show _ = cis _ * cis _
    rw [← N24_5.cis_add]
  rw [e1]
  filter_upwards [hpull, hW] with x h1 h2
  rw [h1, h2]
  show cis _ * _ = _
  unfold cis charGaussian
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

variable {b : Ω → PlaneRay} {g D : Ω → PlaneField}

/-- The mean is known from the record. -/
theorem mean_known {X : Type} [MeasurableSpace X] {c : Ω → X} (hc : Measurable c) (hg : AEMeasurable g κ)
    (hD : AEMeasurable D κ) (χ : LQGMetric.TestC) :
    AEStronglyMeasurable[readSigma κ fun x => (c x, g x - D x)] (fun x => (g x - D x) χ) κ := by
  set F : Ω → X × PlaneField := fun x => (c x, hg.mk g x - hD.mk D x) with hF
  have h1 : Measurable fun x => hg.mk g x - hD.mk D x := N25_2.measurable_fld_iff.2 fun ψ =>
    ((LQGMetric.measurable_distOn_apply ψ).comp hg.measurable_mk).sub
      ((LQGMetric.measurable_distOn_apply ψ).comp hD.measurable_mk)
  have hFm : Measurable F := hc.prodMk h1
  have h2 : readSigma κ (fun x => (c x, g x - D x)) = readSigma κ F := N42_1Fin.readSigma_congr (by
    filter_upwards [hg.ae_eq_mk, hD.ae_eq_mk] with x a1 a2
    simp only [hF, a1, a2])
  rw [h2]
  have h3 : Measurable[readSigma κ F] fun x => (hg.mk g x - hD.mk D x) χ :=
    N42_1Fin.measurable_readSigma_of ((LQGMetric.measurable_distOn_apply χ).comp measurable_snd)
      ((LQGMetric.measurable_distOn_apply χ).comp h1) (ae_of_all _ fun x => rfl)
  refine ⟨_, h3.stronglyMeasurable, ?_⟩
  filter_upwards [hg.ae_eq_mk, hD.ae_eq_mk] with x a1 a2
  rw [a1, a2]

omit mΩ in
/-- **The clause `Fib.law`.** -/
theorem fib_law {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
    {b : Ω → PlaneRay} {g D : Ω → PlaneField} (hG : G ≤ mΩ) (ha : Clean a)
    (hb : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    (hR : ∀ x, N29_8Geo.Runs p φ (b x) l (timesIn l (b x)) (posIn l (b x)))
    (hD : AEMeasurable D κ) (hm : ∀ χ : LQGMetric.TestC, AEStronglyMeasurable[G] (fun x => (g x - D x) χ) κ)
    (hgr : GreenGiven κ G D (fun _ => 0) fun x => off a (b x) t) (ψ : HTest) :
    ∀ᵐ x ∂κ, t ∈ timesIn l (b x) → condExp G κ (fun x => cis (l.field p φ (g x) ψ)) x =
      charGaussian (l.field p φ (g x - D x) ψ) (greenCov (H \ (hp l (b x)).track (cks l (b x) t)) ψ ψ) := by
  obtain ⟨P, h1, h2, h3, -⟩ := ha.rule hb φ
  have e1 : (fun x => cis (l.field p φ (g x) ψ)) = fun x => cis (((g x - D x) (P ψ) + ∫ z, corr p l φ z * ψ z) + D x (P ψ)) := by
    funext x
    rw [h3]
    congr 1
    show _ = g x (P ψ) - D x (P ψ) + _ + _
    ring
  have h4 := law_step hG ((hm (P ψ)).add (aestronglyMeasurable_const (b := ∫ z, corr p l φ z * ψ z)))
    ((LQGMetric.measurable_distOn_apply (P ψ)).comp_aemeasurable hD) (hgr.2.2 (P ψ))
  rw [e1]
  filter_upwards [h4] with x h5 ht
  refine h5.trans ?_
  rw [h3, energy ha hb (hR x) ht (h1 ψ) (h2 ψ)]
  rfl

end IGBlueprint.Lib.N29_8Fib
