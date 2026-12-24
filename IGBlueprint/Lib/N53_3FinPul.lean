import IGBlueprint.Lib.N53_3FinHei
import IGBlueprint.Lib.N46_3FinPak

/-!
# Node 53.3: the mean read in the disk

`tw`: the coordinate term of `OuterView.read`. `read_reg`: a field which is harmonic in the domain is read as a function.
`read_iff`: it is read as the function `m` exactly if the values agree in the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib

/-- A continuous function is determined by its distribution. -/
theorem reg_inj {V : Window} {b b' : ℂ → ℝ} (hb : ContinuousOn b (points V)) (hb' : ContinuousOn b' (points V)) (e : regular V b = regular V b') :
    EqOn b b' (points V) := by
  have hloc : LocallyIntegrableOn (fun z => b z - b' z) (points V) := (hb.sub hb').locallyIntegrableOn V.isOpen.measurableSet
  have hae := V.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgU => by
    let φ : Test V := ⟨g, hg, hgc, hgU⟩
    have h1 := congrArg (fun T : Fld V => T φ) e
    simp only [N25_2.regular_apply (hb.locallyIntegrableOn V.isOpen.measurableSet),
      N25_2.regular_apply (hb'.locallyIntegrableOn V.isOpen.measurableSet)] at h1
    have h5 : ∫ z, (b z * φ z - b' z * φ z) = 0 := by
      rw [integral_sub (N25_2.integrable_mul_test hb φ) (N25_2.integrable_mul_test hb' φ), h1, sub_self]
    have h6 : (∫ x, g x • (b x - b' x)) = ∫ z, (b z * φ z - b' z * φ z) := by
      refine integral_congr_ae (.of_forall fun z => ?_)
      change g z * (b z - b' z) = b z * g z - b' z * g z
      ring
    exact h6.trans h5
  have h1 : b =ᵐ[volume.restrict (points V)] b' := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (show MeasurableSet (points V) from V.isOpen.measurableSet)]
    filter_upwards [hae] with z hz hzV using sub_eq_zero.1 (hz hzV)
  exact Measure.eqOn_open_of_ae_eq h1 V.isOpen hb hb'

variable {U : Window} {o : OuterView} {p : Seed} {M : PlaneField}

/-- The coordinate term. -/
def tw (o : OuterView) (p : Seed) (u : ℂ) : ℝ :=
  p.A * (logRatio D (localCoord o.f) (-o.time) u).im + p.b * (logRatio D (localCoord o.f) (-o.time) u).re +
    p.σ * (logDeriv D (localCoord o.f) (-o.time) u).im

theorem tw_cont (h : normalizedDisk U o.time o.f) : ContinuousOn (tw o p) D := by
  obtain ⟨h1, h2⟩ := N46_3Fin.logs_cont h
  exact (((Complex.continuous_im.comp_continuousOn h1).const_mul _).add ((Complex.continuous_re.comp_continuousOn h1).const_mul _)).add
    ((Complex.continuous_im.comp_continuousOn h2).const_mul _)

/-- **A field which is harmonic in the domain is read as a function.** -/
theorem read_reg (h : normalizedDisk U o.time o.f) (hM : HarmonicDist M (points U)) :
    o.read p M = regular dWin fun ζ => -hvalue M (localCoord o.f ζ) + tw o p ζ := by
  obtain ⟨m, h1, h2⟩ := hM
  have hF := N46_3Fin.chart_conf h
  have hD : points dWin = D := N46_3Fin.dpts
  have hd : DifferentiableOn ℂ (localCoord o.f) (points dWin) := hD.symm ▸ hF.1
  have hi : InjOn (localCoord o.f) (points dWin) := hD.symm ▸ hF.2.injOn
  have hb : ContinuousOn (tw o p) (points dWin) := hD.symm ▸ tw_cont h
  have hmc : ContinuousOn m (points U) := fun w hw => (h1 w hw).1.continuousAt.continuousWithinAt
  have hv : ∀ ζ ∈ points dWin, hvalue M (localCoord o.f ζ) = m (localCoord o.f ζ) := fun ζ hζ =>
    N26_2.hvalue_eq U.isOpen (subset_univ _) h1 h2 (hF.2.mapsTo (hD ▸ hζ))
  have hmF : ContinuousOn (fun ζ => m (localCoord o.f ζ)) (points dWin) :=
    hmc.comp hd.continuousOn fun ζ hζ => hF.2.mapsTo (hD ▸ hζ)
  have hreg : ContinuousOn (fun ζ => -hvalue M (localCoord o.f ζ) + tw o p ζ) (points dWin) :=
    (hmF.neg.add hb).congr fun ζ hζ => by rw [hv ζ hζ]; rfl
  refine N25_2.fld_ext fun φ => ?_
  obtain ⟨ψ, p1, p2⟩ := N21_2Fin.exists_push (U := (⊤ : Window)) (V := dWin) hd hi (fun _ _ => mem_univ _) φ
  have key : ∀ v : ℂ → ℝ, ContinuousOn v (points dWin) → Integrable fun w => v w * φ w := fun v hv => by
    refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun x hx => ?_) φ.hasCompactSupport.mul_left
    have hx' : x ∈ points dWin := φ.tsupport_subset (tsupport_mul_subset_right hx)
    exact (hv.continuousAt (dWin.isOpen.mem_nhds hx')).mul φ.continuous.continuousAt
  show pullAdd dWin (localCoord o.f) (tw o p) (-M) φ = _
  rw [p1.apply hd hi (fun _ _ => mem_univ _) hb, N25_2.regular_apply (hreg.locallyIntegrableOn dWin.isOpen.measurableSet)]
  have h3 : tsupport ψ ⊆ points U := p2.trans (by
    rintro _ ⟨z, hz, rfl⟩; exact hF.2.mapsTo (hD ▸ φ.tsupport_subset hz))
  show -(M ψ) + _ = _
  rw [h2 _ h3, p1.integral hd hi (fun _ _ => mem_univ _), ← integral_neg, ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun w => ?_)
    show -(m (localCoord o.f w) * φ w) + tw o p w * φ w = _
    by_cases hw : w ∈ points dWin
    · show _ = (-hvalue M (localCoord o.f w) + tw o p w) * φ w
      rw [hv w hw]; ring
    · have : φ w = 0 := image_eq_zero_of_notMem_tsupport fun h' => hw (φ.tsupport_subset h')
      rw [this]; simp; exact .inr this
  · exact (key _ hmF).neg
  · exact key _ hb

/-- **The reading is a given function exactly if the values agree.** -/
theorem read_iff (h : normalizedDisk U o.time o.f) (hM : HarmonicDist M (points U)) {m : ℂ → ℝ} (hm : ContinuousOn m D) :
    o.read p M = regular dWin m ↔ ∀ ζ ∈ D, -hvalue M (localCoord o.f ζ) + tw o p ζ = m ζ := by
  have hD : points dWin = D := N46_3Fin.dpts
  have hF := N46_3Fin.chart_conf h
  have hreg : ContinuousOn (fun ζ => -hvalue M (localCoord o.f ζ) + tw o p ζ) (points dWin) := by
    obtain ⟨g, h1, h2⟩ := hM
    have h3 : ContinuousOn (fun ζ => -g (localCoord o.f ζ) + tw o p ζ) (points dWin) := by
      rw [hD]
      exact (ContinuousOn.comp (fun w hw => (h1 w hw).1.continuousAt.continuousWithinAt) hF.1.continuousOn hF.2.mapsTo).neg.add (tw_cont h)
    exact h3.congr fun ζ hζ => by rw [N26_2.hvalue_eq U.isOpen (subset_univ _) h1 h2 (hF.2.mapsTo (hD ▸ hζ))]
  rw [read_reg h hM]
  constructor
  · intro e ζ hζ
    exact reg_inj hreg (hD.symm ▸ hm) e (hD.symm ▸ hζ)
  · intro e
    exact N4_1.regular_congr (hreg.locallyIntegrableOn dWin.isOpen.measurableSet)
      ((hD.symm ▸ hm : ContinuousOn m (points dWin)).locallyIntegrableOn dWin.isOpen.measurableSet) fun z hz => e z (hD ▸ hz)

theorem mean_harm (q : Seed) : Harmonic D (o.mean q) := N21_1.harmonic_harmonic _ _ _

theorem mean_cont (q : Seed) : ContinuousOn (o.mean q) D := fun w hw => (mean_harm q w hw).1.continuousAt.continuousWithinAt

end IGBlueprint.Lib.N53_3Fin
