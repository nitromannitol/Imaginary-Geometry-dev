import IGBlueprint.Lib.N29_8FibLaw
import IGBlueprint.Lib.N29_8FibReg

/-!
# Node 40.4, one fibre: a cell with an abstract obstacle

The argument of node 29.8 for one lens, for any open set `S` and any conformal cell of it. `Cell S Λ A`: the map `exp ∘ Λ`
takes the half plane onto a component of `S`, and `A` is a lift of the argument of `Λ'`. `fd` is the field in the chart, `mn`
the mean in the chart, `rg Λ K` the part of the half plane off the obstacle `K`. For a lens these are the objects of 29.8.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Fib
  IGBlueprint.Lib.N21_2Fin LQGMetric
open IGBlueprint.Lib.N29_8Fib (isOpen_H')

variable {p : Seed} {φ : ℝ} {S K : Set ℂ} {Λ : ℂ → ℂ} {A : ℂ → ℝ}

/-- The projection of the cell. -/
def pr (Λ : ℂ → ℂ) : ℂ → ℂ := fun z => Complex.exp (Λ z)

/-- The correction term of the field in the chart. -/
def cor (p : Seed) (Λ : ℂ → ℂ) (A : ℂ → ℝ) (θ : ℝ) (z : ℂ) : ℝ :=
  θ * p.σ - (p.A + p.σ) * (Λ z).im - p.b * (Λ z).re - p.σ * A z

/-- The field in the chart. -/
def fd (p : Seed) (Λ : ℂ → ℂ) (A : ℂ → ℝ) (θ : ℝ) (h : PlaneField) : HField := pullAdd hWin (pr Λ) (cor p Λ A θ) h

/-- The mean in the chart. -/
def mn (p : Seed) (Λ : ℂ → ℂ) (A : ℂ → ℝ) (θ : ℝ) (J : ℂ → ℝ) (v : ℂ) : ℝ := J (pr Λ v) + cor p Λ A θ v

theorem fd_lens (l : Lens) (θ : ℝ) (h : PlaneField) : fd p l.liftMap l.argument θ h = l.field p θ h := rfl

/-- A conformal cell of the open set `S`, with the lift of its chart. -/
structure Cell (S : Set ℂ) (Λ : ℂ → ℂ) (A : ℂ → ℝ) : Prop where
  dif : DifferentiableOn ℂ Λ H
  lif : IGBlueprint.Lift H Λ A
  inj : InjOn (pr Λ) H
  so : IsOpen S
  comp : IsComp S (pr Λ '' H)

theorem Cell.chart (h : Cell S Λ A) :
    DifferentiableOn ℂ (pr Λ) H ∧ BijOn (pr Λ) H (pr Λ '' H) ∧ pr Λ '' H ⊆ S ∧ IsOpen (pr Λ '' H) := by
  have hd : DifferentiableOn ℂ (pr Λ) H := Complex.differentiable_exp.comp_differentiableOn h.dif
  obtain ⟨z, -, hz⟩ := h.comp
  refine ⟨hd, h.inj.bijOn_image, hz ▸ connectedComponentIn_subset _ _, ?_⟩
  exact N24_3Fin.isOpen_image isOpen_H' hd h.inj

theorem Cell.cor_harm (h : Cell S Λ A) (p : Seed) (θ : ℝ) : InnerProductSpace.HarmonicOnNhd (cor p Λ A θ) H := by
  intro z hz
  have h1 : AnalyticAt ℂ Λ z := h.dif.analyticAt (isOpen_H'.mem_nhds hz)
  exact (((InnerProductSpace.harmonicAt_const (θ * p.σ)).sub ((h1.harmonicAt_im).const_smul (c := p.A + p.σ))).sub
    ((h1.harmonicAt_re).const_smul (c := p.b))).sub ((N4_1.harmonicOnNhd_lift isOpen_H' h.dif h.lif z hz).const_smul (c := p.σ))

theorem Cell.cor_cont (h : Cell S Λ A) (p : Seed) (θ : ℝ) : ContinuousOn (cor p Λ A θ) H := fun z hz =>
  (h.cor_harm p θ z hz).1.continuousAt.continuousWithinAt

/-- **The pullback through the cell** on tests. -/
theorem Cell.rule (h : Cell S Λ A) (p : Seed) (θ : ℝ) :
    ∃ P : HTest → TestC, (∀ ψ : HTest, IsPush (pr Λ) hWin ψ (P ψ)) ∧ (∀ ψ : HTest, tsupport (P ψ : ℂ → ℝ) ⊆ pr Λ '' H) ∧
      (∀ (g : PlaneField) (ψ : HTest), fd p Λ A θ g ψ = g (P ψ) + ∫ z, cor p Λ A θ z * ψ z) ∧
      ∀ (u : ℂ → ℝ) (ψ : HTest), ∫ y, u y * P ψ y = ∫ z, u (pr Λ z) * ψ z := by
  obtain ⟨hd, hb, -, -⟩ := h.chart
  have hU : MapsTo (pr Λ) (points hWin) (points (⊤ : Window)) := fun _ _ => by rw [N29_1.points_top]; trivial
  choose P hP hPs using fun ψ : HTest => exists_push (U := ⊤) (V := hWin) hd hb.injOn hU ψ
  refine ⟨P, hP, fun ψ => (hPs ψ).trans ?_, fun g ψ => ?_, fun u ψ => (hP ψ).integral hd hb.injOn hU u⟩
  · exact image_mono ψ.tsupport_subset
  · exact (hP ψ).apply hd hb.injOn hU (h.cor_cont p θ) g

theorem Cell.fd_meas (h : Cell S Λ A) (p : Seed) (θ : ℝ) : Measurable (fd p Λ A θ) := by
  obtain ⟨P, -, -, h1, -⟩ := h.rule p θ
  refine N25_2.measurable_fld_iff.2 fun ψ => ?_
  simp only [h1]
  exact (LQGMetric.measurable_distOn_apply (P ψ)).add_const _

/-- **The pulled mean**, on an open set which projects off the pasts. -/
theorem mean_rep_on (hC : Cell S Λ A)
    (hf : IsClosed K) {V : Set ℂ} (hA : IsOpen V) (hAH : V ⊆ H) (hm : ∀ z ∈ V, (pr Λ) z ∈ (S \ K)) {T : PlaneField}
    (hT : HarmonicDist T ((S \ K))) (φ : ℝ) :
    Harmonic V (mn p Λ A φ (hvalue T)) ∧ Represents (fd p Λ A φ T) V (mn p Λ A φ (hvalue T)) := by
  obtain ⟨hd, hbj, hsub, ho⟩ := hC.chart
  obtain ⟨g, hg, hgr⟩ := hT
  have hSo : IsOpen (S) := hC.so
  have hO : IsOpen ((S \ K)) := hSo.sdiff hf
  have hJ : ∀ y ∈ (S \ K), hvalue T y = g y := fun y hy =>
    N26_2.hvalue_eq hO (fun _ _ => by rw [N29_1.points_top]; trivial) hg hgr hy
  have hc := hC.cor_harm p φ
  have h1 : Harmonic V fun z => g ((pr Λ) z) + cor p Λ A φ z := fun z hz => by
    have h2 : AnalyticAt ℂ (pr Λ) z := hd.analyticAt (isOpen_H'.mem_nhds (hAH hz))
    exact (N4_1.harmonicAt_comp (hg _ (hm z hz)) h2).add (hc z (hAH hz))
  have he : ∀ z ∈ V, mn p Λ A φ (hvalue T) z = g ((pr Λ) z) + cor p Λ A φ z :=
    fun z hz => by
      show hvalue T ((pr Λ) z) + cor p Λ A φ z = _
      rw [hJ _ (hm z hz)]
  refine ⟨fun z hz => (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (h1 z hz), fun ψ hψ => ?_⟩
  · filter_upwards [hA.mem_nhds hz] with w hw using he w hw
  obtain ⟨P, h3, h4, h5, h6⟩ := hC.rule p φ
  have hPs : tsupport (P ψ : ℂ → ℝ) ⊆ (S \ K) := by
    obtain ⟨χ, hχ, hχs⟩ := exists_push (U := ⊤) (V := hWin) hd hbj.injOn (fun _ _ => by rw [N29_1.points_top]; trivial) ψ
    have h7 : (P ψ : ℂ → ℝ) = χ := (h3 ψ).unique hd hbj.injOn hχ
    rw [h7]
    refine hχs.trans ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hm z (hψ hz)
  rw [h5, hgr _ hPs, h6, ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : ψ z = 0
    · simp only [hz, mul_zero, add_zero]
    · beta_reduce
      rw [he z (hψ (subset_closure hz))]; ring
  · refine N26_1Fin.integrable_mul_test ψ fun z hz => ?_
    have h2 : AnalyticAt ℂ (pr Λ) z := hd.analyticAt (isOpen_H'.mem_nhds (hAH (hψ hz)))
    exact (N4_1.harmonicAt_comp (hg _ (hm z (hψ hz))) h2).1.continuousAt
  · exact N26_1Fin.integrable_mul_test ψ fun z hz => (hc z (hAH (hψ hz))).1.continuousAt

/-- The part of the half plane which projects off the obstacle. -/
def rg (Λ : ℂ → ℂ) (K : Set ℂ) : Set ℂ := H \ pr Λ ⁻¹' K

theorem rg_open (hC : Cell S Λ A) (hf : IsClosed K) : IsOpen (rg Λ K) :=
  hC.chart.1.continuousOn.isOpen_inter_preimage isOpen_H' hf.isOpen_compl

theorem rg_off (hC : Cell S Λ A) : ∀ z ∈ rg Λ K, pr Λ z ∈ S \ K := fun z hz =>
  ⟨hC.chart.2.2.1 (mem_image_of_mem _ hz.1), hz.2⟩

theorem rg_energy (hC : Cell S Λ A)
    (hf : IsClosed K) {ψ : HTest} {χ : LQGMetric.TestC}
    (hP : IsPush (pr Λ) hWin ψ χ) (hχ : tsupport (χ : ℂ → ℝ) ⊆ (pr Λ '' H)) :
    greenCov ((S \ K)) χ χ = greenCov (rg Λ K) ψ ψ := by
  obtain ⟨hd, hbj, hsub, ho⟩ := hC.chart
  have hcl := hf
  have hSo : IsOpen (S) := hC.so
  let U : Window := ⟨(pr Λ '' H), ho⟩
  obtain ⟨χ', hχ', -⟩ := exists_push (U := U) (V := hWin) hd hbj.injOn hbj.mapsTo ψ
  have h1 : (χ : ℂ → ℝ) = χ' := hP.unique hd hbj.injOn hχ'
  have h2 := N24_3Fin.green_push (U := U) (V := hWin) (g := (pr Λ)) hd hbj hcl
    (rg_open hC hf).isClosed_compl
    (fun z hz => ⟨fun h h' => h'.2 h, fun h => by by_contra h'; exact h ⟨hz, h'⟩⟩) hχ' hχ'
  rw [← h1] at h2
  have hreg : points hWin \ (rg Λ K)ᶜ = rg Λ K := by
    rw [Set.sdiff_compl]; exact inter_eq_right.2 fun z hz => hz.1
  rw [hreg] at h2
  refine Eq.trans ?_ h2
  have h3 : (S \ K) \ ((pr Λ '' H) \ K) = (S \ (pr Λ '' H)) \ K := by
    ext z
    show (z ∈ S ∧ z ∉ K) ∧ ¬ (z ∈ (pr Λ '' H) ∧ z ∉ K) ↔ (z ∈ S ∧ z ∉ (pr Λ '' H)) ∧ z ∉ K
    tauto
  have hsub' : (pr Λ '' H) \ K ⊆ (S \ K) := sdiff_subset_sdiff_left hsub
  have hop : IsOpen ((S \ K) \ ((pr Λ '' H) \ K)) := by
    rw [h3]; exact (N4_5J.isOpen_diff_comp hSo hC.comp).sdiff hcl
  have h0 : ∀ x ∈ (S \ K) \ ((pr Λ '' H) \ K), χ x = 0 := fun x hx => by
    rw [h3] at hx
    exact image_eq_zero_of_notMem_tsupport fun h => hx.1.2 (hχ h)
  exact LQGMetric.GM.zeroGFFTestCov_union_eq_left (union_sdiff_cancel hsub').symm (ho.sdiff hcl) hop
    disjoint_sdiff_right h0 h0

variable {Ω : Type}

/-- **The residual field in the chart.** -/
theorem res_green {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {κ : Measure Ω}
    {K : Ω → Set ℂ} {g D : Ω → PlaneField} (hC : Cell S Λ A) (hf : ∀ x, IsClosed (K x))
    (hgr : GreenGiven κ G D (fun _ => 0) fun x => (S \ K x)) :
    GreenGiven κ G (fun x => fd p Λ A φ (g x) - fd p Λ A φ (g x - D x)) (fun _ => 0) fun x => rg Λ (K x) := by
  obtain ⟨P, h1, h2, h3, -⟩ := hC.rule p φ
  refine ⟨aemeasurable_const, fun B hB => ⟨(fun _ => 0) ⁻¹' B, measurable_const hB, ae_of_all _ fun x => Iff.rfl⟩, fun ψ => ?_⟩
  have e1 : (fun x => cis ((fd p Λ A φ (g x) - fd p Λ A φ (g x - D x)) ψ)) = fun x => cis (D x (P ψ)) := by
    funext x
    congr 1
    show fd p Λ A φ (g x) ψ - fd p Λ A φ (g x - D x) ψ = _
    rw [h3, h3]
    show g x (P ψ) + _ - (g x (P ψ) - D x (P ψ) + _) = _
    ring
  rw [e1]
  filter_upwards [hgr.2.2 (P ψ)] with x h5
  refine h5.trans ?_
  rw [rg_energy hC (hf x) (h1 ψ) (h2 ψ)]
  rfl

section
variable [mΩ : MeasurableSpace Ω] {κ : Measure Ω} {K : Ω → Set ℂ} {g D : Ω → PlaneField}

/-- The pulled mean is recorded. -/
theorem mean_recorded {X : Type} [MeasurableSpace X] {c : Ω → X} (hC : Cell S Λ A) (hg : AEMeasurable g κ)
    (hD : AEMeasurable D κ) :
    Recorded κ (readSigma κ fun x => (c x, g x - D x)) (fun x => fd p Λ A φ (g x - D x)) := by
  set F : Ω → X × PlaneField := fun x => (c x, hg.mk g x - hD.mk D x) with hF
  have h1 : Measurable fun x => hg.mk g x - hD.mk D x := N25_2.measurable_fld_iff.2 fun ψ =>
    ((LQGMetric.measurable_distOn_apply ψ).comp hg.measurable_mk).sub
      ((LQGMetric.measurable_distOn_apply ψ).comp hD.measurable_mk)
  have h2 : readSigma κ (fun x => (c x, g x - D x)) = readSigma κ F := N42_1Fin.readSigma_congr (by
    filter_upwards [hg.ae_eq_mk, hD.ae_eq_mk] with x a1 a2
    simp only [hF, a1, a2])
  rw [h2]
  have hm := hC.fd_meas p φ
  have h3 : Measurable[readSigma κ F] fun x => fd p Λ A φ (hg.mk g x - hD.mk D x) :=
    N42_1Fin.measurable_readSigma_of (hm.comp measurable_snd) (hm.comp h1) (ae_of_all _ fun x => rfl)
  have h4 : ∀ᵐ x ∂κ, fd p Λ A φ (g x - D x) = fd p Λ A φ (hg.mk g x - hD.mk D x) := by
    filter_upwards [hg.ae_eq_mk, hD.ae_eq_mk] with x a1 a2
    rw [a1, a2]
  refine ⟨⟨_, hm.comp h1, h4⟩, fun B hB => ⟨_, h3 hB, ?_⟩⟩
  filter_upwards [h4] with x hx
  rw [mem_preimage, mem_preimage, hx]

end

/-- **The pulled mean is the conditional mean.** -/
theorem cond_field {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]
    {K : Ω → Set ℂ} {g D : Ω → PlaneField} (hG : G ≤ mΩ) (hC : Cell S Λ A) (hf : ∀ x, IsClosed (K x))
    (hU : LQGMetric.ZBAdmissible hWin) {m : ℂ → ℝ} (hgf : GFF κ (fun x => fd p Λ A φ (g x)) m)
    (hrec : Recorded κ G fun x => fd p Λ A φ (g x - D x))
    (hm : ∀ χ : LQGMetric.TestC, AEStronglyMeasurable[G] (fun x => (g x - D x) χ) κ)
    (hgr : GreenGiven κ G D (fun _ => 0) fun x => (S \ K x)) :
    IGBlueprint.ConditionalField G κ (fun x => fd p Λ A φ (g x)) fun x => fd p Λ A φ (g x - D x) := by
  obtain ⟨P, h1, h2, h3, -⟩ := hC.rule p φ
  refine ⟨hG, hrec, fun ψ => ?_⟩
  have hR := res_green (p := p) (φ := φ) (g := g) hC hf hgr
  have hMm : AEStronglyMeasurable[G] (fun x => fd p Λ A φ (g x - D x) ψ) κ := by
    refine ((hm (P ψ)).add (aestronglyMeasurable_const (b := ∫ z, cor p Λ A φ z * ψ z))).congr (ae_of_all _ fun x => ?_)
    exact (h3 _ ψ).symm
  have hfm : Measurable fun x => fd p Λ A φ (g x) ψ := (LQGMetric.measurable_distOn_apply ψ).comp hgf.2.1
  have hfi : Integrable (fun x => fd p Λ A φ (g x) ψ) κ := by
    have hX0 := (hgf.2.2.gaussian.hasGaussianLaw_eval ψ).memLp_two.integrable one_le_two
    refine (hX0.add (integrable_const (∫ z, m z * ψ z))).congr (Eventually.of_forall fun x => ?_)
    show fd p Λ A φ (g x) ψ - (∫ z, m z * ψ z) + (∫ z, m z * ψ z) = _
    exact sub_add_cancel _ _
  obtain ⟨hi, h0⟩ := N30_2SplitConditional.residual_condExp_zero hU hG
    (A := fun x => (⟨rg Λ (K x), rg_open hC (hf x)⟩ : Window))
    (ae_of_all _ fun x z hz => hz.1) hR ψ (hfm.aemeasurable.sub (hMm.mono hG).aemeasurable)
  have hMi : Integrable (fun x => fd p Λ A φ (g x - D x) ψ) κ := (hfi.sub hi).congr (ae_of_all _ fun x => by
    show fd p Λ A φ (g x) ψ - (fd p Λ A φ (g x) ψ - fd p Λ A φ (g x - D x) ψ) = _
    ring)
  have h5 := condExp_add (m := G) hMi hi
  have e1 : (fun x => fd p Λ A φ (g x) ψ) = (fun x => fd p Λ A φ (g x - D x) ψ) +
      fun x => (fd p Λ A φ (g x) - fd p Λ A φ (g x - D x)) ψ := by
    funext x
    show _ = _ + (fd p Λ A φ (g x) ψ - fd p Λ A φ (g x - D x) ψ)
    ring
  rw [e1]
  filter_upwards [h5, h0, condExp_of_aestronglyMeasurable' hG hMm hMi] with x c1 c2 c3
  rw [c1, Pi.add_apply, c2, c3, Pi.zero_apply, add_zero]

end IGBlueprint.Lib.N40_4Fin
