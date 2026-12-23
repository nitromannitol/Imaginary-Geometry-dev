import IGBlueprint.Lib.N25_1FinBridge
import IGBlueprint.Lib.N22_1FinRelift
import IGBlueprint.Lib.N27_3K1Pull

/-!
# Node 30.2, step B2: the residual of the plane field at a stop

`rsd p M`: the canonical lift of the plane field without the lift `M` of the conditional mean and without
the integer which matches both. Given the record at the stop it is a field with zero mean (`green_rsd`),
also on the sample space and moved to the seed (`green_seed`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N30_2FinB2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin LQGMetric
open IGBlueprint.Lib.N21_3Fin (r_pos)
open IGBlueprint.Lib.N25_1Fin (resid resid_apply measurable_resid)

/-! ### Moving to a seed -/

/-- A test moved to the origin. -/
def sh (z : ℂ) (φ : TestC) : TestC := N28_2Fin.bk (U := ⊤) (V := ⊤) (-z) (fun _ _ => mem_univ _) φ

/-- A field moved to the seed `z`, with the constant `c` removed. -/
def tb (z : ℂ) (c : ℝ) (g : PlaneField) : PlaneField := moveField ⊤ (-z) (-c) g

theorem sh_apply (z : ℂ) (φ : TestC) (w : ℂ) : sh z φ w = φ (w + z) := by
  show φ (w - -z) = _
  rw [sub_neg_eq_add]

theorem mass_sh (z : ℂ) (φ : TestC) : mass (sh z φ) = mass φ := N28_2Fin.mass_bk _ _

theorem tb_apply (z : ℂ) (c : ℝ) (g : PlaneField) (φ : TestC) : tb z c g φ = g (sh z φ) + -c * mass φ :=
  N28_2Fin.moveField_apply (U := ⊤) (V := ⊤) (fun _ _ => mem_univ _) g φ

theorem measurable_tb (z : ℂ) (c : ℝ) : Measurable (tb z c) :=
  N28_2Fin.measurable_moveField (U := ⊤) (V := ⊤) fun _ _ => mem_univ _

/-- A field is read from the field seen from the seed. -/
theorem seen_apply (z : ℂ) (c : ℝ) (g : PlaneField) (φ : TestC) :
    moveField ⊤ z c g (sh z φ) = g φ + c * mass φ := by
  have h1 := N28_2Fin.moveField_apply (U := ⊤) (V := ⊤) (z := z) (c := c) (fun _ _ => mem_univ _) g (sh z φ)
  rw [h1, mass_sh]
  congr 2
  ext w
  show sh z φ (w - z) = φ w
  rw [sh_apply, sub_add_cancel]

theorem green_sh (z : ℂ) (K : Set ℂ) (φ : TestC) :
    greenCov Kᶜ (sh z φ) (sh z φ) = greenCov ((· + z) '' K)ᶜ φ φ := by
  have h := InteractingSLE.WholeField.zeroGFFTestCov_comp_add z ((· + z) '' K)ᶜ (ρ := φ) (σ := φ)
    φ.continuous φ.continuous
  have e1 : (fun w : ℂ => w + z) ⁻¹' ((· + z) '' K)ᶜ = Kᶜ := by
    rw [preimage_compl, (add_left_injective z).preimage_image]
  rw [e1] at h
  have e2 : (sh z φ : ℂ → ℝ) = fun w => φ (w + z) := funext fun w => sh_apply z φ w
  show QuantumZipper.zeroGFFTestCov _ _ _ = _
  rw [e2]
  exact h

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- A field with zero mean stays one after a move. -/
theorem green_tb {R : Ω → PlaneField} {K : Ω → Set ℂ} (z : ℂ)
    (h : GreenGiven P G R (fun _ => 0) fun x => (K x)ᶜ) :
    GreenGiven P G (fun x => tb z 0 (R x)) (fun _ => 0) fun x => ((· + z) '' K x)ᶜ := by
  refine ⟨h.1, h.2.1, fun φ => ?_⟩
  have e : (fun x => cis (tb z 0 (R x) φ)) = fun x => cis (R x (sh z φ)) := funext fun x => by
    rw [tb_apply, neg_zero, zero_mul, add_zero]
  rw [e]
  refine (h.2.2 (sh z φ)).trans (ae_of_all _ fun x => ?_)
  show charGaussian ((0 : PlaneField) (sh z φ)) _ = charGaussian ((0 : PlaneField) φ) _
  rw [green_sh]
  rfl

theorem green_of_ae {R R' : Ω → PlaneField} {A : Ω → Set ℂ} (h : GreenGiven P G R (fun _ => 0) A)
    (he : ∀ᵐ x ∂P, R x = R' x) : GreenGiven P G R' (fun _ => 0) A := by
  refine ⟨h.1, h.2.1, fun φ => ?_⟩
  refine (condExp_congr_ae ?_).trans (h.2.2 φ)
  filter_upwards [he] with x hx
  rw [hx]

/-! ### The residual at a stop -/

variable {p : Seed} {ν : Measure (PlanePair p)}

/-- The integer which matches the canonical lift with the mean. -/
def ni (p : Seed) (M : PlanePair p → PlaneField) (y : PlanePair p) : ℤ :=
  nIdx p.r fun k => dif Prod.snd M (nearTest k) y

/-- The residual. -/
def rsd (p : Seed) (M : PlanePair p → PlaneField) (y : PlanePair p) : PlaneField :=
  resid p.r (y.2.rep, M y, ni p M y)

theorem rsd_apply (M : PlanePair p → PlaneField) (y : PlanePair p) (φ : TestC) :
    rsd p M y φ = y.2.rep φ - M y φ - p.r * ni p M y * mass φ := by
  unfold rsd
  rw [resid_apply]; ring

variable {τ : PlaneRay → ℝ} {M : PlanePair p → PlaneField} {n : PlanePair p → ℤ}

theorem aem_rsd [IsProbabilityMeasure ν] (hp : p.good) (h : StopData ν τ M n) : AEMeasurable (rsd p M) ν := by
  have hr := r_pos hp
  have h1 : AEMeasurable (ni p M) ν := (measurable_nIdx p.r).comp_aemeasurable
    (aemeasurable_pi_iff.2 fun k => aemeasurable_dif hr measurable_snd.aemeasurable h.green (nearTest k))
  have h2 : Measurable fun y : PlanePair p => y.2.rep := (N21_2.measurable_rep hr).comp measurable_snd
  exact (measurable_resid p.r).comp_aemeasurable (h2.aemeasurable.prodMk (h.green.1.prodMk h1))

/-- **The residual has zero mean given the record.** -/
theorem green_rsd [IsProbabilityMeasure ν] (hp : p.good) (hJ : PlanePrescription p ν) (h : StopData ν τ M n) :
    GreenGiven ν (Fst ν τ) (rsd p M) (fun _ => 0) fun y => (y.1.trace (τ y.1))ᶜ := by
  have hr := r_pos hp
  refine ⟨aemeasurable_const, fun B hB => ⟨_, measurable_const hB, ae_of_all _ fun _ => Iff.rfl⟩, fun φ => ?_⟩
  have h1 := cg_index (F := hist τ) hr measurable_snd.aemeasurable h.green (ae_pit hp hJ τ) φ
  refine EventuallyEq.trans (EventuallyEq.of_eq ?_) ((h1.condExp (fst_le τ) 1).trans (ae_of_all _ fun y => ?_))
  · refine congrArg (fun f => ν[f | Fst ν τ]) (funext fun y => ?_)
    show cis (rsd p M y φ) = cis (1 * _)
    rw [one_mul, rsd_apply]
    rfl
  · show ((Real.exp _ : ℝ) : ℂ) = Complex.exp (Complex.I * ((0 : ℝ) : ℂ) - _)
    rw [Complex.ofReal_zero, mul_zero, zero_sub, Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rfl

/-- **The residual seen on the sample space, at the seed.** -/
theorem green_seed [IsProbabilityMeasure P] (hp : p.good) (hJ : PlanePrescription p ν) (h : StopData ν τ M n)
    {Φ : Ω → PlanePair p} (hΦ : AEMeasurable Φ P) (hν : P.map Φ = ν) (z : ℂ) :
    GreenGiven P (readSigma P fun x => hist (p := p) τ (Φ x)) (fun x => tb z 0 (rsd p M (Φ x))) (fun _ => 0)
      fun x => ((· + z) '' (Φ x).1.trace (τ (Φ x).1))ᶜ := by
  subst hν
  have hprob := hJ.1
  have hR := aem_rsd hp h
  have h1 := green_of_ae (green_rsd hp hJ h) hR.ae_eq_mk
  have h2 := N27_3K1.green_pull hΦ rfl (aem_hist hp hJ h.stop) hR.measurable_mk h1
  exact green_tb z (green_of_ae h2 ((ae_of_ae_map hΦ hR.ae_eq_mk).mono fun x hx => hx.symm))

end IGBlueprint.Lib.N30_2FinB2
