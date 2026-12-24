import IGBlueprint.Lib.N78_MuaTxt
import IGBlueprint.Lib.N78_EdgeAngle
import IGBlueprint.Lib.N79_1PosTubEdg
import IGBlueprint.Lib.N4_1CorrA

/-!
# Node 78.1: the cut term `edgeExt` of the held value

`edgeExt I w` is `im w` plus the Poisson integral of a bounded continuous periodic function. So it is harmonic on `re w < modulus`, at a bounded
distance from `im w`, gains `2πn` under `n` turns, and has the boundary values `edgeAngle` on the outer edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint

variable {I : AnnularCut}

/-- The periodic part of the edge angle is continuous and bounded. -/
theorem per_bdd (hI : I.marked) : Continuous (fun u : ℝ => I.edgeAngle u - u) ∧ ∃ M : ℝ, ∀ u : ℝ, |I.edgeAngle u - u| ≤ M := by
  have hT : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  have hc : Continuous fun u : ℝ => I.edgeAngle u - u := (I.edgeAngle_continuous hI).sub continuous_id
  have hp : Function.Periodic (fun u : ℝ => I.edgeAngle u - u) fullTurn := fun u => by
    have := N79_1Pos.edge_turn hI u
    show I.edgeAngle (u + fullTurn) - (u + fullTurn) = _
    linarith
  refine ⟨hc, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := fullTurn)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨M, fun u => ?_⟩
  obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico₀ hT u
  have e' : I.edgeAngle u - u = I.edgeAngle y - y := e
  rw [e']
  exact hM y ⟨hy.1, hy.2.le⟩

/-- The coordinate of the half plane `re w < modulus`. -/
def rot (I : AnnularCut) (w : ℂ) : ℂ := -Complex.I * (w - (I.modulus : ℂ))

theorem rot_mem {w : ℂ} (hw : w.re < I.modulus) : rot I w ∈ QuantumZipper.H := by
  show 0 < (-Complex.I * (w - (I.modulus : ℂ))).im
  simpa using hw

/-- `edgeExt` as `im w` plus a Poisson integral of an essentially bounded function. -/
theorem ext_eq (hI : I.marked) : ∃ φ : Lp ℝ ∞ (volume : Measure ℝ), (⇑φ =ᵐ[volume] fun u => I.edgeAngle u - u) ∧
    ∀ w, I.edgeExt w = w.im + InteractingSLE.poissonIntegralH φ (rot I w) := by
  obtain ⟨hc, M, hM⟩ := per_bdd hI
  have h : MemLp (fun u : ℝ => I.edgeAngle u - u) ∞ volume := memLp_top_of_bound hc.aestronglyMeasurable M (.of_forall hM)
  refine ⟨h.toLp _, h.coeFn_toLp, fun w => ?_⟩
  show _ + _ = _ + _
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp] with u hu
  rw [hu]; rfl

theorem ext_harm (hI : I.marked) : Harmonic {w : ℂ | w.re < I.modulus} I.edgeExt := by
  obtain ⟨φ, -, h⟩ := ext_eq hI
  have e : I.edgeExt = (fun w => w.im) + (InteractingSLE.poissonIntegralH φ ∘ rot I) := funext h
  intro w hw
  rw [e]
  refine InnerProductSpace.HarmonicAt.add ?_ ?_
  · exact (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_im
  · refine N4_1.harmonicAt_comp (InteractingSLE.harmonicOnNhd_poissonIntegralH φ _ (rot_mem hw)) ?_
    unfold rot; fun_prop

theorem ext_near (hI : I.marked) : ∃ C : ℝ, ∀ w : ℂ, w.re < I.modulus → |I.edgeExt w - w.im| ≤ C := by
  obtain ⟨φ, -, h⟩ := ext_eq hI
  refine ⟨‖φ‖, fun w hw => ?_⟩
  rw [h, add_sub_cancel_left]
  exact InteractingSLE.abs_poissonIntegralH_le φ (rot_mem hw)

theorem ext_deck (n : ℤ) (hI : I.marked) (w : ℂ) : I.edgeExt (deck n w) = I.edgeExt w + fullTurn * n := by
  have hs : ∀ u : ℝ, I.edgeAngle (u + fullTurn * n) - (u + fullTurn * n) = I.edgeAngle u - u := by
    have hp : Function.Periodic (fun u : ℝ => I.edgeAngle u - u) fullTurn := fun u => by
      have := N79_1Pos.edge_turn hI u
      show I.edgeAngle (u + fullTurn) - (u + fullTurn) = _
      linarith
    intro u
    have := hp.int_mul n u
    rw [mul_comm fullTurn]; exact this
  have e : (deck n w).im = w.im + fullTurn * n := by simp [deck]
  unfold AnnularCut.edgeExt
  rw [e, ← integral_add_right_eq_self (μ := volume) _ (fullTurn * n)]
  have : ∀ u : ℝ, InteractingSLE.poissonKernelH (-Complex.I * (deck n w - (I.modulus : ℂ))) (u + fullTurn * n) =
      InteractingSLE.poissonKernelH (-Complex.I * (w - (I.modulus : ℂ))) u := fun u => by
    have e1 : -Complex.I * (deck n w - (I.modulus : ℂ)) = -Complex.I * (w - (I.modulus : ℂ)) + ((fullTurn * n : ℝ) : ℂ) := by
      simp only [deck]; push_cast
      linear_combination (-(fullTurn : ℂ) * n) * Complex.I_sq
    rw [e1]
    unfold InteractingSLE.poissonKernelH
    have e2 : -Complex.I * (w - (I.modulus : ℂ)) + ((fullTurn * n : ℝ) : ℂ) - ((u + fullTurn * n : ℝ) : ℂ) =
        -Complex.I * (w - (I.modulus : ℂ)) - (u : ℂ) := by push_cast; ring
    have e3 : (-Complex.I * (w - (I.modulus : ℂ)) + ((fullTurn * n : ℝ) : ℂ)).im = (-Complex.I * (w - (I.modulus : ℂ))).im := by
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
    rw [e2, e3]
  simp only [this, hs]
  ring

theorem ext_outer (hI : I.marked) (y : ℝ) :
    Tendsto I.edgeExt (𝓝[{w : ℂ | w.re < I.modulus}] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (I.edgeAngle y)) := by
  obtain ⟨φ, h1, h⟩ := ext_eq hI
  have h2 := InteractingSLE.tendsto_poissonIntegralH h1 (per_bdd hI).1.continuousAt (x := y)
  have hr : Tendsto (rot I) (𝓝[{w : ℂ | w.re < I.modulus}] ((I.modulus : ℂ) + y * Complex.I)) (𝓝[QuantumZipper.H] (y : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun w hw => rot_mem hw⟩
    have hc : Continuous (rot I) := by unfold rot; fun_prop
    have := (hc.tendsto ((I.modulus : ℂ) + y * Complex.I)).mono_left (nhdsWithin_le_nhds (s := {w : ℂ | w.re < I.modulus}))
    have e : rot I ((I.modulus : ℂ) + y * Complex.I) = y := by
      unfold rot; linear_combination (-(y : ℂ)) * Complex.I_sq
    rwa [e] at this
  have h3 : Tendsto (fun w : ℂ => w.im) (𝓝[{w : ℂ | w.re < I.modulus}] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 y) := by
    have := (Complex.continuous_im.tendsto ((I.modulus : ℂ) + y * Complex.I)).mono_left (nhdsWithin_le_nhds (s := {w : ℂ | w.re < I.modulus}))
    simpa using this
  have h4 := h3.add (h2.comp hr)
  rw [show y + (I.edgeAngle y - y) = I.edgeAngle y by ring] at h4
  exact h4.congr fun w => (h w).symm

end IGBlueprint.Lib.N78_Mua
