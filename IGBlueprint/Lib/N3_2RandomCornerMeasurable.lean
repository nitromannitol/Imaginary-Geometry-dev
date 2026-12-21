import IGBlueprint.Lib.N3_2RandomFrozenMark
import IGBlueprint.Lib.N3_2ZhanTwoViewDensity
import InteractingSLE.Spec.ZhanGT4.DualSeedJoint2At
import InteractingSLE.Spec.Coupling.Fubini

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4 QuantumZipper

/-- Real powers at arbitrary real arguments have a Borel total read.
This includes the clipped default values outside protected events. -/
theorem measurable_real_power (p : ℝ) : Measurable (fun x : ℝ=>x^p) :=
  measurable_of_continuousOn_compl_singleton 0
    (fun x hx=>(Real.continuousAt_rpow_const x p (Or.inl hx)).continuousWithinAt)

theorem measurable_intermediateV (k ρ : ℝ) : Measurable (intermediateV k ρ) := by
  have hE (a q : ℝ) : Measurable (eulerIntegral a q) := by
    unfold eulerIntegral eulerWeight
    apply InteractingSLE.Coupling.measurable_integral_param
    fun_prop
  have hU : Measurable (intermediateU k ρ) := by
    by_cases h : ρ=0
    · simp [intermediateU,h]
    · simp only [intermediateU,h,if_false,eulerHyp]
      exact (hE _ _).div_const _
  exact (measurable_real_power (ρ/k)).mul hU

/-- The raw density is a Borel function of the elementary scalar
corner and original-gap reads. The proof works for total default
coordinates as well as actual protected positive corners. -/
theorem measurable_intermediate_density {Ω : Type*} [MeasurableSpace Ω]
    (k ρ p : ℝ) {r₁ r₂ D R N F : Ω→ℝ}
    (h₁ : Measurable r₁) (h₂ : Measurable r₂) (hD : Measurable D)
    (hR : Measurable R) (hN : Measurable N) (hF : Measurable F) :
    Measurable (fun ω=>intermediateDensity k ρ p (r₁ ω) (r₂ ω) (D ω) (R ω) (N ω) (F ω)) := by
  unfold intermediateDensity
  exact (((((measurable_const.mul h₁).mul h₂).mul
    ((measurable_real_power _).comp hD)).mul ((measurable_intermediateV k ρ).comp hR)).mul
      ((measurable_real_power _).comp hN)).mul ((measurable_real_power _).comp hF)

/-- The own-coordinate log-density parameters at a fixed own time
and random frozen height are measurable from native random-hull
reads, including the actual other seed and its derivative. -/
theorem random_corner_scalar_measurable {Ω : Type*} [MeasurableSpace Ω]
    {W W' a V : Ω→ℝ→ℝ} {A : Ω→Set ℂ} {φ : Ω→ℂ→ℂ}
    {T : Ω→ℝ} {G : Set Ω} {s : ℝ} (hs : 0≤s)
    (hM : ∀ t∈Icc 0 s,FrzMeasR W W' a A φ T G t)
    {ζ ζ₀ : Ω→ℝ} {q q₀ : ℕ→Ω→ℂ}
    (hq : MarkSeq A φ G ζ q) (hq₀ : MarkSeq A φ G ζ₀ q₀)
    (hζ : ∀ ω∈G,∃ v,IsForwardSol (W' ω) (ζ ω:ℂ) (a ω (T ω)) v)
    (hζ₀ : ∀ ω∈G,∃ v,IsForwardSol (W' ω) (ζ₀ ω:ℂ) (a ω (T ω)) v)
    (hV : Measurable (G.indicator fun ω=>V ω s))
    (hclear : ∀ ω∈G,∃ r>0,Disjoint (ball (V ω s:ℂ) r) (imgHull (W ω) (A ω) s)) :
    let d (ω : Ω) := intermediateCornerAt (W ω) (W' ω) (a ω) (V ω) (φ ω) (ζ ω) (ζ₀ ω) s
    Measurable (G.indicator fun ω=>(d ω).det) ∧
    Measurable (G.indicator fun ω=>(d ω).cross) ∧
    Measurable (G.indicator fun ω=>(d ω).noise) ∧
    Measurable (G.indicator fun ω=>Real.exp (d ω).logF) := by
  intro d
  have h := hM s ⟨hs,le_rfl⟩
  have hA (k : ℕ) : Measurable (G.indicator fun ω=>
      (deriv^[k] (ownExt (W ω) (W' ω) (a ω) (φ ω) s) (W ω s)).re) := by
    convert Complex.measurable_re.comp (h.measurable_iterDeriv_ownExt k) using 1
    funext ω
    by_cases hw : ω∈G <;> simp [hw]
  have hB₀ := h.measurable_F_at 0 hV hclear
  have hB₁ := h.measurable_F_at 1 hV hclear
  have hC := h.measurable_frzImg hq hζ
  have hC₁ := h.measurable_frzImgD hq hζ
  have hO := h.measurable_frzImg hq₀ hζ₀
  have hO₁ := h.measurable_frzImgD hq₀ hζ₀
  have hF := measurable_frzLogFR hs hM
  refine ⟨?_,?_,?_,?_⟩
  · convert (((hB₁.mul hC₁).div ((hB₀.sub hC).pow_const 2))).indicator h.meas using 1
    funext ω
    by_cases hw : ω∈G <;> simp [hw,d,intermediateCornerAt,IntermediateCorner.det]
  · convert ((((hA 0).sub hB₀).mul (hO.sub hC)).div
      (((hA 0).sub hC).mul (hO.sub hB₀))).indicator h.meas using 1
    funext ω
    by_cases hw : ω∈G <;> simp [hw,d,intermediateCornerAt,frzA,IntermediateCorner.cross,intermediateCross]
  · convert ((((hA 1).mul hO₁).div (((hA 0).sub hO).pow_const 2))).indicator h.meas using 1
    funext ω
    by_cases hw : ω∈G <;> simp [hw,d,intermediateCornerAt,frzA,IntermediateCorner.noise]
  · convert (Real.continuous_exp.measurable.comp hF).indicator h.meas using 1
    funext ω
    by_cases hw : ω∈G <;> simp [hw,d,intermediateCornerAt]

end IGBlueprint.Lib.N3_2
