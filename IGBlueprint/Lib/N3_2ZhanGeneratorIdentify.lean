import IGBlueprint.Lib.N3_2ZhanFixedParameterContinuity

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open InteractingSLE.ZhanGT4
namespace IGBlueprint.Lib.N3_2

/-- Identify the actual regular log-field's available jets with the
explicit factor derivatives. This transfers the computed generator to
the field used by the native stopped drifted Itô theorem, including
one-sided time derivatives at either end of a nondegenerate box. -/
theorem actual_log_generator_identify {L Lx Lxx Lxxx Lt : ℝ→ℝ→ℝ} {b c y ρ K t x k l : ℝ}
    (hL : IsLogField L Lx Lxx Lxxx Lt b c y ρ K)
    (hbc : b<c) (ht : t∈Icc b c) (hx : |x-y|<3*ρ)
    {a d e : ℝ}
    (h₁ : HasDerivAt (L t) a x)
    (h₂ : HasDerivAt (deriv (L t)) d x)
    (h₃ : HasDerivWithinAt (fun s=>L s x) e (Icc b c) t)
    (hGen : e+l*a+k/2*(d+a^2)=0) :
    Lt t x+l*Lx t x+k/2*(Lxx t x+(Lx t x)^2)=0 := by
  have hEq₁ : Lx t x=a := (hL.dx t ht x hx).unique h₁
  have he : Lx t=ᶠ[𝓝 x] deriv (L t) := by
    have ho : IsOpen {z : ℝ||z-y|<3*ρ} := isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [ho.mem_nhds hx] with z hz
    exact (hL.dx t ht z hz).deriv.symm
  have hEq₂ : Lxx t x=d := ((hL.dxx t ht x hx).congr_of_eventuallyEq he.symm).unique h₂
  have hEq₃ : Lt t x=e := by
    have hun := uniqueDiffOn_Icc hbc t ht
    rw [←(hL.dt t ht x hx).derivWithin hun,h₃.derivWithin hun]
  rwa [hEq₁,hEq₂,hEq₃]

end IGBlueprint.Lib.N3_2
