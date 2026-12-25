import MoT.Anc7Def

/-!
# Words for the reversed marked driver in the disk (text §7, "The stationary disk chain", 7.7)

The library ray `a : PlaneRay` runs outward with the log capacity `s`; the reverse time is `t = -s`
(`Anc7Def`). `Anc7.rayTip a t = U_t` and `Anc7.rayForce a t = V_t` are points of the unit circle. Here are their
continuous angles, and the filtration of the marked driver from a fixed time on. The function
`𝒫(x) = (1+x)/(1-x)` of the text is the library's `radQ`; its value at a collision, `x = 1`, is `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set IGBlueprint
open scoped NNReal Real

namespace MoT.S07G

/-- The angle `𝔲_t` of the driving point `U_t`, continuous in the reverse time `t`. -/
def tipAngle (a : PlaneRay) (t : ℝ) : ℝ := -a.U (-t)

/-- The angular gap `𝔵_t = arg V_t - arg U_t ∈ [0, 2π]` from the driving point to the force point, at the reverse
time `t`. The library's gap `a.X` is measured from the force point to the driving point, so `𝔵 = 2π - a.X`. -/
def gapAngle (a : PlaneRay) (t : ℝ) : ℝ := 2 * π - a.X (-t)

/-- The angle `𝔳_t = 𝔲_t + 𝔵_t` of the force point `V_t`. -/
def forceAngle (a : PlaneRay) (t : ℝ) : ℝ := tipAngle a t + gapAngle a t

theorem measurable_tipPoint (s : ℝ) : Measurable fun a : PlaneRay => cis (a.w s) := by
  have hc : Measurable cis := by unfold cis; fun_prop
  have hu : Measurable fun a : PlaneRay => a.U s := (measurable_pi_apply s).comp Lib.N20_0.measurable_planeU
  exact hc.comp (Complex.measurable_arg.comp (hc.comp hu)).neg

theorem drivenBy_le (t : ℝ) : Anc7.drivenBy t ≤ (inferInstance : MeasurableSpace PlaneRay) := by
  have h : Measurable (fun a : PlaneRay => fun s : Ici (-t) => (cis (a.w s), a.X s)) :=
    Measurable.of_eval fun s => (measurable_tipPoint s).prodMk ((measurable_pi_apply _).comp Lib.N20_0.measurable_planeX)
  exact h.comap_le

theorem drivenBy_mono {s t : ℝ} (h : s ≤ t) : Anc7.drivenBy s ≤ Anc7.drivenBy t := by
  let r (z : Ici (-t) → ℂ × ℝ) (i : Ici (-s)) : ℂ × ℝ := z ⟨i.1, (neg_le_neg h).trans i.2⟩
  have hr : Measurable r := Measurable.of_eval fun i => measurable_pi_apply _
  rw [show Anc7.drivenBy s = MeasurableSpace.comap (r ∘ fun a : PlaneRay =>
    fun s : Ici (-t) => (cis (a.w s), a.X s)) inferInstance from rfl, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hr.comap_le

/-- **The filtration `s ↦ 𝒟_{t₀+s}`** of the marked driver from the reverse time `t₀` on, for a random ray `a`.
Null sets are added by `InteractingSLE.Ito.nullAugmented`. -/
def drivenFrom {Ω : Type*} [mΩ : MeasurableSpace Ω] {a : Ω → PlaneRay} (ha : Measurable a) (t₀ : ℝ) :
    Filtration ℝ≥0 mΩ where
  seq s := (Anc7.drivenBy (t₀ + s)).comap a
  mono' s u hsu := MeasurableSpace.comap_mono (drivenBy_mono (by have := NNReal.coe_le_coe.2 hsu; linarith))
  le' s := (MeasurableSpace.comap_mono (drivenBy_le _)).trans ha.comap_le

end MoT.S07G
