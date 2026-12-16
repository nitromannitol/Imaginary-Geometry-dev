import IGBlueprint.Lib.ChartPath
import QuantumZipper.Proofs.ItoLite.Dynkin
import InteractingSLE.Spec.ZhanGT4.A1AsmG0

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real

/-! # The chart processes on a probability space

A driver process `w` and a gap process `g`, continuous and adapted, and the parameters
`Prm` (clamp `ε`, pole `x`, winding `k`) give the chart processes of `ChartPath` along each path:
the relative pole `Yt`, `Zt = gDrift(Yt)`, the scale `At`, the translation `Ct`, the clock `ut`
and the singular part `Rt`. All are adapted; all but `Rt` have continuous paths. -/

namespace IGBlueprint.Lib.ChartProc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.GapPath IGBlueprint.Lib.WinDet
  IGBlueprint.Lib.ChartPath

/-- Parameters: clamp `ε`, pole `x`, winding `k`. -/
structure Prm where
  ε : ℝ
  x : ℝ
  k : ℤ

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The path of a process in real time. -/
def rp (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (r : ℝ) : ℝ := X r.toNNReal ω

/-- The initial relative pole `x - w₀ - 2πk`. -/
def y0 (p : Prm) (w : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ := p.x - w 0 ω - 2 * π * p.k

/-- The relative pole. -/
def Yt (p : Prm) (w : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := Yp p.ε (y0 p w ω) (rp w ω) t

/-- The clamped Cayley coordinate. -/
def Zt (p : Prm) (w : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := Zp p.ε (y0 p w ω) (rp w ω) t

/-- The chart scale. -/
def At (p : Prm) (a0 : Ω → ℝ) (w : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Ap (a0 ω) p.ε (y0 p w ω) (rp w ω) t

/-- The chart translation. -/
def Ct (p : Prm) (a0 : Ω → ℝ) (w : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Cp (a0 ω) p.ε (y0 p w ω) (rp w ω) t

/-- The chordal clock. -/
def ut (p : Prm) (a0 : Ω → ℝ) (w : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  up (a0 ω) p.ε (y0 p w ω) (rp w ω) t

/-- The singular part. -/
def Rt (p : Prm) (ρ : ℝ) (a0 : Ω → ℝ) (w g : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Rp ρ p.ε (y0 p w ω) (a0 ω) (rp w ω) (rp g ω) t

variable {p : Prm} {w g : ℝ≥0 → Ω → ℝ} {a0 : Ω → ℝ} {𝓗 : Filtration ℝ≥0 mΩ}

theorem continuous_rp {X : ℝ≥0 → Ω → ℝ} (hc : ∀ ω, Continuous (X · ω)) (ω : Ω) :
    Continuous (rp X ω) :=
  (hc ω).comp continuous_real_toNNReal

theorem rp_coe (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0) : rp X ω t = X t ω := by
  simp [rp]

/-- Along `[0, t]` a real-time path integral is an integral of the process. -/
theorem integral_rp_eq {F : ℝ → ℝ} {G : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ v in (0 : ℝ)..t, F v = ∫ v in (0 : ℝ)..t, F (v.toNNReal : ℝ) := by
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le t.coe_nonneg] at hv
  simp only [Real.coe_toNNReal v hv.1]

theorem Yt_integralEq (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (ω : Ω) (t : ℝ≥0) :
    Yt p w t ω = 0 + (∫ r in (0 : ℝ)..t, gDrift 1 0 p.ε (Yt p w r.toNNReal ω)) +
      (y0 p w ω - (w t ω - w 0 ω)) • (1 : ℝ) := by
  have h := Yp_eq (y0 := y0 p w ω) (continuous_rp hwc ω) hε hεπ t.coe_nonneg
  rw [Yt, h, rp_coe, show rp w ω 0 = w 0 ω from by simp [rp], smul_eq_mul, mul_one]
  have e : ∫ v in (0 : ℝ)..t, Zp p.ε (y0 p w ω) (rp w ω) v =
      ∫ r in (0 : ℝ)..t, gDrift 1 0 p.ε (Yt p w r.toNNReal ω) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le t.coe_nonneg] at hv
    simp only [Zp, Yt, Real.coe_toNNReal v hv.1]
  rw [e]; ring

theorem continuous_Yt (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π) (ω : Ω) :
    Continuous (Yt p w · ω) :=
  (continuousOn_pathSol_Ici (admissible_one hε hεπ)
    (continuous_shift (continuous_rp hwc ω))).comp_continuous NNReal.continuous_coe
    fun t => t.coe_nonneg

theorem measurable_y0 (hwm : StronglyAdapted 𝓗 w) (t : ℝ≥0) :
    Measurable[𝓗 t] (y0 p w) :=
  (measurable_const.sub (((hwm 0).measurable).mono (𝓗.mono (bot_le : (0 : ℝ≥0) ≤ t)) le_rfl)).sub
    measurable_const

theorem measurable_Yt (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hε : 0 < p.ε) (hεπ : p.ε < π) (t : ℝ≥0) : Measurable[𝓗 t] (Yt p w t) := by
  have hBad : ∀ t, Measurable[𝓗 t] (fun ω => y0 p w ω - (w t ω - w 0 ω)) := fun t =>
    (measurable_y0 hwm t).sub ((hwm t).measurable.sub
      (((hwm 0).measurable).mono (𝓗.mono (bot_le : (0 : ℝ≥0) ≤ t)) le_rfl))
  have hBc : ∀ ω, Continuous (fun t => y0 p w ω - (w t ω - w 0 ω)) := fun ω =>
    continuous_const.sub ((hwc ω).sub continuous_const)
  exact QuantumZipper.Dynkin.measurable_of_integralEq 𝓗 hBad hBc
    (lipschitzWith_gDrift zero_le_one hε hεπ)
    (fun y => by rw [Real.norm_eq_abs]; exact abs_gDrift_le zero_le_one hε hεπ y)
    (Yt_integralEq hwc hε hεπ) (continuous_Yt hwc hε hεπ) t

theorem continuous_Zt (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π) (ω : Ω) :
    Continuous (Zt p w · ω) :=
  (continuous_gDrift_one hε hεπ).comp (continuous_Yt hwc hε hεπ ω)

theorem measurable_Zt (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hε : 0 < p.ε) (hεπ : p.ε < π) (t : ℝ≥0) : Measurable[𝓗 t] (Zt p w t) :=
  (continuous_gDrift_one hε hεπ).measurable.comp (measurable_Yt hwm hwc hε hεπ t)

theorem Zt_eq (ω : Ω) {v : ℝ} (hv : 0 ≤ v) :
    Zp p.ε (y0 p w ω) (rp w ω) v = Zt p w v.toNNReal ω := by
  simp only [Zt, Real.coe_toNNReal v hv]

theorem At_eq (ω : Ω) {v : ℝ} (hv : 0 ≤ v) :
    Ap (a0 ω) p.ε (y0 p w ω) (rp w ω) v = At p a0 w v.toNNReal ω := by
  simp only [At, Real.coe_toNNReal v hv]

theorem At_def (t : ℝ≥0) (ω : Ω) :
    At p a0 w t ω = a0 ω * Real.exp (-(1 / 2) *
      ∫ v in (0 : ℝ)..t, (Zt p w v.toNNReal ω ^ 2 + 1)) := by
  rw [At, Ap]
  congr 3
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le t.coe_nonneg] at hv
  simp only [Zt_eq ω hv.1]

theorem measurable_At (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (ha : Measurable[𝓗 0] a0) (hε : 0 < p.ε) (hεπ : p.ε < π) (t : ℝ≥0) :
    Measurable[𝓗 t] (At p a0 w t) := by
  have hI := QuantumZipper.Dynkin.measurable_integral_adapted 𝓗 (X := Zt p w)
    (measurable_Zt hwm hwc hε hεπ) (continuous_Zt hwc hε hεπ)
    (φ := fun z : ℝ => z ^ 2 + 1) (by fun_prop) t
  have e : At p a0 w t = fun ω => a0 ω * Real.exp (-(1 / 2) *
      ∫ v in (0 : ℝ)..t, (Zt p w v.toNNReal ω ^ 2 + 1)) := funext fun ω => At_def t ω
  rw [e]
  exact (ha.mono (𝓗.mono (bot_le : (0 : ℝ≥0) ≤ t)) le_rfl).mul
    (Real.measurable_exp.comp (measurable_const.mul hI))

theorem continuous_At (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (ω : Ω) : Continuous (At p a0 w · ω) := by
  have h : ContinuousOn (Ap (a0 ω) p.ε (y0 p w ω) (rp w ω)) (Ici 0) := by
    intro r hr
    have hc := continuousOn_Ap (A0 := a0 ω) (y0 := y0 p w ω) (continuous_rp hwc ω) hε hεπ
      (T := r + 1) (by linarith [mem_Ici.1 hr])
    have hmem : Icc (0 : ℝ) (r + 1) ∈ 𝓝[Ici 0] r := by
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
    exact (hc r ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin hmem
  exact h.comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg

/-- A function continuous on every `[0, T]` is continuous in nonnegative time. -/
theorem continuous_of_Icc {f : ℝ → ℝ} (h : ∀ T : ℝ, 0 ≤ T → ContinuousOn f (Icc 0 T)) :
    Continuous fun t : ℝ≥0 => f t := by
  have h' : ContinuousOn f (Ici 0) := by
    intro r hr
    have hmem : Icc (0 : ℝ) (r + 1) ∈ 𝓝[Ici 0] r := by
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
    exact ((h (r + 1) (by linarith [mem_Ici.1 hr])) r ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin
      hmem
  exact h'.comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg

theorem continuous_Ct (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (ω : Ω) : Continuous (Ct p a0 w · ω) :=
  continuous_of_Icc fun _ hT r hr =>
    (hasDerivWithinAt_Cp (A0 := a0 ω) (y0 := y0 p w ω) (continuous_rp hwc ω) hε hεπ hT
      hr).continuousWithinAt

theorem continuous_ut (hwc : ∀ ω, Continuous (w · ω)) (hε : 0 < p.ε) (hεπ : p.ε < π)
    (ω : Ω) : Continuous (ut p a0 w · ω) :=
  continuous_of_Icc fun _ hT r hr =>
    (hasDerivWithinAt_up (A0 := a0 ω) (y0 := y0 p w ω) (continuous_rp hwc ω) hε hεπ hT
      hr).continuousWithinAt

theorem Ct_def (t : ℝ≥0) (ω : Ω) :
    Ct p a0 w t ω = -(a0 ω * Zt p w 0 ω) - (1 / 2) *
      ∫ v in (0 : ℝ)..t, At p a0 w v.toNNReal ω * (Zt p w v.toNNReal ω ^ 2 + 1) *
        Zt p w v.toNNReal ω := by
  rw [Ct, WinDet.Cp]
  have h0 : Zp p.ε (y0 p w ω) (rp w ω) 0 = Zt p w 0 ω := by simp [Zt]
  rw [h0]
  congr 2
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le t.coe_nonneg] at hv
  simp only [Zt_eq ω hv.1, At_eq ω hv.1]

theorem ut_def (t : ℝ≥0) (ω : Ω) :
    ut p a0 w t ω = ∫ v in (0 : ℝ)..t,
      At p a0 w v.toNNReal ω ^ 2 * (Zt p w v.toNNReal ω ^ 2 + 1) ^ 2 / 4 := by
  rw [ut, up]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le t.coe_nonneg] at hv
  simp only [Zt_eq ω hv.1, At_eq ω hv.1]

theorem measurable_pair (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (ha : Measurable[𝓗 0] a0) (hε : 0 < p.ε) (hεπ : p.ε < π) (t : ℝ≥0) :
    Measurable[𝓗 t] fun ω => (At p a0 w t ω, Zt p w t ω) :=
  (measurable_At hwm hwc ha hε hεπ t).prodMk (measurable_Zt hwm hwc hε hεπ t)

theorem measurable_Ct (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (ha : Measurable[𝓗 0] a0) (hε : 0 < p.ε) (hεπ : p.ε < π) (t : ℝ≥0) :
    Measurable[𝓗 t] (Ct p a0 w t) := by
  have hI := QuantumZipper.Dynkin.measurable_integral_adapted 𝓗
    (X := fun t ω => (At p a0 w t ω, Zt p w t ω)) (measurable_pair hwm hwc ha hε hεπ)
    (fun ω => (continuous_At hwc hε hεπ ω).prodMk (continuous_Zt hwc hε hεπ ω))
    (φ := fun z : ℝ × ℝ => z.1 * (z.2 ^ 2 + 1) * z.2) (by fun_prop) t
  have e : Ct p a0 w t = fun ω => -(a0 ω * Zt p w 0 ω) - (1 / 2) *
      ∫ v in (0 : ℝ)..t, At p a0 w v.toNNReal ω * (Zt p w v.toNNReal ω ^ 2 + 1) *
        Zt p w v.toNNReal ω := funext fun ω => Ct_def t ω
  rw [e]
  have h0 : Measurable[𝓗 t] fun ω => a0 ω * Zt p w 0 ω :=
    (ha.mono (𝓗.mono (bot_le : (0 : ℝ≥0) ≤ t)) le_rfl).mul
      ((measurable_Zt hwm hwc hε hεπ 0).mono (𝓗.mono (bot_le : (0 : ℝ≥0) ≤ t)) le_rfl)
  exact h0.neg.sub (measurable_const.mul hI)

theorem measurable_ut (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (ha : Measurable[𝓗 0] a0) (hε : 0 < p.ε) (hεπ : p.ε < π) (t : ℝ≥0) :
    Measurable[𝓗 t] (ut p a0 w t) := by
  have hI := QuantumZipper.Dynkin.measurable_integral_adapted 𝓗
    (X := fun t ω => (At p a0 w t ω, Zt p w t ω)) (measurable_pair hwm hwc ha hε hεπ)
    (fun ω => (continuous_At hwc hε hεπ ω).prodMk (continuous_Zt hwc hε hεπ ω))
    (φ := fun z : ℝ × ℝ => z.1 ^ 2 * (z.2 ^ 2 + 1) ^ 2 / 4) (by fun_prop) t
  have e : ut p a0 w t = fun ω => ∫ v in (0 : ℝ)..t,
      At p a0 w v.toNNReal ω ^ 2 * (Zt p w v.toNNReal ω ^ 2 + 1) ^ 2 / 4 :=
    funext fun ω => ut_def t ω
  rw [e]; exact hI

/-! ### The singular part -/

/-- A measurable function of a progressive process is progressive. -/
theorem prog_comp {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓗 u) {F : ℝ → ℝ}
    (hF : Measurable F) : IsStronglyProgressive 𝓗 fun s ω => F (u s ω) := fun i =>
  (hF.comp (hu i).measurable).stronglyMeasurable

theorem prog_of_cont {u : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable[𝓗 t] (u t))
    (hc : ∀ ω, Continuous (u · ω)) : IsStronglyProgressive 𝓗 u :=
  StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hm t).stronglyMeasurable) hc

theorem measurable_cot : Measurable Real.cot := by
  have e : Real.cot = fun y => Real.cos y / Real.sin y := funext Real.cot_eq_cos_div_sin
  rw [e]
  exact Real.measurable_cos.div Real.measurable_sin

/-- The density of the singular part as a process. -/
def Rdt (p : Prm) (ρ : ℝ) (a0 : Ω → ℝ) (w g : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  At p a0 w s ω * (Zt p w s ω ^ 2 + 1) * (ρ * Zt p w s ω - ρ * Real.cot (g s ω / 2)) / 4

theorem Rt_def (ρ : ℝ) (t : ℝ≥0) (ω : Ω) :
    Rt p ρ a0 w g t ω = ∫ v in (0 : ℝ)..t, Rdt p ρ a0 w g v.toNNReal ω := by
  rw [Rt, Rp]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le t.coe_nonneg] at hv
  simp only [Rd, Rdt, Zt_eq ω hv.1, At_eq ω hv.1, kg, rp]

theorem prog_Rdt (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (ha : Measurable[𝓗 0] a0) (hε : 0 < p.ε) (hεπ : p.ε < π) (ρ : ℝ) :
    IsStronglyProgressive 𝓗 (Rdt p ρ a0 w g) := by
  have hA := prog_of_cont (measurable_At hwm hwc ha hε hεπ) (continuous_At hwc hε hεπ)
  have hZ := prog_of_cont (measurable_Zt hwm hwc hε hεπ) (continuous_Zt hwc hε hεπ)
  have hg := prog_of_cont (fun t => (hgm t).measurable) hgc
  have hk := prog_comp hg (F := fun y => Real.cot (y / 2))
    (measurable_cot.comp (measurable_id.div_const 2))
  have hZ2 := prog_comp hZ (F := fun z => z ^ 2 + 1) (by fun_prop)
  have hρZ := prog_comp hZ (F := fun z => ρ * z) (by fun_prop)
  have hρk := prog_comp hk (F := fun z => ρ * z) (by fun_prop)
  have h := ((hA.mul hZ2).mul (hρZ.sub hρk))
  have h4 := prog_comp h (F := fun z => z / 4) (by fun_prop)
  exact h4

theorem measurable_Rt (hwm : StronglyAdapted 𝓗 w) (hwc : ∀ ω, Continuous (w · ω))
    (hgm : StronglyAdapted 𝓗 g) (hgc : ∀ ω, Continuous (g · ω))
    (ha : Measurable[𝓗 0] a0) (hε : 0 < p.ε) (hεπ : p.ε < π) (ρ : ℝ) (t : ℝ≥0) :
    Measurable[𝓗 t] (Rt p ρ a0 w g t) := by
  have h := InteractingSLE.ZhanGT4.A1Asm.measurable_integral_of_progressive
    (prog_Rdt hwm hwc hgm hgc ha hε hεπ ρ) t
  have e : Rt p ρ a0 w g t = fun ω => ∫ v in (0 : ℝ)..t, Rdt p ρ a0 w g v.toNNReal ω :=
    funext fun ω => Rt_def ρ t ω
  rw [e]; exact h

end IGBlueprint.Lib.ChartProc
