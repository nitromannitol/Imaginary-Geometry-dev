import MoT.S07HC
import MoT.S07HD

/-!
# S07H, file G: the state process

`Drive`: the reverse driver from a Brownian motion `B` and a density `c` (`= cot (gap/2)`): `α_t = u₀ - (r/2) ∫₀ᵗ c`,
`β_t = v₀ - ∫₀ᵗ c`, the driving angle is `α + γ B`, the force angle `β`. The state of two points is absolutely continuous, by the
definition of `lq`, and its generator annihilates the observables.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S07H

open InteractingSLE.Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `s⁺`-integral of the density. -/
def Ic (c : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ := ∫ s in (0 : ℝ)..t, c s ω

def alp (r : ℝ) (u₀ : Ω → ℝ) (c : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ := u₀ ω - r / 2 * Ic c (max t 0) ω
def bet (v₀ : Ω → ℝ) (c : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ := v₀ ω - Ic c (max t 0) ω
/-- The driving angle on the whole line, constant before time zero. -/
def dri (γ r : ℝ) (B : ℝ≥0 → Ω → ℝ) (u₀ : Ω → ℝ) (c : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ := alp r u₀ c t ω + γ * B t.toNNReal ω

/-- The reverse driver. -/
structure Drive (γ r : ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (u₀ v₀ : Ω → ℝ) (c : ℝ → Ω → ℝ) : Prop where
  bm : InteractingSLE.IsFilteredBrownianReal 𝓕 B P
  contB : ∀ ω, Continuous (B · ω)
  zeroB : ∀ ω, B 0 ω = 0
  mu : Measurable[𝓕 0] u₀
  mv : Measurable[𝓕 0] v₀
  bu : ∀ ω, |u₀ ω| ≤ 10
  bv : ∀ ω, |v₀ ω| ≤ 10
  intc : ∀ ω s t, IntervalIntegrable (c · ω) volume s t
  mA : ∀ t : ℝ≥0, Measurable[𝓕 t] fun ω => ∫ s in (0 : ℝ)..t, c s ω
  mI : ∀ t : ℝ≥0, Measurable[𝓕 t] fun ω => ∫ s in (0 : ℝ)..t, |c s ω|
  rel : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ, 0 < s → cis (bet v₀ c s ω - dri γ r B u₀ c s ω) ≠ 1 ∧
    radQ (cis (bet v₀ c s ω - dri γ r B u₀ c s ω)) = Complex.I * c s ω

variable {γ r : ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {u₀ v₀ : Ω → ℝ} {c : ℝ → Ω → ℝ}

namespace Drive

variable (H : Drive γ r 𝓕 P B u₀ v₀ c)
include H

theorem contI (ω : Ω) : Continuous fun t => Ic c t ω := intervalIntegral.continuous_primitive (H.intc ω) 0

theorem contα (ω : Ω) : Continuous fun t => alp r u₀ c t ω := by
  have := H.contI ω; unfold alp; fun_prop

theorem contβ (ω : Ω) : Continuous fun t => bet v₀ c t ω := by
  have := H.contI ω; unfold bet; fun_prop

theorem contU (ω : Ω) : Continuous fun t => dri γ r B u₀ c t ω := by
  have := H.contα ω; have := H.contB ω; unfold dri; fun_prop

theorem mα (t : ℝ≥0) : Measurable[𝓕 t] (alp r u₀ c t) := by
  have e : alp r u₀ c t = fun ω => u₀ ω - r / 2 * ∫ s in (0 : ℝ)..t, c s ω := by
    funext ω; rw [alp, Ic, max_eq_left t.coe_nonneg]
  rw [e]
  exact (H.mu.mono (𝓕.mono zero_le) le_rfl).sub ((H.mA t).const_mul _)

theorem mβ (t : ℝ≥0) : Measurable[𝓕 t] (bet v₀ c t) := by
  have e : bet v₀ c t = fun ω => v₀ ω - ∫ s in (0 : ℝ)..t, c s ω := by
    funext ω; rw [bet, Ic, max_eq_left t.coe_nonneg]
  rw [e]
  exact (H.mv.mono (𝓕.mono zero_le) le_rfl).sub (H.mA t)

theorem mU {t : ℝ≥0} (s : ℝ) (hs : s ≤ t) : Measurable[𝓕 t] (dri γ r B u₀ c s) := by
  have h : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs
  have e : dri γ r B u₀ c s = fun ω => alp r u₀ c s.toNNReal ω + γ * B s.toNNReal ω := by
    funext ω; simp only [dri, alp, Real.coe_toNNReal', max_eq_left (le_max_right s 0)]
  rw [e]
  exact ((H.mα _).mono (𝓕.mono h) le_rfl).add (((H.bm.2.1 _).mono (𝓕.mono h) le_rfl).const_mul _)

end Drive

/-- The driver along `ω`. -/
abbrev uu (γ r : ℝ) (B : ℝ≥0 → Ω → ℝ) (u₀ : Ω → ℝ) (c : ℝ → Ω → ℝ) (ω : Ω) : ℝ → ℝ := fun s => dri γ r B u₀ c s ω

/-- The state of the two points `z`, `z'`. -/
def state (γ r : ℝ) (B : ℝ≥0 → Ω → ℝ) (u₀ v₀ : Ω → ℝ) (c : ℝ → Ω → ℝ) (z z' : ℂ) (t : ℝ≥0) (ω : Ω) : St :=
  let u := uu γ r B u₀ c ω
  ((lq u t z 0, lq u t z' 0, lq u t z z'), (lq u t z z, lq u t z' z'), (alp r u₀ c t ω, bet v₀ c t ω, (t : ℝ)))

/-- Its velocity. -/
def vel (γ r : ℝ) (B : ℝ≥0 → Ω → ℝ) (u₀ : Ω → ℝ) (c : ℝ → Ω → ℝ) (z z' : ℂ) (s : ℝ) (ω : Ω) : St :=
  let x := xr (uu γ r B u₀ c ω) s z
  let y := xr (uu γ r B u₀ c ω) s z'
  ((-EE x 0, -EE y 0, -EE x y), (-EE x x, -EE y y), (-(r / 2 * c s ω), -c s ω, 1))

theorem int_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ → E} {g : ℝ → F} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s => (f s, g s)) volume a b ∧ ∫ s in a..b, (f s, g s) = (∫ s in a..b, f s, ∫ s in a..b, g s) := by
  have h : IntervalIntegrable (fun s => (f s, g s)) volume a b := ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩
  refine ⟨h, Prod.ext ?_ ?_⟩
  · exact ((ContinuousLinearMap.fst ℝ E F).intervalIntegral_comp_comm h).symm
  · exact ((ContinuousLinearMap.snd ℝ E F).intervalIntegral_comp_comm h).symm

namespace Drive

variable (H : Drive γ r 𝓕 P B u₀ v₀ c)
include H

theorem xr_center (ω : Ω) (s : ℝ) : xr (uu γ r B u₀ c ω) s 0 = 0 := by rw [xr, fl_center (H.contU ω), zero_mul]

/-- **The state is the integral of its velocity.** -/
theorem state_eq {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) (ω : Ω) (t : ℝ≥0) :
    IntervalIntegrable (vel γ r B u₀ c z z' · ω) volume 0 t ∧
    state γ r B u₀ v₀ c z z' t ω = state γ r B u₀ v₀ c z z' 0 ω + ∫ s in (0 : ℝ)..t, vel γ r B u₀ c z z' s ω := by
  have hu := H.contU ω
  have h0 : (0 : ℂ) ∈ D := mem_D.2 (by simp)
  have hE {a b : ℂ} (ha : a ∈ D) (hb : b ∈ D) :
      IntervalIntegrable (fun s => -EE (xr (uu γ r B u₀ c ω) s a) (xr (uu γ r B u₀ c ω) s b)) volume 0 t ∧
      ∫ s in (0 : ℝ)..t, -EE (xr (uu γ r B u₀ c ω) s a) (xr (uu γ r B u₀ c ω) s b) = lq (uu γ r B u₀ c ω) t a b :=
    ⟨(continuous_EE_path hu ha hb).neg.intervalIntegrable _ _, by rw [intervalIntegral.integral_neg, lq]⟩
  have hx0 := H.xr_center ω
  have e1 := hE hz h0
  have e2 := hE hz' h0
  simp only [hx0] at e1 e2
  have e3 := hE hz hz'
  have e4 := hE hz hz
  have e5 := hE hz' hz'
  have hc := H.intc ω 0 t
  have e6 : IntervalIntegrable (fun s => -(r / 2 * c s ω)) volume 0 t := (hc.const_mul _).neg
  have e7 : IntervalIntegrable (fun s => -c s ω) volume 0 t := hc.neg
  have e8 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 t := intervalIntegrable_const
  have p1 := int_prod e2.1 e3.1
  have p2 := int_prod e1.1 p1.1
  have p3 := int_prod e4.1 e5.1
  have p4 := int_prod e7 e8
  have p5 := int_prod e6 p4.1
  have p6 := int_prod p3.1 p5.1
  have p7 := int_prod p2.1 p6.1
  refine ⟨p7.1, ?_⟩
  have e : ∫ s in (0 : ℝ)..t, vel γ r B u₀ c z z' s ω = _ := p7.2
  rw [e, p2.2, p1.2, p6.2, p3.2, p5.2, p4.2, e1.2, e2.2, e3.2, e4.2, e5.2]
  simp only [state, NNReal.coe_zero, lq_zero, Prod.mk_add_mk, zero_add, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    alp, bet, Ic, max_self, max_eq_left t.coe_nonneg, intervalIntegral.integral_same, mul_zero, neg_zero, add_zero, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, sub_eq_add_neg]

theorem adapted_state {z z' : ℂ} (hz : z ∈ D) (hz' : z' ∈ D) (t : ℝ≥0) : Measurable[𝓕 t] (state γ r B u₀ v₀ c z z' t) := by
  have h0 : (0 : ℂ) ∈ D := mem_D.2 (by simp)
  have h {a b : ℂ} (ha : a ∈ D) (hb : b ∈ D) : Measurable[𝓕 t] fun ω => lq (uu γ r B u₀ c ω) t a b :=
    @measurable_lq Ω (𝓕 t) _ H.contU t t.coe_nonneg (fun s hs => H.mU s hs) a b ha hb
  exact ((h hz h0).prodMk ((h hz' h0).prodMk (h hz hz'))).prodMk (((h hz hz).prodMk (h hz' hz')).prodMk
    ((H.mα t).prodMk ((H.mβ t).prodMk (@measurable_const _ _ _ (𝓕 t) _))))

end Drive

end MoT.S07H
