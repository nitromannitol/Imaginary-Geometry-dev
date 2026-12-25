import IGBlueprint.Lib.PrintedR4AEndPicard
import IGBlueprint.Lib.PrintedR4AEndPoint
import QuantumZipper.Proofs.RS.RealAlive

/-!
# The added force point, followed until its angle leaves the good range
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Real
open QuantumZipper.RS (realDrift lipschitz_realDrift abs_realDrift_le)
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndSigma

open IGBlueprint.PrintedIV.EndPoint

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The flow, the driver and the clock after a stopping time `τ`, followed up to `ρ`. -/
structure In (𝓖 : Filtration ℝ≥0 mΩ) where
  ξ : ℝ≥0 → Ω → ℂ
  Wt : ℝ≥0 → Ω → ℝ
  ck : ℝ≥0 → Ω → ℝ
  τ : Ω → ℝ≥0
  ρ : Ω → ℝ≥0
  L : ℝ
  adξ : ∀ t, Measurable[𝓖 t] (ξ t)
  adW : ∀ t, Measurable[𝓖 t] (Wt t)
  adk : ∀ t, Measurable[𝓖 t] (ck t)
  cξ : ∀ ω, Continuous fun t => ξ t ω
  cW : ∀ ω, Continuous fun t => Wt t ω
  ckc : ∀ ω, Continuous fun t => ck t ω
  pos : ∀ t ω, 0 < (ξ t ω).im
  hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0)
  hρ : IsStoppingTime 𝓖 fun ω => (ρ ω : WithTop ℝ≥0)
  le : ∀ ω, τ ω ≤ ρ ω
  hL : 0 < L
  him : ∀ ω s, s ≤ ρ ω → ((ξ s ω).im)⁻¹ ≤ L

namespace In

variable {𝓖 : Filtration ℝ≥0 mΩ} (I : In 𝓖)

def δ : ℝ := sin (π / 8) / (2 * I.L)

theorem δ_pos : 0 < I.δ := div_pos sin_eighth_pos (mul_pos two_pos I.hL)

theorem adapted_at_min {β : Type*} [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β] {u : ℝ≥0 → Ω → β} (hu : ∀ t, StronglyMeasurable[𝓖 t] (u t))
    (huc : ∀ ω, Continuous fun t => u t ω) (t : ℝ≥0) :
    StronglyMeasurable[𝓖 t] fun ω => u (min t (I.τ ω)) ω := by
  have hp := StronglyAdapted.isStronglyProgressive_of_continuous (f := 𝓖) hu huc
  have h := (hp.stoppedProcess I.hτ).stronglyAdapted t
  have e : (fun ω => u (min t (I.τ ω)) ω)
      = stoppedProcess u (fun ω => (I.τ ω : WithTop ℝ≥0)) t := by
    funext ω
    simp only [stoppedProcess, ← WithTop.coe_min]
    rfl
  rw [e]
  exact h

/-- The data of the integral equation for the side `e`. -/
def Xp (e : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  uu e (I.ξ (min s (I.τ ω)) ω) - e * (I.Wt s ω - I.Wt (min s (I.τ ω)) ω)

theorem cont_uu (e : ℝ) (ω : Ω) : Continuous fun t => uu e (I.ξ t ω) := by
  have harg : Continuous fun t => (I.ξ t ω).arg :=
    continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (f := fun s => I.ξ s ω)
      (Complex.continuousAt_arg (Or.inr (I.pos t ω).ne')) (I.cξ ω).continuousAt
  have hbb : Continuous fun t => bb e (I.ξ t ω) := by
    unfold bb
    split_ifs
    · exact (harg.add continuous_const).min continuous_const
    · exact (harg.sub continuous_const).max continuous_const
  unfold uu
  exact continuous_const.mul ((Complex.continuous_re.comp (I.cξ ω)).sub
    ((Complex.continuous_im.comp (I.cξ ω)).mul ((continuous_cos.comp hbb).div
      (continuous_sin.comp hbb) fun t => (sin_bb_pos (I.pos t ω)).ne')))

theorem meas_uu (e : ℝ) : Measurable fun w : ℂ => uu e w := by
  unfold uu bb
  split_ifs <;> fun_prop

theorem adapted_Xp (e : ℝ) (t : ℝ≥0) : Measurable[𝓖 t] (I.Xp e t) := by
  have h1 := (I.adapted_at_min (fun t => (I.adξ t).stronglyMeasurable) I.cξ t).measurable
  have h2 := (I.adapted_at_min (fun t => (I.adW t).stronglyMeasurable) I.cW t).measurable
  exact ((meas_uu e).comp h1).sub (((I.adW t).sub h2).const_mul e)

theorem cont_Xp (e : ℝ) (ω : Ω) : Continuous fun t => I.Xp e t ω := by
  have hm : Continuous fun t : ℝ≥0 => min t (I.τ ω) := continuous_id.min continuous_const
  exact ((I.cont_uu e ω).comp hm).sub
    (continuous_const.mul ((I.cW ω).sub ((I.cW ω).comp hm)))

theorem exists_U (e : ℝ) : ∃ U : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[𝓖 t] (U t)) ∧
    (∀ ω, Continuous fun t => U t ω) ∧
      ∀ t ω, U t ω = I.Xp e t ω + ∫ r in (0 : ℝ)..t, EndPicard.gate I.τ (realDrift I.δ) U ω r :=
  EndPicard.exists_solution (I.adapted_Xp e) (I.cont_Xp e) I.hτ (lipschitz_realDrift I.δ_pos)
    (M := 2 / I.δ) fun x => abs_realDrift_le I.δ_pos x

/-- The distance from the driver to the added point. -/
def U (e : ℝ) : ℝ≥0 → Ω → ℝ := Classical.choose (I.exists_U e)

theorem adU (e : ℝ) (t : ℝ≥0) : Measurable[𝓖 t] (I.U e t) := (Classical.choose_spec (I.exists_U e)).1 t

theorem cU (e : ℝ) (ω : Ω) : Continuous fun t => I.U e t ω := (Classical.choose_spec (I.exists_U e)).2.1 ω

theorem eqU (e : ℝ) (t : ℝ≥0) (ω : Ω) : I.U e t ω
    = I.Xp e t ω + ∫ r in (0 : ℝ)..t, EndPicard.gate I.τ (realDrift I.δ) (I.U e) ω r :=
  (Classical.choose_spec (I.exists_U e)).2.2 t ω

theorem U_le_tau (e : ℝ) {s : ℝ≥0} {ω : Ω} (hs : s ≤ I.τ ω) : I.U e s ω = uu e (I.ξ s ω) := by
  have h0 : ∫ r in (0 : ℝ)..s, EndPicard.gate I.τ (realDrift I.δ) (I.U e) ω r = 0 := by
    rw [intervalIntegral.integral_of_le s.coe_nonneg]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    exact if_neg (not_lt.2 (hr.2.trans (NNReal.coe_le_coe.2 hs)))
  rw [I.eqU, h0, add_zero, Xp, min_eq_left hs, sub_self, mul_zero, sub_zero]

def gm (e : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ := gam e (I.ξ s ω) (I.U e s ω)

theorem cont_gm (e : ℝ) (ω : Ω) : Continuous fun t => I.gm e t ω := by
  have harg : ∀ f : ℝ≥0 → ℂ, Continuous f → (∀ t, (f t).im ≠ 0) → Continuous fun t => (f t).arg :=
    fun f hf h0 => continuous_iff_continuousAt.2 fun t =>
      (Complex.continuousAt_arg (Or.inr (h0 t))).comp hf.continuousAt
  have h1 := harg _ (I.cξ ω) fun t => (I.pos t ω).ne'
  have h2 := harg (fun t => I.ξ t ω - ((e * I.U e t ω : ℝ) : ℂ))
    ((I.cξ ω).sub (Complex.continuous_ofReal.comp (continuous_const.mul (I.cU e ω))))
    fun t => by simpa using (I.pos t ω).ne'
  unfold gm gam
  exact (continuous_const.mul (h1.sub h2)).add continuous_const

theorem adapted_gm (e : ℝ) (t : ℝ≥0) : Measurable[𝓖 t] (I.gm e t) := by
  unfold gm gam
  exact ((Complex.measurable_arg.comp (I.adξ t)).sub (Complex.measurable_arg.comp
    ((I.adξ t).sub (Complex.measurable_ofReal.comp ((I.adU e t).const_mul e))))).const_mul 2
      |>.add_const _

/-- Negative while the angle and the clock have moved little since `τ`. -/
def Z (e : ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  max (|I.gm e s ω - I.gm e (min s (I.τ ω)) ω| - 1 / 2) (I.ck s ω - I.ck (min s (I.τ ω)) ω - 1)

theorem cont_Z (e : ℝ) (ω : Ω) : Continuous fun t => I.Z e t ω := by
  have hm : Continuous fun t : ℝ≥0 => min t (I.τ ω) := continuous_id.min continuous_const
  exact (((I.cont_gm e ω).sub ((I.cont_gm e ω).comp hm)).abs.sub continuous_const).max
    (((I.ckc ω).sub ((I.ckc ω).comp hm)).sub continuous_const)

theorem adapted_Z (e : ℝ) (t : ℝ≥0) : Measurable[𝓖 t] (I.Z e t) := by
  have h1 := (I.adapted_at_min (fun t => (I.adapted_gm e t).stronglyMeasurable)
    (I.cont_gm e) t).measurable
  have h2 := (I.adapted_at_min (fun t => (I.adk t).stronglyMeasurable) I.ckc t).measurable
  exact ((continuous_abs.measurable.comp ((I.adapted_gm e t).sub h1)).sub_const _).max
    (((I.adk t).sub h2).sub_const _)

theorem Z_neg_of_le (e : ℝ) {s : ℝ≥0} {ω : Ω} (hs : s ≤ I.τ ω) : I.Z e s ω < 0 := by
  unfold Z
  rw [min_eq_left hs, sub_self, sub_self, abs_zero]
  norm_num

/-- The stopping time of the side `e`. -/
def σ (e : ℝ) (ω : Ω) : ℝ≥0 := sInf ({s | 0 ≤ I.Z e s ω} ∪ Ici (I.ρ ω))

theorem σ_mem (e : ℝ) (ω : Ω) : 0 ≤ I.Z e (I.σ e ω) ω ∨ I.ρ ω ≤ I.σ e ω := by
  have hc : IsClosed ({s | 0 ≤ I.Z e s ω} ∪ Ici (I.ρ ω)) :=
    (isClosed_le continuous_const (I.cont_Z e ω)).union isClosed_Ici
  exact hc.csInf_mem ⟨I.ρ ω, Or.inr self_mem_Ici⟩ (OrderBot.bddBelow _)

theorem σ_le (e : ℝ) (ω : Ω) : I.σ e ω ≤ I.ρ ω :=
  csInf_le (OrderBot.bddBelow _) (Or.inr self_mem_Ici)

theorem tau_le_σ (e : ℝ) (ω : Ω) : I.τ ω ≤ I.σ e ω := by
  refine le_csInf ⟨I.ρ ω, Or.inr self_mem_Ici⟩ fun s hs => ?_
  rcases hs with hs | hs
  · by_contra h
    exact absurd (I.Z_neg_of_le e (le_of_not_ge h)) (not_lt.2 hs)
  · exact (I.le ω).trans hs

theorem Z_nonpos (e : ℝ) {s : ℝ≥0} {ω : Ω} (hs : s ≤ I.σ e ω) : I.Z e s ω ≤ 0 := by
  by_cases h : s ≤ I.τ ω
  · exact (I.Z_neg_of_le e h).le
  have hlt : ∀ r < I.σ e ω, I.Z e r ω ≤ 0 := fun r hr => by
    have := notMem_of_lt_csInf hr (OrderBot.bddBelow _)
    exact (not_le.1 fun h' => this (Or.inl h')).le
  have h0 : (I.σ e ω) ≠ 0 := fun h0 => h (hs.trans_eq h0 |>.trans zero_le)
  have hcl : closure (Iio (I.σ e ω)) ⊆ {r | I.Z e r ω ≤ 0} :=
    closure_minimal hlt (isClosed_le (I.cont_Z e ω) continuous_const)
  rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 h0⟩] at hcl
  exact hcl hs

theorem isStoppingTime_σ (e : ℝ) : IsStoppingTime 𝓖 fun ω => (I.σ e ω : WithTop ℝ≥0) := by
  intro t
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have hE : {ω | (I.σ e ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
      = {ω | (I.ρ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
        ∪ ⋂ k : ℕ, ⋃ j : ℕ, {ω | -(1 / ((k : ℝ) + 1)) < I.Z e (min (d j) t) ω} := by
    ext ω
    simp only [mem_setOf_eq, WithTop.coe_le_coe, mem_union, mem_iInter, mem_iUnion]
    constructor
    · intro h
      rcases I.σ_mem e ω with h1 | h1
      swap
      · exact Or.inl (h1.trans h)
      refine Or.inr fun k => ?_
      have ho : IsOpen {s | -(1 / ((k : ℝ) + 1)) < I.Z e (min s t) ω} :=
        isOpen_lt continuous_const ((I.cont_Z e ω).comp (continuous_id.min continuous_const))
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
      obtain ⟨j, hj⟩ := hd.exists_mem_open ho
        ⟨I.σ e ω, show _ < I.Z e (min (I.σ e ω) t) ω by rw [min_eq_left h]; linarith⟩
      exact ⟨j, hj⟩
    · rintro (h | h)
      · exact (I.σ_le e ω).trans h
      obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le : (0 : ℝ≥0) ≤ t))
        (I.cont_Z e ω).continuousOn
      have h0 : 0 ≤ I.Z e s ω := by
        by_contra hc
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.2 (not_le.1 hc))
        obtain ⟨j, hj⟩ := h k
        have := hmax (show min (d j) t ∈ Icc 0 t from ⟨zero_le, min_le_right _ _⟩)
        simp only [mem_setOf_eq] at this
        linarith
      exact (csInf_le (OrderBot.bddBelow _) (Or.inl h0 : s ∈ _)).trans hs.2
  show MeasurableSet[𝓖 t] {ω | (I.σ e ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
  rw [hE]
  exact (I.hρ t).union (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun j =>
    measurableSet_lt measurable_const
      ((I.adapted_Z e _).mono (𝓖.mono (min_le_right _ _)) le_rfl))

/-- The side chosen by the angle at `τ`. -/
def side (ω : Ω) : ℝ := if (I.ξ (I.τ ω) ω).arg ≤ π / 2 then 1 else -1

theorem side_or (ω : Ω) : I.side ω = 1 ∨ I.side ω = -1 := by
  unfold side
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem good_of_le {ω : Ω} {s : ℝ≥0} (h1 : I.τ ω ≤ s) (h2 : s ≤ I.σ (I.side ω) ω) :
    |I.gm (I.side ω) s ω - π| ≤ 5 / 8 ∧ Good (I.side ω) (I.ξ s ω) (I.U (I.side ω) s ω)
      ∧ 2 * I.δ ≤ I.U (I.side ω) s ω := by
  set e := I.side ω with he
  have hz := I.Z_nonpos e h2
  have h3 : |I.gm e s ω - I.gm e (I.τ ω) ω| ≤ 1 / 2 := by
    have := (le_max_left _ _).trans hz
    rw [min_eq_right h1] at this
    linarith
  have h4 := gam_start (ε := e) (I.pos (I.τ ω) ω) (by rw [he]; rfl)
  have h5 : I.gm e (I.τ ω) ω = gam e (I.ξ (I.τ ω) ω) (uu e (I.ξ (I.τ ω) ω)) := by
    rw [gm, I.U_le_tau e le_rfl]
  rw [← h5] at h4
  have h6 : |I.gm e s ω - π| ≤ 5 / 8 := by
    rw [abs_le] at h3 ⊢
    exact ⟨by linarith [h4.1, h3.1], by linarith [h4.2, h3.2]⟩
  have hg : Good e (I.ξ s ω) (I.U e s ω) := by
    have := abs_le.1 h6
    have hp := pi_gt_three
    exact ⟨show π / 4 ≤ I.gm e s ω by linarith [this.1],
      show I.gm e s ω ≤ 7 * π / 4 by linarith [this.2]⟩
  refine ⟨h6, hg, ?_⟩
  have hb := good_bound (I.side_or ω) (I.pos s ω) hg
  have him := I.him ω s (h2.trans (I.σ_le e ω))
  have h7 : I.L⁻¹ ≤ (I.ξ s ω).im := inv_le_of_inv_le₀ (I.pos s ω) him
  have e2 : 2 * I.δ = I.L⁻¹ * sin (π / 8) := by
    have := I.hL.ne'
    unfold δ
    field_simp
  rw [e2]
  exact (mul_le_mul_of_nonneg_right h7 sin_eighth_pos.le).trans hb

end In

end IGBlueprint.PrintedIV.EndSigma
