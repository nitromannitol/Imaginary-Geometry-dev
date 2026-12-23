import IGBlueprint.Lib.N33_1FinIDom
import IGBlueprint.Lib.N33_1FinIHit
import IGBlueprint.Lib.N16_1FinClock

/-!
# Node 33.1: the chord up to its visit of `u` is the radial path

`tip_eq`: the radial tips are the points of the chord read in the disk. `crv_eq`: the initial part of the chord up to
the visit of `u` is the image of the path of the radial driver.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (fwdMap fwdHull logDerivFwd)
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (Nice tauI_cases)

local notation "I" => unitInterval

/-- **A change of clock.** The part up to `T₀` run through an increasing clock onto `[0, T₀)`. -/
theorem reclock {ℓ : ℝ≥0 → ℝ≥0} {T₀ : ℝ≥0} (hm : StrictMono ℓ) (hr : range ℓ = Iio T₀) (hT0 : 0 < T₀) :
    ∃ ψ : I → I, Continuous ψ ∧ Monotone ψ ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧
      ∀ r, N6_1C.tmul (N15_1.tauI T₀) (ψ (N15_1.tauI r)) = N15_1.tauI (ℓ r) := by
  set α := N15_1.tauI T₀ with hα
  have hα0 : 0 < (α : ℝ) := by
    show 0 < (T₀ : ℝ) / (1 + T₀)
    have : (0 : ℝ) < T₀ := hT0
    positivity
  have hℓ : ∀ t, ℓ t < T₀ := fun t => by
    have : ℓ t ∈ range ℓ := ⟨t, rfl⟩
    rwa [hr] at this
  have hmem : ∀ r, (N15_1.tauI (ℓ r) : ℝ) / α ∈ I := fun r => by
    refine ⟨div_nonneg (N15_1.tauI _).2.1 hα0.le, (div_le_one hα0).2 ?_⟩
    exact Subtype.coe_le_coe.2 (N15_1.tau_strictMono.monotone (hℓ r).le)
  let ψ : I → I := fun u => if h : (u : ℝ) < 1 then ⟨_, hmem (((u : ℝ) / (1 - u)).toNNReal)⟩ else 1
  have hψ1 : ψ 1 = 1 := by simp [ψ]
  have hψt : ∀ t, ψ (N15_1.tauI t) = ⟨_, hmem t⟩ := by
    intro t
    have hr : (N15_1.tauI t : ℝ) / (1 - N15_1.tauI t) = t := by
      have h1 : 0 < 1 + (t : ℝ) := by linarith [t.2]
      show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t
      field_simp; ring
    simp only [ψ, N15_1.tau_lt_one, dite_true, hr, Real.toNNReal_coe]
  have hψm : Monotone ψ := by
    intro u w huw
    rcases tauI_cases w with rfl | ⟨t', rfl⟩
    · rw [hψ1]; exact unitInterval.le_one'
    rcases tauI_cases u with rfl | ⟨t, rfl⟩
    · exact absurd (Subtype.coe_le_coe.2 huw) (not_le.2 (N15_1.tau_lt_one t'))
    · rw [hψt, hψt]
      refine Subtype.coe_le_coe.1 (div_le_div_of_nonneg_right ?_ hα0.le)
      exact Subtype.coe_le_coe.2 (N15_1.tau_strictMono.monotone
        (hm.monotone (N15_1.tau_strictMono.le_iff_le.1 huw)))
  have hψs : Function.Surjective ψ := by
    intro w
    rcases w.2.2.lt_or_eq with hw | hw
    · have h1 : (w : ℝ) * α < α := by nlinarith
      obtain ⟨t, ht⟩ := N15_1.tau_surj (mul_nonneg w.2.1 α.2.1) (h1.trans_le α.2.2)
      have h2 : t < T₀ := by
        rw [← N15_1.tau_strictMono.lt_iff_lt]
        exact Subtype.coe_lt_coe.1 (by rw [ht]; exact h1)
      obtain ⟨r, rfl⟩ : t ∈ range ℓ := by rw [hr]; exact h2
      refine ⟨N15_1.tauI r, ?_⟩
      rw [hψt]
      exact Subtype.ext (show (N15_1.tauI (ℓ r) : ℝ) / α = w by rw [ht]; field_simp)
    · exact ⟨1, by rw [hψ1]; exact Subtype.ext hw.symm⟩
  have hψ0 : ψ 0 = 0 := by
    obtain ⟨u, hu⟩ := hψs 0
    exact le_antisymm ((hψm (show (0 : I) ≤ u from u.2.1)).trans_eq hu) (ψ 0).2.1
  refine ⟨ψ, hψm.continuous_of_surjective hψs, hψm, hψ0, hψ1, fun r => ?_⟩
  rw [hψt]
  exact Subtype.ext (by show (α : ℝ) * (_ / α) = _; field_simp)

variable {a : Stage} {u : ℂ} {τ : ℝ}

/-- **The radial tips.** -/
theorem tip_eq (ha : Nice a) (h : Blow a.realDriver u τ) (s : ℝ≥0) :
    radialTip (rW a.realDriver u) s = hd u (a.η (tm a.realDriver u s).toNNReal) := by
  have hS : (0 : ℝ) ≤ s + 1 := by positivity
  have hw := h.window hS
  have h0 := h.tm_nonneg hS
  have hc0 : SW.chordDriver (rA a.realDriver u) (rC a.realDriver u) (rTh a.realDriver u) (rW a.realDriver u)
      (tm a.realDriver u) (s + 1) 0 = 0 := by rw [h.chord_eq hS ⟨le_rfl, h0⟩, h.zero]
  obtain ⟨h1, h2⟩ := IGBlueprint.Lib.RadialChordal.window_trace hw (Wc := a.W) (fun v hv => by
    rw [h.chord_eq hS ⟨v.coe_nonneg, hv⟩]; show _ = a.W _; rw [Real.toNNReal_coe]) ha.trace
  rw [hw.radialTip_eq hc0 h1 h2 (t := s) (by linarith)]
  obtain ⟨e1, e2, e3⟩ := h.at_zero
  have hc : cis fullTurn = 1 := by
    unfold cis fullTurn; push_cast; exact Complex.exp_two_pi_mul_I
  rw [e1, e2, e3, hc, SW.mobInv, one_mul, hd]
  have hu : (u.im : ℂ) ≠ 0 := by exact_mod_cast h.mem.ne'
  have f1 : ∀ y : ℂ, (y - u.re) / u.im - Complex.I = (y - u) / u.im := fun y => by
    field_simp; apply Complex.ext <;> simp
  have f2 : ∀ y : ℂ, (y - u.re) / u.im + Complex.I = (y - star u) / u.im := fun y => by
    field_simp; apply Complex.ext <;> simp
  rw [f1, f2, div_div_div_cancel_right₀ hu]

/-- The chord does not visit `u` before `τ`. -/
theorem not_before (ha : Nice a) (h : Blow a.realDriver u τ) {t : ℝ≥0} (ht : (t : ℝ) < τ) : a.η t ≠ u := fun e =>
  (h.live t t.coe_nonneg ht).2 (visited_mem ha h.mem t.coe_nonneg (by rwa [Real.toNNReal_coe]))

theorem continuousOn_chart (u : ℂ) : ContinuousOn (diskToHalf u) (pt '' {z : ℂ | z ≠ 1}) := by
  rintro _ ⟨z, hz, rfl⟩
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have h1 : Tendsto (fun z => diskToHalf u (pt z)) (𝓝 z) (𝓝 (diskToHalf u (pt z))) := by
    rw [diskToHalf_pt hz]
    refine ((OnePoint.continuous_coe.tendsto _).comp (hasDerivAt_dh hz1).continuousAt.tendsto).congr' ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy using (diskToHalf_pt hy).symm
  refine ContinuousAt.continuousWithinAt ?_
  show Tendsto _ (𝓝 (pt z)) _
  rw [show 𝓝 (pt z) = map pt (𝓝 z) from OnePoint.nhds_coe_eq z]
  exact h1

/-- **The chord up to its visit of `u` is the radial path.** -/
theorem crv_eq (ha : Nice a) (h : Blow a.realDriver u τ) (he : a.η τ.toNNReal = u) {r : Radial}
    (hr : r.W = rW a.realDriver u) : a.path.through {pt u} = r.path.map (diskToHalf u) := by
  set T₀ : ℝ≥0 := τ.toNNReal with hT₀
  have hTτ : (T₀ : ℝ) = τ := Real.coe_toNNReal τ h.pos.le
  have hT0 : 0 < T₀ := Real.toNNReal_pos.2 h.pos
  have hne : ∀ t < T₀, a.η t ≠ a.η T₀ := fun t ht => by
    rw [he]; exact not_before ha h (by rw [← hTτ]; exact_mod_cast ht)
  have hcut := ha.through_eq hne
  rw [he] at hcut
  rw [hcut]
  -- the clock
  set ℓ : ℝ≥0 → ℝ≥0 := fun s => (tm a.realDriver u s).toNNReal with hℓ
  have hℓc : ∀ s, (ℓ s : ℝ) = tm a.realDriver u s := fun s => Real.coe_toNNReal _ (h.tm_nonneg s.coe_nonneg)
  have hℓm : StrictMono ℓ := fun x y hxy => by
    rw [← NNReal.coe_lt_coe, hℓc, hℓc]
    exact h.tm_strict x.coe_nonneg y.coe_nonneg (by exact_mod_cast hxy)
  have hℓr : range ℓ = Iio T₀ := by
    ext t
    constructor
    · rintro ⟨s, rfl⟩
      show ℓ s < T₀
      rw [← NNReal.coe_lt_coe, hℓc, hTτ]; exact h.tm_lt s.coe_nonneg
    · intro (ht : t < T₀)
      have ht' : (t : ℝ) < τ := by rw [← hTτ]; exact_mod_cast ht
      have h0 : 0 ≤ ck a.realDriver u t := by
        rcases t.coe_nonneg.eq_or_lt with h1 | h1
        · rw [← h1, h.ck_zero]
        · rw [← h.ck_zero]; exact (h.ck_lt le_rfl h1 ht').le
      refine ⟨(ck a.realDriver u t).toNNReal, NNReal.coe_injective ?_⟩
      rw [hℓc, Real.coe_toNNReal _ h0, h.tm_ck t.coe_nonneg ht']
  obtain ⟨ψ, hψc, hψm, hψ0, hψ1, hψt⟩ := reclock hℓm hℓr hT0
  set α := N15_1.tauI T₀ with hα
  -- the raw radial path
  have hlt : ∀ x : I, ((N6_1C.tmul α x : I) : ℝ) < 1 := fun x => by
    have h1 : ((N6_1C.tmul α x : I) : ℝ) ≤ α := by
      show (α : ℝ) * x ≤ α
      nlinarith [α.2.1, x.2.2]
    exact h1.trans_lt (N15_1.tau_lt_one T₀)
  let Y : I → ℂ := fun x => a.η (((N6_1C.tmul α x : I) : ℝ) / (1 - (N6_1C.tmul α x : I))).toNNReal
  have hYc : Continuous Y := by
    have h1 : Continuous fun x : I => ((N6_1C.tmul α x : I) : ℝ) := by
      show Continuous fun x : I => (α : ℝ) * x
      fun_prop
    exact ha.cont.comp (continuous_real_toNNReal.comp (h1.div (continuous_const.sub h1) fun x =>
      (sub_pos.2 (hlt x)).ne'))
  have hYim : ∀ x, 0 ≤ (Y x).im := fun x => ha.1.2.1 _ (by rw [ha.2.1]; exact le_top)
  have hu : u ∈ H := h.mem
  have hYn : ∀ x, Y x - star u ≠ 0 := fun x e => by
    have h1 := congrArg Complex.im e
    have h2 : (0 : ℝ) < u.im := hu
    simp at h1; linarith [hYim x]
  have hraw : ∀ x, PathMeasurable.raw a (N6_1C.tmul α x) = pt (Y x) := fun x => by
    rcases tauI_cases (N6_1C.tmul α x) with e | ⟨t, e⟩
    · have := hlt x; rw [e] at this; exact absurd this (lt_irrefl _)
    · have hq : (N15_1.tauI t : ℝ) / (1 - N15_1.tauI t) = t := by
        have h1 : 0 < 1 + (t : ℝ) := by linarith [t.2]
        show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t
        field_simp; ring
      show _ = pt (a.η _)
      rw [e, ha.raw_tau, hq, Real.toNNReal_coe]
  let p : RawCurve := ⟨fun v => pt (hd u (Y (ψ v))), OnePoint.continuous_coe.comp
    (((hYc.comp hψc).sub continuous_const).div ((hYc.comp hψc).sub continuous_const) fun v => hYn _)⟩
  have hp : r.path = Curve.ofRaw p := by
    refine N17_2Chart.ofFun_eq fun v => ?_
    show pt (hd u (Y (ψ v))) = _
    rcases tauI_cases v with rfl | ⟨t, rfl⟩
    · have h1 : N6_1C.tmul α 1 = α := Subtype.ext (by simp [N6_1C.tmul])
      have h2 := hraw 1
      rw [h1, hα, ha.raw_tau, he] at h2
      have h3 : Y 1 = u := (OnePoint.coe_injective h2).symm
      rw [hψ1, h3]
      simp [hd]
    · have hq : (N15_1.tauI t : ℝ) / (1 - N15_1.tauI t) = t := by
        have h1 : 0 < 1 + (t : ℝ) := by linarith [t.2]
        show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t
        field_simp; ring
      have h2 := hraw (ψ (N15_1.tauI t))
      rw [hψt, ha.raw_tau] at h2
      simp only [N15_1.tau_lt_one, ite_true, hq, Real.toNNReal_coe]
      show _ = pt (radialTip r.W t)
      rw [hr, tip_eq ha h, ← OnePoint.coe_injective h2]
  have hK : IsCompact (range p) := isCompact_range p.continuous
  have hKs : range p ⊆ pt '' {z : ℂ | z ≠ 1} := by
    rintro _ ⟨v, rfl⟩
    refine ⟨_, fun e => ?_, rfl⟩
    have h0 := sub_star_ne hu
    have : (Y (ψ v) - u) = Y (ψ v) - star u := (div_eq_one_iff_eq (hYn _)).1 e
    exact h0 (by linear_combination -this)
  rw [hp, N17_2Chart.map_ofRaw hK (fun v => mem_range_self v) ((continuousOn_chart u).mono hKs)]
  refine (N6_3.ofRaw_comp_mono hψc hψm hψ0 hψ1 fun v => ?_).symm
  rw [N17_2Chart.comp_apply]
  show diskToHalf u (pt (hd u (Y (ψ v)))) = PathMeasurable.raw a (N6_1C.tmul α (ψ v))
  obtain ⟨z, hz, e⟩ := hKs (mem_range_self v)
  have e' : z = hd u (Y (ψ v)) := OnePoint.coe_injective e
  rw [← e', diskToHalf_pt hz, e', dh_hd hu (hYn _), hraw]

end IGBlueprint.Lib.N33_1Fin
