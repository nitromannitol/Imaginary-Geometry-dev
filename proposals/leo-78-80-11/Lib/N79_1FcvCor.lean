import IGBlueprint.Lib.N79_1FcvSid
import IGBlueprint.Lib.N79_1FcvTip
import IGBlueprint.Lib.N79_1FogeoExt
import IGBlueprint.Lib.N79_1FogeoBgn

/-!
# `ForeCoverStep` of 79.1: the core

`e` is the first line, `b` a sheet of the second line between the first line and its next sheet, `W` a radial path from `v`, whose tip, at the times when it is
inside, goes to the second line under the chart of `e` at the time `1`, up to a change of the clock `T`. Then the lifted tip goes to the sheet `b` itself
(`core`). `flow_core`: the tip of `W` is continuous. The number of turns is constant in time, and for small times the sides of 29.5 determine it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fcv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N79_1Fogeo
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverTip_exp radialCoverTip_zero)
open IGBlueprint.Lib.N76_10Fin (Flow)
open IGBlueprint.Lib.N79_1RulOrd (Straight exists_global)

variable {e : PlaneRay} {b : ℝ → ℂ} {W : Angle} {T : ℝ≥0 → ℝ} {c : ℝ}

/-- The lifted tip in the cover of the chart. -/
def lft (W : Angle) (c : ℝ) (t : ℝ≥0) : ℂ := radialCoverTip W t + (c : ℂ)

/-- What the core needs from the path and the clock. -/
structure Run (e : PlaneRay) (b : ℝ → ℂ) (W : Angle) (T : ℝ≥0 → ℝ) (c : ℝ) : Prop where
  cont : Continuous W
  gen : ∀ t, diskGenerated W t
  Tc : ContinuousOn T (Ioi 0)
  Tm : StrictMonoOn T (Ioi 0)
  read : ∀ t, 0 < t → radialTip W t ∈ D \ {0} → cexp (Psi e 1 (lft W c t)) = cexp (b (T t))

theorem tip_lft (hc : Continuous W) (hg : ∀ t, diskGenerated W t) (t : ℝ≥0) : radialTip W t = cexp (I * (lft W c t - c)) := by
  rw [lft, add_sub_cancel_right, radialCoverTip_exp hc (hg t)]

theorem lft_H (hc : Continuous W) (hg : ∀ t, diskGenerated W t) {t : ℝ≥0} (h : radialTip W t ∈ D \ {0}) : lft W c t ∈ H := by
  have h1 := h.1
  rw [tip_lft (c := c) hc hg t] at h1
  have h2 : 0 < (lft W c t - c).im := N23_1Fin.exp_mem_D_iff.1 h1
  show 0 < (lft W c t).im
  simpa using h2

/-- At a time inside, the second line is after the closing points, and its lift is the lifted tip up to turns. -/
theorem at_inside (he : Fine e) (h : Mid e.tipLog b) {F : Flattening} (hF : Straight F b) (hR : Run e b W T c) {t : ℝ≥0} (ht : 0 < t)
    (hD : radialTip W t ∈ D \ {0}) : T t ∈ After e b ∧ ∃ m : ℤ, cov e F b (T t) = lft W c t + 2 * π * m := by
  have hy : lft W c t ∈ H := lft_H hR.cont hR.gen hD
  have h1 := hR.read t ht hD
  have h2 : b (T t) ∈ Dm e := by
    show cexp (b (T t)) ∈ e.exterior 1
    rw [← h1]; exact mem_Dm he.gen hy
  have h3 : T t ∈ After e b := fun r hr hcl => late_out he h hcl hr h2
  refine ⟨h3, ?_⟩
  obtain ⟨a1, a2⟩ := cov_spec he h hF h3
  have a3 : cov e F b (T t) ∈ H := im_pos_of he.gen a1 (by rw [a2]; exact h2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have hy' : lft W c t + 2 * π * n ∈ H := by
    show 0 < (lft W c t + 2 * π * n).im
    have : (lft W c t + 2 * π * n).im = (lft W c t).im := by simp
    rw [this]; exact hy
  refine ⟨n, Psi_inj he.gen 1 a3 hy' ?_⟩
  rw [a2, Psi_period, hn]; ring

/-- **The tip is continuous.** -/
theorem flow_core (he : Fine e) (h : Mid e.tipLog b) {F : Flattening} (hF : Straight F b) (hR : Run e b W T c) :
    Flow W ∧ (∀ t, 0 < t → T t ∈ After e b) ∧ ContinuousOn (fun t => cov e F b (T t)) (Ioi 0) ∧
      ∀ t, 0 < t → ∃ m : ℤ, cov e F b (T t) = lft W c t + 2 * π * m := by
  have hA : ∀ t, 0 < t → ∃ u, 0 < u ∧ u < t ∧ T u ∈ After e b := fun t ht => by
    obtain ⟨u, hu, hD⟩ := tip_dense hR.cont hR.gen ht
    exact ⟨u, hu.1, hu.2, (at_inside he h hF hR hu.1 hD).1⟩
  have hAt : ∀ t, 0 < t → T t ∈ After e b := fun t ht r hr => by
    obtain ⟨u, hu, hut, hA⟩ := hA t ht
    exact hA r ((hR.Tm hu ht hut).le.trans hr)
  have hcc : ContinuousOn (fun t => cov e F b (T t)) (Ioi 0) := fun t ht => by
    obtain ⟨u, hu, hut, hA⟩ := hA t ht
    have h1 : ContinuousAt (cov e F b) (T t) :=
      (cov_cont he h hF hA (T t + 1)).continuousAt (Icc_mem_nhds (hR.Tm hu ht hut) (by linarith))
    exact (h1.comp (hR.Tc.continuousAt (Ioi_mem_nhds ht))).continuousWithinAt
  have hper : ∀ (y : ℂ) (m : ℤ), cexp (I * (y + 2 * π * m - c)) = cexp (I * (y - c)) := fun y m => by
    rw [show I * (y + 2 * π * m - c) = I * (y - c) + m * (2 * π * I) by ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨hFl, htip⟩ := flow_of hR.cont hR.gen (g := fun t => cexp (I * (cov e F b (T t) - c)))
    (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul (hcc.sub continuousOn_const))) fun t ht hD => by
      obtain ⟨-, m, hm⟩ := at_inside he h hF hR ht hD
      show _ = cexp (I * (cov e F b (T t) - c))
      rw [hm, hper, ← tip_lft hR.cont hR.gen]
  refine ⟨hFl, hAt, hcc, fun t ht => ?_⟩
  have h1 := htip t ht
  rw [tip_lft (c := c) hR.cont hR.gen t] at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1.symm
  refine ⟨n, ?_⟩
  have h2 : I * (cov e F b (T t) - (lft W c t + 2 * π * n)) = 0 := by linear_combination hn
  have := (mul_eq_zero.1 h2).resolve_left I_ne_zero
  exact sub_eq_zero.1 this

/-- The number of turns does not depend on the time. -/
theorem turns_const {f g : ℝ≥0 → ℂ} (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (h : ∀ t, 0 < t → ∃ m : ℤ, f t = g t + 2 * π * m) : ∃ m : ℤ, ∀ t, 0 < t → f t = g t + 2 * π * m := by
  have hp : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hd : IsDiscrete (range fun j : ℤ => (j : ℂ)) := by
    rw [isDiscrete_iff_discreteTopology]
    exact (Complex.isClosedEmbedding_intCast.isEmbedding.toHomeomorph.symm.isEmbedding).discreteTopology
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (isPreconnected_Ioi (a := (0 : ℝ≥0))).eqOn_const_of_mapsTo hd (f := fun t => (f t - g t) / (2 * π))
    ((hf.sub hg).div_const _) (fun t ht => by
      obtain ⟨m, hm⟩ := h t ht
      exact ⟨m, by show (m : ℂ) = (f t - g t) / (2 * π); rw [hm]; field_simp; ring⟩) ⟨_, 0, rfl⟩
  refine ⟨m, fun t ht => ?_⟩
  have h1 : (f t - g t) / (2 * π) = m := hm ht
  rw [div_eq_iff hp] at h1
  linear_combination h1

/-- **The core.** -/
theorem core (he : Fine e) (hX : e.X 1 ∈ Ioo 0 (2 * π)) (h : Mid e.tipLog b) (hR : Run e b W T c) (h0 : W 0 + c = -e.U 1 - e.X 1) :
    Flow W ∧ ∀ t, 0 < t → Vis e 1 (lft W c t) ∧ Psi e 1 (lft W c t) = b (T t) := by
  obtain ⟨F, hF⟩ := exists_global h.lb
  obtain ⟨hFl, hA, hcc, hm⟩ := flow_core he h hF hR
  have hlc : Continuous (lft W c) := (cover_cont hFl).add continuous_const
  obtain ⟨m, hm⟩ := turns_const hcc hlc.continuousOn hm
  have hl0 : lft W c 0 = ((-e.U 1 - e.X 1 : ℝ) : ℂ) := by
    rw [lft, radialCoverTip_zero hR.cont (hR.gen 0), ← h0]; push_cast; rfl
  have hlim : Tendsto (lft W c) (𝓝[>] 0) (𝓝 ((-e.U 1 - e.X 1 : ℝ) : ℂ)) := hl0 ▸ (hlc.tendsto 0).mono_left nhdsWithin_le_nhds
  -- the values
  have hval : ∀ t, 0 < t → Vis e 1 (lft W c t) ∧ Psi e 1 (lft W c t) = deck m (b (T t)) := fun t ht => by
    obtain ⟨a1, a2⟩ := cov_spec he h hF (hA t ht)
    have e1 : lft W c t = cov e F b (T t) + 2 * π * ((-m : ℤ) : ℂ) := by rw [hm t ht]; push_cast; ring
    refine ⟨e1 ▸ vis_period a1 (-m), ?_⟩
    rw [e1, Psi_period, a2]; unfold deck fullTurn; push_cast; ring
  -- a small time inside
  have hsmall : ∀ {P : ℝ≥0 → Prop}, (∀ᶠ t in 𝓝[>] 0, P t) → ∃ t, 0 < t ∧ lft W c t ∈ H ∧ P t := fun {P} hP => by
    obtain ⟨u, hu, hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (one_pos : (0 : ℝ≥0) < 1)).1 hP
    obtain ⟨t, ht, hD⟩ := tip_dense hR.cont hR.gen (show (0 : ℝ≥0) < u from hu)
    exact ⟨t, ht.1, lft_H hR.cont hR.gen hD, hs ht⟩
  have hU := hX.1
  have hU' := hX.2
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with h1 | h1 | h1
    · exfalso
      obtain ⟨t, ht, hH, hP⟩ := hsmall (hlim.eventually (start_up he (fun s => (free_start he hX s).2) (show -e.U 1 - e.X 1 < -e.U 1 by linarith)))
      have h2 := up_of he hH hP
      rw [(hval t ht).2] at h2
      have h3 : Below (deck m ∘ b) e.tipLog := by
        have := (h.bj (show m ≤ -1 by omega)).trans (Mid.shift h.lb (h.da 1) h.hi (-1))
        have e2 : deck (-1) ∘ deck 1 ∘ e.tipLog = e.tipLog := funext fun x => by
          show deck (-1) (deck 1 _) = _
          unfold deck; push_cast; ring
        rwa [e2] at this
      exact h3.down (h.db m) _ h2
    · exact h1
    · exfalso
      have hlim' : Tendsto (fun t => lft W c t + 2 * π * ((1 : ℤ) : ℂ)) (𝓝[>] 0) (𝓝 ((-e.U 1 + (2 * π - e.X 1) : ℝ) : ℂ)) := by
        have := hlim.add_const (2 * π * ((1 : ℤ) : ℂ))
        convert this using 2
        push_cast; ring
      obtain ⟨t, ht, hH, hP⟩ := hsmall (hlim'.eventually (start_down he (fun s => (free_start he hX s).1)
        (show -e.U 1 < -e.U 1 + (2 * π - e.X 1) by linarith)))
      have hH' : lft W c t + 2 * π * ((1 : ℤ) : ℂ) ∈ H := by
        show 0 < (lft W c t + 2 * π * ((1 : ℤ) : ℂ)).im
        have : (lft W c t + 2 * π * ((1 : ℤ) : ℂ)).im = (lft W c t).im := by simp
        rw [this]; exact hH
      have h2 := down_of he hH' hP
      rw [Psi_period, (hval t ht).2, show deck m (b (T t)) - 2 * π * ((1 : ℤ) : ℂ) * I = deck (m - 1) (b (T t)) by
        unfold deck fullTurn; push_cast; ring] at h2
      exact (h.lo.trans (h.b_above (show 0 ≤ m - 1 by omega))).up (h.db (m - 1)) _ h2
  refine ⟨hFl, fun t ht => ⟨(hval t ht).1, ?_⟩⟩
  rw [(hval t ht).2, hm0, deck0]

end IGBlueprint.Lib.N79_1Fcv
