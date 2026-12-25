import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import Mathlib

/-!
# 7.4, part F: the killed Bessel path is an adapted function of its driving path

`Kill a u b Y ζ`: `Y = u + b + ∫ a/Y`, positive before `ζ`, zero from `ζ` on. The coefficient `a` is any real number. `exists_adapted`: one adapted
process `G` is equal to `Y` on every path on which such `Y`, `ζ` exist. It is the limit of the solutions with the drift `a / max(x, ε)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open InteractingSLE InteractingSLE.OneForce

namespace MoT.S07N4

/-- A killed Bessel path from `u`, with the integral of its inverse finite up to its lifetime. -/
structure Kill (a u : ℝ) (b Y : ℝ≥0 → ℝ) (ζ : ℝ≥0) : Prop where
  cont : Continuous Y
  life : 0 < ζ
  pos : ∀ s < ζ, 0 < Y s
  after : ∀ s, ζ ≤ s → Y s = 0
  int : IntervalIntegrable (fun r : ℝ => (Y r.toNNReal)⁻¹) volume 0 ζ
  eq : ∀ s ≤ ζ, Y s = u + b s + ∫ r in (0 : ℝ)..s, a / Y r.toNNReal

theorem lipData_reg (a : ℝ) {ε : ℝ} (hε : 0 < ε) {w : ℝ → ℝ} (hw : Continuous w) : LipData (Bessel.regDrift a ε) w := by
  rcases le_total 0 a with h | h
  · exact ⟨⟨_, Bessel.lipschitzWith_regDrift h hε⟩, ⟨_, Bessel.abs_regDrift_le h hε⟩, hw⟩
  · exact lipData_regDrift h hε hw

/-- The levels. -/
def lev (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem lev_pos (n : ℕ) : 0 < lev n := by unfold lev; positivity

theorem lev_anti {m n : ℕ} (h : m ≤ n) : lev n ≤ lev m := by unfold lev; gcongr

theorem tendsto_lev : Tendsto lev atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The solution with the regularized drift. -/
def app (a u : ℝ) (b : ℝ → ℝ) (n : ℕ) : ℝ → ℝ := lipSol (Bessel.regDrift a (lev n)) u b

variable {a u : ℝ}

theorem app_eq {b : ℝ → ℝ} (hb : Continuous b) {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {Z : ℝ → ℝ} (hZc : ContinuousOn Z (Icc 0 T))
    (hZε : ∀ s ∈ Icc (0 : ℝ) T, lev n ≤ Z s) (hZ : ∀ s ∈ Icc (0 : ℝ) T, Z s = u + b s + ∫ r in (0 : ℝ)..s, a / Z r) :
    EqOn (app a u b n) Z (Icc 0 T) := by
  refine eqOn_lipSol (lipData_reg a (lev_pos n) hb) hT hZc fun s hs => ?_
  rw [hZ s hs]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hs.1] at hr
  exact (Bessel.regDrift_of_le (hZε r ⟨hr.1, hr.2.trans hs.2⟩)).symm

/-- Above the level the regularized solution solves the true equation. -/
theorem app_true {b : ℝ → ℝ} (hb : Continuous b) {n : ℕ} {T : ℝ} (h : ∀ s ∈ Icc (0 : ℝ) T, lev n < app a u b n s) :
    ∀ s ∈ Icc (0 : ℝ) T, app a u b n s = u + b s + ∫ r in (0 : ℝ)..s, a / app a u b n r := by
  intro s hs
  refine (lipSol_eq (lipData_reg a (lev_pos n) hb) u hs.1).trans ?_
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [uIcc_of_le hs.1] at hr
  exact Bessel.regDrift_of_le (h r ⟨hr.1, hr.2.trans hs.2⟩).le

theorem app_cont {b : ℝ → ℝ} (hb : Continuous b) (n : ℕ) : ContinuousOn (app a u b n) (Ici 0) :=
  continuousOn_lipSol_Ici (lipData_reg a (lev_pos n) hb) u

section Path

variable {D Y : ℝ≥0 → ℝ} {ζ : ℝ≥0}

/-- Before `ζ` the regularized solutions are finally equal to `Y`. -/
theorem Kill.eventually (h : Kill a u D Y ζ) (hD : Continuous D) {t : ℝ≥0} (ht : t < ζ) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) t, app a u (fun r => D r.toNNReal) n s = Y s.toNNReal ∧ lev n < Y s.toNNReal := by
  have hc : Continuous fun s : ℝ => Y s.toNNReal := h.cont.comp continuous_real_toNNReal
  obtain ⟨m, hm, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_isMinOn ⟨0, le_rfl, t.2⟩ hc.continuousOn
  have hlt : ∀ s ∈ Icc (0 : ℝ) t, s.toNNReal < ζ := fun s hs => (Real.toNNReal_le_iff_le_coe.2 hs.2).trans_lt ht
  filter_upwards [tendsto_lev.eventually_lt_const (h.pos _ (hlt m hm))] with n hn
  have h1 : ∀ s ∈ Icc (0 : ℝ) t, lev n < Y s.toNNReal := fun s hs => hn.trans_le (hmin hs)
  have h2 := app_eq (a := a) (u := u) (hD.comp continuous_real_toNNReal) t.2 hc.continuousOn (fun s hs => (h1 s hs).le) fun s hs => by
    have := h.eq s.toNNReal (hlt s hs).le
    rwa [Real.coe_toNNReal _ hs.1] at this
  exact fun s hs => ⟨h2 hs, h1 s hs⟩

/-- A regularized solution does not stay above its level up to the time `ζ`. -/
theorem Kill.not_alive (h : Kill a u D Y ζ) (hD : Continuous D) {t : ℝ≥0} (ht : ζ ≤ t) (n : ℕ)
    (hal : ∀ s ∈ Icc (0 : ℝ) t, lev n < app a u (fun r => D r.toNNReal) n s) : False := by
  have hb : Continuous fun r : ℝ => D r.toNNReal := hD.comp continuous_real_toNNReal
  have hζt : (ζ : ℝ) ≤ t := ht
  have hζ0 : (0 : ℝ) < ζ := h.life
  have h1 : ∀ s ∈ Ico (0 : ℝ) ζ, app a u (fun r => D r.toNNReal) n s = Y s.toNNReal := fun s hs => by
    have hs' : s.toNNReal < ζ := (Real.toNNReal_lt_iff_lt_coe hs.1).2 hs.2
    obtain ⟨m, hm, hnm⟩ := ((h.eventually hD hs').and (eventually_ge_atTop n)).exists
    have hsub : ∀ r ∈ Icc (0 : ℝ) s, r ∈ Icc (0 : ℝ) t := fun r hr => ⟨hr.1, hr.2.trans (hs.2.le.trans hζt)⟩
    have e1 := app_eq (n := m) hb hs.1 ((app_cont (a := a) (u := u) hb n).mono fun r hr => hr.1)
      (fun r hr => (lev_anti hnm).trans (hal r (hsub r hr)).le) (app_true hb fun r hr => hal r (hsub r hr))
    have e2 := (hm s ⟨hs.1, by rw [Real.coe_toNNReal _ hs.1]⟩).1
    rw [← e1 ⟨hs.1, le_rfl⟩, e2]
  have c1 : Tendsto (app a u (fun r => D r.toNNReal) n) (𝓝[<] (ζ : ℝ)) (𝓝 (app a u (fun r => D r.toNNReal) n ζ)) :=
    ((app_cont hb n).continuousAt (Ici_mem_nhds hζ0)).tendsto.mono_left nhdsWithin_le_nhds
  have c2 : Tendsto (fun s : ℝ => Y s.toNNReal) (𝓝[<] (ζ : ℝ)) (𝓝 (Y ζ)) := by
    have := (h.cont.comp continuous_real_toNNReal).tendsto (ζ : ℝ)
    simp only [Function.comp_apply, Real.toNNReal_coe] at this
    exact this.mono_left nhdsWithin_le_nhds
  have c3 : app a u (fun r => D r.toNNReal) n ζ = Y ζ := by
    refine tendsto_nhds_unique_of_eventuallyEq c1 c2 ?_
    filter_upwards [Ico_mem_nhdsLT hζ0] with s hs using h1 s hs
  have := hal ζ ⟨hζ0.le, hζt⟩
  rw [c3, h.after ζ le_rfl] at this
  exact absurd this (not_lt.2 (lev_pos n).le)

end Path

theorem measurable_limsup' {α : Type*} {m : MeasurableSpace α} {f : ℕ → α → ℝ} (h : ∀ n, Measurable[m] (f n)) :
    Measurable[m] fun x => limsup (fun n => f n x) atTop := Measurable.limsup h

/-- **One adapted process is the killed Bessel path on all good paths.** -/
theorem exists_adapted (a u : ℝ) {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 mΩ) {D : ℝ≥0 → Ω → ℝ}
    (hD : ∀ t, Measurable[𝓕 t] (D t)) (hDc : ∀ ω, Continuous (D · ω)) :
    ∃ G : ℝ≥0 → Ω → ℝ, (∀ t, Measurable[𝓕 t] (G t)) ∧
      ∀ ω (Y : ℝ≥0 → ℝ) (ζ : ℝ≥0), Kill a u (D · ω) Y ζ → ∀ t, G t ω = Y t := by
  let A : ℕ → ℝ → Ω → ℝ := fun n s ω => app a u (fun r => D r.toNNReal ω) n s
  have hb : ∀ ω, Continuous fun r : ℝ => D r.toNNReal ω := fun ω => (hDc ω).comp continuous_real_toNNReal
  have hAm : ∀ n (t : ℝ≥0), Measurable[𝓕 t] (A n t) := fun n t => by
    obtain ⟨⟨K, hK⟩, ⟨M, hM⟩, -⟩ := lipData_reg a (lev_pos n) (w := fun _ => (0 : ℝ)) continuous_const
    refine QuantumZipper.Dynkin.measurable_of_integralEq 𝓕 hD hDc hK (fun y => by rw [Real.norm_eq_abs]; exact hM y) (u := u) (e := (1 : ℝ))
      (U := fun t ω => A n t ω) (fun ω t => ?_)
      (fun ω => (app_cont (hb ω) n).comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg) t
    refine (lipSol_eq (lipData_reg a (lev_pos n) (hb ω)) u t.coe_nonneg).trans ?_
    have hI : ∫ s in (0 : ℝ)..t, Bessel.regDrift a (lev n) (app a u (fun r => D r.toNNReal ω) n s) =
        ∫ s in (0 : ℝ)..t, Bessel.regDrift a (lev n) (app a u (fun r => D r.toNNReal ω) n (s.toNNReal : ℝ)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le t.coe_nonneg] at hs
      simp only [Real.coe_toNNReal s hs.1]
    change u + D (t : ℝ).toNNReal ω + (∫ s in (0 : ℝ)..t, Bessel.regDrift a (lev n) (app a u (fun r => D r.toNNReal ω) n s)) = _
    rw [hI, Real.toNNReal_coe, smul_eq_mul, mul_one]
    ring
  let S : ℕ → ℝ≥0 → Set Ω := fun n t => {ω | ∀ s ∈ Icc (0 : ℝ) t, lev n < A n s ω}
  have hS : ∀ n t, MeasurableSet[𝓕 t] (S n t) := fun n t =>
    @measurableSet_forall_Icc_lt Ω (𝓕 t) (A n) t t.coe_nonneg (fun s hs => by
      have := (hAm n s.toNNReal).mono (𝓕.mono (Real.toNNReal_le_iff_le_coe.2 hs.2)) le_rfl
      rwa [Real.coe_toNNReal s hs.1] at this) (fun ω => (app_cont (hb ω) n).mono fun r hr => hr.1) (lev n)
  refine ⟨fun t ω => limsup (fun n => (S n t).indicator (A n t) ω) atTop, fun t => ?_, fun ω Y ζ h t => ?_⟩
  · exact measurable_limsup' fun n => (hAm n t).indicator (hS n t)
  · rcases lt_or_ge t ζ with ht | ht
    · refine (limsup_congr ?_).trans (limsup_const (Y t))
      filter_upwards [h.eventually (hDc ω) ht] with n hn
      have h1 : ω ∈ S n t := fun s hs => by
        show lev n < app a u (fun r => D r.toNNReal ω) n s
        rw [(hn s hs).1]; exact (hn s hs).2
      rw [indicator_of_mem h1]
      have := (hn t ⟨t.coe_nonneg, le_rfl⟩).1
      rwa [Real.toNNReal_coe] at this
    · rw [h.after t ht]
      refine (limsup_congr (Eventually.of_forall fun n => ?_)).trans (limsup_const (0 : ℝ))
      exact indicator_of_notMem (fun h1 : ω ∈ S n t => h.not_alive (hDc ω) ht n h1) _

end MoT.S07N4
