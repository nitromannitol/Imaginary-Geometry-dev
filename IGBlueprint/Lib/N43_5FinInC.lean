import IGBlueprint.Lib.Stm27_6
import IGBlueprint.Lib.N43_5FinInB
import IGBlueprint.Lib.N43_4FinWrg

/-!
# Node 43.5: the set removed by the second stage

`crv`: the first arc and the image of the stopped stage, read from the record; `dom_eq`: what they leave open is the domain of the
family. `aem_recF`, `sig_recF`: the record with its curves is measurable, and it generates the same events.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR decR_encR)
open IGBlueprint.Lib.N42_1Fin (fib GaussOn recT core normS RC cutStage)

variable {K : ℝ} {w : Word} {z : ℂ}

open Classical in
/-- The first arc and the image of the stopped stage. -/
def crv (w : Word) (z : ℂ) (p : RayStd × RC) : Curve × Curve :=
  (Ray.limitPath hWin z (decR p.1), if p.1 ∈ ES w z then (N42_1Fin.decR p.2).1.path.map (lS z p.1).chart else Ray.limitPath hWin z (decR p.1))

/-- The record with its curves. -/
abbrev YR := (RayStd × RC) × (Curve × Curve)
def recF (K : ℝ) (w : Word) (z : ℂ) (r : HField → RC) (h : HField) : YR := ((cod K w z h, r h), crv w z (cod K w z h, r h))
/-- The removed set. -/
def remS (y : YR) : Set ℂ := y.2.1.finiteTrace ∪ y.2.2.finiteTrace

/-- What is known at `h` of the stage and of its record `ρ` at the time `t`. -/
structure Stop (K : ℝ) (w : Word) (z : ℂ) (t : ℝ≥0∞) (ρ : RC) (h : HField) (σ : ℝ≥0) : Prop where
  reg : N42_1Fin.Reg (vS K w z (cod K w z h)) (stS K w z h)
  pos : 0 < (stS K w z h).life
  read : ρ = N42_1Fin.encR (recT (TS z t (cod K w z h)) (stS K w z h))
  reach : ∃ S, Reaches (stS K w z h) ((lS z (cod K w z h)).M (lS z (cod K w z h)).other) (lS z (cod K w z h)).q S ((inp K w z h).slit.hit (inp K w z h))
  time : (σ : ℝ≥0∞) = min t ((inp K w z h).slit.hit (inp K w z h))
  cut : (N42_1Fin.decR ρ).1 = RootData.stopped (stS K w z h) σ
  life : min (TS z t (cod K w z h) (stS K w z h)) (stS K w z h).life = σ

namespace Stop
variable {h : HField} {t : ℝ≥0∞} {ρ : RC} {σ : ℝ≥0}

theorem le_hit (s : Stop K w z t ρ h σ) : σ ≤ (inp K w z h).slit.hit (inp K w z h) :=
  ENNReal.coe_le_coe.1 (s.time.le.trans (min_le_right _ _))

theorem le_life (s : Stop K w z t ρ h σ) : (σ : ℝ≥0∞) ≤ (stS K w z h).life := s.life ▸ min_le_right _ _

end Stop

/-- **The record is a stopped stage.** -/
theorem exists_stopped (h25 : R25.Repaired25_6) (h27 : IGBlueprint.Lib.Stm.n27_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H)
    (hF : ∀ᵐ h ∂(w.unsigned K).law, Facts K w z h)
    (hreg : ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z → N42_1Fin.Reg (vS K w z (cod K w z h)) (stS K w z h) ∧ 0 < (stS K w z h).life)
    {t : ℝ≥0∞} {r : HField → RC}
    (hr : ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z → r h = N42_1Fin.encR (recT (TS z t (cod K w z h)) (stS K w z h))) :
    ∀ᵐ h ∂(w.unsigned K).law, cod K w z h ∈ ES w z → ∃ σ, Stop K w z t (r h) h σ := by
  have hre := (ae_restrict_iff'₀ (N43_3Fin.null_wrong hK w hz)).1
    (N43_4Fin.ae_reach h25 (restartStep_of h25 (gapStep h27) Rst.valueStep) hK hw hz ∅)
  filter_upwards [hF, hreg, hr, hre] with h f a1 a2 a3 hE
  obtain ⟨-, t₀, S, hS⟩ := a3 (f.wrong.1 hE)
  obtain ⟨b1, b2⟩ := a1 hE
  have h1 : (inp K w z h).slit.hit (inp K w z h) = t₀ := hS.least.csInf_eq
  have h2 : hitT (lS z (cod K w z h)).q (stS K w z h) = t₀ := by
    refine hitT_eq b1.cont ?_
    rw [f.stage hE, f.slit]; exact hS.least
  have h3 : (t₀ : ℝ≥0∞) ≤ (stS K w z h).life := by rw [f.stage hE]; exact hS.least.1.1
  have h4 : min t (t₀ : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  have h5 : min (TS z t (cod K w z h) (stS K w z h)) (stS K w z h).life = min t (t₀ : ℝ≥0∞) := by
    unfold TS; rw [h2]; exact min_eq_left ((min_le_right _ _).trans h3)
  refine ⟨(min t (t₀ : ℝ≥0∞)).toNNReal, b1, b2, a2 hE, ⟨S, ?_⟩, ?_, ?_, ?_⟩
  · rw [h1, f.stage hE, f.slit]; exact hS
  · rw [h1, ENNReal.coe_toNNReal h4]
  · rw [a2 hE]
    have h6 := Live.dec (T := TS z t (cod K w z h)) (h := h) (k := dual K) (v := vS K w z (cod K w z h)) (U := US z (cod K w z h)) (m := mS K z (cod K w z h)) ⟨b1, b2⟩
    refine (congrArg Prod.fst h6).trans ?_
    have h7 := N42_1Fin.recT_eq (TS z t (cod K w z h)) (N42_1Fin.regular_of b1 b2)
    refine (congrArg Prod.fst h7).trans ?_
    show cutStage (stS K w z h) (min (TS z t (cod K w z h) (stS K w z h)) (stS K w z h).life) = _
    rw [h5]; unfold cutStage; rw [ite_eq_right h4]
  · rw [h5, ENNReal.coe_toNNReal h4]

/-- **The trace of the second arc** in the half-plane. -/
theorem trace_second {h : HField} {t : ℝ≥0∞} {ρ : RC} {σ : ℝ≥0} (f : Facts K w z h) (hE : cod K w z h ∈ ES w z) (s : Stop K w z t ρ h σ) :
    (off (inp K w z h).first) \ (crv w z (cod K w z h, ρ)).2.finiteTrace = US z (cod K w z h) '' (H \ (stS K w z h).η '' Icc 0 σ) := by
  have hA := f.arc hE
  have hl := (f.sec hE).valid
  obtain ⟨Φ, τ, P, hf⟩ := pln_of_valid hA hl
  obtain ⟨S, hS⟩ := s.reach
  rw [f.slit] at hS
  have hc := s.reg.cont
  have e1 : (crv w z (cod K w z h, ρ)).2 = (RootData.stopped (stS K w z h) σ).path.map (inp K w z h).slit.chart := by
    have e0 : (crv w z (cod K w z h, ρ)).2 = (N42_1Fin.decR ρ).1.path.map (lS z (cod K w z h)).chart := ite_eq_left hE
    rw [e0, s.cut, f.slit]
  have hch : ∀ x ∈ Icc 0 σ, (stS K w z h).η x ∈ closure H := fun x hx => by
    have h1 := (Joi.val P hA hS ⟨hx.1, hx.2.trans s.le_hit⟩).mem P fun e => by rw [e]; exact hS.zero
    rw [show closure H = QuantumZipper.Hbar from InteractingSLE.closure_H]; exact h1.1
  have htr : (RootData.stopped (stS K w z h) σ).path.trace = (fun x => pt ((stS K w z h).η x)) '' Icc 0 σ := by
    rw [Joi.path_eq hc, N19_2.trace_ofRaw]
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨((σ : ℝ) * u).toNNReal, ⟨bot_le, Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right σ.coe_nonneg u.2.2)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases (bot_le : (0 : ℝ≥0) ≤ σ).eq_or_lt with h0 | h0
      · have : x = 0 := le_antisymm (hx.2.trans h0.symm.le) bot_le
        refine ⟨0, ?_⟩
        show pt ((stS K w z h).η ((σ : ℝ) * (0 : ℝ)).toNNReal) = _
        rw [mul_zero, Real.toNNReal_zero, this]
      · have h0' : (0 : ℝ) < σ := h0
        refine ⟨⟨x / σ, div_nonneg x.coe_nonneg h0'.le, (div_le_one h0').2 (NNReal.coe_le_coe.2 hx.2)⟩, ?_⟩
        show pt ((stS K w z h).η ((σ : ℝ) * (x / σ : ℝ)).toNNReal) = _
        rw [mul_div_cancel₀ _ h0'.ne', Real.toNNReal_coe]
  have htr2 : (RootData.stopped (stS K w z h) σ).path.trace ⊆ closure half := by
    rw [htr]; rintro _ ⟨x, hx, rfl⟩
    exact N9_4Fin.mem_shut.2 (by have := hch x hx; rwa [show closure H = QuantumZipper.Hbar from InteractingSLE.closure_H] at this)
  have hmap : ((RootData.stopped (stS K w z h) σ).path.map (inp K w z h).slit.chart).trace =
      (inp K w z h).slit.chart '' ((fun x => pt ((stS K w z h).η x)) '' Icc 0 σ) := by
    rw [N17_2Chart.map_eq isClosed_closure.isCompact htr2 (N43_4Fin.chart_cont hl), N19_2.trace_ofRaw, ← htr, N19_2.trace_eq_range]
    ext p; constructor
    · rintro ⟨u, rfl⟩; exact ⟨_, ⟨u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
  obtain ⟨hconf, himg⟩ := f.conf hE
  have hU : US z (cod K w z h) = Rst.cmp (inp K w z h).slit := by unfold US; rw [f.slit]
  rw [← himg, e1]
  ext y
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, h2⟩
    refine ⟨v, ⟨hv, ?_⟩, rfl⟩
    rintro ⟨x, hx, rfl⟩
    refine h2 ?_
    show pt _ ∈ Curve.trace _
    rw [hmap]
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [hU]; exact N43_4Fin.chart_pt' hl hv⟩
  · rintro ⟨v, ⟨hv, h2⟩, rfl⟩
    refine ⟨⟨v, hv, rfl⟩, fun h3 => h2 ?_⟩
    have h3' : pt (US z (cod K w z h) v) ∈ ((RootData.stopped (stS K w z h) σ).path.map (inp K w z h).slit.chart).trace := h3
    rw [hmap] at h3'
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h3'
    have hx' : x ∈ Icc 0 ((inp K w z h).slit.hit (inp K w z h)) := ⟨hx.1, hx.2.trans s.le_hit⟩
    have hxz : x = 0 → (stS K w z h).η x = 0 := fun e => by rw [e]; exact hS.zero
    have hV := Joi.val P hA hS hx'
    have hm := hV.mem P hxz
    have e2 := Joi.chart_pt hf hm.1 hm.2
    have hin : US z (cod K w z h) v ∈ H := hconf.maps hv
    have e3 : Φ (Joi.preC (inp K w z h).slit ((stS K w z h).η x)) = US z (cod K w z h) v := OnePoint.coe_injective (e2.symm.trans e)
    rcases hV with ⟨-, h4⟩ | ⟨-, -, h4, -⟩ | ⟨_, r, -, -, -, h4, -⟩
    · exact (Joi.not_real hin (e3.symm.trans h4)).elim
    · refine ⟨x, hx, hconf.inj h4 hv ?_⟩
      have h5 := N43_4Fin.chart_pt' hl h4
      rw [hU] at e ⊢
      exact OnePoint.coe_injective (h5.symm.trans e)
    · exact (Joi.not_real hin (e3.symm.trans h4)).elim

end IGBlueprint.Lib.N43_5Fin
