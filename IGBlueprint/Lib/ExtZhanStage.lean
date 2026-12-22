import IGBlueprint.Lib.ExtZhanCode
import IGBlueprint.Lib.ExtZhanGeo
import InteractingSLE.Spec.Sec2.OneForceLaw

/-! # The driver of a one force point stage, and its code -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (drive)
open QuantumZipper.RS (CPath canonBM toCPath measurable_toCPath isBrownianReal_canonBM exists_good_version0)
open InteractingSLE.Bessel
open scoped NNReal ENNReal
open IGBlueprint.Lib.N3_2

namespace IGBlueprint.Lib.ExtZhan

variable {κ l : ℝ}

/-- The one force point word on the right. -/
abbrev wR (ρ : ℝ) : Word := Word.one .right 0 ρ

theorem LimP.tip {c : ℝ} {β U W : ℝ → ℝ} (h : LimP c β U W) {T : ℝ} (hT : 0 < T) :
    Tip W (U T) T := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact (h.le_X (half_pos hx) hT.le).trans_lt (h.alive.X_lt (half_pos hx) (half_lt_self hx) hT.le)
  · have hi := intervalIntegrable_of_Ici (h.alive.contOn_div hx 2 1) le_rfl hT.le
    simp only [pow_one] at hi
    rw [h.alive.X_eq hx hT.le]
    have h1 := h.eqW T hT.le
    have h2 : ∫ s in (0 : ℝ)..T, 2 / X W x s ≤ ∫ s in (0 : ℝ)..T, 2 * (1 / U s) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hT.le hi ((h.int T hT.le).const_mul 2)
        fun s hs => ?_
      have h3 := one_div_le_one_div_of_le (h.pos s hs.1) (h.le_X hx hs.1.le)
      calc 2 / X W x s = 2 * (1 / X W x s) := by ring
        _ ≤ _ := by linarith
    rw [intervalIntegral.integral_const_mul] at h2
    linarith

theorem stage_driver (hκ : 0 < κ) (hl : lc κ ≤ l) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Stage} (hR : Runs κ (wR (κ * l)) P X) :
    ∃ (r : CPath → CPath) (p : Ω → CPath), Measurable p ∧ LimR κ l (P.map p) r ∧
      ∀ᵐ ω ∂P, r (p ω) = p ω ∧ (X ω).generated ∧ (X ω).life = ⊤ ∧
        (X ω).toDrive.realDriver = WP κ l (r (p ω)) := by
  obtain ⟨-, ⟨F, B, hP, hE⟩, hfg⟩ := hR
  haveI := hP
  obtain ⟨B', hm, hc, h0, hB', hae⟩ := exists_good_version0 hE.1.1
  have hpm := measurable_toCPath hm hc
  have hbm := isBrownianReal_canonBM hB'.toIsPreBrownianReal hm hc
  obtain ⟨r, hr⟩ := exists_limR hκ hl hbm
  refine ⟨r, toCPath B' hc, hpm, hr, ?_⟩
  have hd := InteractingSLE.OneForce.ae_eq_construction_right hκ (show (0 : ℝ) ≤ 0 from le_rfl) hE
    hB'.toIsPreBrownianReal hm hc h0 hae
  have hc0 : 0 < (κ * l + 2) / κ := div_pos (by linarith [half_le hκ hl]) hκ
  filter_upwards [ae_of_ae_map hpm.aemeasurable hr.ae, hfg, hd] with ω h1 h2 h3
  have hlife : (X ω).life = ⊤ := by
    refine (h3.1 : (X ω).life = _).trans ?_
    exact InteractingSLE.OneForce.oneζ_of_pos hc0 _
  refine ⟨h1, h2.2, hlife, ?_⟩
  rw [h1]
  funext t
  have h4 := (h3.2 t.toNNReal (by
    show _ < (X ω).life
    rw [hlife]; exact ENNReal.coe_lt_top)).1
  refine (h4 : (X ω).W t.toNNReal = _).trans ?_
  have e : ∀ s : ℝ≥0, besselProc ((2 + κ * l) / κ) 0 (fun t c => -canonBM t c) s (toCPath B' hc ω) =
      besselProc ((2 + κ * l) / κ) 0 (InteractingSLE.OneForce.negProc B') s ω := fun s => rfl
  have hs := Real.sqrt_pos.2 hκ
  have hss : √κ * √κ = κ := Real.mul_self_sqrt hκ.le
  have hc2 : (2 + κ * l) ≠ 0 := by linarith [half_le hκ hl]
  rw [WP, UP, e]
  show InteractingSLE.OneForce.rightWProc κ 0 (κ * l) B' t.toNNReal ω = _
  rw [InteractingSLE.OneForce.rightWProc, InteractingSLE.OneForce.rightVProc,
    InteractingSLE.OneForce.oneJ_of_pos hc0, InteractingSLE.OneForce.oneX_of_pos hc0, zero_div,
    add_comm (κ * l) 2]
  generalize besselProc ((2 + κ * l) / κ) 0 (InteractingSLE.OneForce.negProc B') t.toNNReal ω = z
  have hdr : drive κ canonBM (toCPath B' hc ω) t = √κ * B' t.toNNReal ω := rfl
  rw [hdr, InteractingSLE.OneForce.negProc]
  have hk : 2 / √κ * ((z - 0 - -B' t.toNNReal ω) / ((2 + κ * l) / κ)) =
      2 * ((√κ * z + √κ * B' t.toNNReal ω) / (2 + κ * l)) := by
    rw [div_div_eq_mul_div, div_mul_div_comm, mul_div_assoc', div_eq_div_iff
      (mul_ne_zero hs.ne' hc2) hc2]
    linear_combination (-(2 * (z + B' t.toNNReal ω) * (2 + κ * l))) * hss
  rw [hk, zero_add]

/-- The code of a free chord with a good driver is read off the two-point invariants. -/
theorem stage_code {r : CPath → CPath} {μ : Measure CPath} (hr : LimR κ l μ r) {a : Stage} {c : CPath}
    (hg : a.generated) (hlife : a.life = ⊤) (hW : a.toDrive.realDriver = WP κ l (r c))
    (hc : Free a.path) :
    Jc a.path = Tr (Gv (WP κ l (r c)) (hr.good c).alive) ∧
      Jc (starPath a.path) = Tr (flipG (Gv (WP κ l (r c)) (hr.good c).alive)) := by
  have hη : Continuous a.η := by
    have := hg.1.2.1
    rw [hlife] at this
    simpa [← continuousOn_univ] using this
  have hL := hr.good c
  have hJ : JLim (WP κ l (r c)) (Jr (incident a.path 1)) := by
    refine ⟨hL.alive, Jr_mono hc hc.spec, Jr_eq hc hc.spec one_pos (phr_one hc.spec),
      fun n => UP κ l (r c) (n + 1), fun n => (hL.tip (by positivity)).lt 1 one_pos, fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := Jr_spec hc hc.spec hy
    have h3 := chart_limit hg hlife hη (by rw [hW]; exact hL.alive)
      (U := fun n => UP κ l (r c) (n + 1)) (fun n => by rw [hW]; exact hL.tip (by positivity))
      hc hc.spec h1
    rw [hW, h2] at h3
    exact h3
  have hrel := JLim.rel hc hJ
  refine ⟨hrel.read.symm, ?_⟩
  rw [hrel.flip.read]
  funext q
  exact Jc_star hc q

end IGBlueprint.Lib.ExtZhan
