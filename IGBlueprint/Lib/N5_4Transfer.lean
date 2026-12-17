import IGBlueprint.Lib.N5_4Restart
import IGBlueprint.Lib.N15_1RetF
import InteractingSLE.Foundations.Loewner.YuanTrace
import InteractingSLE.Spec.Sec7.ContinuityProb2Join
import QuantumZipper.Proofs.RS.TraceShift
import QuantumZipper.Proofs.RS.KoebeLoewnerTime

/-!
# Node 5.4, (R2)(c): the restart transfer

The deterministic step of the restart argument: a confined landing of the path restarted at a
small time `t` is a confined landing of the original path, in a corridor larger by `C ε`.

* Curve times: `match_transfer` (matched curves reach the same points with earlier parts inside
  earlier parts), `first_hit`, `rep_match`.
* The unzipping map at time `t` moves points of the closed half-plane by at most
  `24 ε + 8 √t` (Leo's `norm_fwdMapInv_sub_le`, extended to the boundary), maps the half-plane
  into itself, and carries the shifted tip to the trace (`stage_extendFrom_shiftTip`).
* The restarted trace: `η' 0 = 0`; it is the shifted tip before the lifetime unless its real or
  imaginary part collapses to `0`; it is constant after a finite lifetime.
* `restart_transfer : RestartTransfer`, and `n5_4_of_unforcedRight`: node 5.4 from (R1) alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4

open IGBlueprint IGBlueprint.Lib.StageMarkov

local notation "I" => unitInterval

/-! ### Curve times -/

theorem rep_match (p : RawCurve) : matchCost (Curve.ofRaw p).rep p = 0 := by
  have hrep := N4_3Rep.hasRep (Curve.ofRaw p)
  have hq : Curve.ofRaw (Curve.ofRaw p).rep = Curve.ofRaw p := N1_2.ofRaw_rep hrep
  exact CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact hq)

/-- **Matched curves**: every point `p σ` is a point `q τ`, and the part of `q` before `τ` lies in
the part of `p` before `σ`. -/
theorem match_transfer {p q : RawCurve} (hm : matchCost q p = 0) (σ : I) :
    ∃ τ : I, q τ = p σ ∧ ∀ a : I, a ≤ τ → ∃ u : I, u ≤ σ ∧ q a = p u := by
  obtain ⟨e, he⟩ := N6_2.match_seq hm
  obtain ⟨τ, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun k => (e k).symm σ) (fun _ => mem_univ _)
  have hqτ : q τ = p σ := N15_1.symm_lim he hφ hlim
  refine ⟨τ, hqτ, fun a ha => ?_⟩
  rcases ha.lt_or_eq with ha | ha
  · obtain ⟨u, -, ψ, hψ, hlim'⟩ := isCompact_univ.tendsto_subseq
      (x := fun k => e (φ k) a) (fun _ => mem_univ _)
    have hΦ : StrictMono (φ ∘ ψ) := hφ.comp hψ
    refine ⟨u, ?_, N15_1.eq_of_subseq he hΦ hlim'⟩
    have hx' : Tendsto (fun k => (e (φ (ψ k))).symm σ) atTop (𝓝 τ) :=
      hlim.comp hψ.tendsto_atTop
    refine le_of_tendsto hlim' ?_
    filter_upwards [hx'.eventually (eventually_gt_nhds ha)] with k hk
    exact ((OrderIso.lt_symm_apply _).1 hk).le
  · exact ⟨σ, le_rfl, by rw [ha]; exact hqτ⟩

/-- The first time a curve reaches a point it does not start at. -/
theorem first_hit {f : I → Sph} (hf : Continuous f) {y : Sph} {τ : I} (hτ : f τ = y)
    (h0 : f 0 ≠ y) :
    ∃ τ₁ : I, τ₁ ≤ τ ∧ 0 < (τ₁ : ℝ) ∧ f τ₁ = y ∧ ∀ a : I, a < τ₁ → f a ≠ y := by
  have hSc : IsCompact {a : I | f a = y} := (isClosed_eq hf continuous_const).isCompact
  obtain ⟨τ₁, hτ₁S, hlow⟩ := hSc.exists_isLeast ⟨τ, hτ⟩
  refine ⟨τ₁, hlow hτ, ?_, hτ₁S, fun a ha haS => absurd (hlow haS) (not_le.2 ha)⟩
  rcases τ₁.2.1.lt_or_eq with h | h
  · exact h
  · exfalso
    have : τ₁ = 0 := Subtype.ext h.symm
    rw [this] at hτ₁S
    exact h0 hτ₁S

/-- Raw times of a good stage with positive lifetime. -/
theorem raw_time {c : Stage} (hc : c ∈ PathMeasurable.good) (hl : 0 < c.life) {σ₁ : I}
    (hσ0 : 0 < (σ₁ : ℝ)) (hp : PathMeasurable.raw c σ₁ ≠ pole) :
    ∃ v₁ : ℝ≥0, 0 < v₁ ∧ PathMeasurable.raw c σ₁ = pt (c.η v₁) ∧
      ∀ v : ℝ≥0, v < v₁ → ∃ u : I, u < σ₁ ∧ PathMeasurable.raw c u = pt (c.η v) := by
  have hraw : ∀ u : I, PathMeasurable.raw c u = c.fromTime u := fun u => by
    rw [PathMeasurable.raw_apply, if_pos hc]
  have hlow : ∀ v₁ : ℝ≥0, (v₁ : ℝ) / (1 + v₁) ≤ σ₁ → ∀ v : ℝ≥0, v < v₁ →
      ∃ u : I, u < σ₁ ∧ PathMeasurable.raw c u = pt (c.η v) := by
    intro v₁ hv₁ v hv
    have h1 : (v : ℝ) / (1 + v) < σ₁ :=
      (N15_1.phi_lt v.coe_nonneg (NNReal.coe_lt_coe.2 hv)).trans_le hv₁
    refine ⟨⟨(v : ℝ) / (1 + v), div_nonneg v.coe_nonneg (by positivity),
      (N15_1.phi_lt_one v.coe_nonneg).le⟩, h1, ?_⟩
    rw [hraw]
    exact N15_1.fromTime_phi c
  rcases σ₁.2.2.lt_or_eq with h1 | h1
  · refine ⟨N15_1.tau σ₁, Real.toNNReal_pos.2 (div_pos hσ0 (by linarith)), ?_, hlow _ ?_⟩
    · rw [hraw, N6_2.fromTime_of_lt h1]
      rfl
    · rw [N15_1.coe_tau σ₁.2.1 h1, N15_1.phi_tau h1]
  · have hend : PathMeasurable.raw c σ₁ = c.endPoint := by
      rw [hraw]
      simp [Stage.fromTime, h1]
    have htop : c.life ≠ ⊤ := by
      intro h
      apply hp
      rw [hend, Stage.endPoint, if_pos h]
    refine ⟨c.life.toNNReal, ENNReal.toNNReal_pos hl.ne' htop, ?_, hlow _ ?_⟩
    · rw [hend, Stage.endPoint, if_neg htop]
    · rw [h1]
      exact (N15_1.phi_lt_one (c.life.toNNReal).coe_nonneg).le

/-! ### The unzipping map at time `t` on the closed half-plane -/

theorem norm_lim_le {f : ℂ → ℂ} {z₀ y : ℂ} {B : ℝ} (hz : z₀ ∈ closure QuantumZipper.H)
    (hf : Tendsto f (𝓝[QuantumZipper.H] z₀) (𝓝 y))
    (hB : ∀ z ∈ QuantumZipper.H, ‖f z - z‖ ≤ B) : ‖y - z₀‖ ≤ B := by
  haveI : (𝓝[QuantumZipper.H] z₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have h2 : Tendsto (fun z => ‖f z - z‖) (𝓝[QuantumZipper.H] z₀) (𝓝 ‖y - z₀‖) :=
    (hf.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
  exact le_of_tendsto h2 (eventually_nhdsWithin_of_forall hB)

theorem mem_closure_H {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) : z ∈ closure QuantumZipper.H := by
  rw [InteractingSLE.closure_H]
  exact hz

theorem realDriver_cont {a : Stage} (hW : Continuous a.W) :
    Continuous fun s : ℝ => a.W s.toNNReal := hW.comp continuous_real_toNNReal

theorem norm_unzip_sub_le {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) {t : ℝ≥0}
    {ε : ℝ} (hε : ∀ r : ℝ≥0, r ≤ t → |a.W r| ≤ ε) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    ‖a.unzip t z - z‖ ≤ 24 * ε + 8 * Real.sqrt t :=
  InteractingSLE.norm_fwdMapInv_sub_le (W := fun s : ℝ => a.W s.toNNReal) (realDriver_cont hW)
    (by simp [hW0]) t.coe_nonneg
    (fun r hr => hε _ (Real.toNNReal_le_iff_le_coe.2 hr.2)) hz

theorem tip_mem_Hbar {w : ℝ≥0 → ℝ} {T : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (hη : InteractingSLE.IsGeneratingTrace w T η) (hw : Continuous w) (hw0 : w 0 = 0)
    {v : ℝ≥0} (hv : (v : ℝ≥0∞) < T) : η v ∈ QuantumZipper.Hbar := by
  have hI := InteractingSLE.Sec7.IsGeneratingTrace.isGeneratingTraceIcc hη hw.continuousOn hw0 hv
  have hWc : Continuous fun s : ℝ => w s.toNNReal := hw.comp continuous_real_toNNReal
  have hW0 : (fun s : ℝ => w s.toNNReal) 0 = 0 := by simp [hw0]
  haveI : (𝓝[QuantumZipper.H] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (mem_closure_H (by simp [QuantumZipper.Hbar]))
  have hmem : η v ∈ closure QuantumZipper.H :=
    mem_closure_of_tendsto hI.2.2 (eventually_nhdsWithin_of_forall fun z hz =>
      QuantumZipper.RS.fwdMapInv_mem_H hWc hW0 v.coe_nonneg hz)
  rwa [InteractingSLE.closure_H] at hmem

/-- The trace before `t` stays within `24 ε + 8 √t` of `0`. -/
theorem norm_eta_le {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (h : (t : ℝ≥0∞) < a.life) {ε : ℝ} (hε : ∀ r : ℝ≥0, r ≤ t → |a.W r| ≤ ε)
    {s : ℝ≥0} (hs : s ≤ t) : ‖a.η s‖ ≤ 24 * ε + 8 * Real.sqrt t := by
  have hsl : (s : ℝ≥0∞) < a.life := lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) h
  have hI := InteractingSLE.Sec7.IsGeneratingTrace.isGeneratingTraceIcc hg.1 hW.continuousOn hW0 hsl
  have h1 := norm_lim_le (z₀ := 0) (mem_closure_H (by simp [QuantumZipper.Hbar])) hI.2.2
    (fun z hz => norm_unzip_sub_le hW hW0 (t := s) (fun r hr => hε r (hr.trans hs)) hz)
  rw [sub_zero] at h1
  refine h1.trans ?_
  have : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt (NNReal.coe_le_coe.2 hs)
  linarith

theorem frozen_setup {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (h : (t : ℝ≥0∞) < a.life) :
    ∃ t₂ : ℝ, (t : ℝ) < t₂ ∧
      InteractingSLE.IsLoewnerTraceLT (InteractingSLE.frozenDrive a.W t₂) t₂
        (fun s : ℝ => a.η s.toNNReal) ∧
      Continuous (InteractingSLE.frozenDrive a.W t₂) ∧ InteractingSLE.frozenDrive a.W t₂ 0 = 0 ∧
      QuantumZipper.fwdMapInv (InteractingSLE.frozenDrive a.W t₂) t = a.unzip t := by
  obtain ⟨t₂, hut₂, ht₂T⟩ := InteractingSLE.exists_real_btwn_of_lt h
  have htt₂ : (t : ℝ) < t₂ := by simpa using hut₂
  have ht₂ : 0 ≤ t₂ := t.coe_nonneg.trans htt₂.le
  refine ⟨t₂, htt₂, hg.1.isLoewnerTraceLT ht₂T,
    InteractingSLE.continuous_frozenDrive hW.continuousOn, ?_, ?_⟩
  · show a.W (min (0 : ℝ) t₂).toNNReal = 0
    rw [min_eq_left ht₂, Real.toNNReal_zero, hW0]
  · exact InteractingSLE.fwdMapInv_eq_of_eqOn t.coe_nonneg htt₂
      fun r hr => by simp only [InteractingSLE.frozenDrive, min_eq_left hr.2]; rfl

theorem hasBdryLimits_unzip {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {t : ℝ≥0} (h : (t : ℝ≥0∞) < a.life) :
    InteractingSLE.HasBdryLimits (a.unzip t) := by
  obtain ⟨t₂, htt₂, hL, hWc, hW0', hfwd⟩ := frozen_setup hg hW hW0 h
  rw [← hfwd]
  exact hL.hasBdryLimits hWc hW0' t.coe_nonneg htt₂

theorem norm_Fb_sub_le {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (h : (t : ℝ≥0∞) < a.life) {ε : ℝ} (hε : ∀ r : ℝ≥0, r ≤ t → |a.W r| ≤ ε)
    {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) :
    ‖extendFrom QuantumZipper.H (a.unzip t) z - z‖ ≤ 24 * ε + 8 * Real.sqrt t :=
  norm_lim_le (mem_closure_H hz) (tendsto_extendFrom (hasBdryLimits_unzip hg hW hW0 h z hz))
    fun _ hw => norm_unzip_sub_le hW hW0 hε hw

theorem continuousOn_Fb {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (h : (t : ℝ≥0∞) < a.life) :
    ContinuousOn (extendFrom QuantumZipper.H (a.unzip t)) QuantumZipper.Hbar :=
  continuousOn_extendFrom (fun _ hz => mem_closure_H hz) (hasBdryLimits_unzip hg hW hW0 h)

theorem Fb_mem_H {a : Stage} (hW : Continuous a.W) (hW0 : a.W 0 = 0) {t : ℝ≥0} {z : ℂ}
    (hz : z ∈ QuantumZipper.H) : extendFrom QuantumZipper.H (a.unzip t) z ∈ QuantumZipper.H := by
  have hW0' : (fun s : ℝ => a.W s.toNNReal) 0 = 0 := by simp [hW0]
  have hc : ContinuousOn (a.unzip t) QuantumZipper.H :=
    (QuantumZipper.RS.differentiableOn_fwdMapInv (realDriver_cont hW) hW0' t.coe_nonneg).continuousOn
  rw [extendFrom_extends hc z hz]
  exact QuantumZipper.RS.fwdMapInv_mem_H (realDriver_cont hW) hW0' t.coe_nonneg hz

theorem Fb_real {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {t : ℝ≥0} (h : (t : ℝ≥0∞) < a.life) (x : ℝ) :
    (∃ s : ℝ≥0, s ≤ t ∧ extendFrom QuantumZipper.H (a.unzip t) x = a.η s) ∨
      (extendFrom QuantumZipper.H (a.unzip t) x).im = 0 := by
  obtain ⟨t₂, htt₂, hL, hWc, hW0', hfwd⟩ := frozen_setup hg hW hW0 h
  rcases N15_1.extendFrom_real_LT hL hWc hW0' t.coe_nonneg htt₂ x with h1 | h1
  · left
    rw [hfwd] at h1
    obtain ⟨s, hs, hse⟩ := h1
    exact ⟨s.toNNReal, Real.toNNReal_le_iff_le_coe.2 hs.2, hse.symm⟩
  · right
    rw [hfwd] at h1
    exact h1

theorem shiftTip_mem_Hbar {t : ℝ≥0} {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {v : ℝ≥0} (hv : (v : ℝ≥0∞) < a.life - t) :
    InteractingSLE.Zhan.shiftTip a.W t v ∈ QuantumZipper.Hbar := by
  have htv : ((t + v : ℝ≥0) : ℝ≥0∞) < a.life := by
    rw [ENNReal.coe_add]
    exact lt_tsub_iff_left.1 hv
  obtain ⟨ρ, hρ1, hρ2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htv
  have hρ1' : t + v < ρ := ENNReal.coe_lt_coe.1 hρ1
  set u : ℝ≥0 := ρ - t with hu
  have hvu : v < u := lt_tsub_iff_left.2 hρ1'
  have htu : ((t + u : ℝ≥0) : ℝ≥0∞) < a.life := by
    rw [hu, add_tsub_cancel_of_le (le_self_add.trans hρ1'.le)]
    exact hρ2
  have hgen := InteractingSLE.Zhan.isGeneratingTrace_shiftTip hg.1 hW.continuousOn hW0 htu
  have hsc : Continuous (InteractingSLE.Sec7.shiftNN a.W t) :=
    (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  exact tip_mem_Hbar hgen hsc (InteractingSLE.Sec7.shiftNN_zero _ _) (ENNReal.coe_lt_coe.2 hvu)

/-! ### The restarted trace -/

theorem reg_cases (f : ℝ≥0 → ℝ) : (∀ s, StageLaw.reg f s = 0) ∨
    ∀ v, ContinuousWithinAt f (Iic v) v → StageLaw.reg f v = f v := by
  by_cases hUC : ∀ N : ℕ, InteractingSLE.Sec2.Assembly.UC (InteractingSLE.Sec2.Assembly.enc f) N
  · right
    intro v hv
    rw [StageLaw.reg, if_pos hUC, InteractingSLE.Sec2.Assembly.dec_enc hv]
  · left
    intro s
    rw [StageLaw.reg, if_neg hUC]

theorem reg_eq_of_const {f : ℝ≥0 → ℝ} {T0 : ℝ≥0} {c : ℝ} (hf : ∀ s, T0 ≤ s → f s = c)
    {v : ℝ≥0} (hv : T0 ≤ v) : StageLaw.reg f v = StageLaw.reg f T0 := by
  rcases reg_cases f with h0 | h
  · rw [h0, h0]
  · have hgt : ∀ s, T0 < s → StageLaw.reg f s = c := fun s hs => by
      have hev : f =ᶠ[𝓝[Iic s] s] fun _ => c :=
        eventually_nhdsWithin_of_eventually_nhds
          (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hs) fun x hx => hf x (le_of_lt hx))
      rw [h s (continuousWithinAt_const.congr_of_eventuallyEq hev (hf s hs.le)), hf s hs.le]
    have hT0 : StageLaw.reg f T0 = c := by
      have h1 : Tendsto (StageLaw.reg f) (𝓝[>] T0) (𝓝 (StageLaw.reg f T0)) :=
        (StageLaw.continuous_reg f).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (StageLaw.reg f) (𝓝[>] T0) (𝓝 c) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => (hgt s hs).symm)
      exact tendsto_nhds_unique h1 h2
    rcases hv.lt_or_eq with hv | hv
    · rw [hgt v hv, hT0]
    · rw [hv]

section Restarted

variable {w : Word} {t : ℝ≥0} {a : Stage}

/-- The driving trace read by the restarted stage. -/
def rD (w : Word) (t : ℝ≥0) (a : Stage) : ℝ≥0 → ℂ :=
  (InteractingSLE.LP.drivingTrace ((N2_1.Ψ w (stSh w t a)).life, (N2_1.Ψ w (stSh w t a)).W)).2

theorem rStage_eta (s : ℝ≥0) :
    (N15_1.rStage w t a).η s =
      (StageLaw.reg (fun u => (rD w t a u).re) s : ℂ) +
        (StageLaw.reg (fun u => (rD w t a u).im) s : ℂ) * Complex.I := rfl

theorem rD_lt (hg : a.generated) (hW : Continuous a.W) (hV : ∀ s i, Continuous (a.V s i))
    (hW0 : a.W 0 = 0) {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life - t) :
    rD w t a s = InteractingSLE.Zhan.shiftTip a.W t s := by
  show (if (s : ℝ≥0∞) < a.life - t then
    InteractingSLE.LP.traceAt s (N2_1.Ψ w (stSh w t a)).W else _) = _
  rw [if_pos hs]
  exact (N15_1.traceAt_psi hg hW hV hW0 hs).1

theorem reg_comp_cases (hg : a.generated) (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hW0 : a.W 0 = 0) (g : ℂ → ℝ) (hgc : Continuous g) :
    (∀ s, StageLaw.reg (fun u => g (rD w t a u)) s = 0) ∨
      ∀ v : ℝ≥0, (v : ℝ≥0∞) < a.life - t →
        StageLaw.reg (fun u => g (rD w t a u)) v = g (InteractingSLE.Zhan.shiftTip a.W t v) := by
  rcases reg_cases (fun u => g (rD w t a u)) with h0 | h
  · exact Or.inl h0
  · right
    intro v hv
    have hDv : ∀ s ≤ v, rD w t a s = InteractingSLE.Zhan.shiftTip a.W t s := fun s hs =>
      rD_lt hg hW hV hW0 (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hs) hv)
    have hc : ContinuousWithinAt (fun u => g (rD w t a u)) (Iic v) v := by
      have := hgc.continuousAt.comp_continuousWithinAt
        (N15_1.traceAt_psi (w := w) hg hW hV hW0 hv).2
      exact this.congr (fun s hs => by simp [hDv s hs]) (by simp [hDv v le_rfl])
    rw [h v hc, hDv v le_rfl]

theorem rStage_eta_zero (hg : a.generated) (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hW0 : a.W 0 = 0) (hl : (t : ℝ≥0∞) < a.life) :
    (N15_1.rStage w t a).η 0 = 0 := by
  have h0L : ((0 : ℝ≥0) : ℝ≥0∞) < a.life - t := by
    rw [ENNReal.coe_zero]
    exact tsub_pos_of_lt hl
  have htip : InteractingSLE.Zhan.shiftTip a.W t 0 = 0 := by
    have h0 : ((t + 0 : ℝ≥0) : ℝ≥0∞) < a.life := by rw [add_zero]; exact hl
    exact (InteractingSLE.Zhan.isGeneratingTrace_shiftTip hg.1 hW.continuousOn hW0 h0).1
  have hD0 : rD w t a 0 = 0 := by rw [rD_lt hg hW hV hW0 h0L, htip]
  have hc : ∀ f : ℝ≥0 → ℝ, ContinuousWithinAt f (Iic 0) 0 := fun f => by
    have : Iic (0 : ℝ≥0) = {0} := by
      ext x
      simp
    rw [this]
    exact continuousWithinAt_singleton
  have hz : ∀ g : ℂ → ℝ, g 0 = 0 → StageLaw.reg (fun u => g (rD w t a u)) 0 = 0 := fun g hg0 => by
    rcases reg_cases (fun u => g (rD w t a u)) with h0 | h
    · exact h0 0
    · rw [h 0 (hc _), hD0, hg0]
  rw [rStage_eta, hz (fun z => z.re) rfl, hz (fun z => z.im) rfl]
  simp

/-- **The restarted trace**: its real part or its imaginary part is `0` throughout, or it is
the shifted tip before the lifetime. -/
theorem rStage_cases (hg : a.generated) (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hW0 : a.W 0 = 0) :
    (∀ s, ((N15_1.rStage w t a).η s).re = 0) ∨ (∀ s, ((N15_1.rStage w t a).η s).im = 0) ∨
      ∀ v : ℝ≥0, (v : ℝ≥0∞) < a.life - t →
        (N15_1.rStage w t a).η v = InteractingSLE.Zhan.shiftTip a.W t v := by
  rcases reg_comp_cases (w := w) (t := t) hg hW hV hW0 (fun z => z.re) Complex.continuous_re with h1 | h1
  · left
    intro s
    rw [rStage_eta]
    simp [h1 s]
  rcases reg_comp_cases (w := w) (t := t) hg hW hV hW0 (fun z => z.im) Complex.continuous_im with h2 | h2
  · right; left
    intro s
    rw [rStage_eta]
    simp [h2 s]
  right; right
  intro v hv
  rw [rStage_eta, h1 v hv, h2 v hv]
  exact Complex.re_add_im _

/-- After a finite lifetime the restarted trace is constant. -/
theorem rStage_const (hfin : a.life - t ≠ ⊤) {v : ℝ≥0} (hv : (a.life - t).toNNReal ≤ v) :
    (N15_1.rStage w t a).η v = (N15_1.rStage w t a).η (a.life - t).toNNReal := by
  have hD : ∀ s : ℝ≥0, (a.life - t).toNNReal ≤ s →
      rD w t a s = rD w t a (a.life - t).toNNReal := fun s hs => by
    have h1 : ¬ ((s : ℝ≥0∞) < a.life - t) := by
      rw [not_lt, ← ENNReal.coe_toNNReal hfin]
      exact ENNReal.coe_le_coe.2 hs
    have h2 : ¬ ((((a.life - t).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life - t) := by
      rw [ENNReal.coe_toNNReal hfin]
      exact lt_irrefl _
    show (if (s : ℝ≥0∞) < a.life - t then _ else _) =
      (if ((((a.life - t).toNNReal : ℝ≥0)) : ℝ≥0∞) < a.life - t then _ else _)
    rw [if_neg h1, if_neg h2]
  rw [rStage_eta, rStage_eta,
    reg_eq_of_const (fun s hs => congrArg Complex.re (hD s hs)) hv,
    reg_eq_of_const (fun s hs => congrArg Complex.im (hD s hs)) hv]

end Restarted

/-! ### From the restarted path to the restarted trace, and from the trace to the path -/

/-- A confined landing of the path of a good stage, read on its trace. -/
theorem landing_restart {c : Stage} (hc : c ∈ PathMeasurable.good) (hl : 0 < c.life)
    (hη0 : c.η 0 = 0)
    (hconst : c.life ≠ ⊤ → ∀ v : ℝ≥0, c.life.toNNReal ≤ v → c.η v = c.η c.life.toNNReal)
    {ε : ℝ} (hε : 0 < ε) {L : Set ℝ} (hL0 : ∀ x ∈ L, 0 < x) {F : Region}
    (hCL : ConfinedLanding (Curve.ofRaw (PathMeasurable.raw c)) L F (pt '' ball 0 ε) False) :
    ∃ v₀ : ℝ≥0, ∃ x₀ ∈ L, 0 < v₀ ∧ (v₀ : ℝ≥0∞) ≤ c.life ∧ c.η v₀ = x₀ ∧ pt (c.η v₀) ∈ F ∧
      ∀ v : ℝ≥0, v < v₀ → pt (c.η v) ∈ F ∧
        (pt (c.η v) ∉ half → pt (c.η v) ∈ pt '' ball 0 ε) := by
  obtain ⟨τ, hτ, hτL, hτF, hτU, -⟩ := hCL
  obtain ⟨p, hp⟩ : ∃ p, p = PathMeasurable.raw c := ⟨_, rfl⟩
  rw [← hp] at hτL hτF hτU
  set τI : I := ⟨τ, hτ.1.le, hτ.2⟩ with hτI
  have hrun : ∀ u : I, (Curve.ofRaw p).run u = (Curve.ofRaw p).rep u := fun u =>
    N1_2.run_eq_rep _ u
  have hm : matchCost p (Curve.ofRaw p).rep = 0 := by
    rw [CurveBorel.matchCost_comm]
    exact rep_match p
  obtain ⟨σ, hσ, hσall⟩ := match_transfer hm τI
  obtain ⟨x₀, hx₀L, hx₀⟩ := hτL
  have hpσ : p σ = realPt x₀ := by
    rw [hσ, ← hrun τI]
    exact hx₀.symm
  have hraw : ∀ u : I, p u = c.fromTime u := fun u => by
    rw [hp, PathMeasurable.raw_apply, if_pos hc]
  have hp0 : p 0 = pt 0 := by
    rw [hraw, N6_2.fromTime_of_lt (show ((0 : I) : ℝ) < 1 by norm_num)]
    simp [hη0]
  have hx₀ne : realPt x₀ ≠ pt 0 := fun h => (hL0 x₀ hx₀L).ne' (by
    have : (x₀ : ℂ) = 0 := OnePoint.coe_injective h
    exact_mod_cast this)
  have hG : ∀ u : I, u ≤ σ → p u ∈ F ∧
      (p u ∉ half → p u ∈ pt '' ball 0 ε ∨ p u = realPt x₀) := by
    intro u hu
    obtain ⟨a, ha, hpa⟩ := hσall u hu
    have haF : (Curve.ofRaw p).rep a ∈ F := by
      rw [← hrun a]
      exact hτF ⟨a, ⟨a.2.1, ha⟩, rfl⟩
    refine ⟨by rw [hpa]; exact haF, fun hnh => ?_⟩
    rcases a.2.1.lt_or_eq with ha0 | ha0
    · rcases ha.lt_or_eq with haτ | haτ
      · left
        have h1 := hτU a ⟨ha0, haτ⟩ (by rw [hrun a, ← hpa]; exact hnh)
        rw [hrun a, ← hpa] at h1
        exact h1
      · right
        rw [hpa, haτ, ← hσ]
        exact hpσ
    · left
      have h0 : a = 0 := Subtype.ext ha0.symm
      rw [hpa, h0, ← N1_2.eq_at_of_match hm 0 fun e => N1_2.orderIso_zero e, hp0]
      exact ⟨0, mem_ball_self hε, rfl⟩
  obtain ⟨σ₁, hσ₁σ, hσ₁0, hσ₁x, hσ₁first⟩ := first_hit p.continuous hpσ
    (by rw [hp0]; exact fun h => hx₀ne h.symm)
  have hσ₁ne : PathMeasurable.raw c σ₁ ≠ pole := by
    rw [← hp, hσ₁x]
    exact OnePoint.coe_ne_infty _
  obtain ⟨v₁, hv₁0, hv₁, hv₁all⟩ := raw_time hc hl hσ₁0 hσ₁ne
  rw [← hp] at hv₁ hv₁all
  have hlow : ∀ v : ℝ≥0, v < v₁ → pt (c.η v) ∈ F ∧
      (pt (c.η v) ∉ half → pt (c.η v) ∈ pt '' ball 0 ε) := by
    intro v hv
    obtain ⟨u, hu, hpu⟩ := hv₁all v hv
    obtain ⟨h1, h2⟩ := hG u (hu.le.trans hσ₁σ)
    rw [← hpu]
    exact ⟨h1, fun hn => (h2 hn).resolve_right (hσ₁first u hu)⟩
  have hv₁F : pt (c.η v₁) ∈ F := by
    rw [← hv₁]
    exact (hG σ₁ hσ₁σ).1
  have hv₁x : c.η v₁ = x₀ := OnePoint.coe_injective (hv₁.symm.trans hσ₁x)
  by_cases hle : (v₁ : ℝ≥0∞) ≤ c.life
  · exact ⟨v₁, x₀, hx₀L, hv₁0, hle, hv₁x, hv₁F, hlow⟩
  · have htop : c.life ≠ ⊤ := ne_top_of_lt (not_le.1 hle)
    have hlt : c.life.toNNReal < v₁ := by
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal htop]
      exact not_le.1 hle
    have heq := hconst htop v₁ hlt.le
    refine ⟨c.life.toNNReal, x₀, hx₀L, ENNReal.toNNReal_pos hl.ne' htop,
      (ENNReal.coe_toNNReal htop).le, ?_, ?_, fun v hv => hlow v (hv.trans hlt)⟩
    · rw [← heq]
      exact hv₁x
    · rw [← heq]
      exact hv₁F

/-- A landing read on the trace of a generated stage is a confined landing of its path. -/
theorem landing_path {b : Stage} (hg : b.generated) {J : Set ℝ} {T U : Region} {s₀ : ℝ≥0}
    {y : ℝ} (hyJ : y ∈ J) (hy0 : y ≠ 0) (hys : b.η s₀ = y)
    (hT : ∀ s : ℝ≥0, s ≤ s₀ → pt (b.η s) ∈ T)
    (hU : ∀ s : ℝ≥0, s < s₀ → pt (b.η s) ∉ half → pt (b.η s) ∈ U) :
    ConfinedLanding b.path J T U False := by
  obtain ⟨p, hp, hm, -⟩ := N15_1.path_setup
    (PathMeasurable.fromTime_continuousOn_good (PathMeasurable.good_of_generated hg))
  obtain ⟨σ₂, hσ₂⟩ : ∃ σ₂ : I, (σ₂ : ℝ) = s₀ / (1 + s₀) :=
    ⟨⟨(s₀ : ℝ) / (1 + s₀), div_nonneg s₀.coe_nonneg (by positivity),
      (N15_1.phi_lt_one s₀.coe_nonneg).le⟩, rfl⟩
  have hσ1 : (σ₂ : ℝ) < 1 := by
    rw [hσ₂]
    exact N15_1.phi_lt_one s₀.coe_nonneg
  have hpσ : p σ₂ = realPt y := by
    rw [hp, hσ₂, N15_1.fromTime_phi, hys]
    rfl
  have htσ : N15_1.tau σ₂ = s₀ := NNReal.eq (by
    rw [N15_1.coe_tau σ₂.2.1 hσ1, hσ₂]
    exact N15_1.tau_inv s₀.coe_nonneg)
  have hpu : ∀ u : I, u ≤ σ₂ → ∃ s : ℝ≥0, s ≤ s₀ ∧ p u = pt (b.η s) ∧ (u < σ₂ → s < s₀) := by
    intro u hu
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_lt hu hσ1
    refine ⟨N15_1.tau u, ?_, ?_, fun hlt => ?_⟩
    · rw [← htσ]
      exact N15_1.tau_le u.2.1 hu hσ1
    · rw [hp, N6_2.fromTime_of_lt hu1]
      rfl
    · rw [← htσ]
      exact N15_1.tau_lt u.2.1 hlt hσ1
  obtain ⟨τ, hτ, hτall⟩ := match_transfer hm σ₂
  have hq0 : b.path.rep 0 = pt 0 := by
    rw [N1_2.eq_at_of_match hm 0 fun e => N1_2.orderIso_zero e, hp,
      N6_2.fromTime_of_lt (show ((0 : I) : ℝ) < 1 by norm_num)]
    simp [hg.1.1]
  have hne : b.path.rep 0 ≠ p σ₂ := by
    rw [hq0, hpσ]
    intro h
    have : (0 : ℂ) = y := OnePoint.coe_injective h
    exact hy0 (by exact_mod_cast this.symm)
  obtain ⟨τ₁, hτ₁τ, hτ₁0, hτ₁x, hτ₁first⟩ := first_hit b.path.rep.continuous hτ hne
  refine ⟨τ₁, ⟨hτ₁0, τ₁.2.2⟩, ?_, ?_, ?_, fun h => h.elim⟩
  · rw [N1_2.run_eq_rep, hτ₁x, hpσ]
    exact ⟨y, hyJ, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxe : b.path.run x = b.path.rep ⟨x, hx.1, hx.2.trans τ₁.2.2⟩ :=
      N1_2.run_eq_rep b.path ⟨x, hx.1, hx.2.trans τ₁.2.2⟩
    rw [hxe]
    obtain ⟨u, hu, hqu⟩ := hτall ⟨x, hx.1, hx.2.trans τ₁.2.2⟩
      (le_trans (show (⟨x, hx.1, hx.2.trans τ₁.2.2⟩ : I) ≤ τ₁ from hx.2) hτ₁τ)
    obtain ⟨s, hs, hps, -⟩ := hpu u hu
    rw [hqu, hps]
    exact hT s hs
  · intro x hx hnh
    have hxe : b.path.run x = b.path.rep ⟨x, hx.1.le, hx.2.le.trans τ₁.2.2⟩ :=
      N1_2.run_eq_rep b.path ⟨x, hx.1.le, hx.2.le.trans τ₁.2.2⟩
    rw [hxe] at hnh ⊢
    obtain ⟨u, hu, hqu⟩ := hτall ⟨x, hx.1.le, hx.2.le.trans τ₁.2.2⟩
      ((show (⟨x, hx.1.le, hx.2.le.trans τ₁.2.2⟩ : I) ≤ τ₁ from hx.2.le).trans hτ₁τ)
    have hune : u ≠ σ₂ := fun h => hτ₁first _ hx.2 (by rw [hqu, h])
    obtain ⟨s, -, hps, hlt⟩ := hpu u hu
    rw [hqu, hps] at hnh ⊢
    exact hU s (hlt (lt_of_le_of_ne hu hune)) hnh

/-! ### The restart transfer -/

/-- **(R2)(c), the new chart**: a confined landing of the path restarted at a small time is a
confined landing of the original path, in a corridor larger by `64 ε`. -/
theorem restart_transfer : RestartTransfer := by
  refine ⟨64, by norm_num, ?_⟩
  intro w b t ε hg hfr hW0 ht0 htl hsq hWε L J F T U hL hF hpF hU hCL
  have hW : Continuous b.W := hfr.1
  have hV : ∀ s i, Continuous (b.V s i) := hfr.2.1
  have hε : 0 < ε := (Real.sqrt_pos.2 (by exact_mod_cast ht0)).trans_le hsq
  have hB : 24 * ε + 8 * Real.sqrt t ≤ 32 * ε := by linarith
  have hL'0 : 0 < b.life - t := tsub_pos_of_lt htl
  have hgood' : N15_1.rStage w t b ∈ PathMeasurable.good := by
    by_contra hng
    obtain ⟨τ, hτ, hτL, -⟩ := hCL
    obtain ⟨x₀, -, hx₀⟩ := hτL
    have hsub : (rpath w t b).trace ⊆ {pole} :=
      N17_2Comp.trace_ofRaw_subset isClosed_singleton fun u => by
        show PathMeasurable.raw (N15_1.rStage w t b) u ∈ ({pole} : Set Sph)
        rw [PathMeasurable.raw_apply, if_neg hng]
        exact mem_singleton _
    have h1 := hsub ⟨τ, ⟨hτ.1.le, hτ.2⟩, rfl⟩
    rw [← hx₀] at h1
    exact OnePoint.coe_ne_infty _ h1
  obtain ⟨v₀, x₀, hx₀L, hv₀0, hv₀L, hv₀x, hv₀F, hlow⟩ :=
    landing_restart hgood' hL'0 (rStage_eta_zero hg hW hV hW0 htl)
      (fun htop v hv => rStage_const htop hv) hε
      (fun x hx => lt_trans (by positivity) (hL x hx).1) hCL
  have hx₀big : 64 * ε < x₀ := (hL x₀ hx₀L).1
  rcases rStage_cases (w := w) (t := t) hg hW hV hW0 with hre | him | hgd
  · exfalso
    have h1 := hre v₀
    rw [hv₀x, Complex.ofReal_re] at h1
    linarith
  · exfalso
    have hsmall : ∀ v : ℝ≥0, v < v₀ → ‖(N15_1.rStage w t b).η v‖ ≤ ε := by
      intro v hv
      obtain ⟨z, hz, hze⟩ := (hlow v hv).2 (N15_1.pt_notMem_half (him v))
      rw [← OnePoint.coe_injective hze]
      exact (mem_ball_zero_iff.1 hz).le
    haveI : (𝓝[<] v₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv₀0⟩
    have hlim : Tendsto (fun v => ‖(N15_1.rStage w t b).η v‖) (𝓝[<] v₀)
        (𝓝 ‖(N15_1.rStage w t b).η v₀‖) :=
      ((hgood'.1.tendsto v₀).mono_left nhdsWithin_le_nhds).norm
    have h1 := le_of_tendsto hlim (eventually_nhdsWithin_of_forall hsmall)
    rw [hv₀x, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [le_abs_self x₀]
  have hvL : ∀ v : ℝ≥0, v < v₀ → (v : ℝ≥0∞) < b.life - t := fun v hv =>
    lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hv) hv₀L
  have hHbar : ∀ v : ℝ≥0, v ≤ v₀ → (N15_1.rStage w t b).η v ∈ QuantumZipper.Hbar := by
    intro v hv
    rcases hv.lt_or_eq with hv | hv
    · rw [hgd v (hvL v hv)]
      exact shiftTip_mem_Hbar hg hW hW0 (hvL v hv)
    · rw [hv, hv₀x]
      simp [QuantumZipper.Hbar]
  have hlt : ∀ v : ℝ≥0, v < v₀ → b.η (t + v) =
      extendFrom QuantumZipper.H (b.unzip t) ((N15_1.rStage w t b).η v) := by
    intro v hv
    have htv : ((t + v : ℝ≥0) : ℝ≥0∞) < b.life := by
      rw [ENNReal.coe_add]
      exact lt_tsub_iff_left.1 (hvL v hv)
    rw [hgd v (hvL v hv)]
    exact (stage_extendFrom_shiftTip hg hW hW0 htv).symm
  have hK : ∀ v : ℝ≥0, v ≤ v₀ → b.η (t + v) =
      extendFrom QuantumZipper.H (b.unzip t) ((N15_1.rStage w t b).η v) := by
    intro v hv
    rcases hv.lt_or_eq with hv | hv
    · exact hlt v hv
    · rw [hv]
      haveI : (𝓝[<] v₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv₀0⟩
      have hbc : Continuous b.η := (PathMeasurable.good_of_generated hg).1
      have h1 : Tendsto (fun x => b.η (t + x)) (𝓝[<] v₀) (𝓝 (b.η (t + v₀))) :=
        ((hbc.comp (continuous_const.add continuous_id)).tendsto v₀).mono_left
          nhdsWithin_le_nhds
      have hin : Tendsto (N15_1.rStage w t b).η (𝓝[<] v₀)
          (𝓝[QuantumZipper.Hbar] ((N15_1.rStage w t b).η v₀)) :=
        tendsto_nhdsWithin_iff.2 ⟨(hgood'.1.tendsto v₀).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun x hx => hHbar x (le_of_lt hx)⟩
      have h2 : Tendsto
          (fun x => extendFrom QuantumZipper.H (b.unzip t) ((N15_1.rStage w t b).η x))
          (𝓝[<] v₀)
          (𝓝 (extendFrom QuantumZipper.H (b.unzip t) ((N15_1.rStage w t b).η v₀))) :=
        ((continuousOn_Fb hg hW hW0 htl) _ (hHbar v₀ le_rfl)).tendsto.comp hin
      exact tendsto_nhds_unique h1
        (h2.congr' (eventually_nhdsWithin_of_forall fun x hx => (hlt x hx).symm))
  obtain ⟨y, hy⟩ : ∃ y, extendFrom QuantumZipper.H (b.unzip t) (x₀ : ℂ) = y := ⟨_, rfl⟩
  have hx₀H : ((x₀ : ℝ) : ℂ) ∈ QuantumZipper.Hbar := by simp [QuantumZipper.Hbar]
  have hyx : ‖y - x₀‖ ≤ 32 * ε := by
    rw [← hy]
    exact (norm_Fb_sub_le hg hW hW0 htl hWε hx₀H).trans hB
  have hnx : ‖((x₀ : ℝ) : ℂ)‖ = x₀ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hny : x₀ - 32 * ε ≤ ‖y‖ := by
    have := norm_sub_norm_le ((x₀ : ℝ) : ℂ) y
    rw [norm_sub_rev, hnx] at this
    linarith
  have hyim : y.im = 0 := by
    rcases Fb_real hg hW hW0 htl x₀ with ⟨s, hs, hse⟩ | h
    · exfalso
      rw [hy] at hse
      have := norm_eta_le hg hW hW0 htl hWε hs
      rw [← hse] at this
      linarith
    · rwa [hy] at h
  have hyre : |y.re - x₀| ≤ 32 * ε := by
    have := Complex.abs_re_le_norm (y - x₀)
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  have hyJ : y.re ∈ J := (hL x₀ hx₀L).2 y.re (by linarith)
  have hy0 : y.re ≠ 0 := by
    have := (abs_le.1 hyre).1
    intro h
    linarith
  have hyc : y = (y.re : ℂ) := Complex.ext rfl (by simp [hyim])
  refine landing_path hg (s₀ := t + v₀) hyJ hy0 ?_ ?_ ?_
  · rw [hK v₀ le_rfl, hv₀x, hy, ← hyc]
  · intro s hs
    by_cases hst : s ≤ t
    · exact (hU (b.η s) (by have := norm_eta_le hg hW hW0 htl hWε hst; linarith)).2
    · replace hst := not_le.1 hst
      obtain ⟨v, rfl⟩ : ∃ v, s = t + v := ⟨s - t, (add_tsub_cancel_of_le hst.le).symm⟩
      have hv : v ≤ v₀ := le_of_add_le_add_left hs
      rw [hK v hv]
      have hFv : pt ((N15_1.rStage w t b).η v) ∈ F := by
        rcases hv.lt_or_eq with h | h
        · exact (hlow v h).1
        · rw [h]
          exact hv₀F
      exact hF _ hFv _ (by have := norm_Fb_sub_le hg hW hW0 htl hWε (hHbar v hv); linarith)
  · intro s hs hnh
    by_cases hst : s ≤ t
    · exact (hU (b.η s) (by have := norm_eta_le hg hW hW0 htl hWε hst; linarith)).1
    · replace hst := not_le.1 hst
      obtain ⟨v, rfl⟩ : ∃ v, s = t + v := ⟨s - t, (add_tsub_cancel_of_le hst.le).symm⟩
      have hv : v < v₀ := lt_of_add_lt_add_left hs
      rw [hK v hv.le] at hnh ⊢
      have hnH : (N15_1.rStage w t b).η v ∉ QuantumZipper.H := fun hH =>
        hnh (N17_2Chart.mem_half.2 (Fb_mem_H (t := t) hW hW0 hH))
      have hpt : pt ((N15_1.rStage w t b).η v) ∉ half := fun h => hnH (N17_2Chart.mem_half.1 h)
      obtain ⟨z, hz, hze⟩ := (hlow v hv).2 hpt
      have hz' : ‖(N15_1.rStage w t b).η v‖ < ε := by
        rw [← OnePoint.coe_injective hze]
        exact mem_ball_zero_iff.1 hz
      have h3 := norm_Fb_sub_le hg hW hW0 htl hWε (hHbar v hv.le)
      have h4 := norm_sub_norm_le
        (extendFrom QuantumZipper.H (b.unzip t) ((N15_1.rStage w t b).η v))
        ((N15_1.rStage w t b).η v)
      exact (hU _ (by linarith)).1

/-- **Node 5.4 from the unforced corridor alone**: with `restart_transfer`, the only remaining
input is (R1). -/
theorem n5_4_of_unforcedRight (h1 : ∀ k, flowing k → UnforcedRight k)
    (k : ℝ) (w : Word) (hk : flowing k) (hw : w.ready)
    (s : Side) (J : Set ℝ) (r : ℝ) (hJ : OpenReading w s J r) (hj : Disjoint J w.marks)
    (hr : r ∈ Ioo (crit k) (avoid k))
    (a : Curve) (ha : Crosscut half a) (h0 : a.start = pt 0) (h1' : a.finish ∈ realPt '' J)
    (T U : Region) (hT : IsOpen T) (ht : a.trace ⊆ T) (hU : U ∈ 𝓝 (pt 0)) :
    Positive (chordal k w) {c | ConfinedLanding c J T U (∀ e, w.cum e 0 = 0)} :=
  n5_4_of_unforced h1 restart_transfer k w hk hw s J r hJ hj hr a ha h0 h1' T U hT ht hU

end IGBlueprint.Lib.N5_4
