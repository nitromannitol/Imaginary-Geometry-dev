import MoT.S08BA
import MoT.S08AB
import MoT.S08BDef

/-!
# Piece 8b, part B: real points beyond the opening point, and the force

Let `v₀ < v < v₁` be an excursion of the chord with real end points `p < q`. The real points alive at the time `v` are those beyond `p`.
Their centered images `flow a v y` increase, are beyond the force `forceAt a v`, and tend to it for `y ↓ p`. So `back a v` takes the force
to `p`: the force is the access of `p` from the right.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open QuantumZipper (Hbar fwdMap fwdMapInv fwdHull)
open InteractingSLE (IsLoewnerTrace IsLoewnerTraceLT)
open InteractingSLE.MartChar.RealFlow
open scoped NNReal

namespace MoT.S08B
open Anc8 S08A S08E

variable {a : Stage}

/-- The centered image of a real point. -/
def flow (a : Stage) (v : ℝ≥0) (y : ℝ) : ℝ := cflow a.realDriver y v

section Gap
variable {T : ℝ≥0} (h : Chord a) (g : ArcGap a T) {v : ℝ≥0} (hv : v ∈ Ioo g.1.1 g.1.2)
include h

theorem traceLT (t : ℝ) : IsLoewnerTraceLT a.realDriver t (fun s : ℝ => a.η s.toNNReal) :=
  ⟨(trace h).1, (trace h).2.1.mono Ico_subset_Ici_self, fun u hu _ => (trace h).2.2 u hu⟩

theorem p_nonneg : 0 ≤ g.p := h.re_nonneg (gap_im₀ g h)

include hv

theorem v_pos : 0 < v := bot_le.trans_lt hv.1

/-- Inside the excursion the chord is in `ℍ`. -/
theorem eta_pos : 0 < (a.η v).im :=
  lt_of_le_of_ne (h.im_nonneg v) fun e => g.2.1.empty v hv ((mem_zeros h).2 e.symm)

/-- A real point visited before the time `v` is at most `p`. -/
theorem visited_le {s : ℝ≥0} (hs : s ≤ v) (hi : (a.η s).im = 0) : (a.η s).re ≤ g.p := by
  have h1 : s ≤ g.1.1 := by
    by_contra! hlt
    exact g.2.1.empty s ⟨hlt, hs.trans_lt hv.2⟩ ((mem_zeros h).2 hi)
  rcases h1.eq_or_lt with h2 | h2
  · exact (congrArg (fun r => (a.η r).re) h2).le
  · exact (h.re_lt h2 hi (gap_im₀ g h)).le

theorem alive {y : ℝ} (hy : g.p < y) : Alive a.realDriver y v := by
  refine InteractingSLE.Theorem14.GW2Bh.alive_of_traceLT_off (cW h) (W0 h) (traceLT h (v + 1)) v.coe_nonneg (by linarith)
    ((p_nonneg h g).trans_lt hy) fun s hs r hr e => ?_
  have e : a.η s.toNNReal = r := e
  have h1 := visited_le h g hv (Real.toNNReal_le_iff_le_coe.2 hs.2) (by rw [e]; simp)
  rw [e, Complex.ofReal_re] at h1
  linarith

theorem not_alive {y : ℝ} (h0 : 0 < y) (hy : y ≤ g.p) : ¬ Alive a.realDriver y v := by
  intro hal
  have hp : 0 < g.p := h0.trans_le hy
  have hv0 : 0 < g.1.1 := by
    refine lt_of_le_of_ne bot_le fun e => hp.ne' ?_
    rw [ArcGap.p, ← e, h.start]; rfl
  have hv0' : (0 : ℝ) < g.1.1 := hv0
  have hle : (g.1.1 : ℝ) ≤ v := hv.1.le
  have h1 : Alive a.realDriver y g.1.1 := by
    obtain ⟨X, hX⟩ := hal
    exact ⟨X, hX.mono hle⟩
  have key := InteractingSLE.Theorem14.GW2Bh.rightImg_eq_of_alive_tip (cW h) (W0 h) hv0' (traceLT h _)
    (h.cont.comp continuous_real_toNNReal).continuousOn (by simpa using gap_im₀ g h) (x₀ := g.p) hp (by simp [ArcGap.p])
    (fun s hs => InteractingSLE.Theorem14.GW2Bh.alive_of_traceLT_off (cW h) (W0 h) (traceLT h g.1.1) hs.1 hs.2 hp fun r hr x hx e => by
      have h2 : r.toNNReal < g.1.1 := (Real.toNNReal_lt_iff_lt_coe hr.1).2 (hr.2.trans_lt hs.2)
      have e : a.η r.toNNReal = x := e
      have h3 := h.re_lt h2 (by rw [e]; simp) (gap_im₀ g h)
      rw [e, Complex.ofReal_re] at h3
      exact absurd (show g.p ≤ x from hx) (not_le.2 h3)) (x := y) (by simpa [ArcGap.p] using hy)
  rw [rightImg_eq_gImg (cW h) hv0'.le h1] at key
  exact (h1.lt_gImg (cW h) ⟨hv0'.le, le_rfl⟩).ne' key

theorem tendsto_real {y : ℝ} (hy : g.p < y) : Tendsto (a.centered v) (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (flow a v y : ℂ)) :=
  InteractingSLE.tendsto_fwdMap_of_isForwardSol (cW h) v.coe_nonneg
    (InteractingSLE.WangWu.isForwardSol_of_alive (cW h) (alive h g hv hy))

theorem back_flow {y : ℝ} (hy : g.p < y) : back a v (flow a v y) = y :=
  InteractingSLE.WangWu.extendFrom_eq_of_isForwardSol (trace h) (cW h) (W0 h) v.coe_nonneg (show (0 : ℝ) ≤ (y : ℂ).im by simp)
    (InteractingSLE.WangWu.isForwardSol_of_alive (cW h) (alive h g hv hy))

theorem flow_lt {y y' : ℝ} (hy : g.p < y) (hyy : y < y') : flow a v y < flow a v y' :=
  (cflow_lt_and_sub_le (cW h) (alive h g hv hy) hyy v.coe_nonneg ⟨v.coe_nonneg, le_rfl⟩).1

omit hv in
theorem force_eq : forceAt a v = rightImg a.realDriver 0 v - a.realDriver v := by
  rw [forceAt, h.force]; simp [Drive.realDriver]

theorem force_lt {y : ℝ} (hy : g.p < y) : forceAt a v < flow a v y := by
  obtain ⟨y', h1, h2⟩ := exists_between hy
  refine lt_of_le_of_lt ?_ (flow_lt h g hv h1 h2)
  have h3 := rightImg_le_gImg (cW h) v.coe_nonneg ((p_nonneg h g).trans_lt h1) (alive h g hv h1)
  rw [force_eq h, flow]
  unfold gImg at h3
  linarith

theorem tendsto_force : Tendsto (flow a v) (𝓝[>] g.p) (𝓝 (forceAt a v)) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy using hc.trans (force_lt h g hv hy)
  · obtain ⟨y, h0, hal, hlt⟩ := exists_lt_of_rightImg_lt (cW h) (x := 0) (c := c + a.realDriver v) v.coe_nonneg
      (by rw [force_eq h] at hc; linarith)
    have hy : g.p < y := by
      by_contra! hle
      exact not_alive h g hv h0 hle hal
    filter_upwards [Ioo_mem_nhdsGT hy] with y' hy'
    refine (flow_lt h g hv hy'.1 hy'.2).trans ?_
    unfold gImg at hlt
    unfold flow
    linarith

theorem force_pos : 0 < forceAt a v := by
  refine lt_of_le_of_ne ?_ fun e => g.2.1.empty v hv (sub_eq_zero.1 e.symm)
  rw [force_eq h]
  linarith [le_rightImg (cW h) 0 v.coe_nonneg]

/-- **The force is the access of `p` from the right.** -/
theorem back_force : back a v (forceAt a v) = g.p := by
  have h1 : Tendsto (fun y : ℝ => ((flow a v y : ℝ) : ℂ)) (𝓝[>] g.p) (𝓝[Hbar] (forceAt a v : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto _).comp (tendsto_force h g hv),
      Eventually.of_forall fun y => show (0 : ℝ) ≤ ((flow a v y : ℝ) : ℂ).im by simp⟩
  have h2 := (back_cont h v (forceAt a v : ℂ) (show (0 : ℝ) ≤ ((forceAt a v : ℝ) : ℂ).im by simp)).tendsto.comp h1
  refine tendsto_nhds_unique (h2.congr' ?_) ((Complex.continuous_ofReal.tendsto g.p).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with y hy using back_flow h g hv hy

end Gap
end MoT.S08B
