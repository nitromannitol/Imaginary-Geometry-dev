import IGBlueprint.Lib.N5_4FinLog
import IGBlueprint.Lib.N4_5ZK
import IGBlueprint.Lib.N61_1G
import InteractingSLE.Spec.Supplement.SB2WeOrig
import InteractingSLE.Spec.RealContact.TermEntryChart

/-!
# Node 5.4: marks that are not swallowed

`right_eq`, `left_eq`: while a mark `x` is not swallowed, its position relative to the driver is the
value of the centered flow at `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4Fin

open IGBlueprint QuantumZipper InteractingSLE

variable {W : ℝ → ℝ}

theorem Alive.ofReal_re (hW : Continuous W) {T : ℝ} (hT : 0 ≤ T) {x : ℝ} (h : Alive W x T) :
    fwdMap W T x = ((fwdMap W T x).re : ℂ) :=
  InteractingSLE.RealContact.Term.fwdMap_ofReal_real hW hT h

theorem Alive.lt (hW : Continuous W) (hW0 : W 0 = 0) {T : ℝ} (hT : 0 ≤ T) {x y : ℝ}
    (hx : Alive W x T) (hy : Alive W y T) (hxy : x < y) :
    (fwdMap W T x).re < (fwdMap W T y).re :=
  InteractingSLE.Theorem14.GW1W.strictMonoOn_re_fwdMap_alive hW hW0 hT hx hy hxy

theorem Alive.continuousAt_re (hW : Continuous W) {T : ℝ} (hT : 0 ≤ T) {x : ℝ}
    (h : Alive W x T) : ContinuousAt (fun y : ℝ => (fwdMap W T y).re) x :=
  Complex.continuous_re.continuousAt.comp
    ((h.differentiableAt hW hT).continuousAt.comp Complex.continuous_ofReal.continuousAt)

theorem Alive.eventually (hW : Continuous W) {T : ℝ} (hT : 0 ≤ T) {x : ℝ}
    (h : Alive W x T) : ∀ᶠ y : ℝ in 𝓝 x, Alive W y T :=
  (N61_1.isOpen_alive hW hT).mem_nhds h

theorem sInf_eq (hW : Continuous W) (hW0 : W 0 = 0) {T : ℝ} (hT : 0 ≤ T) {x : ℝ}
    (h : Alive W x T) :
    sInf {c : ℝ | ∃ y : ℝ, x < y ∧ (∃ u, IsForwardSol W (y : ℂ) T u) ∧
      c = (fwdMap W T y).re} = (fwdMap W T x).re := by
  refine IsGLB.csInf_eq ⟨?_, fun b hb => ?_⟩ ?_
  · rintro _ ⟨y, hy, hal, rfl⟩
    exact (Alive.lt hW hW0 hT h hal hy).le
  · refine ge_of_tendsto ((h.continuousAt_re hW hT).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi x))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h.eventually hW hT)] with y hy hal
    exact hb ⟨y, hy, hal, rfl⟩
  · obtain ⟨y, hy, hal⟩ := ((eventually_mem_nhdsWithin (a := x) (s := Ioi x)).and
      (eventually_nhdsWithin_of_eventually_nhds (h.eventually hW hT))).exists
    exact ⟨_, y, hy, hal, rfl⟩

theorem sSup_eq (hW : Continuous W) (hW0 : W 0 = 0) {T : ℝ} (hT : 0 ≤ T) {x : ℝ}
    (h : Alive W x T) :
    sSup {c : ℝ | ∃ y : ℝ, y < x ∧ (∃ u, IsForwardSol W (y : ℂ) T u) ∧
      c = (fwdMap W T y).re} = (fwdMap W T x).re := by
  refine IsLUB.csSup_eq ⟨?_, fun b hb => ?_⟩ ?_
  · rintro _ ⟨y, hy, hal, rfl⟩
    exact (Alive.lt hW hW0 hT hal h hy).le
  · refine le_of_tendsto ((h.continuousAt_re hW hT).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio x))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h.eventually hW hT)] with y hy hal
    exact hb ⟨y, hy, hal, rfl⟩
  · obtain ⟨y, hy, hal⟩ := ((eventually_mem_nhdsWithin (a := x) (s := Iio x)).and
      (eventually_nhdsWithin_of_eventually_nhds (h.eventually hW hT))).exists
    exact ⟨_, y, hy, hal, rfl⟩

variable {a : Stage} {w : Word}

theorem right_eq (htr : a.toDrive.transports w) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < a.life) (i : Fin w.right.length)
    (h : Alive a.realDriver (w.xR i) s) :
    ((a.toDrive.right w i s - a.W s : ℝ) : ℂ) = fwdMap a.realDriver s (w.xR i) := by
  have hWc : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  have h0 : a.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  rw [N4_5ZK.right_sub htr hs i, h.ofReal_re hWc s.coe_nonneg]
  exact congrArg _ (sInf_eq hWc h0 s.coe_nonneg h)

theorem left_eq (htr : a.toDrive.transports w) (hW : Continuous a.W) (hW0 : a.W 0 = 0) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < a.life) (i : Fin w.left.length)
    (h : Alive a.realDriver (w.xL i) s) :
    ((a.toDrive.left w i s - a.W s : ℝ) : ℂ) = fwdMap a.realDriver s (w.xL i) := by
  have hWc : Continuous a.realDriver := hW.comp continuous_real_toNNReal
  have h0 : a.realDriver 0 = 0 := by simpa [Drive.realDriver] using hW0
  rw [N4_5ZK.left_sub htr hs i, h.ofReal_re hWc s.coe_nonneg]
  exact congrArg _ (sSup_eq hWc h0 s.coe_nonneg h)

end IGBlueprint.Lib.N5_4Fin
