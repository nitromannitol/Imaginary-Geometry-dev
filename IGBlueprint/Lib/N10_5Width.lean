import IGBlueprint.Lib.N10_5
import IGBlueprint.Lib.N9_2Flow

/-!
# Node 10.5: the width of two force images controls the driver and the time

IG.tex 4337-4341: "The hull has radius `O(G)` by the driver and time bounds." For two real Loewner
flows `P` (right of the driver) and `M` (left of it), with `G = P - M`:

* `flow_mono`: `P` is nondecreasing and `M` nonincreasing;
* `sq_width_ge`: `(P₀ - M₀)^2 + 16 t ≤ (P_t - M_t)^2`, since `d(G^2)/dt = 4G^2/(ac) ≥ 16` for the
  gaps `a = P - W`, `c = W - M`;
* `abs_W_le`: if `M₀ ≤ 0 ≤ P₀`, then `|W_t| ≤ G_t`;
* `flow_of_fwdSol`: centered real solutions from `b > 0` and from `x < 0` give such flows;
* `width_of_driveEv`: on a drive whose driver has such flows up to every time before the
  lifetime, the drive event `DriveEv ρ` forces `G > ρ/2` at some time before the lifetime.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

open IGBlueprint

/-- Two real Loewner flows on either side of the driver on `[0, T]`. -/
def Flow (W P M : ℝ → ℝ) (T : ℝ) : Prop :=
  ContinuousOn W (Icc 0 T) ∧ ContinuousOn P (Icc 0 T) ∧ ContinuousOn M (Icc 0 T) ∧
  (∀ s ∈ Icc 0 T, M s < W s ∧ W s < P s) ∧
  (∀ t ∈ Icc 0 T, P t = P 0 + ∫ s in (0 : ℝ)..t, 2 / (P s - W s)) ∧
  (∀ t ∈ Icc 0 T, M t = M 0 + ∫ s in (0 : ℝ)..t, 2 / (M s - W s))

section Flow

variable {W P M : ℝ → ℝ} {T : ℝ}

theorem Flow.contP (h : Flow W P M T) : ContinuousOn (fun s => 2 / (P s - W s)) (Icc 0 T) :=
  continuousOn_const.div (h.2.1.sub h.1) fun s hs => (sub_pos.2 (h.2.2.2.1 s hs).2).ne'

theorem Flow.contM (h : Flow W P M T) : ContinuousOn (fun s => 2 / (M s - W s)) (Icc 0 T) :=
  continuousOn_const.div (h.2.2.1.sub h.1) fun s hs => (sub_neg.2 (h.2.2.2.1 s hs).1).ne

/-- **Monotonicity of the two flows.** -/
theorem flow_mono (h : Flow W P M T) {t : ℝ} (ht : t ∈ Icc 0 T) : P 0 ≤ P t ∧ M t ≤ M 0 := by
  constructor
  · rw [h.2.2.2.2.1 t ht]
    refine le_add_of_nonneg_right (integral_nonneg ht.1 fun s hs => ?_)
    exact (div_pos two_pos (sub_pos.2 (h.2.2.2.1 s ⟨hs.1, hs.2.trans ht.2⟩).2)).le
  · rw [h.2.2.2.2.2 t ht]
    refine add_le_of_nonpos_right ?_
    have : 0 ≤ ∫ s in (0 : ℝ)..t, -(2 / (M s - W s)) := integral_nonneg ht.1 fun s hs => by
      have := div_neg_of_pos_of_neg two_pos (sub_neg.2 (h.2.2.2.1 s ⟨hs.1, hs.2.trans ht.2⟩).1)
      linarith
    rw [intervalIntegral.integral_neg] at this
    linarith

/-- The width increment as one integral. -/
theorem width_eq (h : Flow W P M T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    P t - M t = (P 0 - M 0) + ∫ s in (0 : ℝ)..t, (2 / (P s - W s) - 2 / (M s - W s)) := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have i1 : IntervalIntegrable (fun s => 2 / (P s - W s)) volume 0 t :=
    (h.contP.mono hsub).intervalIntegrable_of_Icc ht.1
  have i2 : IntervalIntegrable (fun s => 2 / (M s - W s)) volume 0 t :=
    (h.contM.mono hsub).intervalIntegrable_of_Icc ht.1
  rw [integral_sub i1 i2, h.2.2.2.2.1 t ht, h.2.2.2.2.2 t ht]
  ring

/-- `2(a+c)(2/a + 2/c) ≥ 16`. -/
theorem rate_ge {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : 16 ≤ 2 * (a + c) * (2 / a + 2 / c) := by
  have e : 2 * (a + c) * (2 / a + 2 / c) - 16 = 4 * (a - c) ^ 2 / (a * c) := by
    field_simp
    ring
  have : 0 ≤ 4 * (a - c) ^ 2 / (a * c) := by positivity
  linarith

/-- **The width squared grows at rate at least 16.** -/
theorem sq_width_ge (h : Flow W P M T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (P 0 - M 0) ^ 2 + 16 * t ≤ (P t - M t) ^ 2 := by
  set g : ℝ → ℝ := fun s => 2 / (P s - W s) - 2 / (M s - W s) with hg
  have hgc : ContinuousOn g (Icc 0 T) := h.contP.sub h.contM
  set F : ℝ → ℝ := fun s => (P s - M s) ^ 2 - 16 * s with hF
  have hFc : ContinuousOn F (Icc 0 T) :=
    ((h.2.1.sub h.2.2.1).pow 2).sub (continuousOn_const.mul continuousOn_id)
  have hder : ∀ s ∈ Ioo 0 T, HasDerivAt F (2 * (P s - M s) * g s - 16) s := by
    intro s hs
    have hsI : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
    have hgI : IntervalIntegrable g volume 0 s :=
      (hgc.mono (Icc_subset_Icc_right hsI.2)).intervalIntegrable_of_Icc hsI.1
    have hgat : ContinuousAt g s := hgc.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hmeas : StronglyMeasurableAtFilter g (𝓝 s) :=
      (hgc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hint := integral_hasDerivAt_right hgI hmeas hgat
    have hG : HasDerivAt (fun u => P u - M u) (g s) s := by
      have h1 : HasDerivAt (fun u => (P 0 - M 0) + ∫ x in (0 : ℝ)..u, g x) (g s) s := by
        simpa using hint.const_add (P 0 - M 0)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      exact width_eq h (Ioo_subset_Icc_self hu)
    have := (hG.pow 2).sub ((hasDerivAt_id s).const_mul 16)
    exact this.congr_deriv (by norm_num)
  have hmono : MonotoneOn F (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hFc ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hder s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hder s hs).deriv]
      obtain ⟨h1, h2⟩ := h.2.2.2.1 s (Ioo_subset_Icc_self hs)
      have e : P s - M s = (P s - W s) + (W s - M s) := by ring
      have e2 : g s = 2 / (P s - W s) + 2 / (W s - M s) := by
        simp only [hg]
        rw [show M s - W s = -(W s - M s) by ring, div_neg]
        ring
      rw [e, e2]
      linarith [rate_ge (sub_pos.2 h2) (sub_pos.2 h1)]
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have := hmono h0 ht ht.1
  simp only [hF, mul_zero, sub_zero] at this
  linarith

/-- **The driver is bounded by the width.** -/
theorem abs_W_le (h : Flow W P M T) (hP0 : 0 ≤ P 0) (hM0 : M 0 ≤ 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |W t| ≤ P t - M t := by
  obtain ⟨hP, hM⟩ := flow_mono h ht
  obtain ⟨h1, h2⟩ := h.2.2.2.1 t ht
  rw [abs_le]
  constructor <;> linarith

end Flow

/-- A centered real solution from a negative point stays negative. -/
theorem fwdSol_neg {W : ℝ → ℝ} {x t : ℝ} {u : ℝ → ℝ} (hW0 : W 0 = 0) (ht : 0 ≤ t) (hx : x < 0)
    (h : N9_2Unhit.FwdSol W x t u) : ∀ s ∈ Icc (0 : ℝ) t, u s < 0 := by
  intro s hs
  by_contra hns
  push Not at hns
  have hu0 : u 0 = x := N9_2Unhit.FwdSol.zero hW0 ht h
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hs.1 (h.1.mono (Icc_subset_Icc_right hs.2))
    ⟨by rw [hu0]; exact hx.le, hns⟩
  exact (h.2 r ⟨hr.1, hr.2.trans hs.2⟩).1 hr0

/-- **Flows from centered real solutions.** -/
theorem flow_of_fwdSol {W : ℝ → ℝ} {b x T : ℝ} {up um : ℝ → ℝ} (hW : ContinuousOn W (Icc 0 T))
    (hW0 : W 0 = 0) (hT : 0 ≤ T) (hb : 0 < b) (hx : x < 0) (hp : N9_2Unhit.FwdSol W b T up)
    (hm : N9_2Unhit.FwdSol W x T um) :
    Flow W (fun s => up s + W s) (fun s => um s + W s) T := by
  have hpos := N9_2Flow.pos_on hW0 hb hp
  have hneg := fwdSol_neg hW0 hT hx hm
  have hp0 : up 0 = b := N9_2Unhit.FwdSol.zero hW0 hT hp
  have hm0 : um 0 = x := N9_2Unhit.FwdSol.zero hW0 hT hm
  refine ⟨hW, hp.1.add hW, hm.1.add hW, fun s hs => ⟨?_, ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · linarith [hneg s hs]
  · linarith [hpos s hs]
  · simp only [add_sub_cancel_right, hp0, hW0, add_zero]
    rw [(hp.2 t ht).2]
    ring
  · simp only [add_sub_cancel_right, hm0, hW0, add_zero]
    rw [(hm.2 t ht).2]
    ring

/-- **The drive event forces a wide pair of images.** `DriveEv ρ` gives a time `t` before the
lifetime at which every pair of flows on `[0, t]` with `M₀ ≤ 0 ≤ P₀` has width above `ρ/2`. -/
theorem width_of_driveEv {a : Drive} {ρ : ℝ} (h : DriveEv ρ a) :
    ∃ t : ℝ, 0 ≤ t ∧ ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life ∧
      ∀ P M : ℝ → ℝ, Flow (fun s => a.W s.toNNReal) P M t → 0 ≤ P 0 → M 0 ≤ 0 →
        ρ / 2 < P t - M t := by
  obtain ⟨hl, h | h⟩ := h
  · obtain ⟨s, hs, hW⟩ := h
    refine ⟨s, s.2, by simpa using hs, fun P M hF hP0 hM0 => ?_⟩
    have := abs_W_le hF hP0 hM0 ⟨s.2, le_rfl⟩
    have e : a.W s = a.W ((s : ℝ).toNNReal) := congrArg a.W Real.toNNReal_coe.symm
    calc ρ / 2 < |a.W s| := hW
      _ = |a.W ((s : ℝ).toNNReal)| := by rw [← e]
      _ ≤ P s - M s := this
  · set t : ℝ := (ρ / 6) ^ 2 with htdef
    have ht0 : 0 ≤ t := sq_nonneg _
    have hlt : ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := by
      have hl' : a.life = ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_toNNReal hl.ne).symm
      rw [hl', ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht0]
      exact h
    refine ⟨t, ht0, hlt, fun P M hF _ _ => ?_⟩
    have hsq := sq_width_ge hF ⟨ht0, le_rfl⟩
    have hG0 : 0 < P 0 - M 0 := by
      obtain ⟨h1, h2⟩ := hF.2.2.2.1 0 ⟨le_rfl, ht0⟩
      linarith
    have hGt : 0 < P t - M t := by
      obtain ⟨h1, h2⟩ := hF.2.2.2.1 t ⟨ht0, le_rfl⟩
      linarith
    -- `(P_t - M_t)^2 > 16 (ρ/6)^2 ≥ (ρ/2)^2`
    have hsq' : (ρ / 2) ^ 2 < (P t - M t) ^ 2 := by
      have : (ρ / 2) ^ 2 ≤ 16 * t := by rw [htdef]; nlinarith
      nlinarith [sq_pos_of_pos hG0]
    exact lt_of_pow_lt_pow_left₀ 2 hGt.le hsq'

/-! ### `DriveTail` from the width of the images of `±b` -/

/-- The point `x` is exposed before the lifetime, almost surely along every run: a centered real
solution from `x` exists on `[0, T]` for every `T` before the lifetime. -/
def ExposedBefore {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Stage) (x : ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T → ((T.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life →
    ∃ u : ℝ → ℝ, N9_2Unhit.FwdSol (fun s => (X ω).W s.toNNReal) x T u

/-- **Exposure of `b`** (right of all right marks) before the lifetime. -/
def ExpoRight (k : ℝ) (l r : List ℝ) : Prop :=
  ∀ w : Word, w.hasWeights l r → w.ready → w.protects k .left →
  ∀ b : ℝ, 0 < b → (∀ x ∈ w.sites .right, x ≤ b) →
  ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X → ExposedBefore e.law X b

/-- **Exposure of `-b`** (on the protected side) before the lifetime. -/
def ExpoLeft (k : ℝ) (l r : List ℝ) : Prop :=
  ∀ w : Word, w.hasWeights l r → w.ready → w.protects k .left →
  ∀ b : ℝ, 0 < b → (∀ x ∈ w.sites .right, x ≤ b) →
  ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X → ExposedBefore e.law X (-b)

/-- **The width tail**: the images of `±b` separate beyond `R b / 2` before a finite lifetime
with probability at most `C R^{-c}`. -/
def WidthTail (k : ℝ) (l r : List ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ w : Word, w.hasWeights l r → w.ready → w.protects k .left →
    ∀ b R : ℝ, 0 < b → (∀ x ∈ w.sites .right, x ≤ b) → 2 ≤ R →
    ∀ (e : Experiment) (X : e.space → Stage), Runs k w e.law X →
      e.law {ω | (X ω).life < ⊤ ∧ ∃ t : ℝ, 0 ≤ t ∧ ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < (X ω).life ∧
        ∃ up um : ℝ → ℝ, N9_2Unhit.FwdSol (fun s => (X ω).W s.toNNReal) b t up ∧
          N9_2Unhit.FwdSol (fun s => (X ω).W s.toNNReal) (-b) t um ∧
          R * b / 2 < up t - um t} ≤ ENNReal.ofReal (C * R ^ (-c))

/-- **`DriveTail` from the exposure and the width tail.** -/
theorem driveTail_of_width {k : ℝ} {l r : List ℝ} (hxr : ExpoRight k l r) (hxl : ExpoLeft k l r)
    (hw : WidthTail k l r) : DriveTail k l r := by
  obtain ⟨C, c, hC, hc, hT⟩ := hw
  refine ⟨C, c, hC, hc, fun w hwl hrd hp b R hb hsite hR e X hX => ?_⟩
  refine le_trans (measure_mono_ae ?_) (hT w hwl hrd hp b R hb hsite hR e X hX)
  filter_upwards [hxr w hwl hrd hp b hb hsite e X hX, hxl w hwl hrd hp b hb hsite e X hX,
    N9_2Flow.ae_driver hX] with ω hωr hωl hdr
  intro hev
  change DriveEv (R * b) (X ω).toDrive at hev
  obtain ⟨-, hWc, hW0⟩ := hdr
  set W : ℝ → ℝ := fun s => (X ω).W s.toNNReal with hWdef
  have hWc' : Continuous W := hWc.comp continuous_real_toNNReal
  have hW0' : W 0 = 0 := by simp [hWdef, hW0]
  obtain ⟨t, ht0, htl, hgt⟩ := width_of_driveEv (a := (X ω).toDrive) hev
  obtain ⟨up, hup⟩ := hωr t ht0 htl
  obtain ⟨um, hum⟩ := hωl t ht0 htl
  refine ⟨hev.1, t, ht0, htl, up, um, hup, hum, ?_⟩
  have h := hgt (fun s => up s + W s) (fun s => um s + W s)
    (flow_of_fwdSol hWc'.continuousOn hW0' ht0 hb (by linarith) hup hum)
    (by simp only [N9_2Unhit.FwdSol.zero hW0' ht0 hup, hW0']; linarith)
    (by simp only [N9_2Unhit.FwdSol.zero hW0' ht0 hum, hW0']; linarith)
  have e : up t + W t - (um t + W t) = up t - um t := by ring
  linarith

end IGBlueprint.Lib.N10_5
