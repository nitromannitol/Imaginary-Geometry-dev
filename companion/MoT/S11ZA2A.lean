import MoT.S03A4
import MoT.S03A2M
import MoT.Sk04Def
import MoT.S11ZGA
import MoT.SrfGroup

/-!
# 11.Za2, part A: the length near the root as a function of the distance; windows, dilations, constants

`len γ s h a` is the length of the bank `s` between the root `0` and the distance `a`. `Good γ h`: the field `h` has its length in the strong
sense of 3.A2 (`Sk03.EdgeGood`), and the length of each bank grows continuously from `0` to `∞` (4.L5).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11ZA2

open Anc
open MoT.Sk03 (EdgeGood)

variable {γ : ℝ} {s : Side} {h h' : HField}

/-- The part of the bank `s` at distance at most `a` from the root. -/
def bk (s : Side) (a : ℝ) : Set ℝ := {x | 0 < s.sign * x ∧ s.sign * x ≤ a}

theorem measurableSet_bk (s : Side) (a : ℝ) : MeasurableSet (bk s a) :=
  (measurableSet_lt measurable_const (measurable_const_mul _)).inter (measurableSet_le (measurable_const_mul _) measurable_const)

theorem bk_mono (s : Side) {a a' : ℝ} (h : a ≤ a') : bk s a ⊆ bk s a' := fun _ hx => ⟨hx.1, hx.2.trans h⟩

theorem abs_sign (s : Side) (x : ℝ) : |s.sign * x| = |x| := by cases s <;> simp [Side.sign]

theorem bk_zero (s : Side) : bk s 0 = ∅ := eq_empty_of_forall_notMem fun _ hx => absurd hx.1 (not_lt.2 hx.2)

theorem bk_ne {a x : ℝ} (hx : x ∈ bk s a) : x ≠ 0 := by
  rintro rfl
  have := hx.1
  simp at this

theorem bk_abs {a x : ℝ} (hx : x ∈ bk s a) : |x| ≤ a := by
  rw [← abs_sign s x, abs_of_pos hx.1]; exact hx.2

/-- The limit which defines the length off the root exists. -/
def Lm (γ : ℝ) (h : HField) : Prop := QuantumZipper.IsVagueLimitOnR {0}ᶜ (edgeSeq γ h) (edgeLen γ {0}ᶜ h)

/-- The length of the bank `s` up to the distance `a`. -/
def len (γ : ℝ) (s : Side) (h : HField) (a : ℝ) : ℝ≥0∞ := edgeLen γ {0}ᶜ h (bk s a)

theorem len_mono (γ : ℝ) (s : Side) (h : HField) : Monotone (len γ s h) := fun _ _ ha => measure_mono (bk_mono s ha)

theorem bankLen_Ioc (γ : ℝ) (h : HField) (s : Side) (a : ℝ) : bankLen γ h s (Ioc 0 a) = len γ s h a := by
  have hm : Measurable fun x : ℝ => s.sign * x := measurable_const_mul _
  unfold bankLen len qLen
  rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self, Measure.map_apply hm measurableSet_Ioc, edgeLen_half]
  rfl

theorem flat (J : Set ℝ) (hJ : IsOpen J) : FlatEdge hWin J := ⟨hJ, fun _ _ => ⟨1, one_pos, inter_comm _ _⟩⟩

theorem open0 : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton

/-- The window of the gauge. -/
def Jw (D : Set ℂ) : Set ℝ := {x : ℝ | x ≠ 0 ∧ (x : ℂ) ∈ D}

theorem open_Jw {D : Set ℂ} (hD : IsOpen D) : IsOpen (Jw D) :=
  open0.inter (hD.preimage Complex.continuous_ofReal)

theorem size_eq (D : Set ℂ) (h : HField) (a : ℝ) : (Gauge.len s).size γ D h a = edgeLen γ (Jw D) h (bk s a) := by
  rw [edgeLen_half]; rfl

theorem size_univ (h : HField) (a : ℝ) : (Gauge.len s).size γ univ h a = len γ s h a := by
  rw [size_eq, show Jw univ = ({0}ᶜ : Set ℝ) by ext x; simp [Jw]]; rfl

/-- The gauge read on radius `r` is the length. -/
theorem size_ball (H : Lm γ h) {r a : ℝ} (ha : a < r) : (Gauge.len s).size γ (Metric.ball 0 r) h a = len γ s h a := by
  have hJ := open_Jw (D := Metric.ball (0 : ℂ) r) Metric.isOpen_ball
  have hJ0 : Jw (Metric.ball (0 : ℂ) r) ⊆ {0}ᶜ := fun x hx => hx.1
  have h1 := S03A2.Vg.restrict H hJ hJ0
  rw [size_eq, (S03A2.edgeLen_spec h1).unique hJ h1, Measure.restrict_apply (measurableSet_bk s a), len]
  congr 1
  refine inter_eq_left.2 fun x hx => ⟨bk_ne hx, ?_⟩
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  exact (bk_abs hx).trans_lt ha

/-! ## The length is local -/

theorem mem_ballH {r : ℝ} {z : ℂ} : z ∈ points (ballWin hWin r) ↔ ‖z‖ < r ∧ 0 < z.im := by
  have h1 : IsOpen (Metric.ball (0 : ℂ) r ∩ points hWin) := Metric.isOpen_ball.inter hWin.isOpen
  change z ∈ interior (Metric.ball (0 : ℂ) r ∩ points hWin) ↔ _
  rw [h1.interior_eq, mem_inter_iff, mem_ball_zero_iff]
  rfl

theorem flat_ball (r : ℝ) : FlatEdge (ballWin hWin r) (Jw (Metric.ball 0 r)) := by
  refine ⟨open_Jw Metric.isOpen_ball, fun x hx => ?_⟩
  have h1 : ‖(x : ℂ)‖ < r := by simpa using hx.2
  refine ⟨r - ‖(x : ℂ)‖, by linarith, ?_⟩
  ext z
  constructor
  · exact fun hz => ⟨hz.2, (mem_ballH.1 hz.1).2⟩
  · intro hz
    refine ⟨mem_ballH.2 ⟨?_, hz.2⟩, hz.1⟩
    have h2 : ‖z - x‖ < r - ‖(x : ℂ)‖ := by simpa [dist_eq_norm] using hz.1
    calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - x‖ + ‖(x : ℂ)‖ := norm_add_le _ _
      _ < r := by linarith

theorem len_local (H : Lm γ h) (H' : Lm γ h') {r a : ℝ} (he : near r h = near r h') (ha : a < r) : len γ s h a = len γ s h' a := by
  have h1 := S03A4.edge_local (S11ZG.ballWin_le hWin r) (S11ZG.ballWin_le hWin r) (flat_ball r) (fun x hx => hx.1) (fun x hx => hx.1) H H' he
  have hs : bk s a ⊆ Jw (Metric.ball 0 r) := fun x hx => ⟨bk_ne hx, by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact (bk_abs hx).trans_lt ha⟩
  have h2 : (edgeLen γ {0}ᶜ h).restrict (Jw (Metric.ball 0 r)) (bk s a) = (edgeLen γ {0}ᶜ h').restrict (Jw (Metric.ball 0 r)) (bk s a) := by
    exact congrArg (fun μ : Measure ℝ => μ (bk s a)) h1
  rw [Measure.restrict_apply (measurableSet_bk s a), Measure.restrict_apply (measurableSet_bk s a), inter_eq_left.2 hs] at h2
  exact h2

/-! ## Dilations and constants -/

theorem chart0 {q : ℝ} (hq : 0 < q) : EdgeChart (mulChart q) hWin hWin {0}ᶜ {0}ᶜ fun x => q * x := by
  refine ⟨conf_mul_half hq, flat _ open0, fun x hx => ⟨mul_ne_zero hq.ne' hx, ?_⟩⟩
  have h : Continuous (mulChart (q : ℂ)) := continuous_const.mul continuous_id
  have := (h.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
  simpa [mulChart] using this

theorem good_dil (hγ : γ ∈ Ioo 0 2) (H : EdgeGood γ {0}ᶜ h) {q : ℝ} (hq : 0 < q) :
    EdgeGood γ {0}ᶜ (chg γ hWin (mulChart q) h) ∧ ∀ s a, len γ s (chg γ hWin (mulChart q) h) a = len γ s h (q * a) := by
  obtain ⟨-, -, h1, h2⟩ := S03A4.edge_chart hγ (flat _ open0) H (chart0 hq)
  refine ⟨h1, fun s a => ?_⟩
  unfold len
  rw [h2 _ (fun x hx => bk_ne hx) (measurableSet_bk s a)]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e : s.sign * (q * y) = q * (s.sign * y) := by ring
    exact ⟨by rw [e]; exact mul_pos hq hy.1, by rw [e]; exact mul_le_mul_of_nonneg_left hy.2 hq.le⟩
  · intro hx
    have e : s.sign * (q⁻¹ * x) = q⁻¹ * (s.sign * x) := by ring
    refine ⟨q⁻¹ * x, ⟨by rw [e]; exact mul_pos (inv_pos.2 hq) hx.1, ?_⟩, mul_inv_cancel_left₀ hq.ne' x⟩
    rw [e, inv_mul_le_iff₀ hq]; exact hx.2

theorem good_add (H : EdgeGood γ {0}ᶜ h) {u : ℂ → ℝ} (hu : Continuous u) : EdgeGood γ {0}ᶜ (h + regular hWin u) := by
  obtain ⟨h1, -⟩ := S03A2.edge_weyl (flat _ open0) ⟨H.lim, H.bands⟩ (u := u) hu.continuousOn
  exact ⟨h1.lim, h1.bands, S03A2M.class_test.2.2.2 hWin _ h u (flat _ open0) hu.continuousOn H.test⟩

theorem len_shift (H : EdgeGood γ {0}ᶜ h) (c : ℝ) (s : Side) (a : ℝ) :
    len γ s (shift h c) a = ENNReal.ofReal (Real.exp (γ / 2 * c)) * len γ s h a := by
  obtain ⟨-, h2⟩ := S03A2.edge_weyl (flat _ open0) ⟨H.lim, H.bands⟩ (u := fun _ => c) continuousOn_const
  unfold len shift
  rw [h2, withDensity_const, Measure.smul_apply, smul_eq_mul]

/-- What is used of a field: its length exists off the root, and grows on each bank from `0` to `∞`. -/
structure Good (γ : ℝ) (h : HField) : Prop where
  edge : EdgeGood γ {0}ᶜ h
  grow : ∀ s, Sk04.Grows (len γ s h)

theorem Good.dil (hγ : γ ∈ Ioo 0 2) (H : Good γ h) {q : ℝ} (hq : 0 < q) : Good γ (chg γ hWin (mulChart q) h) := by
  obtain ⟨h1, h2⟩ := good_dil hγ H.edge hq
  refine ⟨h1, fun s => ?_⟩
  have G := H.grow s
  rw [show len γ s (chg γ hWin (mulChart q) h) = fun a => len γ s h (q * a) from funext (h2 s)]
  have hc : Continuous fun a : ℝ => q * a := continuous_const.mul continuous_id
  have hp : MapsTo (fun a : ℝ => q * a) (Ioi 0) (Ioi 0) := fun a ha => mul_pos hq ha
  refine ⟨fun x => G.fin _, G.cont.comp hc.continuousOn hp, fun a ha b hb hab => G.mono (hp ha) (hp hb) (mul_lt_mul_of_pos_left hab hq), ?_, ?_⟩
  · refine G.zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono hp⟩)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  · exact G.top.comp (tendsto_id.const_mul_atTop hq)

end MoT.S11ZA2
