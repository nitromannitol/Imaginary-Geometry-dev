import IGBlueprint.Lib.N34_3_WideOrder
import IGBlueprint.Lib.N25_6MeasurableTurn
import Batteries.Tactic.OpenPrivate

/-! Node 29.8, piece N4: the argument of the derivative of a lens chart is read from the
values of the chart and from one value of its turn. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_8

open IGBlueprint IGBlueprint.Lib N25_6

open private const_of_cis isPreconnected_punctured isOpen_H' liftMap_differentiableOn
  liftMap_injOn argument_spec from IGBlueprint.Lib.N34_3_WideOrder

theorem mem_base {w : ℂ} (h : 0 ≤ w.im) (h0 : w ≠ 0) : w ∈ closure H \ {0} := by
  refine ⟨?_, h0⟩
  have hc : closure {z : ℂ | 0 < z.im} = {z : ℂ | 0 ≤ z.im} :=
    Complex.closure_setOfPred_lt_im 0
  change w ∈ closure {z : ℂ | 0 < z.im}
  rw [hc]
  exact h

theorem ne_zero_of_im {w : ℂ} (h : 0 < w.im) : w ≠ 0 := by
  rintro rfl
  exact lt_irrefl _ h

/-- The turn of a valid lens has a limit on the diagonal. -/
theorem tendsto_turn {l : Lens} (hv : l.valid) {z : ℂ} (hz : z ∈ H) :
    Tendsto (l.turn z) (𝓝[≠] z) (𝓝 (l.argument z)) := by
  have hz' : 0 < z.im := hz
  have hd := liftMap_differentiableOn hv
  have hD0 : deriv l.liftMap z ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_H' hd (liftMap_injOn hv) hz
  have hturn := hv.2.2.2.2
  set f := l.liftMap with hf
  set D := deriv f z with hD
  let q : ℂ → ℂ := fun b => (f b - f z) / (b - z)
  have hlim : Tendsto q (𝓝[≠] z) (𝓝 D) := by
    have h1 := ((hd z hz).differentiableAt (isOpen_H'.mem_nhds hz)).hasDerivAt
    refine h1.tendsto_slope.congr fun b => ?_
    rw [slope_def_field]
  have hlim1 : Tendsto (fun b => q b / D) (𝓝[≠] z) (𝓝 1) := by
    have h1 := hlim.div_const D
    rwa [div_self hD0] at h1
  have hslit : ∀ᶠ b in 𝓝[≠] z, q b / D ∈ Complex.slitPlane :=
    hlim1.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  have hH : ∀ᶠ b in 𝓝[≠] z, b ∈ H := mem_nhdsWithin_of_mem_nhds (isOpen_H'.mem_nhds hz)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hslit.and hH)
  have hS : ∀ b ∈ ball z r \ {z}, q b / D ∈ Complex.slitPlane ∧ b ∈ H := fun b hb =>
    hball ⟨hb.1, hb.2⟩
  let e : ℂ → ℝ := fun b => l.turn z b - (q b / D).arg - D.arg
  have hzb : z ∈ closure H \ {0} := mem_base hz'.le (ne_zero_of_im hz')
  have hbb : ∀ b ∈ ball z r \ {z}, b ∈ closure H \ {0} := fun b hb => by
    have h : 0 < b.im := (hS b hb).2
    exact mem_base h.le (ne_zero_of_im h)
  have hcis : ∀ b ∈ ball z r \ {z}, cis (e b) = 1 := by
    intro b hb
    have hzbne : z ≠ b := fun h => hb.2 h.symm
    have h7 := (hturn.2 z hzb b (hbb b hb) hzbne).1
    have h8 : q b = (‖q b‖ : ℂ) * cis (l.turn z b) := h7.2
    have hq0 : q b ≠ 0 := h7.1
    have h9 : cis (l.turn z b) = cis (e b) * cis ((q b / D).arg) * cis D.arg := by
      unfold cis
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [e]
      push_cast
      ring
    have h10 : ((‖q b / D‖ : ℝ) : ℂ) * cis ((q b / D).arg) = q b / D :=
      Complex.norm_mul_exp_arg_mul_I _
    have h11 : (‖D‖ : ℂ) * cis D.arg = D := Complex.norm_mul_exp_arg_mul_I _
    have hn : ‖q b / D‖ * ‖D‖ = ‖q b‖ := by
      rw [norm_div (q b) D, div_mul_cancel₀ _ (norm_pos_iff.2 hD0).ne']
    have h12 : cis (e b) * q b = 1 * q b := by
      calc cis (e b) * q b
          = cis (e b) * (((‖q b / D‖ : ℝ) : ℂ) * cis ((q b / D).arg)) *
              ((‖D‖ : ℂ) * cis D.arg) := by
            rw [h10, h11, mul_assoc, div_mul_cancel₀ _ hD0]
        _ = (‖q b‖ : ℂ) * cis (l.turn z b) := by
            rw [h9, ← hn]
            push_cast
            ring
        _ = 1 * q b := by rw [← h8, one_mul]
    exact mul_right_cancel₀ hq0 h12
  have hcont : ContinuousOn e (ball z r \ {z}) := by
    intro x hx
    have hxH := (hS x hx).2
    have hxz : z ≠ x := fun h => hx.2 h.symm
    have hqc : ContinuousAt (fun x => q x / D) x := by
      have hfx : ContinuousAt f x := hd.continuousOn.continuousAt (isOpen_H'.mem_nhds hxH)
      exact ((hfx.sub (continuousAt_const (y := f z))).div
        (continuousAt_id.sub (continuousAt_const (y := z)))
        (sub_ne_zero.2 hxz.symm)).div_const D
    have htc : ContinuousWithinAt (fun x => l.turn z x) (ball z r \ {z}) x := by
      have h13 := hturn.1 (z, x) ⟨hzb, hbb x hx, hxz⟩
      have hm : MapsTo (fun x : ℂ => (z, x)) (ball z r \ {z})
          {p : ℂ × ℂ | p.1 ∈ closure H \ {0} ∧ p.2 ∈ closure H \ {0} ∧ p.1 ≠ p.2} :=
        fun y hy => ⟨hzb, hbb y hy, fun h => hy.2 h.symm⟩
      exact h13.comp (Continuous.prodMk_right z).continuousWithinAt hm
    have hac : ContinuousAt (fun x => (q x / D).arg) x :=
      ContinuousAt.comp (g := Complex.arg) (f := fun x => q x / D)
        (Complex.continuousAt_arg (hS x hx).1) hqc
    exact (htc.sub hac.continuousWithinAt).sub continuousWithinAt_const
  set b₀ : ℂ := z + (r / 2 : ℝ) with hb₀
  have hr2 : (0 : ℝ) < r / 2 := by linarith
  have hb₀S : b₀ ∈ ball z r \ {z} := by
    have h1 : dist b₀ z = r / 2 := by
      rw [hb₀, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr2.le]
    refine ⟨?_, fun h => ?_⟩
    · rw [mem_ball, h1]
      linarith
    · rw [mem_singleton_iff.1 h, dist_self] at h1
      exact hr2.ne h1
  have hform : ∀ b ∈ ball z r \ {z}, l.turn z b = (q b / D).arg + (D.arg + e b₀) := by
    intro b hb
    have h1 : e b = e b₀ := const_of_cis (isPreconnected_punctured z r) hcont hcis hb hb₀S
    have h2 : l.turn z b - (q b / D).arg - D.arg = e b₀ := h1
    linarith
  have harg : Tendsto (fun b => (q b / D).arg + (D.arg + e b₀)) (𝓝[≠] z)
      (𝓝 ((1 : ℂ).arg + (D.arg + e b₀))) :=
    ((Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hlim1).add_const _
  have hmem : ball z r \ {z} ∈ 𝓝[≠] z := by
    rw [sdiff_eq]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)) self_mem_nhdsWithin
  have hT : Tendsto (l.turn z) (𝓝[≠] z) (𝓝 ((1 : ℂ).arg + (D.arg + e b₀))) := by
    refine harg.congr' ?_
    filter_upwards [hmem] with b hb
    exact (hform b hb).symm
  exact tendsto_nhds_limUnder ⟨_, hT⟩

/-- The clamp to the unit interval. -/
def clamp (r : ℝ) : ℝ := max 0 (min 1 r)

theorem clamp_mem (r : ℝ) : clamp r ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_eq {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : clamp r = r := by
  rw [clamp, min_eq_right hr.2, max_eq_right hr.1]

theorem continuous_clamp : Continuous clamp := by
  unfold clamp
  fun_prop

/-- First point of the pair that moves from `(1,2)` to `(z,z+1/(n+1))`. -/
def lowPath (z : ℂ) (r : ℝ) : ℂ := ((1 - clamp r : ℝ) : ℂ) + (clamp r : ℂ) * z

/-- Second point of the pair that moves from `(1,2)` to `(z,z+1/(n+1))`. -/
def highPath (z : ℂ) (n : ℕ) (r : ℝ) : ℂ :=
  lowPath z r + (((1 - clamp r) + clamp r * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)

theorem pathGap_pos (n : ℕ) (r : ℝ) :
    0 < (1 - clamp r) + clamp r * (1 / ((n : ℝ) + 1)) := by
  have h := clamp_mem r
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rcases h.1.eq_or_lt with h0 | h0
  · rw [← h0]
    norm_num
  · have := mul_pos h0 hn
    linarith [h.2]

theorem lowPath_im (z : ℂ) (r : ℝ) : (lowPath z r).im = clamp r * z.im := by
  simp [lowPath]

theorem highPath_im (z : ℂ) (n : ℕ) (r : ℝ) : (highPath z n r).im = clamp r * z.im := by
  rw [highPath, Complex.add_im, lowPath_im, Complex.ofReal_im, add_zero]

theorem lowPath_mem {z : ℂ} (hz : z ∈ H) (r : ℝ) : lowPath z r ∈ closure H \ {0} := by
  have hz' : 0 < z.im := hz
  have h := clamp_mem r
  refine mem_base ?_ ?_
  · rw [lowPath_im]
    exact mul_nonneg h.1 hz'.le
  · rcases h.1.eq_or_lt with h0 | h0
    · rw [lowPath, ← h0]
      norm_num
    · refine ne_zero_of_im ?_
      rw [lowPath_im]
      exact mul_pos h0 hz'

theorem highPath_mem {z : ℂ} (hz : z ∈ H) (n : ℕ) (r : ℝ) :
    highPath z n r ∈ closure H \ {0} := by
  have hz' : 0 < z.im := hz
  have h := clamp_mem r
  refine mem_base ?_ ?_
  · rw [highPath_im]
    exact mul_nonneg h.1 hz'.le
  · rcases h.1.eq_or_lt with h0 | h0
    · rw [highPath, lowPath, ← h0]
      norm_num
    · refine ne_zero_of_im ?_
      rw [highPath_im]
      exact mul_pos h0 hz'

theorem lowPath_ne_highPath (z : ℂ) (n : ℕ) (r : ℝ) : lowPath z r ≠ highPath z n r := by
  intro h
  have h1 : (((1 - clamp r) + clamp r * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) = 0 := by
    have h2 : lowPath z r + (((1 - clamp r) + clamp r * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)
        = lowPath z r + 0 := by
      rw [add_zero]
      exact h.symm
    exact add_left_cancel h2
  exact (pathGap_pos n r).ne' (Complex.ofReal_eq_zero.1 h1)

theorem continuous_lowPath (z : ℂ) : Continuous (lowPath z) := by
  have := continuous_clamp
  unfold lowPath
  fun_prop

theorem continuous_highPath (z : ℂ) (n : ℕ) : Continuous (highPath z n) := by
  have := continuous_clamp
  have := continuous_lowPath z
  unfold highPath
  fun_prop

/-- The difference quotient of `f` along the moving pair. -/
def pairRatio (f : ℂ → ℂ) (z : ℂ) (n : ℕ) (r : ℝ) : ℂ :=
  (f (highPath z n r) - f (lowPath z r)) / (highPath z n r - lowPath z r)

/-- The reading of the argument from the values of the map and the turn at `(1,2)`. -/
def argRead (f : ℂ → ℂ) (c : ℝ) (z : ℂ) : ℝ :=
  readTerminal fun n => c + readTurn (pairRatio f z n)

theorem argRead_eq {l : Lens} (hv : l.valid) {z : ℂ} (hz : z ∈ H) :
    argRead l.liftMap (l.turn 1 2) z = l.argument z := by
  have hturn := hv.2.2.2.2
  have hstep : ∀ n : ℕ, l.turn 1 2 + readTurn (pairRatio l.liftMap z n)
      = l.turn z (z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) := by
    intro n
    have hB : ContinuousOn (fun r => l.turn (lowPath z r) (highPath z n r)) (Icc 0 1) := by
      have h1 : Continuous fun r => (lowPath z r, highPath z n r) :=
        (continuous_lowPath z).prodMk (continuous_highPath z n)
      exact hturn.1.comp h1.continuousOn fun r _ =>
        ⟨lowPath_mem hz r, highPath_mem hz n r, lowPath_ne_highPath z n r⟩
    have h2 := readTurn_eq hB (V := pairRatio l.liftMap z n) fun r _ =>
      (hturn.2 _ (lowPath_mem hz r) _ (highPath_mem hz n r) (lowPath_ne_highPath z n r)).1
    have h0c : clamp 0 = 0 := clamp_eq ⟨le_rfl, zero_le_one⟩
    have h1c : clamp 1 = 1 := clamp_eq ⟨zero_le_one, le_rfl⟩
    have hl0 : lowPath z 0 = 1 := by simp [lowPath, h0c]
    have hh0 : highPath z n 0 = 2 := by
      rw [highPath, hl0, h0c]
      norm_num
    have hl1 : lowPath z 1 = z := by simp [lowPath, h1c]
    have hh1 : highPath z n 1 = z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
      rw [highPath, hl1, h1c]
      norm_num
    rw [h2]
    simp only [hl0, hh0, hl1, hh1]
    ring
  have hseq : Tendsto (fun n : ℕ => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n h => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := h1.const_add z
      rwa [Complex.ofReal_zero, add_zero] at h2
    · have h1 : z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = z := h
      have h2 : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 0 := by
        have h3 : z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = z + 0 := by rw [h1, add_zero]
        exact add_left_cancel h3
      have h4 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact h4.ne' (Complex.ofReal_eq_zero.1 h2)
  have hfin := (tendsto_turn hv hz).comp hseq
  unfold argRead readTerminal
  refine Tendsto.limUnder_eq ?_
  refine hfin.congr fun n => ?_
  exact (hstep n).symm

/-- The reading depends only on the values of the map away from the entrance. -/
theorem argRead_congr {f g : ℂ → ℂ} (h : EqOn f g (closure H \ {0})) (c : ℝ) {z : ℂ}
    (hz : z ∈ H) : argRead f c z = argRead g c z := by
  have h1 : ∀ n, pairRatio f z n = pairRatio g z n := by
    intro n
    funext r
    rw [pairRatio, pairRatio, h (lowPath_mem hz r), h (highPath_mem hz n r)]
  simp only [argRead, h1]

theorem measurable_argRead {X : Type} [MeasurableSpace X] {f : X → ℂ → ℂ} {c : X → ℝ}
    (hf : ∀ w ∈ closure H \ {0}, Measurable fun x => f x w) (hc : Measurable c) {z : ℂ}
    (hz : z ∈ H) : Measurable fun x => argRead (f x) (c x) z := by
  refine measurable_readTerminal fun n => hc.add (measurable_readTurn fun r => ?_)
  exact ((hf _ (highPath_mem hz n r)).sub (hf _ (lowPath_mem hz r))).div_const _

/-- Two valid lenses with the same chart and the same turn at `(1,2)` have the same argument. -/
theorem argument_congr {l m : Lens} (hl : l.valid) (hm : m.valid)
    (h : EqOn l.liftMap m.liftMap (closure H \ {0})) (h12 : l.turn 1 2 = m.turn 1 2) {z : ℂ}
    (hz : z ∈ H) : l.argument z = m.argument z := by
  rw [← argRead_eq hl hz, ← argRead_eq hm hz, h12, argRead_congr h _ hz]

theorem continuousOn_argument {l : Lens} (hv : l.valid) : ContinuousOn l.argument H :=
  (argument_spec hv).1

end IGBlueprint.Lib.N29_8
