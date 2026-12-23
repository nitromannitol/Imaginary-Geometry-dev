import IGBlueprint.Lib.N79_1LwcPar
import IGBlueprint.Geometry

/-!
# Node 79.1, `LawCode`: Borel versions of the lift of the disk coordinate and of its turn

The lift is a limit of finite sums of logarithms of quotients (`N79_1EdgeLog`), and so is the argument of its derivative.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Metric Filter TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Edge
open scoped Topology Real

namespace IGBlueprint.Lib.N79_1Lwc

/-- The logarithm of `F` on the strip which is 0 at the right end, as a limit of finite sums. -/
def Lw (F : ℂ → ℂ) (s : ℝ) (w : ℂ) : ℂ := limUnder atTop fun m : ℕ => Lsum F s w m

theorem Lw_eq {F ζ : ℂ → ℂ} {s : ℝ} (hs : 0 < s) (hζ : ContinuousOn ζ (strip s)) (hζe : ∀ w ∈ strip s, Complex.exp (ζ w) = F w)
    (hζ0 : Tendsto ζ (𝓝[strip s] (s : ℂ)) (𝓝 0)) {w : ℂ} (hw : w ∈ strip s) : Lw F s w = ζ w := by
  have h := eventually_Lsum hs (fun v hv => by rw [← hζe v hv]; exact Complex.exp_ne_zero _) hζ hζe hζ0 hw
  exact (tendsto_const_nhds.congr' (h.mono fun m hm => hm.symm)).limUnder_eq

/-- The derivative along the real direction, as a limit of quotients. -/
def dq (ζ : ℂ → ℂ) (w : ℂ) : ℂ := limUnder atTop fun n : ℕ => ((n : ℂ) + 1) * (ζ (w + 1 / ((n : ℂ) + 1)) - ζ w)

theorem dq_eq {ζ ξ : ℂ → ℂ} {w : ℂ} (hξ : DifferentiableAt ℂ ξ w) (h : ∀ᶠ v in 𝓝 w, ζ v = ξ v) : dq ζ w = deriv ξ w := by
  have hn : ∀ n : ℕ, ((n : ℂ) + 1) ≠ 0 := fun n => Nat.cast_add_one_ne_zero n
  have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n : ℕ => w + 1 / ((n : ℂ) + 1)) atTop (𝓝[≠] w) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h0.const_add w, Eventually.of_forall fun n hc => ?_⟩
    have : 1 / ((n : ℂ) + 1) = 0 := by
      have := mem_singleton_iff.1 hc
      simpa using this
    exact one_div_ne_zero (hn n) this
  refine Tendsto.limUnder_eq ?_
  refine (hξ.hasDerivAt.tendsto_slope.comp ht).congr' ?_
  filter_upwards [(ht.mono_right nhdsWithin_le_nhds).eventually h] with n h1
  simp only [Function.comp, slope_def_field, add_sub_cancel_left]
  rw [h1, h.self_of_nhds, div_div_eq_mul_div, div_one, mul_comm]

/-- The turn of `ζ`: the argument of its derivative, 0 at the right end. -/
def Tw (ζ : ℂ → ℂ) (s : ℝ) (w : ℂ) : ℝ := (Lw (fun v => dq ζ v / (‖dq ζ v‖ : ℂ)) s w).im

theorem Tw_eq {ζ ξ : ℂ → ℂ} {τ : ℂ → ℝ} {s : ℝ} (hs : 0 < s) (hξ : DifferentiableOn ℂ ξ (strip s)) (h : EqOn ζ ξ (strip s))
    (hτ : Lift (strip s) ξ τ) (hτ0 : Tendsto τ (𝓝[strip s] (s : ℂ)) (𝓝 0)) {w : ℂ} (hw : w ∈ strip s) : Tw ζ s w = τ w := by
  have ho := isOpen_strip s
  have h1 : ∀ v ∈ strip s, dq ζ v = deriv ξ v := fun v hv =>
    dq_eq (hξ.differentiableAt (ho.mem_nhds hv)) (h.eventuallyEq_of_mem (ho.mem_nhds hv))
  have h2 : Lw (fun v => dq ζ v / (‖dq ζ v‖ : ℂ)) s w = (τ w : ℂ) * Complex.I := by
    refine Lw_eq (ζ := fun v => (τ v : ℂ) * Complex.I) hs ?_ (fun v hv => ?_) ?_ hw
    · exact (Complex.continuous_ofReal.comp_continuousOn hτ.1).mul continuousOn_const
    · obtain ⟨h3, h4⟩ := hτ.2 v hv
      rw [h1 v hv]
      have h5 : (‖deriv ξ v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h3)
      rw [eq_div_iff h5, mul_comm]
      have h6 : cis (τ v) = Complex.exp ((τ v : ℂ) * Complex.I) := by unfold cis; ring_nf
      rw [← h6]
      exact h4.symm
    · have := ((Complex.continuous_ofReal.tendsto 0).comp hτ0).mul_const Complex.I
      simpa using this
  unfold Tw
  rw [h2]
  simp

/-! ### Measurability -/

variable {X : Type*} [MeasurableSpace X] {s : X → ℝ}

theorem measurable_Lw {F : X → ℂ → ℂ} (hF : Measurable fun q : X × ℂ => F q.1 q.2) (hs : Measurable s) :
    Measurable fun q : X × ℂ => Lw (F q.1) (s q.1) q.2 := by
  have hsx : Measurable fun q : X × ℂ => s q.1 := hs.comp measurable_fst
  have hF' : ∀ w : X × ℂ → ℂ, Measurable w → Measurable fun q => F q.1 (w q) := fun w hw => hF.comp (measurable_fst.prodMk hw)
  have hbase : ∀ m : ℕ, Measurable fun q : X × ℂ => (base (s q.1) m : ℂ) := fun m =>
    Complex.measurable_ofReal.comp (hsx.mul_const _)
  unfold Lw
  refine (StronglyMeasurable.limUnder fun m => ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  unfold Lsum
  refine (Complex.measurable_log.comp (hF' _ (hbase m))).add (Finset.measurable_sum _ fun j _ => ?_)
  exact Complex.measurable_log.comp
    ((hF' _ ((hbase m).add (measurable_const.mul (measurable_snd.sub (hbase m))))).div
      (hF' _ ((hbase m).add (measurable_const.mul (measurable_snd.sub (hbase m))))))

theorem measurable_dq {ζ : X → ℂ → ℂ} (h : Measurable fun q : X × ℂ => ζ q.1 q.2) :
    Measurable fun q : X × ℂ => dq (ζ q.1) q.2 := by
  unfold dq
  refine (StronglyMeasurable.limUnder fun n => ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  exact measurable_const.mul ((h.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub h)

theorem measurable_Tw {ζ : X → ℂ → ℂ} (h : Measurable fun q : X × ℂ => ζ q.1 q.2) (hs : Measurable s) :
    Measurable fun q : X × ℂ => Tw (ζ q.1) (s q.1) q.2 := by
  have h1 := measurable_dq h
  have h2 : Measurable fun q : X × ℂ => dq (ζ q.1) q.2 / (‖dq (ζ q.1) q.2‖ : ℂ) :=
    h1.div (Complex.measurable_ofReal.comp h1.norm)
  exact Complex.measurable_im.comp (measurable_Lw (F := fun x v => dq (ζ x) v / (‖dq (ζ x) v‖ : ℂ)) h2 hs)

end IGBlueprint.Lib.N79_1Lwc
