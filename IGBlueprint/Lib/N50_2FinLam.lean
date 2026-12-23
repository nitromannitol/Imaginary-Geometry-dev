import IGBlueprint.Lib.N50_2FinCov
import IGBlueprint.Lib.RadialLog
import IGBlueprint.Lib.N23_1RadialCover

/-!
# Node 50.2: the logarithmic coordinate of a disk

`M` is a chart of a disk which is injective on the closed round disk, with `M 0 = 0`. `Lam M Λ`: `Λ` is the lift of `M` to the logarithmic planes,
at bounded distance of the identity. It has a continuous inverse, which is holomorphic inside.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open Complex (exp)

/-- The closed left half-plane. -/
def Lh : Set ℂ := {t | t.re ≤ 0}

theorem Lh_closed : IsClosed Lh := isClosed_le Complex.continuous_re continuous_const

/-- **The lift of a chart to the logarithmic planes.** -/
structure Lam (M Λ : ℂ → ℂ) : Prop where
  cont : ContinuousOn Λ Lh
  ex : ∀ t ∈ Lh, exp (Λ t) = M (exp t)
  inj : InjOn Λ Lh
  bd : ∃ C, ∀ t ∈ Lh, ‖Λ t - t‖ ≤ C
  per : ∀ (t : ℂ) (n : ℤ), Λ (t + n * (2 * π * Complex.I)) = Λ t + n * (2 * π * Complex.I)
  dif : ∀ t : ℂ, t.re < 0 → DifferentiableAt ℂ Λ t

theorem exists_lam {M : ℂ → ℂ} (hc : ContinuousOn M (closedBall 0 1)) (hi : InjOn M (closedBall 0 1)) (hd : DifferentiableOn ℂ M (ball 0 1))
    (h0 : M 0 = 0) : ∃ Λ, Lam M Λ := by
  have hD : closure D = closedBall (0:ℂ) 1 := closure_ball _ one_ne_zero
  have z0 : (0:ℂ) ∈ closedBall (0:ℂ) 1 := mem_closedBall_self zero_le_one
  have b0 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hd0 : DifferentiableAt ℂ M 0 := hd.differentiableAt (isOpen_ball.mem_nhds b0)
  have hF : ContinuousOn (dslope M 0) (closedBall 0 1) :=
    (continuousOn_dslope (mem_of_superset (isOpen_ball.mem_nhds b0) ball_subset_closedBall)).2 ⟨hc, hd0⟩
  have hFe : ∀ w, w * dslope M 0 w = M w := fun w => by
    have := sub_smul_dslope M 0 w
    rw [h0, sub_zero, sub_zero, smul_eq_mul] at this; exact this
  have hFn : ∀ w ∈ closedBall (0:ℂ) 1, dslope M 0 w ≠ 0 := fun w hw h => by
    by_cases hw0 : w = 0
    · subst hw0
      rw [dslope_same] at h
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd (hi.mono ball_subset_closedBall) b0 h
    · have := hFe w
      rw [h, mul_zero, ← h0] at this
      exact hw0 (hi z0 hw this).symm
  obtain ⟨L, hLc, -, hL⟩ := N23_1.exists_log_closedDisk (F := dslope M 0) (hD ▸ hF) (hD ▸ hFn) (c := Complex.log (dslope M 0 0)) (Complex.exp_log (hFn 0 z0))
  rw [hD] at hLc hL
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hLc
  have me : MapsTo exp Lh (closedBall (0:ℂ) 1) := fun t ht => exp_cball ht
  have hE : ∀ t ∈ Lh, exp (t + L (exp t)) = M (exp t) := fun t ht => by rw [Complex.exp_add, hL _ (me ht), hFe]
  have hcn : ContinuousOn (fun t => t + L (exp t)) Lh := continuousOn_id.add (hLc.comp Complex.continuous_exp.continuousOn me)
  refine ⟨fun t => t + L (exp t), hcn, hE, fun x hx y hy e => ?_,
    ⟨C, fun t ht => by simpa using hC _ (me ht)⟩, fun t n => ?_, fun t ht => ?_⟩
  · have e1 : exp x = exp y := hi (me hx) (me hy) (by rw [← hE x hx, ← hE y hy]; exact congrArg exp e)
    have e : x + L (exp x) = y + L (exp y) := e
    rw [e1] at e; exact add_right_cancel e
  · show t + n * (2 * π * Complex.I) + L (exp (t + n * (2 * π * Complex.I))) = t + L (exp t) + _
    rw [show exp (t + n * (2 * π * Complex.I)) = exp t from Complex.exp_eq_exp_iff_exists_int.2 ⟨n, rfl⟩]; ring
  · have ho : IsOpen {t : ℂ | t.re < 0} := isOpen_lt Complex.continuous_re continuous_const
    have hs : {t : ℂ | t.re < 0} ⊆ Lh := fun t ht => le_of_lt (show t.re < 0 from ht)
    have h1 : DifferentiableOn ℂ (fun t => M (exp t)) {t : ℂ | t.re < 0} := hd.comp Complex.differentiable_exp.differentiableOn fun t ht => exp_ball ht
    exact IGBlueprint.Lib.differentiableAt_of_exp_eq ho h1 (hcn.mono hs) (fun z hz => hE z (hs hz)) ht

namespace Lam
variable {M Λ : ℂ → ℂ} (h : Lam M Λ)
include h

/-- The inverse. -/
def ri (_ : Lam M Λ) : ℂ → ℂ := Function.invFunOn Λ Lh

theorem ri_mem {w : ℂ} (hw : w ∈ Λ '' Lh) : h.ri w ∈ Lh ∧ Λ (h.ri w) = w := ⟨Function.invFunOn_mem hw, Function.invFunOn_eq hw⟩

theorem ri_eq {t : ℂ} (ht : t ∈ Lh) : h.ri (Λ t) = t := h.inj (h.ri_mem ⟨t, ht, rfl⟩).1 ht (h.ri_mem ⟨t, ht, rfl⟩).2

/-- Each point over the closed disk is in the image. -/
theorem onto {w m : ℂ} (hm : m ∈ closedBall (0:ℂ) 1) (h0 : M 0 = 0) (e : exp w = M m) : ∃ t ∈ Lh, Λ t = w ∧ exp t = m := by
  have hm0 : m ≠ 0 := fun h1 => Complex.exp_ne_zero w (by rw [e, h1, h0])
  have h1 : Complex.log m ∈ Lh := by
    show (Complex.log m).re ≤ 0
    rw [Complex.log_re]; exact Real.log_nonpos (norm_nonneg _) (mem_closedBall_zero_iff.1 hm)
  have h2 := h.ex _ h1
  rw [Complex.exp_log hm0, ← e] at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2.symm
  refine ⟨Complex.log m + n * (2 * π * Complex.I), ?_, by rw [h.per, hn], ?_⟩
  · have h3 : (Complex.log m).re ≤ 0 := h1
    show (_ : ℂ).re ≤ 0
    simpa using h3
  · rw [show exp (Complex.log m + n * (2 * π * Complex.I)) = exp (Complex.log m) from Complex.exp_eq_exp_iff_exists_int.2 ⟨n, rfl⟩, Complex.exp_log hm0]

theorem closedEmb : IsClosedEmbedding (fun t : Lh => Λ t) := by
  have hc : Continuous fun t : Lh => Λ t := h.cont.domRestrict
  obtain ⟨C, hC⟩ := h.bd
  have hp : Tendsto (fun t : Lh => Λ t) (cocompact Lh) (cocompact ℂ) := by
    refine Tendsto.mono_right (tendsto_norm_atTop_iff_cobounded.1 ?_) Metric.cobounded_eq_cocompact.le
    have h1 : Tendsto (fun t : Lh => ‖(t:ℂ)‖) (cocompact Lh) atTop :=
      tendsto_norm_cocompact_atTop.comp Lh_closed.isClosedEmbedding_subtypeVal.tendsto_cocompact
    refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-C) h1)
    have h2 := hC t t.2
    have h3 : ‖(t:ℂ)‖ ≤ ‖Λ t‖ + ‖Λ t - t‖ := by
      have := norm_sub_le (Λ t) (Λ t - t)
      rwa [sub_sub_cancel] at this
    linarith
  exact .of_continuous_injective_isClosedMap hc (fun x y e => Subtype.ext (h.inj x.2 y.2 e)) (isProperMap_iff_tendsto_cocompact.2 ⟨hc, hp⟩).isClosedMap

theorem ri_cont : ContinuousOn h.ri (Λ '' Lh) := by
  rintro _ ⟨t, ht, rfl⟩
  have hE := h.closedEmb
  show Tendsto h.ri (𝓝[Λ '' Lh] (Λ t)) (𝓝 (h.ri (Λ t)))
  rw [h.ri_eq ht]
  have h1 : Λ '' Lh = range fun t : Lh => Λ t := by rw [image_eq_range]
  rw [h1, show Λ t = (fun t : Lh => Λ t) ⟨t, ht⟩ from rfl, ← hE.toIsEmbedding.map_nhds_eq, tendsto_map'_iff]
  refine (continuous_subtype_val.tendsto (⟨t, ht⟩ : Lh)).congr fun x => (h.ri_eq x.2).symm

theorem img_nhds {t : ℂ} (ht : t.re < 0) : Λ '' Lh ∈ 𝓝 (Λ t) := by
  have ho : IsOpen {t : ℂ | t.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  have hs : {t : ℂ | t.re < 0} ⊆ Lh := fun t ht => le_of_lt (show t.re < 0 from ht)
  have hd : DifferentiableOn ℂ Λ {t : ℂ | t.re < 0} := fun t ht => (h.dif t ht).differentiableWithinAt
  have h2 := QuantumZipper.CA.deriv_ne_zero_of_injOn ho hd (h.inj.mono hs) ht
  rw [← ((hd.analyticOnNhd ho) t ht).hasStrictDerivAt.map_nhds_eq h2]
  exact image_mem_map (mem_of_superset (ho.mem_nhds ht) hs)

theorem ri_dif {t : ℂ} (ht : t.re < 0) : DifferentiableAt ℂ h.ri (Λ t) := by
  have ho : IsOpen {t : ℂ | t.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  have hs : {t : ℂ | t.re < 0} ⊆ Lh := fun t ht => le_of_lt (show t.re < 0 from ht)
  have hd : DifferentiableOn ℂ Λ {t : ℂ | t.re < 0} := fun t ht => (h.dif t ht).differentiableWithinAt
  have h2 := QuantumZipper.CA.deriv_ne_zero_of_injOn ho hd (h.inj.mono hs) ht
  have h3 := h.img_nhds ht
  refine (HasDerivAt.of_local_left_inverse (f := Λ) (f' := deriv Λ t) (h.ri_cont.continuousAt h3) ?_ h2 ?_).differentiableAt
  · rw [h.ri_eq (hs ht)]; exact (h.dif t ht).hasDerivAt
  · filter_upwards [h3] with w hw
    exact (h.ri_mem hw).2

/-- Far points have far lifts. -/
theorem ri_far {ι : Type} {l : Filter ι} {w : ι → ℂ} (hw : ∀ᶠ i in l, w i ∈ Λ '' Lh) (hl : Tendsto (fun i => ‖w i‖) l atTop) :
    Tendsto (fun i => ‖h.ri (w i)‖) l atTop := by
  obtain ⟨C, hC⟩ := h.bd
  refine tendsto_atTop_mono' l ?_ (tendsto_atTop_add_const_right _ (-C) hl)
  filter_upwards [hw] with i hi
  obtain ⟨h1, h2⟩ := h.ri_mem hi
  have h3 := hC _ h1
  rw [h2] at h3
  have h4 : ‖w i‖ ≤ ‖h.ri (w i)‖ + ‖w i - h.ri (w i)‖ := by
    have := norm_add_le (h.ri (w i)) (w i - h.ri (w i))
    rwa [add_sub_cancel] at this
  linarith

end Lam

end IGBlueprint.Lib.N50_2Fin
