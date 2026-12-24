import IGBlueprint.Lib.N46_3FinDrv
import IGBlueprint.Lib.N4_6Component
import IGBlueprint.Lib.N30_4FinSMeB

/-!
# Node 46.3: the radial chain is measurable in the lifted path

`Mf d w`: the lifted path is measurable at each time, and each path is valid with the driver `w`. Then the domain, the clock, the lift in the
clock and the driver are measurable at a measurable time (`dom_meas`, `phys_meas`, `lift_meas`, `reg_meas`, `drv_meas`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib InwardLift
open IGBlueprint.Lib.N45_1Fin (drives_pre chart lg bd past_closed dom_open zero_D)
open IGBlueprint.Lib.N34_5Fin (chart_val chart_diff chart_inj)

variable {T : Type} [MeasurableSpace T] {d : T → InwardLift} {w : T → ℝ → ℝ} {σ : T → ℝ} {t : ℝ}

/-- Paths which are valid, with their drivers, measurable at each time. -/
structure Mf (d : T → InwardLift) (w : T → ℝ → ℝ) : Prop where
  L : ∀ t, Measurable fun x => (d x).L t
  val : ∀ x, (d x).valid
  drv : ∀ x, (d x).drives (w x)

theorem meq {Y : Type} [MeasurableSpace Y] {f g : T → Y} (h : Measurable f) (e : f = g) : Measurable g := e ▸ h

namespace Mf

variable (M : Mf d w)
include M

theorem X (t : ℝ) : Measurable fun x => (d x).X t := by
  have h : (fun x => (d x).X t) = fun x => Complex.exp ((d x).L t) := funext fun x => ((M.val x).2.2.2.2.1 t).1.symm
  rw [h]; exact Complex.measurable_exp.comp (M.L t)

/-- A compact set which the past misses. -/
theorem miss {K : Set ℂ} (hK : IsCompact K) (t : ℝ) : MeasurableSet {x | K ⊆ ((d x).X '' Iic t)ᶜ} := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have e : {x | K ⊆ ((d x).X '' Iic t)ᶜ} = ⋃ n : ℕ, ⋂ q : {q : ℚ // (q : ℝ) < t}, {x | 1 / ((n : ℝ) + 1) ≤ infDist ((d x).X q.1) K} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨δ, hδ, h1⟩ := (disjoint_left.2 fun k hk h2 => h hk h2 : Disjoint K ((d x).X '' Iic t)).exists_thickenings hK
        (past_closed (M.val x) t)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine ⟨n, fun q => hn.le.trans (not_lt.1 fun h2 => ?_)⟩
      exact disjoint_left.1 h1 (mem_thickening_iff_infDist_lt hne |>.2 h2) (self_subset_thickening hδ _ (mem_image_of_mem _ (le_of_lt q.2)))
    · rintro ⟨n, hn⟩ k hk ⟨r, hr, rfl⟩
      have h1 : IsClosed {r | 1 / ((n : ℝ) + 1) ≤ infDist ((d x).X r) K} :=
        isClosed_le continuous_const ((continuous_infDist_pt K).comp (M.val x).1)
      have h2 : Iic t ⊆ {r | 1 / ((n : ℝ) + 1) ≤ infDist ((d x).X r) K} := by
        rw [← closure_Iio]
        refine closure_minimal ((Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio).trans (closure_minimal ?_ h1)) h1
        rintro _ ⟨hq, q, rfl⟩; exact hn ⟨q, hq⟩
      have h3 : 1 / ((n : ℝ) + 1) ≤ infDist ((d x).X r) K := h2 hr
      rw [infDist_zero_of_mem hk] at h3
      exact absurd h3 (not_le.2 (by positivity))
  rw [e]
  exact .iUnion fun n => .iInter fun q => measurableSet_le measurable_const ((continuous_infDist_pt K).measurable.comp (M.X q.1))

theorem dom_sub {K : Set ℂ} (hK : IsCompact K) (t : ℝ) : MeasurableSet {x | K ⊆ (d x).dom t} :=
  N4_6Component.measurable_compact_component (U := fun x => ((d x).X '' Iic t)ᶜ) (fun x => (past_closed (M.val x) t).isOpen_compl)
    (fun _ hK => M.miss hK t) 0 hK

theorem pts_dom (x : T) (t : ℝ) : points (win ((d x).dom t)) = (d x).dom t := (dom_open (M.val x) t).interior_eq

theorem dom_meas (t : ℝ) : Measurable fun x => win ((d x).dom t) :=
  N34_5FinPrj.meas_of_sub fun K hK => by simp only [M.pts_dom]; exact M.dom_sub hK t

theorem time_meas (t : ℝ) : Measurable fun x => (d x).time t := by
  obtain ⟨H, hH, h⟩ := exists_reads 0 zero_D
  refine meq (measurable_fst.comp (hH.comp (M.dom_meas t))) (funext fun x => ?_)
  have hc := (M.drv x).1
  have h1 := (hc.2.2.2 ((d x).time t)).1
  unfold regionAt at h1
  rw [phys_time hc] at h1
  exact congrArg Prod.fst (h _ _ _ h1)

theorem phys_meas (hσ : Measurable σ) : Measurable fun x => (d x).phys (σ x) := by
  refine measurable_of_Iic fun t => ?_
  have e : (fun x => (d x).phys (σ x)) ⁻¹' Iic t = {x | σ x ≤ (d x).time t} := by
    ext x
    have hc := (M.drv x).1
    show (d x).phys (σ x) ≤ t ↔ σ x ≤ (d x).time t
    rw [← hc.1.le_iff_le, time_phys hc]
  rw [e]; exact measurableSet_le hσ (M.time_meas t)

theorem L_joint (hσ : Measurable σ) : Measurable fun x => (d x).L (σ x) :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun t x => (d x).L t) (fun x => (M.val x).2.2.2.1) M.L).comp (hσ.prodMk measurable_id)

theorem lift_meas (hσ : Measurable σ) : Measurable fun x => (d x).liftAt (σ x) := M.L_joint (M.phys_meas hσ)

theorem reg_meas (hσ : Measurable σ) : Measurable fun x => win ((d x).regionAt (σ x)) := by
  refine N34_5FinPrj.meas_of_sub fun K hK => ?_
  have e : {x | K ⊆ points (win ((d x).regionAt (σ x)))} = ⋃ q : ℚ, {x | (d x).phys (σ x) < q} ∩ {x | K ⊆ (d x).dom q} := by
    ext x
    have hc := (M.drv x).1
    have hv := M.val x
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      obtain ⟨t, ht, h1⟩ := (region_right hv hc).2 _ K hK h
      obtain ⟨q, h2, h3⟩ := exists_rat_btwn (phys_mono hc ht)
      rw [N45_1Fin.points_region hv] at h1
      exact ⟨q, h2, h1.trans (N45_1Fin.dom_anti hv h3.le)⟩
    · rintro ⟨q, h2, h3⟩
      rw [N45_1Fin.points_region hv]
      exact h3.trans (N45_1Fin.dom_anti hv h2.le)
  rw [e]
  exact .iUnion fun q => (measurableSet_lt (M.phys_meas hσ) measurable_const).inter (M.dom_sub hK q)

/-- The logarithm of the chart at a measurable point. -/
theorem lg_meas (hσ : Measurable σ) {ζ : T → ℂ} (hζ : Measurable ζ) (hD : ∀ x, ζ x ∈ D) : Measurable fun x => lg ((d x).f (σ x)) (σ x) (ζ x) := by
  refine N30_4FinSMe.measurable_at_point (g := fun x => lg ((d x).f (σ x)) (σ x)) (fun x => (chart (M.drv x).1 _).lg_spec.1.continuousOn)
    (fun u hu => ?_) hζ hD
  obtain ⟨H, hH, h⟩ := exists_reads u hu
  refine meq ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (hH.comp (M.reg_meas hσ))) (funext fun x => ?_)
  exact congrArg (fun y : ℝ × ℂ × ℂ × ℂ => y.2.2.1) (h _ _ _ (chart (M.drv x).1 (σ x)).norm)

theorem f_meas (hσ : Measurable σ) {ζ : ℂ} (hζ : ζ ∈ D) : Measurable fun x => localCoord ((d x).f (σ x)) ζ := by
  obtain ⟨H, hH, h⟩ := exists_chart
  refine meq (((measurable_pi_apply ζ).comp hH).comp (M.reg_meas hσ)) (funext fun x => ?_)
  exact h _ _ _ (chart (M.drv x).1 (σ x)).norm ζ hζ

theorem df_meas (hσ : Measurable σ) {ζ : ℂ} (hζ : ζ ∈ D) : Measurable fun x => deriv (localCoord ((d x).f (σ x))) ζ := by
  obtain ⟨H, hH, h⟩ := exists_chart
  refine meq (((N29_2.measurable_derivativeRead ζ).comp hH).comp (M.reg_meas hσ)) (funext fun x => ?_)
  have hN := (chart (M.drv x).1 (σ x)).norm
  have h1 : H (win ((d x).regionAt (σ x))) =ᶠ[𝓝 ζ] localCoord ((d x).f (σ x)) := eventuallyEq_of_mem (isOpen_ball.mem_nhds hζ) (h _ _ _ hN)
  show N29_2.derivativeRead (H _) ζ = _
  rw [N29_2.derivativeRead_eq (((chart_diff hN).differentiableAt (isOpen_ball.mem_nhds hζ)).congr_of_eventuallyEq h1), h1.deriv_eq]

/-- The point of the driver on the circle. -/
theorem cis_meas (hσ : Measurable σ) : Measurable fun x => cis (w x (σ x)) := by
  have h1 : Measurable fun x => cis (-w x (σ x)) := by
    have hq : ∀ n, Measurable fun x => ((inc n : ℝ) : ℂ)⁻¹ * (localCoord ((d x).f (σ x + inc n)) (1/2) - localCoord ((d x).f (σ x)) (1/2)) := fun n =>
      ((M.f_meas (hσ.add_const _) half_D).sub (M.f_meas hσ half_D)).const_mul _
    have hG := measurable_of_tendsto_metrizable hq (tendsto_pi_nhds.2 fun x => drv_lim (M.drv x) half_D)
    have hc : Measurable fun q : ℂ × ℂ => cre q.1 q.2 := by unfold cre; fun_prop
    refine meq (hc.comp ((M.df_meas hσ half_D).prodMk hG)) (funext fun x => ?_)
    have hN := (chart (M.drv x).1 (σ x)).norm
    exact cre_eq (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball (chart_diff hN) (chart_inj hN) half_D) (norm_cis _)
  refine meq h1.inv (funext fun x => ?_)
  show (cis (-w x (σ x)))⁻¹ = _
  rw [cis, cis, ← Complex.exp_neg]; push_cast; ring_nf

/-- **The driver.** -/
theorem drv_meas (hσ : Measurable σ) : Measurable fun x => w x (σ x) := by
  have h1 : ∀ n, Measurable fun x => lg ((d x).f (σ x)) (σ x) ((1 - (inc n / 2 : ℝ) : ℝ) * cis (w x (σ x))) := fun n =>
    M.lg_meas hσ ((M.cis_meas hσ).const_mul _) fun x => by
      refine mem_ball_zero_iff.2 ?_
      have h3 := inc_pos n
      have h4 : (inc n : ℝ) ≤ 1 := by
        unfold inc; push_cast; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have h2 := measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun x => (drv_val (s := σ x) (M.drv x)).1)
  exact meq (Complex.measurable_im.comp ((M.lift_meas hσ).sub h2)) (funext fun x => (drv_val (s := σ x) (M.drv x)).2.symm)

end Mf

end IGBlueprint.Lib.N46_3Fin
