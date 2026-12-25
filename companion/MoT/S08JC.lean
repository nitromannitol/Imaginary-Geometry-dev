import MoT.S08FF
import MoT.S07IA
import MoT.S07GDef

/-!
# Piece 8j, part C: the driver as a random path; the flow and the physical chart are Borel

`pathR a v`: the marked driver of the ray after the inward time `v`, as a continuous path. `flR p r z`: the reverse flow, read from a path `p`.
* `measurable_path`: jointly in the reverse time `t ≤ T` and in `ω`, from the marked driver through the time `T`;
* `flR_eq`: `flR` of the driver after `v` is the map `(a.inward v).inv r`, for all `r`;
* `measurable_chart`: the physical chart is a measurable function of the ray, for all rays of a good set at once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec2.Assembly
open scoped NNReal Real Classical

namespace MoT.S08J
open Anc7 S08F S07I

/-- A real lift of the driving point. -/
def drv (p : C(ℝ≥0, ℂ × ℝ)) (t : ℝ≥0) : ℝ := lft (ptD p) t

/-- The reverse flow, read from the path of the driver. -/
def flR (p : C(ℝ≥0, ℂ × ℝ)) (r : ℝ≥0) (z : ℂ) : ℂ := N21_1Pair.diskInvRead (enc (drv p), (r, z))

theorem measurable_drv : Measurable drv :=
  measurable_pi_iff.2 fun _ => measurable_lft (fun s => measurable_fst.comp (measurable_ev s)) measurable_const

theorem measurable_flR : Measurable fun x : C(ℝ≥0, ℂ × ℝ) × (ℝ≥0 × ℂ) => flR x.1 x.2.1 x.2.2 :=
  N21_1Pair.measurable_diskInvRead.comp ((OneStrong.measurable_enc.comp (measurable_drv.comp measurable_fst)).prodMk measurable_snd)

theorem flR_eq {a : PlaneRay} (hg : a.generated) {v : ℝ} {p : C(ℝ≥0, ℂ × ℝ)} (hp : ∀ s, p s = Sk08.aheadD a v s) (r : ℝ≥0) {z : ℂ} (hz : z ∈ D) :
    flR p r z = (a.inward v).inv r z := by
  have hA := N28_1Fin.inward_allGen hg v
  set W := (a.inward v).W with hW
  have hu : ∀ s, ptD p s = cis (W s) := fun s => by
    show (p s).1 = _
    rw [hp s, cis_inward]; rfl
  have hd : drv p = fun t => (cis (W 0)).arg + (W t - W 0) := funext fun t => lft_eq hA.cont fun s _ => hu s
  have hdc : Continuous (drv p) := by rw [hd]; exact continuous_const.add (hA.cont.sub continuous_const)
  have hcis : ∀ t, cis (drv p t) = cis (W t) := fun t => by
    have h3 : cis (cis (W 0)).arg = cis (W 0) := by
      have := Complex.norm_mul_exp_arg_mul_I (cis (W 0))
      rwa [ArcNonconstancy.norm_cis, Complex.ofReal_one, one_mul] at this
    rw [hd, N29_6Fin.cis_add, h3, ← N29_6Fin.cis_add]; congr 1; ring
  show N21_1Pair.diskInvRead _ = radialInv W r z
  rw [← (N20_0.radial_geometry_of_cis hcis).2.2.1]
  unfold N21_1Pair.diskInvRead
  rw [ite_eq_left hz]
  show radialInv (N21_1Pair.decodeAngle (enc (drv p))) r z = _
  rw [N21_1Pair.decodeAngle_enc hdc]

/-- The marked driver after the inward time `v`. -/
def pathR (a : PlaneRay) (v : ℝ) : C(ℝ≥0, ℂ × ℝ) := if h : Continuous (Sk08.aheadD a v) then ⟨_, h⟩ else 0

/-- The marked driver at one time. -/
def mark (a : PlaneRay) (v : ℝ) : ℂ × ℝ := (cis (a.w v), a.X v)

theorem pathR_eq {a : PlaneRay} (h : Continuous (mark a)) (v : ℝ) (s : ℝ≥0) : pathR a v s = Sk08.aheadD a v s := by
  have h1 : Continuous (Sk08.aheadD a v) := h.comp (continuous_const.add NNReal.continuous_coe)
  rw [pathR, dite_eq_left h1]; rfl

theorem measurable_mark {t r : ℝ} (h : -t ≤ r) : Measurable[drivenBy t] fun a : PlaneRay => mark a r := by
  have h1 : Measurable[drivenBy t] fun a : PlaneRay => fun s : Ici (-t) => (cis (a.w s), a.X s) := comap_measurable _
  exact (measurable_pi_apply (⟨r, h⟩ : Ici (-t))).comp h1

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {a : Ω → PlaneRay} {Γ : Set Ω}

/-- **The driver after the reverse time `t`**, jointly in `t ≤ T` and `ω`. -/
theorem measurable_path (hΓ : MeasurableSet Γ) (hc : ∀ ω ∈ Γ, Continuous (mark (a ω))) {T : ℝ≥0}
    (hm : ∀ r : ℝ, -(T : ℝ) ≤ r → Measurable fun ω => mark (a ω) r) :
    Measurable fun p : Iic T × Ω => if p.2 ∈ Γ then pathR (a p.2) (-((p.1 : ℝ≥0) : ℝ)) else 0 := by
  refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
  have h1 : Measurable (Function.uncurry fun (t : Iic T) (ω : Ω) => if ω ∈ Γ then mark (a ω) (-((t : ℝ≥0) : ℝ) + s) else 0) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun ω => ?_) fun t => ?_
    · by_cases h : ω ∈ Γ
      · simp only [h, ite_true]
        exact (hc ω h).comp ((NNReal.continuous_coe.comp continuous_subtype_val).neg.add continuous_const)
      · simp only [h, ite_false]; exact continuous_const
    · refine Measurable.ite hΓ (hm _ ?_) measurable_const
      have h2 : ((t : ℝ≥0) : ℝ) ≤ T := NNReal.coe_le_coe.2 t.2
      linarith [s.coe_nonneg]
  convert h1 using 1
  funext p
  simp only [Function.uncurry]
  by_cases h : p.2 ∈ Γ
  · simp only [h, ite_true]; exact pathR_eq (hc _ h) _ s
  · simp only [h, ite_false]; rfl

/-- The same at one time, from the whole ray. -/
theorem measurable_path_at (hΓ : MeasurableSet Γ) (ha : Measurable a) (hc : ∀ ω ∈ Γ, Continuous (mark (a ω))) (v : ℝ) :
    Measurable fun ω => if ω ∈ Γ then pathR (a ω) v else 0 := by
  refine ContinuousMap.measurable_iff_eval.2 fun s => ?_
  have h1 : Measurable fun ω => if ω ∈ Γ then mark (a ω) (v + s) else 0 :=
    Measurable.ite hΓ (((measurable_mark (t := -(v + s)) (by simp)).mono (S07G.drivenBy_le _) le_rfl).comp ha) measurable_const
  convert h1 using 1
  funext ω
  by_cases h : ω ∈ Γ
  · simp only [h, ite_true]; exact pathR_eq (hc _ h) _ s
  · simp only [h, ite_false]; rfl

attribute [local irreducible] flR

/-- **The physical chart is measurable**, for all rays of the good event. -/
theorem measurable_chart (hΓ : MeasurableSet Γ) (ha : Measurable a) (hc : ∀ ω ∈ Γ, Continuous (mark (a ω)))
    (hg : ∀ ω ∈ Γ, (a ω).generated) (t : ℝ) {z : ℂ} (hz : z ∈ D) :
    Measurable fun ω => if ω ∈ Γ then rayChart (a ω) t z else z := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) ω => if ω ∈ Γ then
    (Real.exp n : ℂ) * flR (if ω ∈ Γ then pathR (a ω) (-(n : ℝ)) else 0) ((n : ℝ) - t).toNNReal z else z) (fun n => ?_)
    (tendsto_pi_nhds.2 fun ω => ?_)
  · refine Measurable.ite hΓ (Measurable.const_mul ?_ _) measurable_const
    have h1 : Measurable fun ω => ((if ω ∈ Γ then pathR (a ω) (-(n : ℝ)) else 0 : C(ℝ≥0, ℂ × ℝ)), (((n : ℝ) - t).toNNReal, z)) :=
      (measurable_path_at hΓ ha hc _).prodMk measurable_const
    exact Measurable.comp (g := fun x : C(ℝ≥0, ℂ × ℝ) × (ℝ≥0 × ℂ) => flR x.1 x.2.1 x.2.2) measurable_flR h1
  · by_cases h : ω ∈ Γ
    · simp only [h, ite_true]
      refine ((flow_tendsto (hg ω h) t hz).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
      show _ * (a ω |>.inward (-(n : ℝ))).inv ((n : ℝ) - t).toNNReal z = _
      rw [flR_eq (hg ω h) (pathR_eq (hc ω h) _) _ hz]
    · simp only [h, ite_false]; exact tendsto_const_nhds

end MoT.S08J
