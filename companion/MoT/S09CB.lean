import MoT.S09CA
import MoT.S09B1
import MoT.Sk09Def

/-!
# 9c, part B: the sample, the law of `h¹` on it, the identity outside the ball

Sample: `((q, β), Y)`, with `q` a Brownian half-path, `(β, Y)` the sample of the cone. `D = hitT 1 d b β` is the last visit of the negative half
to `-b`. The radial path of `h¹` is `b + X(· - D)` on the right and the fresh motion `q` on the left; its lateral part is `Y(e^{-D} ·)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09C

open Anc S04L4

variable {γ d b : ℝ}

/-! ## The sample -/

/-- A Brownian half-path and the sample of the cone. -/
abbrev Smp : Type := (HalfPath × TwoSided) × PlaneField

def smp : Measure Smp := (wiener.prod twoSided).prod (gaussField ⊤ latC)

instance : IsProbabilityMeasure smp := by unfold smp; infer_instance

/-- `D_b`. -/
def time (d b : ℝ) (β : TwoSided) : ℝ := (S04B1.hitT 1 d (b - 0) β : ℝ)

/-- The radial path of `h¹`. -/
def path (d b : ℝ) (r : HalfPath × TwoSided) : C(ℝ, ℝ) := glue d (S09B1.shifted 1 d 0 b r.2) r.1

/-- The field `h¹` for the height `b`. -/
def circ1 (γ d b : ℝ) (ω : Smp) : PlaneField := fieldOf γ (path d b ω.1, dil ⊤ (-time d b ω.1.2) ω.2)

theorem measurable_time (d b : ℝ) : Measurable (time d b) := by
  have h := (S09B1.measurable_hitT 1 d).comp (measurable_prodMk_left (x := ((0 : ℝ), b)))
  exact measurable_coe_nnreal_real.comp h

theorem mp_path (hd : 0 ≤ d) (hb : 0 < b) : MeasurePreserving (path d b) (wiener.prod twoSided) (radD d) := by
  have hS := S09B1.measurable_shifted_right 1 d 0 b
  have hm : Measurable (path d b) := (measurable_glue d).comp ((hS.comp measurable_snd).prodMk measurable_fst)
  have hL := S04L1.measurable_lin_right 1 d 0
  have h1 : MeasurePreserving (S09B1.shifted 1 d 0 b) twoSided (wiener.map (S04L1.lin 1 d 0)) := ⟨hS, S09B1.map_shifted one_pos hd hb⟩
  have h2 : MeasurePreserving (S04L1.lin 1 d 0) wiener (wiener.map (S04L1.lin 1 d 0)) := ⟨hL, rfl⟩
  have h3 := (h1.prod (MeasurePreserving.id wiener)).comp (Measure.measurePreserving_swap (μ := wiener) (ν := twoSided))
  have h4 := h2.prod (MeasurePreserving.id wiener)
  refine ⟨hm, ?_⟩
  unfold radD
  have e1 : (wiener.prod wiener).map (fun r => glue d (S04L1.lin 1 d 0 r.1) r.2) =
      ((wiener.map (S04L1.lin 1 d 0)).prod wiener).map fun r => glue d r.1 r.2 := by
    rw [← h4.map_eq, Measure.map_map (measurable_glue d) h4.measurable]; rfl
  rw [e1, ← h3.map_eq, Measure.map_map (measurable_glue d) h3.measurable]; rfl

/-- A path which keeps the law, and the lateral field seen from any time which is a function of the path. -/
theorem mp_skew' {A : Type} [MeasurableSpace A] {μ : Measure A} [SFinite μ] {ν : Measure C(ℝ, ℝ)} [SFinite ν] {S : A → C(ℝ, ℝ)}
    (hS : MeasurePreserving S μ ν) {τ : A → ℝ} (hτ : Measurable τ) :
    MeasurePreserving (fun q : A × PlaneField => (S q.1, dil ⊤ (τ q.1) q.2)) (μ.prod (gaussField ⊤ latC)) (ν.prod (gaussField ⊤ latC)) := by
  have h1 : Measurable fun q : A × PlaneField => (τ q.1, q.2) := (hτ.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable fun q : A × PlaneField => dil ⊤ (τ q.1) q.2 := (measurable_dil Lat.cylinder).comp h1
  have h3 : ∀ᵐ a ∂μ, (gaussField ⊤ latC).map (dil ⊤ (τ a)) = gaussField ⊤ latC := ae_of_all _ fun a => (mp_dil Lat.cylinder (τ a)).map_eq
  exact hS.skew_product (g := fun a => dil ⊤ (τ a)) h2 h3

/-- The path and the lateral field seen from `D`. -/
theorem mp_pair (hd : 0 ≤ d) (hb : 0 < b) :
    MeasurePreserving (fun ω : Smp => (path d b ω.1, dil ⊤ (-time d b ω.1.2) ω.2)) smp ((radD d).prod (gaussField ⊤ latC)) := by
  have hτ : Measurable fun r : HalfPath × TwoSided => -time d b r.2 := ((measurable_time d b).comp measurable_snd).neg
  exact mp_skew' (mp_path hd hb) hτ

theorem mp_circ1 (γ : ℝ) (hd : 0 ≤ d) (hb : 0 < b) : MeasurePreserving (circ1 γ d b) smp (modelC (Q γ - d)) := by
  have h := mp_pair hd hb
  refine ⟨(measurable_fieldOf γ).comp h.measurable, ?_⟩
  rw [← modelC_law, ← h.map_eq, Measure.map_map (measurable_fieldOf γ) h.measurable]; rfl

/-! ## The identity outside the ball -/

theorem dil_dil (T : ℝ) (Y : PlaneField) : dil ⊤ T (dil ⊤ (-T) Y) = Y := by
  have h1 := conf_dil Lat.cylinder (-T)
  have h2 := conf_dil Lat.cylinder T
  unfold dil S03F1.comp
  rw [Lib.N4_6FieldCompose.pullAdd_comp h1.diff h1.inj h1.maps continuousOn_const h2.diff h2.inj h2.maps continuousOn_const]
  have e : mulChart (Real.exp (-T)) ∘ mulChart (Real.exp T) = id := by
    funext z
    show ((Real.exp (-T) : ℝ) : ℂ) * (((Real.exp T : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; simp
  rw [e]
  have h3 := Lib.N21_2.pullAdd_id_restrict (U := (⊤ : Window)) (V := ⊤) le_rfl Y
  simp only [add_zero]
  rw [h3]
  refine S03S2.fext fun φ => ?_
  rw [S03F1.restrict_eval le_rfl]
  congr 1; ext z; exact S03F1.asTest_apply le_rfl φ z

/-- `rescale` with the constant first. -/
theorem rescale_eq (γ T c : ℝ) (h : PlaneField) : rescale γ (Real.exp T) c h = chg γ ⊤ (mulChart (Real.exp T)) (shift h c) :=
  (S03S2.chg_add γ (conf_dil Lat.cylinder T) h continuousOn_const).symm

theorem points_outside (D : ℝ) : points (Sk09.outside D) = {z | Real.exp (-D) < ‖z‖} :=
  (isOpen_lt continuous_const continuous_norm).interior_eq

/-- Two fields with the same lateral part, whose radial paths agree from `-D` on, agree on `|z| > e^{-D}`. -/
theorem fieldOf_outside {f g : C(ℝ, ℝ)} (hf : Tme f) (hg : Tme g) {D : ℝ} (h : ∀ x, -D ≤ x → f x = g x) (Y : PlaneField) :
    restrictField (Sk09.outside D) (fieldOf γ (f, Y)) = restrictField (Sk09.outside D) (fieldOf γ (g, Y)) := by
  have hl : ∀ {f : C(ℝ, ℝ)}, Tme f → LocallyIntegrableOn (fun z : ℂ => f (Real.log ‖z‖) - Q γ * Real.log ‖z‖) (points ⊤) :=
    fun hf => (LocallyIntegrable.sub hf (loc_log.smul (Q γ))).locallyIntegrableOn _
  unfold fieldOf radField
  rw [ite_eq_left hf, ite_eq_left hg, S03S2.rest_add le_top, S03S2.rest_add le_top, S03S2.rest_reg le_top (hl hf), S03S2.rest_reg le_top (hl hg)]
  congr 1
  refine S03S2.reg_congr fun z hz => ?_
  rw [points_outside] at hz
  have h1 : -D ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans hz)).2 (le_of_lt hz)
  show f _ - _ = g _ - _
  rw [h _ h1]

theorem ae_smp {p : TwoSided → Prop} (h : ∀ᵐ β ∂twoSided, p β) : ∀ᵐ ω ∂smp, p ω.1.2 :=
  Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae h)

/-- **The identity**: in the chart `z ↦ e^{D} z` the field `h¹ - b` is the cone on `|z| > e^{-D}`. -/
theorem agree (γ : ℝ) (hd : 0 ≤ d) (hb : 0 < b) : ∀ᵐ ω ∂smp,
    restrictField (Sk09.outside (time d b ω.1.2)) (rescale γ (Real.exp (time d b ω.1.2)) (-b) (circ1 γ d b ω)) =
      restrictField (Sk09.outside (time d b ω.1.2)) (radField γ (firstHit 1 d ω.1.2) ω.2) := by
  have ht : ∀ᵐ ω ∂smp, Tme (path d b ω.1) := by
    have h := ae_tme_radD d
    rw [← (mp_path hd hb).map_eq] at h
    exact Measure.quasiMeasurePreserving_fst.ae (ae_of_ae_map (mp_path hd hb).measurable.aemeasurable h)
  filter_upwards [ht, ae_smp (S04B1.ae_zero 1 d), ae_smp (ae_tme_hp zero_le_one d), ae_smp (S09B1.radial_path one_pos hd),
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae ae_zero_wiener)] with ω h1 h0 h2 h3 h4
  set D := time d b ω.1.2 with hD
  rw [rescale_eq, circ1, fieldOf_chart γ Lat.cylinder h1 D b, dil_dil, firstHit_eq h0]
  have e2 : radField γ (two (hp 1 d ω.1.2)) ω.2 = fieldOf γ (two (hp 1 d ω.1.2), ω.2) := (ite_eq_left h2).symm
  rw [e2]
  refine fieldOf_outside (h1.shR D b) h2 (fun x hx => ?_) ω.2
  have hx' : 0 ≤ D + x := by linarith
  have hq : (S04L1.lin 1 d 0 (-ω.1.1)) 0 = 0 := by
    show 0 + √1 * (-(ω.1.1 0)) + d * ((0 : ℝ≥0) : ℝ) = 0
    rw [h4]; simp
  show path d b ω.1 (D + x) - b = _
  unfold path glue
  rw [two_nonneg hq hx', (h3.2.1 0 b hb).2.2.2.2, Real.coe_toNNReal _ hx', ← firstHit_eq h0]
  show b + firstHit 1 d ω.1.2 (D + x - D) - b = _
  rw [add_sub_cancel_left, add_sub_cancel_left]

/-- `D_b > 0`, and `D_b → ∞`. -/
theorem time_pos (hd : 0 ≤ d) : ∀ᵐ ω ∂smp, ∀ b, 0 < b → 0 < time d b ω.1.2 := by
  filter_upwards [ae_smp (S04B1.ae_zero 1 d), ae_smp (S09B1.radial_path one_pos hd)] with ω h0 h3 b hb
  refine lt_of_le_of_ne (NNReal.coe_nonneg _) fun h => ?_
  have h1 : firstHit 1 d ω.1.2 (-(time d b ω.1.2)) = 0 - b := (h3.2.1 0 b hb).1.1
  rw [← h, neg_zero] at h1
  have h2 : firstHit 1 d ω.1.2 0 = 0 := by unfold firstHit; simp [h0.1]
  linarith

theorem time_far (hd : 0 ≤ d) : ∀ᵐ ω ∂smp, Tendsto (fun b => time d b ω.1.2) atTop atTop := by
  filter_upwards [ae_smp (S09B1.radial_path one_pos hd)] with ω h3
  exact NNReal.tendsto_coe_atTop.2 (h3.2.2 0)

end MoT.S09C
