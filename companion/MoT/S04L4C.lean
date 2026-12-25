import MoT.S04L4B
import MoT.S03F3
import MoT.SrfGroup

/-!
# L4, part C: the lateral field along the recentering; statement (a)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L4

open Anc

variable {U : Window} {G : ℂ → ℂ → ℝ} {v d : ℝ}

theorem pos_of_lat (hv : Lat U G v) : 0 < v := by cases hv <;> norm_num

/-- The dilation is a chart of the window. -/
theorem conf_dil (hv : Lat U G v) (T : ℝ) : Conf (mulChart (Real.exp T)) U U := by
  cases hv
  · exact conf_mul_half (Real.exp_pos T)
  · exact conf_mul_plane (Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne')

/-- The lateral field seen from the section `x = T`. -/
def dil (U : Window) (T : ℝ) (Y : Fld U) : Fld U := S03F1.comp U (mulChart (Real.exp T)) Y

theorem measurable_dil (hv : Lat U G v) : Measurable (Function.uncurry (dil U)) := by
  have h := Lib.N29_2.measurable_pullAdd_chartFamily (U := U) (V := U) (fun T : ℝ => mulChart (Real.exp T)) (fun _ _ => 0)
    (fun T => (conf_dil hv T).diff) (fun T => (conf_dil hv T).inj) (fun T => (conf_dil hv T).maps)
    (fun z _ => (Complex.measurable_ofReal.comp Real.measurable_exp).mul_const z) (fun _ => continuousOn_const) fun _ _ => measurable_const
  exact h.comp measurable_swap

theorem mp_dil (hv : Lat U G v) (T : ℝ) : MeasurePreserving (dil U T) (gaussField U G) (gaussField U G) := by
  refine ⟨(measurable_dil hv).comp measurable_prodMk_left, ?_⟩
  cases hv
  · exact (S03F3.symm_half.1 (Real.exp T) (Real.exp_pos T)).2
  · exact (S03F3.symm_plane.1 _ (Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne')).2

theorem toR_coe (f : C(ℝ, ℝ)) : toR f = f := by
  unfold toR; rw [dite_eq_left f.continuous]; rfl

theorem seenFrom_coe (f : C(ℝ, ℝ)) (Y : Fld U) (T a : ℝ) : seenFrom f Y T a = (shR (T, a, f), dil U T Y) :=
  Prod.ext (toR_coe (shR (T, a, f))) rfl

/-- The first-hit chart as a path. -/
theorem firstHit_eq {b : TwoSided} (h : b.1 0 = 0 ∧ condPos v d b.2.1 0 = 0) : firstHit v d b = two (hp v d b) := by
  have h1 : (hp v d b).1 0 = 0 := by
    show 0 + √v * b.1 0 + d * ((0 : ℝ≥0) : ℝ) = 0
    rw [h.1]; simp
  funext x
  unfold firstHit
  split_ifs with hx
  · refine Eq.trans ?_ (two_nonneg (p := (hp v d b).1) (r := (hp v d b).2) h.2 hx).symm
    show _ = 0 + √v * b.1 x.toNNReal + d * (x.toNNReal : ℝ)
    rw [Real.coe_toNNReal x hx, zero_add]
  · exact (two_nonpos (p := (hp v d b).1) (r := (hp v d b).2) h1 (not_le.1 hx).le).symm

theorem ae_sample {p : TwoSided → Prop} (h : ∀ᵐ b ∂twoSided, p b) : ∀ᵐ q ∂fieldSample U G, p q.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

/-- The radial path and the lateral field are independent. -/
theorem mp_sample (U : Window) (G : ℂ → ℂ → ℝ) (v d : ℝ) :
    MeasurePreserving (fun p : TwoSided × Fld U => (two (hp v d p.1), p.2)) (fieldSample U G) ((radF v d).prod (gaussField U G)) :=
  ((mp_two _ _).comp (mp_hp v d)).prod (MeasurePreserving.id _)

theorem map_sample (U : Window) (G : ℂ → ℂ → ℝ) (v d : ℝ) :
    (fieldSample U G).map (fun p => (toR (firstHit v d p.1), p.2)) = (radF v d).prod (gaussField U G) := by
  rw [← (mp_sample U G v d).map_eq]
  refine Measure.map_congr ?_
  filter_upwards [ae_sample (S04B1.ae_zero v d)] with p hp
  rw [firstHit_eq hp, toR_coe]

/-- The recentering of the pair at a time read off the radial path. -/
theorem mp_skew (hv : Lat U G v) {μ ν : Measure C(ℝ, ℝ)} [SFinite μ] [SFinite ν] {S : C(ℝ, ℝ) → C(ℝ, ℝ)} (hS : MeasurePreserving S μ ν)
    {τ : C(ℝ, ℝ) → ℝ} (hτ : Measurable τ) :
    MeasurePreserving (fun q : C(ℝ, ℝ) × Fld U => (S q.1, dil U (τ q.1) q.2)) (μ.prod (gaussField U G)) (ν.prod (gaussField U G)) := by
  have h1 : Measurable fun q : C(ℝ, ℝ) × Fld U => (τ q.1, q.2) := (hτ.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable fun q : C(ℝ, ℝ) × Fld U => dil U (τ q.1) q.2 := (measurable_dil hv).comp h1
  have h3 : ∀ᵐ f ∂μ, (gaussField U G).map (dil U (τ f)) = gaussField U G := ae_of_all _ fun f => (mp_dil hv (τ f)).map_eq
  exact hS.skew_product (g := fun f => dil U (τ f)) h2 h3

/-- **L4 (a).** -/
theorem level_aux (hv : Lat U G v) (hd : 0 ≤ d) (a : ℝ) :
    (∀ᵐ p ∂fieldSample U G, {x | firstHit v d p.1 x = a}.Nonempty ∧ BddBelow {x | firstHit v d p.1 x = a}) ∧
    HasLawOn (fieldSample U G) (fun p => seenFrom (firstHit v d p.1) p.2 (firstTime (firstHit v d p.1) a) a)
      ((fieldSample U G).map fun p => (toR (firstHit v d p.1), p.2)) := by
  have hv0 := pos_of_lat hv
  have h1 : ∀ᵐ p ∂fieldSample U G, Gd (hp v d p.1).1 (hp v d p.1).2 := ae_sample ((mp_hp v d).quasiMeasurePreserving.ae (ae_Gd hv0 hd))
  have h2 := ae_sample (U := U) (G := G) (S04B1.ae_zero v d)
  have hM := (mp_skew hv (mp_rec hv0 hd a) (measurable_tau a)).comp (mp_sample U G v d)
  have hE : (fun p : TwoSided × Fld U => seenFrom (firstHit v d p.1) p.2 (firstTime (firstHit v d p.1) a) a) =ᵐ[fieldSample U G]
      (fun q : C(ℝ, ℝ) × Fld U => (rec a q.1, dil U (tau a q.1) q.2)) ∘ fun p => (two (hp v d p.1), p.2) := by
    filter_upwards [h1, h2] with p g hz
    rw [firstHit_eq hz, seenFrom_coe, show firstTime (two (hp v d p.1)) a = _ from g.firstTime a]
    rfl
  refine ⟨?_, hM.measurable.aemeasurable.congr hE.symm, ?_⟩
  · filter_upwards [h1, h2] with p g hz
    rw [firstHit_eq hz]
    exact ⟨⟨_, (g.isLeast a).1⟩, ⟨_, (g.isLeast a).2⟩⟩
  · rw [map_sample, Measure.map_congr hE, hM.map_eq]

end MoT.S04L4
