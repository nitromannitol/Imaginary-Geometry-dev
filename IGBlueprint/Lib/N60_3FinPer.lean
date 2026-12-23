import IGBlueprint.Lib.N60_3FinCrv
import IGBlueprint.Lib.N60_3FinArc
import IGBlueprint.Lib.N60_3FinRun

/-!
# Node 60.3: the function of the perimeter

`yy s` is the real parameter of the perimeter of the side `s`, `per d s` its function. `runs_along`: `Runs` in the parameter of the
perimeter.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib

def yy (s : Side) (t : ℝ) : ℝ := -s.sign * Real.tan (π * (t - 1/2))

def per (d : Fusion) (s : Side) (t : ℝ) : Sph := if t ∈ Ioo (0 : ℝ) 1 then Fusion.chart d (realPt (yy s t)) else (Fusion.past d).finish

theorem perimeter_eq (d : Fusion) (s : Side) : perimeter d s = Curve.ofFun (per d s) := rfl

theorem per_in {d : Fusion} {s : Side} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : per d s t = Fusion.chart d (realPt (yy s t)) := ite_eq_left ht
theorem per_zero (d : Fusion) (s : Side) : per d s 0 = (Fusion.past d).finish := ite_eq_right fun h => lt_irrefl _ h.1
theorem per_one (d : Fusion) (s : Side) : per d s 1 = (Fusion.past d).finish := ite_eq_right fun h => lt_irrefl _ h.2

theorem ang_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : π * (t - 1/2) ∈ Ioo (-(π/2)) (π/2) :=
  ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩

theorem tan_mono {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) (h : t < t') :
    Real.tan (π * (t - 1/2)) < Real.tan (π * (t' - 1/2)) :=
  Real.tan_lt_tan_of_lt_of_lt_pi_div_two (ang_mem ht).1 (ang_mem ht').2 (by nlinarith [Real.pi_pos])

theorem yy_cont (s : Side) : ContinuousOn (yy s) (Ioo 0 1) :=
  continuousOn_const.mul (Real.continuousOn_tan_Ioo.comp (by fun_prop) fun _ ht => ang_mem ht)

theorem yy_inj (s : Side) : InjOn (yy s) (Ioo 0 1) := fun t ht t' ht' e => by
  have h1 := mul_left_cancel₀ (neg_ne_zero.2 (side_ne s)) e
  rcases lt_trichotomy t t' with h | h | h
  exacts [absurd h1 (tan_mono ht ht' h).ne, h, absurd h1 (tan_mono ht' ht h).ne']

theorem yy_surj (s : Side) (y : ℝ) : ∃ t ∈ Ioo (0 : ℝ) 1, yy s t = y := by
  have hp := Real.pi_pos
  have h1 := Real.neg_pi_div_two_lt_arctan (-s.sign * y)
  have h2 := Real.arctan_lt_pi_div_two (-s.sign * y)
  refine ⟨1/2 + Real.arctan (-s.sign * y) / π, ⟨?_, ?_⟩, ?_⟩
  · have : -(1/2) < Real.arctan (-s.sign * y) / π := by rw [lt_div_iff₀ hp]; linarith
    linarith
  · have : Real.arctan (-s.sign * y) / π < 1/2 := by rw [div_lt_iff₀ hp]; linarith
    linarith
  · unfold yy
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hp.ne', Real.tan_arctan]
    rcases sq_sign s with h | h <;> rw [h] <;> ring

/-- The boundary values at infinity. -/
theorem bdry_lim {d : Fusion} (hF : Fused d) {l : Filter ℝ} (hl : l ≤ cocompact ℝ) :
    Tendsto (fun y : ℝ => Fusion.chart d (realPt y)) l (𝓝 (Fusion.past d).finish) := by
  have h2 : Tendsto (fun y : ℝ => (realPt y : Sph)) l (𝓝[closure half] pole) := by
    refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall N9_8.realPt_mem_closure_half)⟩
    have h3 : Tendsto (fun z : ℂ => (pt z : Sph)) (cocompact ℂ) (𝓝 pole) := by
      rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
    exact h3.comp (Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left hl)
  have h3 := (hF.marked.2.1.2 pole N1_1.pole_mem_closure_half).tendsto.comp h2
  rw [hF.marked.2.2.1] at h3; exact h3

theorem per_cont {d : Fusion} (hF : Fused d) (s : Side) : ContinuousOn (per d s) (Icc 0 1) := by
  have hp := Real.pi_pos
  have hyb : ∀ {l : Filter ℝ}, (Tendsto (fun t => Real.tan (π * (t - 1/2))) l atTop ∨ Tendsto (fun t => Real.tan (π * (t - 1/2))) l atBot) →
      Tendsto (yy s) l (cocompact ℝ) := fun {l} h => by
    rw [cocompact_eq_atBot_atTop]
    unfold yy
    rcases sq_sign s with h1 | h1 <;> rw [h1] <;> rcases h with h | h
    · exact ((tendsto_neg_atTop_atBot.comp h).congr fun t => by simp).mono_right le_sup_left
    · exact ((tendsto_neg_atBot_atTop.comp h).congr fun t => by simp).mono_right le_sup_right
    · exact (h.congr fun t => by simp).mono_right le_sup_right
    · exact (h.congr fun t => by simp).mono_right le_sup_left
  have hang : Continuous fun t : ℝ => π * (t - 1/2) := by fun_prop
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · subst h
    have h1 : Tendsto (fun t : ℝ => π * (t - 1/2)) (𝓝[>] 0) (𝓝[>] (-(π/2))) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
      · have := hang.tendsto 0
        rw [show π * ((0:ℝ) - 1/2) = -(π/2) by ring] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        show -(π/2) < π * (t - 1/2)
        nlinarith [show (0:ℝ) < t from ht]
    have h2 := (bdry_lim hF le_rfl).comp (hyb (Or.inr (Real.tendsto_tan_neg_pi_div_two.comp h1)))
    have h3 : ContinuousWithinAt (per d s) (Ioi 0) 0 := by
      show Tendsto _ _ (𝓝 (per d s 0)); rw [per_zero]
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht; exact (per_in ht).symm
    exact (continuousWithinAt_Ioi_iff_Ici.1 h3).mono Icc_subset_Ici_self
  rcases ht.2.eq_or_lt with h' | h'
  · subst h'
    have h1 : Tendsto (fun t : ℝ => π * (t - 1/2)) (𝓝[<] 1) (𝓝[<] (π/2)) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
      · have := hang.tendsto 1
        rw [show π * ((1:ℝ) - 1/2) = π/2 by ring] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        show π * (t - 1/2) < π/2
        nlinarith [show t < (1:ℝ) from ht]
    have h2 := (bdry_lim hF le_rfl).comp (hyb (Or.inl (Real.tendsto_tan_pi_div_two.comp h1)))
    have h3 : ContinuousWithinAt (per d s) (Iio 1) 1 := by
      show Tendsto _ _ (𝓝 (per d s 1)); rw [per_one]
      refine h2.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht; exact (per_in ht).symm
    exact (continuousWithinAt_Iio_iff_Iic.1 h3).mono Icc_subset_Iic_self
  · have h1 : ContinuousAt (fun t => Fusion.chart d (realPt (yy s t))) t :=
      ContinuousAt.comp (f := yy s) (bdry_cont hF).continuousAt ((yy_cont s).continuousAt (Ioo_mem_nhds h h'))
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Ioo_mem_nhds h h'] with t ht; exact (per_in ht).symm

theorem runs_along {A : Curve} (hA : A.Simple) {d : Fusion} {s : Side} {S P : Set ℝ} (h : Runs A s (Fusion.chart d) S)
    (hP : P ⊆ Ioo 0 1) (hS : ∀ t ∈ P, yy s t ∈ S) : Along A (per d s) P := by
  obtain ⟨τ, h1, h2⟩ := h
  refine along_of hA (τ := τ ∘ yy s) (fun t ht => ⟨Ioo_subset_Icc_self (h1 _ (hS t ht)).1, by
    rw [per_in (hP ht)]; exact (h1 _ (hS t ht)).2⟩) fun t ht t' ht' htt => ?_
  have h3 := tan_mono (hP ht) (hP ht') htt
  rcases sq_sign s with h | h
  · have h4 : yy s t' < yy s t := by unfold yy; rw [h]; linarith
    have h5 : s.sign * τ (yy s t) < s.sign * τ (yy s t') := h2 (hS t' ht') (hS t ht) h4
    rw [h] at h5; simpa using h5
  · have h4 : yy s t < yy s t' := by unfold yy; rw [h]; linarith
    have h5 : s.sign * τ (yy s t') < s.sign * τ (yy s t) := h2 (hS t ht) (hS t' ht') h4
    rw [h] at h5; simpa using h5

end IGBlueprint.Lib.N60_3Fin
