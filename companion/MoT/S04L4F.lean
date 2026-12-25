import MoT.S04L4E

/-!
# L4, part F: statement (b); the field as a measurable function of its two parts; the change of chart on the sample space
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L4

open Anc

variable {U : Window} {G : ℂ → ℂ → ℝ} {v d : ℝ}

/-! ## The last-zero chart -/

theorem mp_sampleZ (U : Window) (G : ℂ → ℂ → ℝ) (v d : ℝ) :
    MeasurePreserving (fun p : TwoSided × Fld U => (two (hz v d p.1), p.2)) (fieldSample U G) ((radZ v d).prod (gaussField U G)) :=
  ((mp_two _ _).comp (mp_hz v d)).prod (MeasurePreserving.id _)

theorem map_sampleZ (U : Window) (G : ℂ → ℂ → ℝ) (v d : ℝ) :
    (fieldSample U G).map (fun p => (toR (Anc.lastZero v d p.1), p.2)) = (radZ v d).prod (gaussField U G) := by
  rw [← (mp_sampleZ U G v d).map_eq]
  refine Measure.map_congr ?_
  filter_upwards [ae_sample (S04B1.ae_zero v d)] with p hp
  rw [lastZero_eq hp, toR_coe]

/-- **L4 (b).** -/
theorem last_zero_aux (hv : Lat U G v) (hd : 0 < d) :
    (∀ᵐ p ∂fieldSample U G, {x | firstHit v d p.1 x = 0}.Nonempty ∧ BddAbove {x | firstHit v d p.1 x = 0}) ∧
    HasLawOn (fieldSample U G) (fun p => seenFrom (firstHit v d p.1) p.2 (lastTime (firstHit v d p.1) 0) 0)
      ((fieldSample U G).map fun p => (toR (Anc.lastZero v d p.1), p.2)) := by
  have hv0 := pos_of_lat hv
  have h1 : ∀ᵐ p ∂fieldSample U G, IsGreatest {x | two (hp v d p.1) x = 0} (lz (two (hp v d p.1))) := by
    suffices h : ∀ᵐ q ∂(Dl v d).prod (Cl v d), IsGreatest {x | two q x = 0} (lz (two q)) from
      ae_sample ((mp_hp v d).quasiMeasurePreserving.ae h)
    filter_upwards [ae_Gd hv0 hd.le, Measure.quasiMeasurePreserving_fst.ae (S04L3.ae_good' v hd)] with q g hg
    have := g.isGreatest hg
    unfold lz; rwa [show halves (two q) = q from halves_two g.p0 g.r0]
  have h2 := ae_sample (U := U) (G := G) (S04B1.ae_zero v d)
  have hM := (mp_skew hv (mp_recL hv0 hd) measurable_lz).comp (mp_sample U G v d)
  have hE : (fun p : TwoSided × Fld U => seenFrom (firstHit v d p.1) p.2 (lastTime (firstHit v d p.1) 0) 0) =ᵐ[fieldSample U G]
      (fun q : C(ℝ, ℝ) × Fld U => (recL q.1, dil U (lz q.1) q.2)) ∘ fun p => (two (hp v d p.1), p.2) := by
    filter_upwards [h1, h2] with p g hz
    rw [firstHit_eq hz, seenFrom_coe, show lastTime (two (hp v d p.1)) 0 = _ from g.csSup_eq]
    rfl
  refine ⟨?_, hM.measurable.aemeasurable.congr hE.symm, ?_⟩
  · filter_upwards [h1, h2] with p g hz
    rw [firstHit_eq hz]
    exact ⟨⟨_, g.1⟩, ⟨_, g.2⟩⟩
  · rw [map_sampleZ, Measure.map_congr hE, hM.map_eq]

/-! ## The field as a function of its two parts -/

theorem ae_tme_F (hv : 0 ≤ v) (d : ℝ) : ∀ᵐ f ∂(radF v d), Tme f := by
  have h := (mp_two _ _).comp (mp_hp v d)
  rw [radF, ← h.map_eq]
  exact (ae_map_iff h.measurable.aemeasurable measurableSet_tme).2 (ae_tme_hp hv d)

theorem ae_tme_Z (v d : ℝ) : ∀ᵐ f ∂(radZ v d), Tme f := by
  have h := (mp_two _ _).comp (mp_hz v d)
  rw [radZ, ← h.map_eq]
  exact (ae_map_iff h.measurable.aemeasurable measurableSet_tme).2 (ae_tme_hz v d)

/-- `Y + (f(log|z|) - Q log|z|)` for the paths `f` for which this has a meaning, else `Y`. -/
def fieldOf (γ : ℝ) (q : C(ℝ, ℝ) × Fld U) : Fld U := if Tme q.1 then radField γ q.1 q.2 else q.2

theorem measurable_fieldOf (γ : ℝ) : Measurable (fieldOf γ : C(ℝ, ℝ) × Fld U → Fld U) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  have e : (fun q : C(ℝ, ℝ) × Fld U => fieldOf γ q φ) = fun q =>
      if Tme q.1 then q.2 φ + ((∫ z, q.1 (Real.log ‖z‖) * φ z) - Q γ * ∫ z, Real.log ‖z‖ * φ z) else q.2 φ := by
    funext q
    unfold fieldOf
    split_ifs with h
    · exact radField_apply γ h q.2 φ
    · rfl
  rw [e]
  have h1 : Measurable fun q : C(ℝ, ℝ) × Fld U => q.2 φ := (Lib.N25_2.measurable_eval φ).comp measurable_snd
  have h2 : Measurable fun q : C(ℝ, ℝ) × Fld U => ∫ z, q.1 (Real.log ‖z‖) * φ z :=
    (S03F3.GPath.meas_int S03F3.measurable_logn φ.continuous.measurable).comp measurable_fst
  exact Measurable.ite (measurable_fst measurableSet_tme) (h1.add (h2.sub_const _)) h1

theorem fieldOf_ae (γ : ℝ) {μ : Measure C(ℝ, ℝ)} [SFinite μ] (h : ∀ᵐ f ∂μ, Tme f) (ρ : Measure (Fld U)) [SFinite ρ] :
    (fun q : C(ℝ, ℝ) × Fld U => radField γ q.1 q.2) =ᵐ[μ.prod ρ] fieldOf γ := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with q hq
  exact (ite_eq_left hq).symm

theorem aemeasurable_radField_aux (γ : ℝ) (hv : Lat U G v) (d : ℝ) :
    AEMeasurable (fun q : C(ℝ, ℝ) × Fld U => radField γ q.1 q.2)
      ((fieldSample U G).map fun p => (toR (firstHit v d p.1), p.2)) := by
  rw [map_sample]
  exact (measurable_fieldOf γ).aemeasurable.congr (fieldOf_ae γ (ae_tme_F (pos_of_lat hv).le d) _).symm

/-- The field of the first-hit chart on the sample space. -/
theorem ae_firstHit_field (γ : ℝ) (hv : Lat U G v) (d : ℝ) : ∀ᵐ p ∂fieldSample U G,
    radField γ (firstHit v d p.1) p.2 = fieldOf γ (two (hp v d p.1), p.2) := by
  filter_upwards [ae_sample (S04B1.ae_zero v d), ae_sample (ae_tme_hp (pos_of_lat hv).le d)] with p h0 h1
  rw [firstHit_eq h0]; exact (ite_eq_left h1).symm

theorem ae_lastZero_field (γ : ℝ) (U : Window) (G : ℂ → ℂ → ℝ) (v d : ℝ) : ∀ᵐ p ∂fieldSample U G,
    radField γ (Anc.lastZero v d p.1) p.2 = fieldOf γ (two (hz v d p.1), p.2) := by
  filter_upwards [ae_sample (S04B1.ae_zero v d), ae_sample (ae_tme_hz v d)] with p h0 h1
  rw [lastZero_eq h0]; exact (ite_eq_left h1).symm

theorem firstHit_law (γ : ℝ) (hv : Lat U G v) (d : ℝ) :
    HasLawOn (fieldSample U G) (fun p => radField γ (firstHit v d p.1) p.2) (((radF v d).prod (gaussField U G)).map (fieldOf γ)) := by
  have hE := ae_firstHit_field γ hv d
  have hM := mp_sample U G v d
  refine ⟨((measurable_fieldOf γ).comp hM.measurable).aemeasurable.congr (hE.mono fun p h => h.symm), ?_⟩
  rw [Measure.map_congr hE, ← hM.map_eq, Measure.map_map (measurable_fieldOf γ) hM.measurable]; rfl

theorem lastZero_law (γ : ℝ) (U : Window) (G : ℂ → ℂ → ℝ) (v d : ℝ) :
    HasLawOn (fieldSample U G) (fun p => radField γ (Anc.lastZero v d p.1) p.2) (((radZ v d).prod (gaussField U G)).map (fieldOf γ)) := by
  have hE := ae_lastZero_field γ U G v d
  have hM := mp_sampleZ U G v d
  refine ⟨((measurable_fieldOf γ).comp hM.measurable).aemeasurable.congr (hE.mono fun p h => h.symm), ?_⟩
  rw [Measure.map_congr hE, ← hM.map_eq, Measure.map_map (measurable_fieldOf γ) hM.measurable]; rfl

/-! ## The change of chart -/

theorem fieldOf_chart (γ : ℝ) (hv : Lat U G v) {f : C(ℝ, ℝ)} (hf : Tme f) (T a : ℝ) (Y : Fld U) :
    chg γ U (mulChart (Real.exp T)) (shift (fieldOf γ (f, Y)) (-a)) = fieldOf γ (shR (T, a, f), dil U T Y) := by
  unfold fieldOf
  rw [ite_eq_left hf, ite_eq_left (hf.shR T a)]
  exact chart_eq γ (conf_dil hv T) hf a (hf.shR T a) Y

theorem chart_aux (γ : ℝ) (hv : Lat U G v) (d : ℝ) :
    ∀ᵐ p ∂fieldSample U G, Continuous (firstHit v d p.1) ∧ ∀ T a : ℝ,
      chg γ U (mulChart (Real.exp T)) (shift (radField γ (firstHit v d p.1) p.2) (-a)) =
        radField γ (seenFrom (firstHit v d p.1) p.2 T a).1 (seenFrom (firstHit v d p.1) p.2 T a).2 := by
  filter_upwards [ae_sample (S04B1.ae_zero v d), ae_sample (ae_tme_hp (pos_of_lat hv).le d)] with p h0 h1
  refine ⟨S04B1.continuous_firstHit h0, fun T a => ?_⟩
  rw [firstHit_eq h0, seenFrom_coe]
  exact chart_eq γ (conf_dil hv T) h1 a (h1.shR T a) p.2

end MoT.S04L4
