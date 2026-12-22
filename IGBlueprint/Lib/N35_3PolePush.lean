import IGBlueprint.Targets
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.Lib.N61_1F
import IGBlueprint.Lib.N61_1C

/-!
# Node 35.3: the pair of path and field seen from a boundary target

* `targetMap_eq`: the target map is a chain of translations, a dilation and the exchange.
* `continuous_targetMap`, `targetMap_neg_comp`: it is continuous on the sphere, and the map with
  the opposite target is its inverse, also at the pole and at infinity.
* `polePush35`: the pulled boundary target and the pulled field have the coupled pair law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

theorem continuous_translate (a : ℂ) : Continuous (translate a) :=
  (Homeomorph.addRight a).onePointCongr.continuous

theorem exchange_pt {z : ℂ} (hz : z ≠ 0) : exchange (pt z) = pt (-z⁻¹) := by
  change dilation (-1) (if z = 0 then pole else pt z⁻¹) = _
  rw [if_neg hz]
  change pt (((-1 : ℝ) : ℂ)*z⁻¹) = _
  congr 1
  push_cast
  ring

theorem exchange_zero : exchange (pt 0) = pole := by
  change dilation (-1) (if (0 : ℂ) = 0 then pole else pt (0 : ℂ)⁻¹) = _
  rw [if_pos rfl]
  rfl

theorem exchange_pole : exchange pole = pt 0 := by
  change pt (((-1 : ℝ) : ℂ)*0) = _
  rw [mul_zero]

theorem targetMap_eq {e : ℝ} (he : e ≠ 0) :
    targetMap e = translate (e : ℂ) ∘ exchange ∘ dilation ((e^2)⁻¹) ∘ translate (e : ℂ) := by
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he
  funext x
  refine OnePoint.rec ?_ (fun z => ?_) x
  · change realPt e = translate (e : ℂ) (exchange pole)
    rw [exchange_pole]
    change pt (e : ℂ) = pt (0 + (e : ℂ))
    rw [zero_add]
  · change (if z = -(e : ℂ) then pole else pt (e*z/(e+z))) =
      translate (e : ℂ) (exchange (pt ((((e^2)⁻¹ : ℝ) : ℂ)*(z+e))))
    by_cases h : z = -(e : ℂ)
    · rw [if_pos h, h, neg_add_cancel, mul_zero, exchange_zero]
      rfl
    · have h1 : z + (e : ℂ) ≠ 0 := fun h0 => h (eq_neg_of_add_eq_zero_left h0)
      have h2 : (e : ℂ) + z ≠ 0 := by rwa [add_comm]
      rw [if_neg h, exchange_pt (mul_ne_zero (Complex.ofReal_ne_zero.2
        (inv_ne_zero (pow_ne_zero 2 he))) h1)]
      change _ = pt (_ + (e : ℂ))
      congr 1
      push_cast
      field_simp
      ring

theorem continuous_exchange : Continuous exchange :=
  (N61_1.continuous_dilation (by norm_num)).comp SphereTopology.continuous_invert

theorem continuous_targetMap {e : ℝ} (he : e ≠ 0) : Continuous (targetMap e) := by
  rw [targetMap_eq he]
  exact (continuous_translate _).comp (continuous_exchange.comp
    ((N61_1.continuous_dilation (inv_ne_zero (pow_ne_zero 2 he))).comp (continuous_translate _)))

theorem targetMap_neg_comp {e : ℝ} (he : e ≠ 0) : targetMap (-e) ∘ targetMap e = id := by
  have he' : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he
  funext x
  refine OnePoint.rec ?_ (fun z => ?_) x
  · change (if (e : ℂ) = -((-e : ℝ) : ℂ) then pole else pt _) = pole
    rw [if_pos (by push_cast; ring)]
  · change targetMap (-e) (if z = -(e : ℂ) then pole else pt (e*z/(e+z))) = pt z
    by_cases h : z = -(e : ℂ)
    · rw [if_pos h, h]
      change pt ((-e : ℝ) : ℂ) = _
      rw [Complex.ofReal_neg]
    · have h2 : (e : ℂ) + z ≠ 0 := fun h0 => h (eq_neg_of_add_eq_zero_right h0)
      have h3 : (e : ℂ) - e*z/(e+z) ≠ 0 := by
        have : (e : ℂ) - e*z/(e+z) = e^2/(e+z) := by field_simp; ring
        rw [this]
        exact div_ne_zero (pow_ne_zero 2 he') h2
      have h4 : (e : ℂ)*z/(e+z) ≠ -((-e : ℝ) : ℂ) := fun h0 => h3 (by
        rw [h0]
        push_cast
        ring)
      rw [if_neg h]
      change (if (e : ℂ)*z/(e+z) = -((-e : ℝ) : ℂ) then pole else
        pt (((-e : ℝ) : ℂ)*(e*z/(e+z))/(((-e : ℝ) : ℂ)+e*z/(e+z)))) = _
      rw [if_neg h4]
      congr 1
      have h5 : ((-e : ℝ) : ℂ)+e*z/(e+z) ≠ 0 := fun h0 => h3 (by
        rw [Complex.ofReal_neg] at h0
        linear_combination -h0)
      rw [div_eq_iff h5]
      push_cast
      field_simp
      ring

theorem polePush35 (K : ℝ) (w : Word) (hK : 0 < K) (e : ℝ) (he : e ≠ 0)
    (hl : (w.retarget K e).legal)
    (hp : HasLawOn (w.field K) (targetField K e) ((w.retarget K e).field K)) :
    HasLawOn (w.field K) (fun h => ((boundaryTarget K w e h).map (targetMap (-e)),
      targetField K e h)) (paired K (w.retarget K e)) := by
  set a := w.retarget K e with ha
  obtain ⟨hG, hGa⟩ := N5_4.fieldGraph_graphPath hK hl.1
  have hfun : (fun h => ((boundaryTarget K w e h).map (targetMap (-e)), targetField K e h)) =
      (fun x : HField => (graphPath K a x, x)) ∘ targetField K e := by
    funext h
    refine Prod.ext ?_ rfl
    change ((graphPath K a (targetField K e h)).map (targetMap e)).map (targetMap (-e)) =
      graphPath K a (targetField K e h)
    rw [N61_1.map_comp_curve (continuous_targetMap he) (continuous_targetMap (neg_ne_zero.2 he)),
      targetMap_neg_comp he, N61_1.map_id_curve]
  have hm : Measurable (fun x : HField => (graphPath K a x, x)) := hG.prodMk measurable_id
  rw [hfun]
  refine ⟨hm.comp_aemeasurable hp.1, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hp.1, hp.2,
    ← N4_1.paired_snd' hK hl.1, Measure.map_map hm measurable_snd]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [hGa] with x hx
  exact Prod.ext hx rfl

end IGBlueprint.Lib.N35_3
