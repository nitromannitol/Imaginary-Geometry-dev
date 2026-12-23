import IGBlueprint.Lib.N47_2FinRnd
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N33_1FinBdField

/-!
# Node 47.2: `PlaceStep`, the chart of a candidate in the disc

The frame of a candidate is a homeomorphism of the sphere which keeps the closed half-plane and its interior; `roundIn u` is the round
chart. So `d.place u` is a homeomorphism of the closed half-plane onto the closed disc, and it sends infinity to the opening.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

/-- What a boundary Möbius map does. -/
structure Turn (g : SphereMap) : Prop where
  cont : Continuous g
  inj : Function.Injective g
  image : g '' half = half

theorem Turn.comp {g h : SphereMap} (hg : Turn g) (hh : Turn h) : Turn (g ∘ h) :=
  ⟨hg.cont.comp hh.cont, hg.inj.comp hh.inj, by rw [image_comp, hh.image, hg.image]⟩

theorem Turn.maps {g : SphereMap} (hg : Turn g) : MapsTo g half half := fun _ hx => hg.image ▸ mem_image_of_mem g hx

theorem Turn.maps' {g : SphereMap} (hg : Turn g) : MapsTo g (closure half) (closure half) := hg.maps.closure hg.cont

theorem Turn.bij {g : SphereMap} (hg : Turn g) : BijOn g half half := ⟨hg.maps, hg.inj.injOn, hg.image.ge⟩

theorem turn_id : Turn id := ⟨continuous_id, Function.injective_id, image_id _⟩

theorem turn_exchange : Turn exchange := by
  refine ⟨N17_2Rev.continuous_exchange, N7_1C.exchange_injective, ?_⟩
  refine Subset.antisymm (image_subset_iff.2 N17_2Raw.mapsTo_exchange_half) fun x hx => ?_
  exact ⟨exchange x, N17_2Raw.mapsTo_exchange_half hx, N3_2.exchange_exchange x⟩

theorem turn_translate (x : ℝ) : Turn (translate (x : ℂ)) := by
  refine ⟨N5_2.continuous_translate _, N5_2L.translate_injective _, ?_⟩
  refine Subset.antisymm (image_subset_iff.2 (N5_2L.translate_half (by simp))) ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz' : 0 < z.im := hz
  exact ⟨pt (z - x), ⟨_, show 0 < (z - x).im by simpa using hz', rfl⟩, by
    show pt (z - x + x) = pt z
    rw [sub_add_cancel]⟩

theorem turn_target {e : ℝ} (he : e ≠ 0) : Turn (targetMap e) := by
  have hm : ∀ {e : ℝ}, e ≠ 0 → MapsTo (targetMap e) half half := by
    rintro e he _ ⟨z, hz, rfl⟩
    have hz' : 0 < z.im := hz
    have h1 : (e : ℂ) + z ≠ 0 := fun h => by
      have := congrArg Complex.im h
      simp at this; linarith
    have h2 : z ≠ -(e : ℂ) := fun h => h1 (by rw [h]; ring)
    have h3 : targetMap e (pt z) = pt (e * z / (e + z)) := ite_eq_right h2
    rw [h3]
    refine ⟨_, ?_, rfl⟩
    show 0 < (e * z / (e + z)).im
    have h4 : (e : ℂ) * z / (e + z) = (e * z * star ((e : ℂ) + z)) / (Complex.normSq (e + z) : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]
      have h5 : star ((e : ℂ) + z) ≠ 0 := star_ne_zero.2 h1
      show _ = _ / (star ((e : ℂ) + z) * _)
      field_simp
    rw [h4, Complex.div_ofReal_im]
    refine div_pos ?_ (Complex.normSq_pos.2 h1)
    have : (e * z * star ((e : ℂ) + z)).im = e ^ 2 * z.im := by simp; ring
    rw [this]; positivity
  have hn : -e ≠ 0 := neg_ne_zero.2 he
  have hinv : ∀ x, targetMap (-e) (targetMap e x) = x := fun x => by
    have := N33_1Fin.targetMap_inv hn x
    rwa [neg_neg] at this
  refine ⟨N33_1Fin.continuous_targetMap he, Function.LeftInverse.injective hinv, ?_⟩
  exact Subset.antisymm (image_subset_iff.2 (hm he)) fun x hx =>
    ⟨targetMap (-e) x, hm hn hx, N33_1Fin.targetMap_inv he x⟩

theorem value_ne_zero {e : Sph} (he : e ∈ frontier half) (h0 : e ≠ pt 0) (hp : e ≠ pole) : (value e).re ≠ 0 := by
  rcases N17_2Far.frontier_half_cases he with rfl | ⟨t, rfl⟩
  · exact absurd rfl hp
  · show ((t : ℝ) : ℂ).re ≠ 0
    rw [Complex.ofReal_re]
    rintro rfl
    exact h0 (by simp)

theorem turn_frame {d : Candidate} (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) : Turn d.frame := by
  unfold Candidate.frame
  refine Turn.comp ?_ (turn_exchange.comp (turn_translate d.x))
  split_ifs with h
  · exact turn_id
  · exact turn_target (value_ne_zero he h0 h)

theorem frame_pole {d : Candidate} (he : d.e ∈ frontier half) (h0 : d.e ≠ pt 0) : d.frame pole = pt 0 := by
  show (if d.e = pole then id else targetMap (value d.e).re) (exchange (translate (d.x : ℂ) pole)) = _
  rw [N59_2Fin.translate_pole, N59_2Fin.exchange_pole]
  split_ifs with h
  · rfl
  · have h1 : (0 : ℂ) ≠ -((value d.e).re : ℂ) := fun h1 => value_ne_zero he h0 h (by
      have := congrArg Complex.re h1
      simpa using this)
    show (if (0 : ℂ) = -((value d.e).re : ℂ) then pole else _) = _
    rw [ite_eq_right h1]; simp

/-- **The chart of a candidate in the disc.** -/
theorem placeStep : PlaceStep := by
  intro d u hu he h0
  have h := turn_frame he h0
  refine ⟨(continuousOn_roundIn hu).comp h.cont.continuousOn h.maps', (injOn_roundIn hu).comp h.inj.injOn h.maps',
    (bijOn_roundIn hu).comp h.bij, ?_⟩
  show roundIn u (d.frame pole) = _
  rw [frame_pole he h0, roundIn_zero hu]

end IGBlueprint.Lib.N47_2Fin

