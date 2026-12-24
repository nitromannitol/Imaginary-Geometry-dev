import IGBlueprint.Lib.N46_3FinGdXScl
import IGBlueprint.Lib.N28_4FinRkC
import IGBlueprint.Lib.N40_2RepOrg
import IGBlueprint.SectorGaps
import IGBlueprint.Lib.N46_3FinEnd

/-!
# Node 46.3, `GoodStep`: the two walls at scale two

`upSet_add`, `downSet_add`: the sides of a translated proper line. `ae_wall`: the line of the ray from the origin at scale two is the translated line,
with the integer of the section. `ae_inside`: hence the same for the points of the strip.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (scaledRepresentative scaledOffset upSet downSet ProperLine cc_eq_of_split)
open IGBlueprint.Lib.N29_2 (angleOffset rep_raise_shift)

/-! ### Translated lines -/

variable {f g : ℝ → ℂ} {w : ℂ}

theorem range_add (f : ℝ → ℂ) (w : ℂ) : range (fun t => f t + w) = (fun z => z + w) '' range f := by
  ext z; constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩

/-- The complement and its two sides, translated. -/
theorem sides_add (hf : ProperLine f) (w : ℂ) : IsOpen ((fun z => z + w) '' upSet f) ∧ IsOpen ((fun z => z + w) '' downSet f) ∧
    Disjoint ((fun z => z + w) '' upSet f) ((fun z => z + w) '' downSet f) ∧
    (fun z => z + w) '' upSet f ∪ (fun z => z + w) '' downSet f = (range fun t => f t + w)ᶜ ∧
    IsPreconnected ((fun z => z + w) '' upSet f) ∧ IsPreconnected ((fun z => z + w) '' downSet f) := by
  obtain ⟨a, b, c, d, e, i, -⟩ := hf.sides
  have hc : Continuous fun z : ℂ => z + w := continuous_add_const w
  have hi : Function.Injective fun z : ℂ => z + w := add_left_injective w
  refine ⟨isOpenMap_add_right w _ a, isOpenMap_add_right w _ b, (disjoint_image_iff hi).2 c, ?_, e.image _ hc.continuousOn, i.image _ hc.continuousOn⟩
  rw [← image_union, d, range_add, image_compl_eq ⟨hi, fun z => ⟨z - w, sub_add_cancel z w⟩⟩]

theorem upSet_add (hf : ProperLine f) (w : ℂ) : upSet (fun t => f t + w) = (fun z => z + w) '' upSet f := by
  obtain ⟨a, b, c, d, e, i⟩ := sides_add hf w
  obtain ⟨H, hH⟩ := hf.exists_im_bound (-w.re) (-w.re)
  have key : ∀ y : ℝ, H + w.im ≤ y → (y : ℂ) * Complex.I ∈ (fun z => z + w) '' upSet f := fun y hy => by
    refine ⟨y * Complex.I - w, hf.mem_upSet_of_ray fun t ht => ?_, sub_add_cancel _ _⟩
    rintro ⟨s, hs⟩
    have h1 := hH s (by rw [hs]; simp)
    rw [hs] at h1
    have h2 := (abs_lt.1 h1).2
    simp at h2; linarith
  ext z; constructor
  · intro hz
    obtain ⟨y, h1, h2⟩ := (hz.and (eventually_ge_atTop (H + w.im))).exists
    rwa [cc_eq_of_split a b c d e (key y h2)] at h1
  · intro hz
    show ∀ᶠ y : ℝ in atTop, _
    filter_upwards [eventually_ge_atTop (H + w.im)] with y hy
    rwa [cc_eq_of_split a b c d e (key y hy)]

theorem downSet_add (hf : ProperLine f) (w : ℂ) : downSet (fun t => f t + w) = (fun z => z + w) '' downSet f := by
  obtain ⟨a, b, c, d, e, i⟩ := sides_add hf w
  obtain ⟨H, hH⟩ := hf.exists_im_bound (-w.re) (-w.re)
  have key : ∀ y : ℝ, y ≤ -H + w.im → (y : ℂ) * Complex.I ∈ (fun z => z + w) '' downSet f := fun y hy => by
    refine ⟨y * Complex.I - w, hf.mem_downSet_of_ray fun t ht => ?_, sub_add_cancel _ _⟩
    rintro ⟨s, hs⟩
    have h1 := hH s (by rw [hs]; simp)
    rw [hs] at h1
    have h2 := (abs_lt.1 h1).1
    simp at h2; linarith
  ext z; constructor
  · intro hz
    obtain ⟨y, h1, h2⟩ := (hz.and (eventually_le_atBot (-H + w.im))).exists
    rwa [cc_eq_of_split b a c.symm (by rw [union_comm]; exact d) i (key y h2)] at h1
  · intro hz
    show ∀ᶠ y : ℝ in atBot, _
    filter_upwards [eventually_le_atBot (-H + w.im)] with y hy
    rwa [cc_eq_of_split b a c.symm (by rw [union_comm]; exact d) i (key y hy)]

theorem up_range (h : range f = range g) : upSet f = upSet g := by unfold N29_1.upSet; rw [h]
theorem down_range (h : range f = range g) : downSet f = downSet g := by unfold N29_1.downSet; rw [h]

/-! ### The line of a ray from the origin -/

/-- The line of the ray of angle `θ`. -/
def wl (p : Seed) (θ : ℝ) (h : PlaneField) : ℝ → ℂ := (sheets p θ (originRay p θ h).sequence 0).pos

/-- Translation at scale two: the integer of the section is taken away. -/
def tw (m : ℤ) : ℂ := -(Real.log 2 : ℂ) - (m : ℂ) * fullTurn * Complex.I

theorem deck_eq (m : ℤ) (z : ℂ) : deck m z = z + (m : ℂ) * fullTurn * Complex.I := by unfold deck; ring

theorem inside_iff (p : Seed) (u : ℂ) (h : PlaneField) :
    stripInside p u h ↔ u ∈ upSet (wl p (π/2) h) ∧ u ∈ downSet (wl p (3*π/2) h) := Iff.rfl

variable {p : Seed}

/-- **A wall at scale two.** -/
theorem ae_wall (hp : p.good) (hq : p.q < 4) (θ : ℝ) : ∀ᵐ y ∂wpField p.r, ProperLine (wl p θ y.rep) ∧ ProperLine (wl p θ (dyadicField p y).rep) ∧
    range (wl p θ (dyadicField p y).rep) = range fun t => wl p θ y.rep t + tw (mm p y) := by
  have hr := N21_2.seed_r_pos hp
  have hF := N40_2Rep.planeVersion_spec hp hq
  have hInv := (IGBlueprint.n24_4 p hp).1
  obtain ⟨L, -, h1⟩ := N28_4Fin.Rk.exists_covariant_entrance_line_aligned hp hq hInv
  set c := θ * p.σ
  have hR := N29_1.measurable_modField_raise hr c
  have hmp : MeasurePreserving (fun h : WPField p.r => h.raise c) (wpField p.r) (wpField p.r) := ⟨hR, N29_1.wpField_map_raise hp c⟩
  have hD := dy_mp hp
  -- all facts on the field
  have h2 : ∀ᵐ x ∂entrance p, N29_1.TipProps x.1 := (ent_facts hp).mono fun _ h => h.2
  have h3 := h1.and h2
  rw [N29_2Closed.entrance_eq_map hp hF] at h3
  have h4 := hmp.quasiMeasurePreserving.ae (ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable h3)
  have h5 := hmp.quasiMeasurePreserving.ae (N29_2Closed.ae_planeVersion_dyadic hp hF hInv)
  have hal := (N40_2Rep.originRay_spec hp hq θ).2
  -- one field
  have key : ∀ y : WPField p.r, (planeVersion p (y.raise c)).generated → N29_1.TipProps (planeVersion p (y.raise c)) →
      (∀ i : ℤ, ((planeVersion p (y.raise c)).addIndex i).aligned p (y.raise c).rep → L (y.raise c) (planeVersion p (y.raise c)) =
        deck i ∘ (planeVersion p (y.raise c)).tipLog) →
      (originRay p θ y.rep).aligned p (shift y.rep c) →
      wl p θ y.rep = fun t => deck (angleOffset p c y) (L (y.raise c) (planeVersion p (y.raise c)) t) := by
    intro y a1 a2 a3 a4
    set e := planeVersion p (y.raise c)
    obtain ⟨j, hj⟩ : ∃ j : ℤ, originRay p θ y.rep = e.addIndex j := ⟨_, rfl⟩
    have hs : (y.raise c).rep = shift (shift y.rep c) ((-angleOffset p c y : ℤ) * p.r) := by
      rw [← rep_raise_shift hp c y, N25_2Pin.shift_shift]
      conv_lhs => rw [← N25_2Pin.shift_zero (y.raise c).rep]
      congr 1; push_cast; ring
    rw [hj] at a4
    have h6 := N29_1.aligned_add_int (N24_5Ray.atTip_of_generated a1 0).1 a4 (-angleOffset p c y)
    rw [← hs] at h6
    rw [a3 _ h6]
    show (Passage.logLine ⊤ (originRay p θ y.rep).sequence p θ 0).pos = _
    rw [hj, N29_1.logLine_pos a2 j 0 ⊤ rfl p θ]
    funext t
    show _ = deck _ (deck _ _)
    rw [N46_2Fin.deck_add', add_zero]
    show deck j _ = _
    congr 1; ring
  filter_upwards [h4, h5, hal, hD.quasiMeasurePreserving.ae h4, hD.quasiMeasurePreserving.ae hal] with y ⟨⟨b1, b2, _, b3, b4, b5⟩, b6⟩ b7 b8 ⟨⟨c1, _, _, _, _, c5⟩, c6⟩ c8
  have e1 := key y b1 b6 b5 b8
  have e2 := key (dyadicField p y) c1 c6 c5 c8
  have e3 : (dyadicField p y).raise c = dyadicField p (y.raise c) := (N29_1.dyadicField_raise hp c y).symm
  rw [e3] at e2
  change planeVersion p (dyadicField p (y.raise c)) = _ at b7
  rw [b7] at e2
  have e4 := N29_1.scaledOffset_raise hp y c
  have pd : ∀ {f : ℝ → ℂ} (m : ℤ), ProperLine f → ProperLine fun t => deck m (f t) := fun m h => N29_2.properLine_deck h m
  refine ⟨e1 ▸ pd _ b2, e2 ▸ pd _ b3, ?_⟩
  rw [e1, e2]
  have e5 : (range fun t => deck (angleOffset p c (dyadicField p y)) (L (dyadicField p (y.raise c)) (dyadicRay (planeVersion p (y.raise c))) t)) =
      deck (angleOffset p c (dyadicField p y)) '' range (L (dyadicField p (y.raise c)) (dyadicRay (planeVersion p (y.raise c)))) := range_comp (deck (angleOffset p c (dyadicField p y))) _
  rw [e5]
  change range (L (dyadicField p (y.raise c)) (dyadicRay (planeVersion p (y.raise c)))) = _ at b4
  rw [b4, image_image, ← range_comp]
  congr 1; funext t
  show deck _ (L _ _ t + _) = deck _ (L _ _ t) + tw _
  rw [deck_eq, deck_eq, tw]
  have e6 : ((scaledOffset p (y.raise c) : ℤ) : ℂ) + (angleOffset p c y : ℂ) = (scaledOffset p y : ℂ) + (angleOffset p c (dyadicField p y) : ℂ) := by exact_mod_cast e4
  simp only [id]
  linear_combination (-(fullTurn : ℂ) * Complex.I) * e6

/-- **The points of the strip at scale two.** -/
theorem ae_inside (hp : p.good) (hq : p.q < 4) : ∀ᵐ y ∂wpField p.r, ∀ u : ℂ,
    stripInside p u y.rep ↔ stripInside p (u + tw (mm p y)) (dyadicField p y).rep := by
  filter_upwards [ae_wall hp hq (π/2), ae_wall hp hq (3*π/2)] with y ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ u
  have hi : Function.Injective fun z : ℂ => z + tw (mm p y) := add_left_injective _
  rw [inside_iff, inside_iff, up_range a3, down_range b3, upSet_add a1, downSet_add b1, hi.mem_set_image, hi.mem_set_image]

end IGBlueprint.Lib.N46_3Fin
