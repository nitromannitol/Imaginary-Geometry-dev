import IGBlueprint.Lib.N27_4_FlatReflect
import IGBlueprint.Lib.N27_4_DiskAtlas
import IGBlueprint.Lib.N79_1Cut
import IGBlueprint.Lib.N4_5

/-!
# Step 1a of 79.1, `StartStep`: the chart of a band near the mark

`z ↦ spin s y z = -i s z + i y` sends the half disc of radius 4 into the band, with the real line on the inner edge. Read in the chart
of the band it extends by reflection to an injective map `G` of the disc of radius 4 which fixes 0 and is real and increasing on the
real line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint

/-- The common coordinate at the height `y` of the inner edge. -/
def spin (s y : ℝ) (z : ℂ) : ℂ := -Complex.I * (s * z) + y * Complex.I

theorem spin_re (s y : ℝ) (z : ℂ) : (spin s y z).re = s * z.im := by simp [spin]
theorem spin_im (s y : ℝ) (z : ℂ) : (spin s y z).im = y - s * z.re := by simp [spin]; ring
theorem spin_zero (s y : ℝ) : spin s y 0 = y * Complex.I := by simp [spin]
theorem spin_diff (s y : ℝ) : Differentiable ℂ (spin s y) := by unfold spin; fun_prop
theorem spin_deriv (s y : ℝ) (z : ℂ) : HasDerivAt (spin s y) (-Complex.I * s) z := by
  have h := (((hasDerivAt_id z).const_mul (s : ℂ)).const_mul (-Complex.I)).add_const ((y : ℂ) * Complex.I)
  rwa [mul_one] at h
theorem spin_inj {s : ℝ} (hs : s ≠ 0) (y : ℝ) : Function.Injective (spin s y) := fun a b h => by
  have h1 := add_right_cancel h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs) (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h1)

variable {f : SphereMap} {B : Set ℂ} {x y' : Sph}

theorem chart_pt (hf : ChordChart f (pt '' B) x y') {z : ℂ} (hz : z ∈ H) : localCoord f z ∈ B ∧ f (pt z) = pt (localCoord f z) := by
  obtain ⟨w, hw, e⟩ := hf.1.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have h1 : localCoord f z = w := by show value (f (pt z)) = w; rw [← e]; rfl
  rw [h1]; exact ⟨hw, e.symm⟩

theorem chart_diff (hf : ChordChart f (pt '' B) x y') : DifferentiableOn ℂ (localCoord f) H := fun z hz =>
  (hf.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [(chart_pt hf hz).2]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt

theorem chart_inj (hf : ChordChart f (pt '' B) x y') : InjOn (localCoord f) H := fun a ha b hb h => by
  have h1 : f (pt a) = f (pt b) := by rw [(chart_pt hf ha).2, (chart_pt hf hb).2, h]
  exact OnePoint.coe_injective (hf.1.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h1)

/-- The inverse of the chart, in the plane. -/
def inv (f : SphereMap) : ℂ → ℂ := localCoord (InverseOn f half)

theorem inv_spec (hf : ChordChart f (pt '' B) x y') {w : ℂ} (hw : w ∈ B) : inv f w ∈ H ∧ localCoord f (inv f w) = w := by
  obtain ⟨p, hp, e⟩ := hf.1.1.2.2.1.surjOn (mem_image_of_mem pt hw)
  have h := Classical.epsilon_spec (p := fun x => x ∈ half ∧ f x = pt w) ⟨p, hp, e⟩
  obtain ⟨⟨z, hz, h1⟩, h2⟩ := h
  have h3 : inv f w = z := by
    show value (InverseOn f half (pt w)) = z
    unfold InverseOn
    rw [← h1]; rfl
  rw [h3]
  refine ⟨hz, ?_⟩
  show value (f (pt z)) = w
  rw [h1, h2]; rfl

theorem inv_diff (hf : ChordChart f (pt '' B) x y') : DifferentiableOn ℂ (inv f) B := by
  have h := N79_1Cut.isOpen_image_and_inverse QuantumZipper.isOpen_H (chart_diff hf) (chart_inj hf)
  have hB : B ⊆ localCoord f '' H := fun w hw => ⟨_, inv_spec hf hw⟩
  refine (h.2.mono hB).congr fun w hw => ?_
  have h1 := inv_spec hf hw
  have h2 := Function.invFunOn_mem (hB hw)
  exact chart_inj hf h1.1 h2 (h1.2.trans (Function.invFunOn_eq (hB hw)).symm)

theorem inv_inj (hf : ChordChart f (pt '' B) x y') : InjOn (inv f) B := fun a ha b hb h => by
  rw [← (inv_spec hf ha).2, ← (inv_spec hf hb).2, h]

/-- At a point of the edge other than the end the inverse of the chart has imaginary part tending to 0. -/
theorem inv_edge (hf : ChordChart f (pt '' B) x y') {w0 : ℂ} (h0 : w0 ∉ B) (hy : y' ≠ pt w0) :
    Tendsto (fun w => (inv f w).im) (𝓝[B] w0) (𝓝 0) := by
  have hpos : ∀ᶠ w in 𝓝[B] w0, 0 < (inv f w).im := by
    filter_upwards [self_mem_nhdsWithin] with w hw using (inv_spec hf hw).1
  refine tendsto_order.2 ⟨fun a ha => hpos.mono fun w hw => ha.trans hw, fun e he => ?_⟩
  set K : Set Sph := pt '' {z : ℂ | e ≤ z.im} ∪ {pole} with hK
  have hKc : IsClosed K := by
    have hopen : IsOpen {z : ℂ | z.im < e} := isOpen_lt Complex.continuous_im continuous_const
    have h1 : K = (pt '' {z : ℂ | z.im < e})ᶜ := by
      ext p
      induction p using OnePoint.rec with
      | infty => exact iff_of_true (Or.inr rfl) (by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h)
      | coe z =>
        constructor
        · rintro (⟨w, hw, h⟩ | h)
          · rintro ⟨v, hv, h'⟩
            have h2 : w = v := OnePoint.coe_injective (h.trans h'.symm)
            subst h2
            exact absurd (show w.im < e from hv) (not_lt.2 (show e ≤ w.im from hw))
          · exact absurd h (OnePoint.coe_ne_infty z)
        · intro h
          exact Or.inl ⟨z, show e ≤ z.im from not_lt.1 fun h' => h ⟨z, h', rfl⟩, rfl⟩
    rw [h1]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ hopen).isClosed_compl
  have hKs : K ⊆ closure half := by
    rintro p (⟨z, hz, rfl⟩ | rfl)
    · exact subset_closure ⟨z, he.trans_le hz, rfl⟩
    · exact N4_5.pole_mem_closure_half
  have h2 : pt w0 ∉ f '' K := by
    rintro ⟨p, ⟨z, hz, rfl⟩ | rfl, h⟩
    · obtain ⟨h3, h4⟩ := chart_pt hf (he.trans_le hz : (0:ℝ) < z.im)
      exact h0 (OnePoint.coe_injective (h4.symm.trans h) ▸ h3)
    · exact hy (hf.2.2.symm.trans h)
  have h3 : IsClosed (f '' K) := (hKc.isCompact.image_of_continuousOn (hf.1.2.mono hKs)).isClosed
  have h4 : ∀ᶠ w in 𝓝 w0, pt w ∉ f '' K :=
    (OnePoint.continuous_coe.tendsto w0).eventually (h3.isOpen_compl.mem_nhds h2)
  filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with w h5 h6
  by_contra h7
  obtain ⟨h8, h9⟩ := inv_spec hf h6
  exact h5 ⟨pt (inv f w), Or.inl ⟨_, not_lt.1 h7, rfl⟩, by rw [(chart_pt hf h8).2, h9]⟩

end IGBlueprint.Lib.N79_1PosSta
