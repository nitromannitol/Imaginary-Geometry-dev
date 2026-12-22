import IGBlueprint.Lib.N4_1Mk

/-! Node 27.1 (board draft, igc-c2), I-c piece: the last clause of `Corridor.fits` (near each contact
`f` leaves every compact of `V`) follows from a continuous left inverse `φ : V → H` of the corridor
map on its outer region. In the 27.1 route `f` is the inverse uniformizing map of the slit window,
so `φ` is the uniformizing map. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- One real point: if `φ ∘ f = id` on `O`, `O` contains a punctured upper half-neighbourhood of `t`,
and `φ` is continuous on the compact `K` with values in `H`, then `f` eventually avoids `K` at `t`. -/
theorem eventually_not_mem_of_leftInv {f φ : ℂ → ℂ} {O : Set ℂ}
    (hinv : ∀ z ∈ O, φ (f z) = z) {K : Set ℂ} (hK : IsCompact K) (hφ : ContinuousOn φ K)
    (hφK : φ '' K ⊆ IGBlueprint.H) {t : ℝ} (hO : ∀ᶠ z in 𝓝[IGBlueprint.H] (t : ℂ), z ∈ O) :
    ∀ᶠ z in 𝓝[IGBlueprint.H] (t : ℂ), f z ∉ K := by
  have hc : IsClosed (φ '' K) := (hK.image_of_continuousOn hφ).isClosed
  have ht : (t : ℂ) ∉ φ '' K := fun h => by
    have h' : 0 < ((t : ℂ)).im := hφK h
    simp at h'
  have h1 : ∀ᶠ z in 𝓝 (t : ℂ), z ∉ φ '' K := hc.isOpen_compl.mem_nhds ht
  filter_upwards [nhdsWithin_le_nhds h1, hO] with z hz1 hz2 hfz
  exact hz1 ⟨f z, hfz, hinv z hz2⟩

/-- Escape from a boundary limit outside `V`. -/
theorem eventually_not_mem_of_tendsto {f : ℂ → ℂ} {t : ℝ} {q : ℂ} {V K : Set ℂ} (hq : q ∉ V)
    (hf : Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q)) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∀ᶠ z in 𝓝[IGBlueprint.H] (t : ℂ), f z ∉ K :=
  hf (hK.isClosed.isOpen_compl.mem_nhds fun h => hq (hKV h))

theorem ofReal_mem_ball_of_mem_Ioo {x r t : ℝ} (ht : t ∈ Ioo (x - r) (x + r)) :
    (t : ℂ) ∈ Metric.ball (x : ℂ) r := by
  rw [Metric.mem_ball, Complex.dist_of_im_eq (z := (t : ℂ)) (w := (x : ℂ)) (by simp),
    Complex.ofReal_re, Complex.ofReal_re, Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [ht.1, ht.2]

/-- **Escape clause of `Corridor.fits`.** It holds for any corridor whose map has a continuous left
inverse `φ : V → H` on its outer region, given the collar inclusions at the contacts. -/
theorem corridor_escape {C : Corridor} {V : Window} {φ : ℂ → ℂ}
    (hinv : ∀ z ∈ points C.outer, φ (C.f z) = z) (hφ : ContinuousOn φ (points V))
    (hφV : MapsTo φ (points V) IGBlueprint.H)
    (hcol : ∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ Metric.ball (x : ℂ) r ∩ IGBlueprint.H ⊆ points C.outer) :
    ∀ x ∈ C.contacts, ∃ r : ℝ, 0 < r ∧ Metric.ball (x : ℂ) r ∩ IGBlueprint.H ⊆ points C.outer ∧
      ∀ t ∈ Ioo (x - r) (x + r), ∀ K ⊆ points V, IsCompact K →
        ∀ᶠ z in 𝓝[IGBlueprint.H] (t : ℂ), C.f z ∉ K := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := hcol x hx
  refine ⟨r, hr, hball, fun t ht K hKV hK => ?_⟩
  have hO : ∀ᶠ z in 𝓝[IGBlueprint.H] (t : ℂ), z ∈ points C.outer := by
    have hb : ∀ᶠ z in 𝓝 (t : ℂ), z ∈ Metric.ball (x : ℂ) r :=
      Metric.isOpen_ball.mem_nhds (ofReal_mem_ball_of_mem_Ioo ht)
    filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with z hz1 hz2
    exact hball ⟨hz1, hz2⟩
  exact eventually_not_mem_of_leftInv hinv hK (hφ.mono hKV)
    (fun _ ⟨w, hw, hwz⟩ => hwz ▸ hφV (hKV hw)) hO

end IGBlueprint.Lib.N27_1
