import IGBlueprint.Lib.N78_MzgLoc
import IGBlueprint.Lib.N78_MzoStp

/-!
# Node 78.1, `cx_mass`: `FarStep`, near a point of a run

`near_diff`: along a run of a simple line `X` the two densities `g` (off `R`) and `gX` (off `X`) have the same boundary values, also if the chart of `R` meets another part of `X`.
`val_of`: values of `gX` in a chart are values of `g`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzo

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mzg IGBlueprint.Lib.N78_Mvc

variable {φ : ℂ → ℂ} {a : ℂ → ℝ} {s t : ℝ} {X : Curve} {τ : ℝ → ℝ}

/-- The points of a run are on the removed set or on the wall. -/
theorem on_edge {R : Set ℂ} (hR : IsOpen (H \ R)) (hch : IsChart R φ a) (hc : ContinuousOn φ (H ∪ bar s t)) {x : ℝ} (hx : x ∈ Ioo s t) : φ (x : ℂ) ∉ H \ R := by
  intro hH
  obtain ⟨z₀, hz₀, hd, hi, him, la⟩ := hch
  have hD : IsOpen (connectedComponentIn (H \ R) (φ x)) := hR.connectedComponentIn
  have := bot_real x
  obtain ⟨u, hu1, hu2⟩ := (((lim_at hc hx).eventually (hD.mem_nhds (mem_connectedComponentIn hH))).and self_mem_nhdsWithin).exists
  have h3 : φ u ∈ connectedComponentIn (H \ R) z₀ := him ▸ mem_image_of_mem φ hu2
  have h4 : connectedComponentIn (H \ R) z₀ = connectedComponentIn (H \ R) (φ x) := (connectedComponentIn_eq h3).trans (connectedComponentIn_eq hu1).symm
  exact off_image hd hi hc hx (by rw [him, h4]; exact mem_connectedComponentIn hH)

/-- **The same boundary values near a point of a run.** -/
theorem near_diff {R : Set ℂ} {g gX : ℂ → ℝ} (hX : X.Simple) (hR : IsOpen (H \ R))
    (hsame : SameAt (H \ (R ∪ X.finiteTrace)) R X.finiteTrace g gX) (hch : IsChart R φ a) (hc : ContinuousOn φ (H ∪ bar s t)) (h : OnWide φ X τ s t)
    (hm : StrictMonoOn τ (Ioo s t) ∨ StrictAntiOn τ (Ioo s t)) {x₀ : ℝ} (hx : x₀ ∈ Ioo s t) :
    Tendsto (fun u => g (φ u) - gX (φ u)) (𝓝[H] (x₀ : ℂ)) (𝓝 0) := by
  have hbd := fun x (hx : x ∈ Ioo s t) => on_edge hR hch hc hx
  obtain ⟨z₀, hz₀, hd, hi, him, la⟩ := hch
  have hφR : MapsTo φ H (H \ R) := fun u hu => connectedComponentIn_subset _ _ (him ▸ mem_image_of_mem φ hu)
  obtain ⟨r₀, hr₀, hoff⟩ := off_near hX hd hi hc h hm hx
  set ρ := min r₀ (min (x₀ - s) (t - x₀)) with hρd
  have hρ : 0 < ρ := lt_min hr₀ (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2))
  have hρ1 : ρ ≤ r₀ := min_le_left _ _
  have hρ2 : ρ ≤ x₀ - s := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ t - x₀ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨e, ed, ei, em, ec, m, m1, m2, m3, m4⟩ := N78_Mvq.exists_window x₀ hρ
  have emH : MapsTo e H H := fun u hu => (em hu).1
  have hmst : ∀ x ∈ Ioo (0 : ℝ) 2, m x ∈ Ioo s t := fun x hx' => ⟨by linarith [(m4 x hx').2.1], by linarith [(m4 x hx').2.2]⟩
  set f : ℂ → ℂ := φ ∘ e with hf
  have fd : DifferentiableOn ℂ f H := hd.comp ed emH
  have fi : InjOn f H := hi.comp ei emH
  have fr : ∀ x ∈ Ioo (0 : ℝ) 2, f (x : ℂ) = φ ((m x : ℝ) : ℂ) := fun x hx' => by rw [hf, Function.comp_apply, (m4 x hx').1]
  have fc : ContinuousOn f (H ∪ bar 0 2) := hc.comp ec (by
    rintro u (hu | ⟨x, hx', rfl⟩)
    · exact .inl (emH hu)
    · exact .inr ⟨m x, hmst x hx', (m4 x hx').1.symm⟩)
  have fB : MapsTo f H (H \ (R ∪ X.finiteTrace)) := fun u hu => by
    have h1 := hφR (emH hu)
    exact ⟨h1.1, fun h2 => h2.elim h1.2 (hoff _ ⟨emH hu, ball_subset_ball hρ1 (em hu).2⟩)⟩
  have fS : ∀ x ∈ Ioo (0 : ℝ) 2, f (x : ℂ) ∈ X.finiteTrace := fun x hx' => ⟨_, (h.2 _ (hmst x hx')).1, by rw [fr x hx']; exact (h.2 _ (hmst x hx')).2.symm⟩
  have hin : ∀ x ∈ Ioo s t, φ (x : ℂ) ∈ R ∨ (φ (x : ℂ)).im = 0 := fun x hx' => by
    by_contra hcon
    push Not at hcon
    have h1 : 0 ≤ (φ (x : ℂ)).im := by
      have := bot_real x
      exact ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (lim_at hc hx')) (by filter_upwards [self_mem_nhdsWithin] with u hu using le_of_lt (hφR hu).1)
    exact hbd x hx' ⟨lt_of_le_of_ne h1 (Ne.symm hcon.2), hcon.1⟩
  obtain ⟨C, hC⟩ := N27_1.exists_lift_H ed ei
  obtain ⟨n, m', -, -, w3, w4, Θ, w5⟩ := N78_Mvq.wall_lift ed emH ei hC (s := 0) (t := 2) two_pos fun x hx' => by
    have h1 := (Complex.continuous_im.tendsto _).comp (lim_at ec hx')
    rw [(m4 x hx').1, Complex.ofReal_im] at h1
    exact h1
  have i0 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by constructor <;> norm_num
  have hmm : m' 1 = m 1 := by
    have := bot_real 1
    have h1 := tendsto_nhds_unique ((w3 1 i0).mono_right nhdsWithin_le_nhds) (lim_at ec i0)
    rw [(m4 1 i0).1] at h1
    exact_mod_cast h1
  have key := hsame f fd fi fB 0 2 fc fS (fun x hx' => by rw [fr x hx']; exact hin _ (hmst x hx')) 1 i0
  obtain ⟨c1, c2⟩ := w5 1 i0
  rw [hmm, m3] at c1 c2
  refine (key.comp c1).congr' ?_
  filter_upwards [c2] with u hu
  show g (φ (e (Θ u))) - gX (φ (e (Θ u))) = _
  rw [hu]

/-- Values of `gX` along the runs are values of `g`. -/
theorem val_of {q θ : ℝ} {g gX : ℂ → ℝ} {c : Curve} {s' t' : ℝ} {m : ℤ} (h : FarVals q θ gX φ a c s' t' m s t)
    (hd : ∀ τ, N78_Mzd.Along φ c τ s t → StrictMonoOn τ (Ioo s t) ∨ StrictAntiOn τ (Ioo s t) →
      ∀ x ∈ Ioo s t, Tendsto (fun u => g (φ u) - gX (φ u)) (𝓝[H] (x : ℂ)) (𝓝 0)) : FarVals q θ g φ a c s' t' m s t := by
  have key : ∀ τ, N78_Mzd.Along φ c τ s t → StrictMonoOn τ (Ioo s t) ∨ StrictAntiOn τ (Ioo s t) → ∀ v, HasVal q gX φ a s t v → HasVal q g φ a s t v := by
    intro τ hτ hm v hv x hx
    have h1 := (hv x hx).add (hd τ hτ hm x hx)
    rw [add_zero] at h1
    exact h1.congr fun u => by ring
  intro τ hτ
  obtain ⟨h1, h2⟩ := h τ hτ
  exact ⟨fun hm => ⟨fun h3 => key τ hτ (.inl hm) _ ((h1 hm).1 h3), fun h3 => key τ hτ (.inl hm) _ ((h1 hm).2 h3)⟩,
    fun hm => ⟨fun h3 => key τ hτ (.inr hm) _ ((h2 hm).1 h3), fun h3 => key τ hτ (.inr hm) _ ((h2 hm).2 h3)⟩⟩

end IGBlueprint.Lib.N78_Mzo
