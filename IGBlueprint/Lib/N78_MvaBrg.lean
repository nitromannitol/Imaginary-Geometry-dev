import IGBlueprint.Lib.N78_MvaChr
import IGBlueprint.Lib.N78_McoLoc

/-!
# Node 78.1: a mean which is odd at the banks has the old values there

`inherit_lim`: from `inheritsOn` to a limit, in the chart of a component.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mva

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib

/-- **The difference of the two densities tends to zero at the bank.** -/
theorem inherit_lim {S T : Set ℂ} (hT : IsOpen (H \ T)) (hST : S ⊆ T) {g g' : ℂ → ℝ} (hg : Harmonic (H \ S) g)
    (hg' : Harmonic (H \ T) g') (lg : LocallyIntegrableOn g (points hWin)) (lg' : LocallyIntegrableOn g' (points hWin))
    (h : inheritsOn (H \ S) (H \ T) (regular hWin g) (regular hWin g')) {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H)
    (hm : MapsTo φ H (H \ T)) {s t : ℝ} (hc : ContinuousOn φ (H ∪ bar s t)) (hb : ∀ x ∈ Ioo s t, φ (x : ℂ) ∈ S ∨ (φ (x : ℂ)).im = 0) {x : ℝ}
    (hx : x ∈ Ioo s t) : Tendsto (fun u => g' (φ u) - g (φ u)) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hr : 0 < min (x - s) (t - x) := lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2)
  set r := min (x - s) (t - x) with hrd
  have hsub : H \ T ⊆ H \ S := sdiff_subset_sdiff_right hST
  let f : ℂ → ℂ := fun w => φ (x + w)
  have hsh : ∀ w ∈ halfDisk r, (x : ℂ) + w ∈ H := fun w hw => by
    show 0 < ((x : ℂ) + w).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact hw.1
  have hchart : bankChart (H \ S) r f := by
    refine ⟨hr, hd.comp ((differentiable_const _).add differentiable_id).differentiableOn hsh,
      fun a ha b hb hab => add_left_cancel (hi (hsh a ha) (hsh b hb) hab), fun w hw => hsub (hm (hsh w hw)), fun y hy L hL hLc => ?_⟩
    have hy' : x + y ∈ Ioo s t := by
      have h1 := (lt_min_iff.1 hy.2).1
      have h2 := (lt_min_iff.1 hy.2).2
      have h3 := (lt_min_iff.1 (neg_lt.1 hy.1)).1
      exact ⟨by linarith, by linarith⟩
    have hout : φ ((x + y : ℝ) : ℂ) ∉ L := fun h1 => by
      rcases hb _ hy' with h2 | h2
      · exact (hL h1).2 h2
      · have h3 : 0 < (φ ((x + y : ℝ) : ℂ)).im := (hL h1).1
        exact h3.ne' h2
    have h1 : Tendsto (fun w : ℂ => (x : ℂ) + w) (𝓝[halfDisk r] (y : ℂ)) (𝓝[H] ((x + y : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono hsh⟩
      have : ContinuousAt (fun w : ℂ => (x : ℂ) + w) y := by fun_prop
      have h4 := this.tendsto
      rw [← Complex.ofReal_add] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto φ (𝓝[H] ((x + y : ℝ) : ℂ)) (𝓝 (φ ((x + y : ℝ) : ℂ))) := (hc _ (.inr ⟨_, hy', rfl⟩)).mono_left (nhdsWithin_mono _ subset_union_left)
    exact (h2.comp h1).eventually (hLc.isClosed.isOpen_compl.mem_nhds hout)
  obtain ⟨u, u1, u2, u3⟩ := h r f hchart (fun w hw => hm (hsh w hw)) (r / 2) ⟨by linarith, by linarith⟩
  have h2r : 0 < r / 2 := by linarith
  have h0 : u 0 = 0 := by
    have := u3 0 (mem_ball_self h2r)
    rw [star_zero] at this
    linarith
  have hval : ∀ y ∈ H \ T, hvalue (regular hWin g' - regular hWin g) y = g' y - g y := fun y hy =>
    N27_3K1.hvalue_sub hT sdiff_subset hg' (fun y hy => hg y (hsub hy)) (fun φ _ => N25_2.regular_apply lg' φ) (fun φ _ => N25_2.regular_apply lg φ) hy
  have hcu : ContinuousAt u 0 := (u1 0 (mem_ball_self h2r)).1.continuousAt
  have hinv : Tendsto (fun y : ℂ => y - x) (𝓝[H] (x : ℂ)) (𝓝[halfDisk (r / 2)] 0) := by
    have h1 : Tendsto (fun y : ℂ => y - x) (𝓝 (x : ℂ)) (𝓝 0) := by
      have : ContinuousAt (fun y : ℂ => y - x) x := by fun_prop
      simpa using this.tendsto
    refine tendsto_nhdsWithin_iff.2 ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, (h1.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds (0 : ℂ) h2r)] with y hy hy2
    refine ⟨?_, hy2⟩
    show 0 < (y - (x : ℂ)).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hy
  have h5 := (hcu.tendsto.mono_left nhdsWithin_le_nhds).comp hinv
  rw [h0] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hinv.eventually self_mem_nhdsWithin] with y hy hy2
  have h6 := u2 hy2
  have h7 : f (y - x) = φ y := by show φ (x + (y - x)) = φ y; rw [add_sub_cancel]
  rw [Function.comp_apply, h6, Function.comp_apply, h7]
  exact hval _ (hm hy)

/-- **`Follows`** from the oddness at the banks. -/
theorem follows_of {q : ℝ} {S T : Set ℂ} (hS : IsOpen (H \ S)) (hT : IsOpen (H \ T)) (hA : N78_Mco.Attached S) (hST : S ⊆ T) {g g' : ℂ → ℝ}
    (hg : Harmonic (H \ S) g) (hg' : Harmonic (H \ T) g') (lg : LocallyIntegrableOn g (points hWin)) (lg' : LocallyIntegrableOn g' (points hWin))
    (h : inheritsOn (H \ S) (H \ T) (regular hWin g) (regular hWin g')) : Follows q S T g g' := by
  intro φ a hc s t _ hcont hb s₁ t₁ h1 h2 h3
  obtain ⟨ψ, b, m, μ, tw⟩ := exists_twin hS hA hST hc hcont hb h1 h2 h3
  obtain ⟨z₀, -, hd, hi, him, -⟩ := hc
  exact ⟨ψ, b, m, tw.moved fun x hx => inherit_lim hT hST hg hg' lg lg' h hd hi
    (fun u hu => connectedComponentIn_subset _ _ (him ▸ mem_image_of_mem φ hu)) hcont hb ⟨h1.trans hx.1, hx.2.trans h3⟩⟩

end IGBlueprint.Lib.N78_Mva
