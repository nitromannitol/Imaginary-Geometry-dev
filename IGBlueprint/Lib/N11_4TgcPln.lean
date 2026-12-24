import IGBlueprint.Lib.N11_4RchJor
import IGBlueprint.Lib.N10_8FinSep
import IGBlueprint.Lib.N11_4AcoChg

/-! # Maps of the half plane into itself keep the order of three points of the line (node 11.4)

`Slot φ`: `φ` is continuous on the closed half plane, one to one on the open one, and takes it into itself; the pole is fixed.
* `Slot.between`: if `x₁` is not between `x₂` and `x₃`, then its value is not between theirs.
* `Slot.no_turn`: two such maps with the same value at `0` and increasing there do not take a point of the right ray and a point of the left ray to the
  same point of the line. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Tgc
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Rch (semi semi_cont semi_zero semi_one semi_im)

/-- A map of the half plane into itself with boundary values, which fixes the pole. -/
structure Slot (φ : SphereMap) : Prop where
  cont : ContinuousOn φ (closure half)
  maps : MapsTo φ half half
  inj : InjOn φ half
  fix : φ pole = pole

namespace Slot
variable {φ χ : SphereMap}

theorem fin_half {z : Sph} (h : z ∈ half) : pt (value z) = z ∧ 0 < (value z).im := by
  obtain ⟨w, hw, rfl⟩ := h; exact ⟨rfl, hw⟩

/-- **A point outside keeps its place.** -/
theorem between (h : Slot φ) {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ} (h23 : x₂ < x₃) (h1 : x₁ < x₂ ∨ x₃ < x₁) (e₁ : φ (realPt x₁) = realPt y₁) (e₂ : φ (realPt x₂) = realPt y₂)
    (e₃ : φ (realPt x₃) = realPt y₃) (hy : (y₂ < y₁ ∧ y₁ < y₃) ∨ (y₃ < y₁ ∧ y₁ < y₂)) : False := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  set m : ℝ := (x₂ + x₃) / 2 with hm
  set ρ : ℝ := (x₃ - x₂) / 2 with hρd
  have hρ : 0 < ρ := by rw [hρd]; linarith
  set F : ℂ → ℂ := fun z => value (φ (pt z)) with hF
  have Fu : ∀ {z : ℂ}, 0 < z.im → pt (F z) = φ (pt z) ∧ 0 < (F z).im := fun hz => fin_half (h.maps ⟨_, hz, rfl⟩)
  have cl : ∀ {z : ℂ}, 0 ≤ z.im → pt z ∈ closure half := fun hz => N10_8Fin.mem_closed.2 hz
  have F1 : F (x₁ : ℂ) = y₁ := by show value (φ (realPt x₁)) = _; rw [e₁]; rfl
  have F2 : F (x₂ : ℂ) = y₂ := by show value (φ (realPt x₂)) = _; rw [e₂]; rfl
  have F3 : F (x₃ : ℂ) = y₃ := by show value (φ (realPt x₃)) = _; rw [e₃]; rfl
  -- `F` is continuous where `φ` is finite
  have Fc : ∀ {S : Set ℂ}, (∀ z ∈ S, 0 < z.im ∨ z = x₁ ∨ z = x₂ ∨ z = x₃) → ContinuousOn F S := fun {S} hS z hz => by
    have cl' : ∀ w ∈ S, pt w ∈ closure half := fun w hw => by
      rcases hS w hw with k | rfl | rfl | rfl
      · exact cl k.le
      all_goals exact cl (by simp)
    have c1 : ContinuousWithinAt (fun w : ℂ => φ (pt w)) S z :=
      (h.cont _ (cl' z hz)).comp hpt.continuousWithinAt cl'
    have c2 : ContinuousAt value (φ (pt z)) := by
      rcases hS z hz with k | rfl | rfl | rfl
      · rw [← (Fu k).1]; exact N1_1.continuousAt_value _
      · rw [show pt (x₁ : ℂ) = realPt x₁ from rfl, e₁]; exact N1_1.continuousAt_value _
      · rw [show pt (x₂ : ℂ) = realPt x₂ from rfl, e₂]; exact N1_1.continuousAt_value _
      · rw [show pt (x₃ : ℂ) = realPt x₃ from rfl, e₃]; exact N1_1.continuousAt_value _
    exact ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => φ (pt w)) c2 c1
  -- the arc over `x₂, x₃`
  have s0 : semi m ρ 0 = (x₂ : ℂ) := by rw [semi_zero]; congr 1; rw [hm, hρd]; ring
  have s1 : semi m ρ 1 = (x₃ : ℂ) := by rw [semi_one]; congr 1; rw [hm, hρd]; ring
  have ar : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (semi m ρ t).im ∨ t = 0 ∨ t = 1 := fun t ht => by
    rcases ht.1.eq_or_lt with k | k
    · exact Or.inr (Or.inl k.symm)
    rcases ht.2.eq_or_lt with k' | k'
    · exact Or.inr (Or.inr k')
    · exact Or.inl (semi_im hρ ⟨k, k'⟩)
  have cA : ContinuousOn (fun t => F (semi m ρ t) - y₁) (Icc 0 1) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine (Fc (S := semi m ρ '' Icc 0 1) ?_).comp (semi_cont m ρ).continuousOn (mapsTo_image _ _)
    rintro _ ⟨t, ht, rfl⟩
    rcases ar t ht with k | rfl | rfl
    · exact Or.inl k
    · exact Or.inr (Or.inr (Or.inl s0))
    · exact Or.inr (Or.inr (Or.inr s1))
  -- the way from `x₁` to the pole
  have cB : ContinuousOn (fun t : ℝ => F ⟨x₁, t⟩ - y₁) (Ici 0) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine (Fc (S := (fun t : ℝ => (⟨x₁, t⟩ : ℂ)) '' Ici 0) ?_).comp ?_ (mapsTo_image _ _)
    · rintro _ ⟨t, ht, rfl⟩
      rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with k | k
      · exact Or.inr (Or.inl (Complex.ext rfl k.symm))
      · exact Or.inl k
    · have : (fun t : ℝ => (⟨x₁, t⟩ : ℂ)) = fun t : ℝ => (x₁ : ℂ) + t * Complex.I := by
        funext t; apply Complex.ext <;> simp
      show ContinuousOn (fun t : ℝ => (⟨x₁, t⟩ : ℂ)) _
      rw [this]; fun_prop
  have hcomp := isCompact_Icc.image_of_continuousOn cA
  obtain ⟨M, hM⟩ := hcomp.isBounded.exists_norm_le
  -- a far point on the way
  obtain ⟨T, hT0, hT⟩ : ∃ T : ℝ, 0 ≤ T ∧ M < ‖F ⟨x₁, T⟩ - y₁‖ := by
    have t1 : Tendsto (fun t : ℝ => pt (⟨x₁, t⟩ : ℂ)) atTop (𝓝[closure half] pole) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, (eventually_ge_atTop 0).mono fun t ht => cl ht⟩
      have k : Tendsto (fun t : ℝ => (⟨x₁, t⟩ : ℂ)) atTop (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun t => ?_) tendsto_id
        exact (le_abs_self t).trans (Complex.abs_im_le_norm (⟨x₁, t⟩ : ℂ))
      exact OnePoint.tendsto_coe_infty.comp k
    have t2 : Tendsto (fun t : ℝ => φ (pt (⟨x₁, t⟩ : ℂ))) atTop (𝓝 pole) := by
      have := (h.cont _ pole_mem_closure_half).tendsto.comp t1
      rwa [h.fix] at this
    have t3 : ∀ᶠ t : ℝ in atTop, φ (pt (⟨x₁, t⟩ : ℂ)) ∉ pt '' closedBall (y₁ : ℂ) M :=
      t2 (((isCompact_closedBall _ _).image hpt).isClosed.isOpen_compl.mem_nhds fun ⟨w, _, e⟩ => OnePoint.coe_ne_infty w e)
    obtain ⟨t, t3, t4⟩ := (t3.and (eventually_gt_atTop 0)).exists
    refine ⟨t, t4.le, ?_⟩
    by_contra k
    exact t3 ⟨F ⟨x₁, t⟩, by rw [mem_closedBall, dist_eq_norm]; exact not_lt.1 k, (Fu (z := ⟨x₁, t⟩) t4).1⟩
  have im_of : ∀ (w : ℂ) (y : ℝ), (w - y).im = w.im := fun w y => by simp
  have hJi : ∀ z ∈ (fun t => F (semi m ρ t) - y₁) '' Icc 0 1, 0 ≤ z.im := by
    rintro _ ⟨t, ht, rfl⟩
    rw [im_of]
    rcases ar t ht with k | rfl | rfl
    · exact (Fu k).2.le
    · rw [s0, F2]; simp
    · rw [s1, F3]; simp
  have hKi : ∀ z ∈ (fun t : ℝ => F ⟨x₁, t⟩ - y₁) '' Ici 0, 0 ≤ z.im := by
    rintro _ ⟨t, ht, rfl⟩
    rw [im_of]
    rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with k | k
    · rw [show (⟨x₁, t⟩ : ℂ) = x₁ from Complex.ext rfl k.symm, F1]; simp
    · exact (Fu (z := ⟨x₁, t⟩) k).2.le
  have a2 : ((y₂ - y₁ : ℝ) : ℂ) ∈ (fun t => F (semi m ρ t) - y₁) '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp only []; rw [s0, F2]; push_cast; ring⟩
  have a3 : ((y₃ - y₁ : ℝ) : ℂ) ∈ (fun t => F (semi m ρ t) - y₁) '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp only []; rw [s1, F3]; push_cast; ring⟩
  have k0 : (0 : ℂ) ∈ (fun t : ℝ => F ⟨x₁, t⟩ - y₁) '' Ici 0 := ⟨0, mem_Ici.2 le_rfl, by
    simp only []; rw [show (⟨x₁, 0⟩ : ℂ) = x₁ from Complex.ext rfl rfl, F1, sub_self]⟩
  have meet : ((fun t : ℝ => F ⟨x₁, t⟩ - y₁) '' Ici 0 ∩ (fun t => F (semi m ρ t) - y₁) '' Icc 0 1).Nonempty := by
    have cc := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image _ cA
    have cd := (isPreconnected_Ici (a := (0 : ℝ))).image _ cB
    have far : ∀ z ∈ (fun t => F (semi m ρ t) - y₁) '' Icc 0 1, ‖z‖ < ‖F ⟨x₁, T⟩ - y₁‖ := fun z hz => (hM z hz).trans_lt hT
    rcases hy with ⟨k, k'⟩ | ⟨k, k'⟩
    · exact N10_8Fin.cross_far hcomp cc hJi (sub_neg.2 k) (sub_pos.2 k') a2 a3 cd hKi k0 ⟨T, hT0, rfl⟩ far
    · exact N10_8Fin.cross_far hcomp cc hJi (sub_neg.2 k) (sub_pos.2 k') a3 a2 cd hKi k0 ⟨T, hT0, rfl⟩ far
  obtain ⟨_, ⟨t, ht, rfl⟩, ⟨r, hr, e⟩⟩ := meet
  have e' : F (semi m ρ r) = F ⟨x₁, t⟩ := sub_left_injective e
  have ny2 : y₁ ≠ y₂ := by rintro rfl; rcases hy with k | k <;> exact lt_irrefl _ (by first | exact k.1 | exact k.2)
  have ny3 : y₁ ≠ y₃ := by rintro rfl; rcases hy with k | k <;> exact lt_irrefl _ (by first | exact k.1 | exact k.2)
  rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with k | k
  · rw [show (⟨x₁, t⟩ : ℂ) = x₁ from Complex.ext rfl k.symm, F1] at e'
    rcases ar r hr with q | rfl | rfl
    · have := (Fu q).2; rw [e'] at this; simp at this
    · rw [s0, F2] at e'; exact ny2 (Complex.ofReal_injective e'.symm)
    · rw [s1, F3] at e'; exact ny3 (Complex.ofReal_injective e'.symm)
  · have up := (Fu (z := ⟨x₁, t⟩) k).2
    rcases ar r hr with q | rfl | rfl
    · have g1 : φ (pt (semi m ρ r)) = φ (pt ⟨x₁, t⟩) := by rw [← (Fu q).1, ← (Fu (z := ⟨x₁, t⟩) k).1, e']
      have h2 := OnePoint.coe_injective (h.inj ⟨_, q, rfl⟩ ⟨_, k, rfl⟩ g1)
      have h3 : m - ρ * Real.cos (Real.pi * r) = x₁ := congrArg Complex.re h2
      have h4 := Real.neg_one_le_cos (Real.pi * r)
      have h5 := Real.cos_le_one (Real.pi * r)
      have h6 : x₂ ≤ x₁ := by rw [← h3, hm]; nlinarith
      have h7 : x₁ ≤ x₃ := by rw [← h3, hm]; nlinarith
      rcases h1 with k | k <;> linarith
    · rw [← e', s0, F2] at up; simp at up
    · rw [← e', s1, F3] at up; simp at up

/-- **Two maps which agree at `0`.** -/
theorem no_turn (h : Slot φ) (k : Slot χ) {δ : ℝ} (hδ : 0 < δ) {ψ ψ' : ℝ → ℝ} (m : StrictMonoOn ψ (Ioo (-δ) δ)) (m' : StrictMonoOn ψ' (Ioo (-δ) δ))
    (c : ContinuousAt ψ 0) (c' : ContinuousAt ψ' 0) (e : ∀ x ∈ Ioo (-δ) δ, φ (realPt x) = realPt (ψ x)) (e' : ∀ x ∈ Ioo (-δ) δ, χ (realPt x) = realPt (ψ' x))
    (h0 : ψ 0 = ψ' 0) {u v q : ℝ} (hu : 0 < u) (hv : v < 0) (eu : φ (realPt u) = realPt q) (ev : χ (realPt v) = realPt q) : q = ψ 0 := by
  have a1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ψ (-x) ≤ q := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hu)] with x hx
    have h1 : x < δ := hx.2.trans_le (min_le_left _ _)
    have h2 : x < u := hx.2.trans_le (min_le_right _ _)
    have i1 : -x ∈ Ioo (-δ) δ := ⟨by linarith, by linarith [hx.1]⟩
    have i2 : x ∈ Ioo (-δ) δ := ⟨by linarith [hx.1], h1⟩
    by_contra hc
    exact h.between h2 (Or.inl (by linarith [hx.1])) (e _ i1) (e _ i2) eu (Or.inr ⟨not_le.1 hc, m i1 i2 (by linarith [hx.1])⟩)
  have a2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), q ≤ ψ' x := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (neg_pos.2 hv))] with x hx
    have h1 : x < δ := hx.2.trans_le (min_le_left _ _)
    have h2 : x < -v := hx.2.trans_le (min_le_right _ _)
    have i1 : -x ∈ Ioo (-δ) δ := ⟨by linarith, by linarith [hx.1]⟩
    have i2 : x ∈ Ioo (-δ) δ := ⟨by linarith [hx.1], h1⟩
    by_contra hc
    exact k.between (x₁ := x) (x₂ := v) (x₃ := -x) (by linarith) (Or.inr (by linarith [hx.1])) (e' _ i2) ev (e' _ i1)
      (Or.inr ⟨m' i1 i2 (by linarith [hx.1]), not_le.1 hc⟩)
  have t1 : Tendsto (fun x : ℝ => ψ (-x)) (𝓝[>] 0) (𝓝 (ψ 0)) := by
    have : Tendsto (fun x : ℝ => -x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact c.tendsto.comp this
  have t2 : Tendsto ψ' (𝓝[>] 0) (𝓝 (ψ 0)) := by rw [h0]; exact c'.tendsto.mono_left nhdsWithin_le_nhds
  exact le_antisymm (ge_of_tendsto t2 a2) (le_of_tendsto t1 a1)

end Slot
end IGBlueprint.Lib.N11_4Tgc
