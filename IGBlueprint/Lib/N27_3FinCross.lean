import IGBlueprint.Lib.N27_3FinSide
import IGBlueprint.Lib.ExtYuOrder

/-!
# Node 27.3: the left side of the receiver, seen through the first-contact chart

`ψ` maps the half-plane into the physical domain and carries a proper curve `γ` from `0` to the
outgoing part of the receiver. `left_of_leftSide`: points of `leftSide γ` close to `0` are carried
strictly to the left of the receiver, in any physical straightening `F`. The proof follows a small
semicircle from the point to its first point on `γ`, which it reaches from the left.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open InteractingSLE (seedRayClosure)
open InteractingSLE.Supp9B (IsProperCurve leftSide rightSide)

variable {γ : ℝ≥0 → ℂ}

/-- Points of a proper curve close to its start have small times. -/
theorem small_times (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) {U : ℝ} (hU : 0 < U) :
    ∃ r > 0, ∀ u : ℝ≥0, ‖γ u - γ 0‖ < r → (u : ℝ) < U := by
  have hE := closedLine_embedding hγ h0
  have hcl : IsClosed (closedLine γ '' Ici U) := hE.isClosedMap _ isClosed_Ici
  have hz : closedLine γ 0 = γ 0 := by rw [closedLine_pos le_rfl, Real.toNNReal_zero]
  have hn : γ 0 ∉ closedLine γ '' Ici U := by
    rintro ⟨u, hu, he⟩
    have : u = 0 := hE.injective (he.trans hz.symm)
    subst this
    exact absurd hu (not_le.2 hU)
  obtain ⟨r, hr, hd⟩ := Metric.mem_nhds_iff.1 (hcl.isOpen_compl.mem_nhds hn)
  refine ⟨r, hr, fun u hu => ?_⟩
  by_contra! h
  exact hd (by rwa [mem_ball, dist_eq_norm]) ⟨u, h, by
    rw [closedLine_pos (NNReal.coe_nonneg u), Real.toNNReal_coe]⟩

theorem isOpen_H' : IsOpen (H : Set ℂ) := QuantumZipper.isOpen_H

/-- **Left in the chart is left in the plane.** -/
theorem left_of_leftSide (hγ : IsProperCurve γ) (h0 : γ 0 = 0) {U : ℝ} (hU : 0 < U)
    (hup : ∀ u : ℝ≥0, 0 < u → (u : ℝ) < U → 0 < (γ u).im) {ψ : ℂ → ℂ} {ℓ : ℂ → ℂ → ℝ}
    (hψ : PairLift H ψ ℓ) (hψc : ContinuousOn ψ H) {F : ℂ ≃ₜ ℂ} {L : ℂ → ℂ → ℝ}
    (hF : PairLift univ F L)
    (hreal : ∀ᶠ w in 𝓝[H] (0 : ℂ), (F (ψ w)).im = 0 → w ∈ range γ)
    (hst : ∀ u : ℝ≥0, 0 < u → (u : ℝ) < U → ∃ d,
      Straight (fun z => F (ψ z) - F (ψ (γ u))) (closedLine γ) u d ∧ (F (ψ (γ u))).im = 0) :
    ∀ᶠ w in 𝓝[H] (0 : ℂ), w ∈ leftSide γ → 0 < (F (ψ w)).im := by
  have h0i : (γ 0).im = 0 := by rw [h0]; rfl
  have hE := closedLine_embedding hγ h0i
  have hS : range (closedLine γ) = seedRayClosure γ := range_closedLine h0i
  have hScl : IsClosed (seedRayClosure γ) := hS ▸ hE.isClosed_range
  obtain ⟨r₁, hr₁, ht⟩ := small_times hγ h0i hU
  obtain ⟨r₂, hr₂, hre⟩ := Metric.mem_nhdsWithin_iff.1 hreal
  filter_upwards [inter_mem_nhdsWithin H (ball_mem_nhds (0 : ℂ) (lt_min hr₁ hr₂))] with w hw hwL
  have hwH : 0 < w.im := hw.1
  have hwn : ‖w‖ < min r₁ r₂ := by simpa using hw.2
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwH; exact lt_irrefl _ hwH
  set ε := ‖w‖ with hε
  have hε0 : 0 < ε := norm_pos_iff.2 hw0
  let c : ℝ → ℂ := fun θ => (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hcc : Continuous c := by fun_prop
  have hcn : ∀ θ, ‖c θ‖ = ε := fun θ => by
    show ‖(ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ε
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε0]
  have hci : ∀ θ, (c θ).im = ε * Real.sin θ := fun θ => by
    show ((ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = _
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hw_arg : c w.arg = w := Complex.norm_mul_exp_arg_mul_I w
  have hθ₀ : w.arg ∈ Ioo 0 π := by
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hwH.le) fun h => ?_,
      lt_of_le_of_ne (Complex.arg_le_pi w) fun h => ?_⟩
    · have := hci w.arg
      rw [hw_arg, ← h, Real.sin_zero, mul_zero] at this; linarith
    · have := hci w.arg
      rw [hw_arg, h, Real.sin_pi, mul_zero] at this; linarith
  have hwr₁ : ε < r₁ := hwn.trans_le (min_le_left _ _)
  have hwr₂ : ε < r₂ := hwn.trans_le (min_le_right _ _)
  set S := seedRayClosure γ with hSdef
  have hSpos : ∀ z ∈ S, 0 < z.im → ‖z‖ = ε → ∃ u : ℝ≥0, 0 < u ∧ (u : ℝ) < U ∧ γ u = z := by
    rintro z (⟨u, rfl⟩ | ⟨-, h2⟩) hz hzn
    · refine ⟨u, pos_of_ne_zero fun h => ?_, ht u (by rw [h0, sub_zero, hzn]; exact hwr₁), rfl⟩
      rw [h, h0i] at hz; exact lt_irrefl _ hz
    · rw [h0i] at h2; linarith
  have hLS : leftSide γ ⊆ Sᶜ := connectedComponentIn_subset _ _
  have hRo : IsOpen (rightSide γ) := hScl.isOpen_compl.connectedComponentIn
  have hsin : ∀ θ ∈ Ioc 0 w.arg, 0 < (c θ).im := fun θ hθ => by
    rw [hci]; exact mul_pos hε0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_lt hθ₀.2))
  have hc0 : c 0 = (ε : ℂ) := by simp [c]
  have hε0S : (ε : ℂ) ∉ S := by
    rintro (⟨u, hu⟩ | ⟨h1, -⟩)
    · have h1 : (u : ℝ) < U := ht u (by
        rw [h0, sub_zero, hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]; exact hwr₁)
      have h2 : 0 < u := pos_of_ne_zero fun h => by
        rw [h, h0] at hu; exact hε0.ne' (by exact_mod_cast hu.symm)
      have h3 := hup u h2 h1
      rw [hu, Complex.ofReal_im] at h3; exact lt_irrefl _ h3
    · rw [h0] at h1; simp at h1; exact hε0.ne' h1
  -- the real point is on the right
  have hεR : (ε : ℂ) ∈ rightSide γ := by
    let Q : Set ℂ := {z | 0 < z.re} ∩ {z | z.im < 0}
    have hQc : Convex ℝ Q := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)
    have hεcl : (ε : ℂ) ∈ closure Q := by
      refine mem_closure_of_tendsto (f := fun x : ℝ => (ε : ℂ) - (x : ℂ) * Complex.I)
        (b := 𝓝[>] 0) ?_ ?_
      · have : Tendsto (fun x : ℝ => (ε : ℂ) - (x : ℂ) * Complex.I) (𝓝 0)
            (𝓝 ((ε : ℂ) - ((0 : ℝ) : ℂ) * Complex.I)) := Continuous.tendsto (by fun_prop) 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact ⟨by simpa using hε0, by simpa using hx⟩
    have hQ' : IsPreconnected (insert (ε : ℂ) Q) :=
      hQc.isPreconnected.subset_closure (subset_insert _ _)
        (insert_subset hεcl subset_closure)
    have hQS : insert (ε : ℂ) Q ⊆ Sᶜ := by
      rintro z (rfl | hz) hzS
      · exact hε0S hzS
      · rcases hzS with ⟨u, rfl⟩ | ⟨h1, -⟩
        · exact absurd hz.2 (not_lt.2 (hγ.2.2.1 u))
        · have h2 := hz.1
          rw [mem_ofPred_eq, h1, h0] at h2; exact lt_irrefl _ h2
    refine hQ'.subset_connectedComponentIn (Or.inr ⟨?_, ?_⟩) hQS (mem_insert _ _) <;> simp [h0]
  -- the last point on the curve
  let A : Set ℝ := Icc 0 w.arg ∩ c ⁻¹' S
  have hAc : IsCompact A := isCompact_Icc.inter_right (hScl.preimage hcc)
  have hAne : A.Nonempty := by
    by_contra! hA
    have h1 : c '' Icc 0 w.arg ⊆ Sᶜ := by
      rintro _ ⟨θ, hθ, rfl⟩ h
      exact (hA ▸ (⟨hθ, h⟩ : θ ∈ A) : θ ∈ (∅ : Set ℝ))
    have h2 : c '' Icc 0 w.arg ⊆ leftSide γ := by
      have h3 := (isPreconnected_Icc.image c hcc.continuousOn).subset_connectedComponentIn
        ⟨w.arg, ⟨hθ₀.1.le, le_rfl⟩, hw_arg⟩ h1
      rwa [show leftSide γ = connectedComponentIn Sᶜ w from connectedComponentIn_eq hwL]
    have h4 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), c θ ∈ rightSide γ :=
      (hcc.tendsto 0).mono_left nhdsWithin_le_nhds (by rw [hc0]; exact hRo.mem_nhds hεR)
    obtain ⟨θ, h5, h6⟩ := (h4.and (Ioc_mem_nhdsGT hθ₀.1)).exists
    exact ExtYu.disjoint_sides hγ h0i (hsin θ h6) (h2 ⟨θ, ⟨h6.1.le, h6.2⟩, rfl⟩) h5
  set θ₁ := sSup A with hθ₁
  have hθA : θ₁ ∈ A := hAc.sSup_mem hAne
  have hθpos : 0 < θ₁ := lt_of_le_of_ne hθA.1.1 fun h => by
    have := hθA.2
    rw [mem_preimage, ← h, hc0] at this; exact hε0S this
  have hθlt : θ₁ < w.arg := lt_of_le_of_ne hθA.1.2 fun h => by
    have := hθA.2
    rw [mem_preimage, h, hw_arg] at this; exact hLS hwL this
  have hκS : c '' Ioc θ₁ w.arg ⊆ Sᶜ := by
    rintro _ ⟨θ, hθ, rfl⟩ h
    exact absurd (le_csSup hAc.bddAbove (⟨⟨hθpos.le.trans hθ.1.le, hθ.2⟩, h⟩ : θ ∈ A))
      (not_le.2 hθ.1)
  have hκL : c '' Ioc θ₁ w.arg ⊆ leftSide γ := by
    have h3 := (isPreconnected_Ioc.image c hcc.continuousOn).subset_connectedComponentIn
      ⟨w.arg, ⟨hθlt, le_rfl⟩, hw_arg⟩ hκS
    rwa [show leftSide γ = connectedComponentIn Sᶜ w from connectedComponentIn_eq hwL]
  obtain ⟨u₁, hu₁, hu₁U, hu₁e⟩ := hSpos (c θ₁) hθA.2 (hsin θ₁ ⟨hθpos, hθlt.le⟩) (hcn θ₁)
  have hu₁' : (0 : ℝ) < u₁ := by exact_mod_cast hu₁
  have hΓu : closedLine γ (u₁ : ℝ) = γ u₁ := by
    rw [closedLine_pos (NNReal.coe_nonneg u₁), Real.toNNReal_coe]
  obtain ⟨F₁, L₁, d₁, hF₁, hS₁, hsd⟩ := local_sides hγ h0i hu₁'
  obtain ⟨d₂, hS₂, hreal₂⟩ := hst u₁ hu₁ hu₁U
  set g : ℂ → ℂ := fun z => F (ψ z) - F (ψ (γ u₁)) with hg
  have hgi : ∀ z, (g z).im = (F (ψ z)).im := fun z => by
    show (F (ψ z) - F (ψ (γ u₁))).im = _
    rw [Complex.sub_im, hreal₂, sub_zero]
  have hgL : PairLift H g fun z w => ℓ z w + L (ψ z) (ψ w) := by
    have h1 := pairLift_comp hψ hψc hF (mapsTo_univ _ _)
    refine ⟨h1.1, fun z hz w hw hzw => ?_⟩
    have h2 := h1.2 z hz w hw hzw
    have e : g w - g z = (F ∘ ψ) w - (F ∘ ψ) z := by simp [hg]
    rwa [e]
  have hdm := lt_min hS₁.pos hS₂.pos
  have hS₁' := hS₁.shrink hdm (min_le_left _ _)
  have hS₂' := hS₂.shrink hdm (min_le_right _ _)
  have hγH : H ∈ 𝓝 (closedLine γ u₁) := by
    rw [hΓu]; exact isOpen_H'.mem_nhds (hup u₁ hu₁ hu₁U)
  have hballn : ball (0 : ℂ) r₂ ∈ 𝓝 (closedLine γ u₁) := by
    refine isOpen_ball.mem_nhds ?_
    rw [hΓu, hu₁e, mem_ball_zero_iff, hcn]; exact hwr₂
  have hsame := same_side hF₁ hgL hγH
    ((F.continuous.comp_continuousOn hψc).sub continuousOn_const) hS₁' hS₂'
    hE.continuous.continuousOn (by
      have h1 : IsClosed (closedLine γ '' (Ioo ((u₁ : ℝ) - min d₁ d₂) (u₁ + min d₁ d₂))ᶜ) :=
        hE.isClosedMap _ isOpen_Ioo.isClosed_compl
      have h2 : closedLine γ u₁ ∉ closedLine γ '' (Ioo ((u₁ : ℝ) - min d₁ d₂) (u₁ + min d₁ d₂))ᶜ := by
        rintro ⟨x, hx, he⟩
        rw [hE.injective he] at hx
        exact hx ⟨by linarith, by linarith⟩
      filter_upwards [hγH, hballn, h1.isOpen_compl.mem_nhds h2] with z hzH hzb hzn hz0
      rw [hgi] at hz0
      obtain ⟨x, hx⟩ : z ∈ range (closedLine γ) := by
        rw [hS]; exact Or.inl (hre ⟨hzb, hzH⟩ hz0)
      have hxI : x ∈ Ioo ((u₁ : ℝ) - min d₁ d₂) (u₁ + min d₁ d₂) := by
        by_contra h
        exact hzn ⟨x, h, hx⟩
      rw [← hx]
      exact hS₁'.real x (Ioo_subset_Icc_self hxI))
  -- just after the last contact the semicircle is on the left
  have hct : Tendsto c (𝓝[>] θ₁) (𝓝 (closedLine γ u₁)) := by
    rw [hΓu, hu₁e]; exact (hcc.tendsto θ₁).mono_left nhdsWithin_le_nhds
  have harc := hS₁.on_arc hE.continuous.continuousOn
  obtain ⟨θ₂, ⟨h1, h2, h3⟩, hθ₂⟩ := ((hct.eventually (hsame.and (hsd.and harc))).and
    (Ioc_mem_nhdsGT hθlt)).exists
  have hθ₂L := hκL ⟨θ₂, hθ₂, rfl⟩
  have hθ₂i := hsin θ₂ ⟨hθpos.trans hθ₂.1, hθ₂.2⟩
  have hpos₂ : 0 < (F (ψ (c θ₂))).im := by
    rw [← hgi]
    refine h1.1.1 ?_
    rcases lt_trichotomy (F₁ (c θ₂)).im 0 with h4 | h4 | h4
    · exact (ExtYu.disjoint_sides hγ h0i hθ₂i hθ₂L (h2.2 h4)).elim
    · obtain ⟨x, -, hx⟩ := h3 h4
      exact absurd (hS ▸ ⟨x, hx⟩ : c θ₂ ∈ S) (hLS hθ₂L)
    · exact h4
  -- it stays on the left up to the given point
  by_contra! hneg
  have hcH : MapsTo c (Icc θ₂ w.arg) H := fun θ hθ =>
    hsin θ ⟨hθpos.trans (hθ₂.1.trans_le hθ.1), hθ.2⟩
  have hfc : ContinuousOn (fun θ => (F (ψ (c θ))).im) (Icc θ₂ w.arg) :=
    Complex.continuous_im.comp_continuousOn
      (F.continuous.comp_continuousOn (hψc.comp hcc.continuousOn hcH))
  obtain ⟨θ, hθ, h5⟩ := intermediate_value_Icc' hθ₂.2 hfc
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [hw_arg]; exact hneg, hpos₂.le⟩)
  have h6 : c θ ∈ range γ := hre ⟨by rw [mem_ball_zero_iff, hcn]; exact hwr₂, hcH hθ⟩ h5
  exact hκS ⟨θ, ⟨hθ₂.1.trans_le hθ.1, hθ.2⟩, rfl⟩ (Or.inl h6)

end IGBlueprint.Lib.N27_3Fin
