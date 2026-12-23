import IGBlueprint.Lib.N37_4FinBnkIdxB

/-!
# Node 37.4, `IndexStep`: the pulled back view and the cover

`view_pre`: a view composed with a map of the half-plane which is real on an interval is a view. `cvr_cov`: the chart of a `Cvr` covers the nest.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H)
open IGBlueprint.Lib.N27_1Fin (kcap kcap_region)

variable {C : Window} {v c : SlitView}

/-- Continuity on the sphere from continuity in the plane. -/
theorem contOn_sph {A : Set ℂ} {f : SphereMap} (h : ContinuousOn (fun z : ℂ => f (pt z)) A) : ContinuousOn f (pt '' A) := by
  rintro _ ⟨z, hz, rfl⟩
  show Tendsto f (𝓝[pt '' A] (pt z)) (𝓝 (f (pt z)))
  have h2 : 𝓝[pt '' A] (pt z) = map pt (𝓝[A] z) := (OnePoint.isOpenEmbedding_coe.isInducing.map_nhdsWithin_eq A z).symm
  rw [h2]; exact h z hz

/-- **The pulled back view.** -/
theorem view_pre (hv : v.valid C) {M : ℂ → ℂ} {J : Set ℝ} (hJ : IsOpen J) (hJo : OrdConnected J) (h0 : (0 : ℝ) ∈ J) (hd : DifferentiableOn ℂ M H)
    (hi : InjOn M H) (hm : MapsTo M H H) (hc : ∀ x ∈ J, ContinuousAt M (x : ℂ)) (hr : ∀ x ∈ J, ∃ t ∈ v.I, M x = ((t : ℝ) : ℂ)) {f : SphereMap}
    (hf : ∀ z ∈ H, f (pt z) = v.f (pt (M z))) (hfR : ∀ x ∈ J, f (realPt x) = v.f (pt (M x))) {S : Set ℂ}
    (hS : S = (fun z => localCoord v.f (M z)) '' H) : (⟨win S, J, f⟩ : SlitView).valid C := by
  have hF := view_conf hv
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  set X : ℂ → ℂ := fun z => localCoord v.f (M z) with hX
  have hXd : DifferentiableOn ℂ X H := hF.1.comp hd hm
  have hXi : InjOn X H := hF.2.injOn.comp hi hm
  have hfX : ∀ z ∈ H, f (pt z) = pt (X z) := fun z hz => by rw [hf z hz, view_pt hv (hm hz)]
  have hW : points (win S) = X '' H := by
    rw [hS]; exact (QuantumZipper.CA.isOpen_image_of_injOn hHo hXd hXi hHo subset_rfl).interior_eq
  have hcon : ContinuousOn (fun z : ℂ => f (pt z)) (H ∪ Complex.ofReal '' J) := by
    have h1 : ContinuousOn (fun z : ℂ => v.f (pt (M z))) (H ∪ Complex.ofReal '' J) := by
      refine hv.2.2.2.2.2.1.comp (f := fun z : ℂ => pt (M z)) (fun z hz => ?_) fun z hz => ?_
      · refine (OnePoint.continuous_coe.continuousAt.comp ?_).continuousWithinAt
        rcases hz with hz | ⟨x, hx, rfl⟩
        exacts [(hd.differentiableAt (hHo.mem_nhds hz)).continuousAt, hc x hx]
      · rcases hz with hz | ⟨x, hx, rfl⟩
        · exact Or.inl ⟨M z, hm hz, rfl⟩
        · obtain ⟨t, ht, he⟩ := hr x hx
          exact Or.inr ⟨t, ht, by show pt _ = pt (M x); rw [he]⟩
    refine h1.congr fun z hz => ?_
    rcases hz with hz | ⟨x, hx, rfl⟩
    exacts [hf z hz, hfR x hx]
  refine ⟨fun z hz => ?_, hJ, hJo, h0, ⟨N1_2.isRegion_half, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · have h1 : z ∈ X '' H := hW ▸ hz
    obtain ⟨w, hw, rfl⟩ := h1
    exact hv.1 (hF.2.mapsTo (hm hw))
  · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (TopologicalSpace.Opens.isOpen _)
  · show IsConnected (pt '' points (win S))
    rw [hW]
    have h1 : IsConnected (H : Set ℂ) := ⟨⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp⟩, N27_1Fin.convex_H.isPreconnected⟩
    exact (h1.image _ hXd.continuousOn).image _ OnePoint.continuous_coe.continuousOn
  · rintro _ ⟨z, hz, rfl⟩
    show f (pt z) ∈ pt '' points (win S)
    rw [hW, hfX z hz]; exact ⟨X z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    have h1 : f (pt z) = f (pt w) := h
    rw [hfX z hz, hfX w hw] at h1
    exact congrArg pt (hXi hz hw (OnePoint.coe_injective h1))
  · rintro _ ⟨y, hy, rfl⟩
    have h1 : y ∈ points (win S) := hy
    rw [hW] at h1
    obtain ⟨z, hz, rfl⟩ := h1
    exact ⟨pt z, ⟨z, hz, rfl⟩, hfX z hz⟩
  · exact contOn_sph (hcon.mono subset_union_left)
  · rintro z ⟨w, hw, h⟩ -
    rw [← OnePoint.coe_injective h]
    refine (hXd.differentiableAt (hHo.mem_nhds hw)).congr_of_eventuallyEq ?_
    filter_upwards [hHo.mem_nhds hw] with u hu
    show value (f (pt u)) = X u
    rw [hfX u hu]; rfl
  · have e : half ∪ realPt '' J = pt '' (H ∪ Complex.ofReal '' J) := by rw [image_union, image_image]; rfl
    show ContinuousOn f (half ∪ realPt '' J)
    rw [e]; exact contOn_sph hcon
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, he⟩ := hr x hx
    show f (realPt x) ∈ _
    rw [hfR x hx, he]
    exact hv.2.2.2.2.2.2 ⟨t, ht, rfl⟩

variable {ψ : ℂ → ℂ} {g : ℝ → ℝ} {x₁ x₂ : ℝ} {N : Nest} {m k w B : ℂ → ℂ} {h a : ℚ} {y : ℝ → ℝ}

/-- The closed region of a cap in the plane. -/
def capQ (A : Cap) : Set ℂ := pt ⁻¹' closure (onSphere A.inside)

theorem capQ_img {A : Cap} (hA : A.valid) : pt '' capQ A = closure (onSphere A.inside) := by
  refine image_preimage_eq_of_subset fun z hz => ?_
  rcases closure_cap hA hz with ⟨u, -, rfl⟩ | ⟨x, -, rfl⟩
  exacts [⟨u, rfl⟩, ⟨x, rfl⟩]

theorem capQ_cpt {A : Cap} (hA : A.valid) : IsCompact (capQ A) := by
  have hi := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing
  refine (hi.isCompact_preimage_iff ?_).2 isClosed_closure.isCompact
  rw [← capQ_img hA]; exact image_subset_range _ _

theorem capQ_dom {A : Cap} (hA : A.valid) : ∀ z ∈ capQ A, z ∈ H ∨ ∃ x ∈ Icc A.l A.r, z = ((x : ℝ) : ℂ) := fun z hz => by
  rcases closure_cap hA hz with ⟨u, hu, h1⟩ | ⟨x, hx, h1⟩
  · exact Or.inl (OnePoint.coe_injective h1 ▸ hu)
  · exact Or.inr ⟨x, hx, (OnePoint.coe_injective h1).symm⟩

/-- **The chart covers the nest.** -/
theorem cvr_cov (hN : N.valid) (R : Cvr ψ g x₁ x₂ (capQ N.outer) m k h a w B y) (hh : 0 < h) (ha : 0 < a) (ha1 : a < 1)
    (hc : ∀ z ∈ Hi, c.f (pt z) = v.f (pt (w z))) (a₂ a₃ : ℝ) {l r : ℝ} (hw : (Word.adjacent l r).ready) : covers c (kn h a a₂ a₃) v N l r := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1' : (a : ℝ) < 1 := by exact_mod_cast ha1
  have hO := hN.2.2.1
  have hl0 : N.outer.l < 0 := hO.1
  have hr0 : 0 < N.outer.r := hO.2.1
  have hop : IsOpen (points N.outer.inside) := N.outer.inside.isOpen
  have hOH : points N.outer.inside ⊆ H := N37_3.inside_le_hWin hO
  have hOQ : points N.outer.inside ⊆ capQ N.outer := fun z hz => subset_closure (mem_image_of_mem _ hz)
  have hfQ : ∀ x ∈ N.outer.flat, (x : ℂ) ∈ capQ N.outer := fun x hx => N4_1.realPt_mem_closure hO hx
  have hBH : ∀ z ∈ points N.outer.inside, B z ∈ H := fun z hz => (R.up z (hOQ hz) (hOH hz)).1
  have hsm : ∀ t ∈ Ioo (-(a : ℝ)) a, t ∈ Ioo (-1 : ℝ) 1 := fun t ht => ⟨by linarith [ht.1], ht.2.trans ha1'⟩
  have hBr : ∀ x ∈ N.outer.flat, ∃ t ∈ Ioo (-(a : ℝ)) a, B x = ((t : ℝ) : ℂ) ∧ y t = x := fun x hx => by
    obtain ⟨t, ht, he⟩ := R.base x (hfQ x hx)
    have h1 := R.back _ (hfQ x hx)
    rw [he, R.real t (hsm t ht)] at h1
    exact ⟨t, ht, he, by exact_mod_cast h1⟩
  have hBi : ∀ z ∈ capQ N.outer, B z ∈ Hi := fun z hz => by
    rcases capQ_dom hO z hz with h1 | ⟨x, hx, rfl⟩
    · exact Or.inl (R.up z hz h1).1
    · obtain ⟨t, ht, he, -⟩ := hBr x hx
      rw [he]; exact Or.inr ⟨Complex.ofReal_im t, by rw [Complex.ofReal_re]; exact abs_lt.2 (hsm t ht)⟩
  obtain ⟨ω, o1, o2, o3⟩ := R.edge.exists_turn ⟨0, by norm_num, one_pos⟩
  have hBc : ContinuousOn B (points N.outer.inside) := fun z hz => (R.diff z (hOQ hz)).continuousAt.continuousWithinAt
  have hder : ∀ z ∈ points N.outer.inside, deriv B z = (deriv w (B z))⁻¹ := fun z hz => by
    have d1 := (R.diff z (hOQ hz)).hasDerivAt
    have d2 := (R.edge.diff.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hBH z hz))).hasDerivAt
    have d3 := (d2.comp z d1).congr_of_eventuallyEq (f₁ := id) (by
      filter_upwards [hop.mem_nhds hz] with u hu using (R.back u (hOQ hu)).symm)
    have d4 := d3.unique (hasDerivAt_id z)
    exact eq_inv_of_mul_eq_one_right d4
  have hcl := capQ_img hO
  refine ⟨atInfinity B, fun z => -ω (B z), ⟨hw, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩, fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨t, ht, he, h1⟩ := hBr 0 ⟨hl0.le, hr0.le⟩
    have h2 : t = 0 := R.mono.injOn (hsm t ht) ⟨by norm_num, one_pos⟩ (h1.trans R.zero.symm)
    rw [h2, Complex.ofReal_zero] at he
    show pt (B 0) = pt 0
    rw [he]
  · rw [← hcl]
    exact contOn_sph (f := atInfinity B) fun z hz =>
      (OnePoint.continuous_coe.continuousAt.comp (R.diff z hz).continuousAt).continuousWithinAt
  · rw [← hcl]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ he
    have h1 : B z = B z' := OnePoint.coe_injective he
    rw [← R.back z hz, ← R.back z' hz', h1]
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨B z, hBH z hz, rfl⟩
  · rw [← hcl]
    rintro ⟨_, ⟨z, -, rfl⟩, he⟩
    exact OnePoint.coe_ne_infty _ he
  · exact fun z hz => (R.diff z (hOQ hz)).differentiableWithinAt
  · exact (o1.comp hBc hBH).neg
  · intro z hz
    show ArgOf (-ω (B z)) (deriv B z)
    rw [hder z hz]; exact N27_1Fin.argOf_inv' (o2 _ (hBH z hz))
  · intro x hx x' hx' hxx
    obtain ⟨t, ht, he, h1⟩ := hBr x hx
    obtain ⟨t', ht', he', h1'⟩ := hBr x' hx'
    show (B x).re < (B x').re
    rw [he, he', Complex.ofReal_re, Complex.ofReal_re]
    by_contra! h2
    have h3 := R.mono.monotoneOn (hsm t' ht') (hsm t ht) h2
    rw [h1, h1'] at h3
    exact absurd hxx (not_lt.2 h3)
  · intro x hx
    obtain ⟨t, -, he, -⟩ := hBr x hx
    show pt (B x) = pt (((B x).re : ℝ) : ℂ)
    rw [he, Complex.ofReal_re]
  · have hx' : x ∈ N.outer.flat := ⟨hx.1.le, hx.2.le⟩
    obtain ⟨t, ht, he, -⟩ := hBr x hx'
    have h1 : Tendsto B (𝓝[points N.outer.inside] (x : ℂ)) (𝓝[H] (t : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨he ▸ (R.diff _ (hfQ x hx')).continuousAt.tendsto.mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with z hz using hBH z hz⟩
    have h2 := ((o3 t (hsm t ht)).comp h1).neg
    rwa [neg_zero] at h2
  · rw [← hcl]
    rintro _ ⟨z, hz, rfl⟩
    show v.f (pt z) = c.f (pt (B z))
    rw [hc _ (hBi z hz), R.back z hz]
  · rw [← hcl]
    rintro _ ⟨z, hz, rfl⟩
    rcases capQ_dom hO z hz with h1 | ⟨x, hx, rfl⟩
    · refine Or.inl ?_
      show pt (B z) ∈ onSphere (N27_1Fin.capW _ _ _ _).inside
      rw [(kcap_region hh' ha').onS]
      exact ⟨B z, R.up z hz h1, rfl⟩
    · obtain ⟨t, ht, he, -⟩ := hBr x hx
      exact Or.inr ⟨t, ht, by show pt _ = pt (B x); rw [he]⟩

end IGBlueprint.Lib.N37_4Fin
