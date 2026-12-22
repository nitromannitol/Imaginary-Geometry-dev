import IGBlueprint.Lib.N4_1StopFacts
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N4_3Rep
import InteractingSLE.Foundations.Topology.ThetaCurve
import InteractingSLE.Foundations.Topology.Jordan.Complex

/-!
# The complement of the image of a cap is connected

For the image chain (`N4_1Chain`). The boundary of a cap is a Jordan curve (its edge and its base), and so is the
image of this curve under the embedding of a launch; the image of the open cap is its interior
(`compl_image_connected`), so the complement of the image of the closed cap is connected
(`isPreconnected_compl_image`).
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.Foundations.ThetaCurve (arc IsArcFrom isJordanCurve_arc_union)

namespace IGBlueprint.Lib.N4_1Chain

open IGBlueprint IGBlueprint.Lib.N4_1

/-- **An embedded closed Jordan domain has connected complement.** -/
theorem compl_image_connected {E Γ K : Set ℂ} {e : ℂ → ℂ} (hK : IsCompact K) (hKe : K = E ∪ Γ) (hd : Disjoint E Γ)
    (hE : IsPreconnected E) (hEn : E.Nonempty) (he : ContinuousOn e K) (hi : InjOn e K) (hop : IsOpen (e '' E))
    (hΓ : IsJordanCurve (e '' Γ)) : IsPreconnected (e '' K)ᶜ := by
  obtain ⟨x₁, hx₁, x₀, hx₀, hb, hu, hdis, hun, -, -⟩ :=
    InteractingSLE.Foundations.Jordan.jordan_curve_components_complex hΓ
  set I := connectedComponentIn (e '' Γ)ᶜ x₁ with hI
  set O := connectedComponentIn (e '' Γ)ᶜ x₀ with hO
  have hEK : E ⊆ K := hKe ▸ subset_union_left
  have hΓK : Γ ⊆ K := hKe ▸ subset_union_right
  have hG : e '' E ⊆ (e '' Γ)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    exact Set.disjoint_left.1 hd hz (hi (hΓK hw) (hEK hz) hwz ▸ hw)
  have hGp : IsPreconnected (e '' E) := hE.image e (he.mono hEK)
  have hKc : IsClosed (e '' K) := (hK.image_of_continuousOn he).isClosed
  have hcover : (e '' Γ)ᶜ ⊆ e '' E ∪ (e '' K)ᶜ := fun z hz => by
    by_cases h : z ∈ e '' K
    · rw [hKe, image_union] at h
      exact Or.inl (h.resolve_right hz)
    · exact Or.inr h
  have hdisj : Disjoint (e '' E) (e '' K)ᶜ := Set.disjoint_left.2 fun z hz hn => hn (image_mono hEK hz)
  -- the component met by the image of the domain is the image of the domain
  have key : ∀ x, x ∈ (e '' Γ)ᶜ → ∀ g ∈ e '' E, g ∈ connectedComponentIn (e '' Γ)ᶜ x →
      connectedComponentIn (e '' Γ)ᶜ x = e '' E := fun x hx g hg hgx => by
    refine Subset.antisymm ?_ ?_
    · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hop hKc.isOpen_compl hdisj
        ((connectedComponentIn_subset _ _).trans hcover) ⟨g, hgx, hg⟩
    · rw [connectedComponentIn_eq hgx]
      exact hGp.subset_connectedComponentIn hg hG
  obtain ⟨z₀, hz₀⟩ := hEn
  have hg : e z₀ ∈ e '' E := ⟨z₀, hz₀, rfl⟩
  have hIE : I = e '' E := by
    have hmem : e z₀ ∈ I ∪ O := hun ▸ hG hg
    rcases hmem with h | h
    · exact key x₁ hx₁ _ hg h
    · have h1 := key x₀ hx₀ _ hg h
      have h2 : Bornology.IsBounded (e '' E) := (hK.image_of_continuousOn he).isBounded.subset (image_mono hEK)
      rw [← h1] at h2
      exact absurd h2 hu
  have hfin : (e '' K)ᶜ = O := by
    ext z
    constructor
    · intro hz
      have hz1 : z ∈ (e '' Γ)ᶜ := fun h => hz (image_mono hΓK h)
      rw [hun] at hz1
      exact hz1.resolve_left fun h => hz (image_mono hEK (hIE ▸ h))
    · intro hz hzK
      rw [hKe, image_union] at hzK
      rcases hzK with h | h
      · exact Set.disjoint_left.1 hdis (hIE ▸ h : z ∈ I) hz
      · exact (connectedComponentIn_subset _ _ hz) h
  rw [hfin]
  exact isPreconnected_connectedComponentIn

/-- The points of the closed cap, as a subset of the plane. -/
def clos (A : Cap) : Set ℂ := pt ⁻¹' closure (onSphere A.inside)

theorem pt_injective : Function.Injective pt := OnePoint.coe_injective

theorem exists_pt {A : Cap} (hA : A.valid) {y : Sph} (hy : y ∈ closure (onSphere A.inside)) :
    ∃ z ∈ clos A, y = pt z := by
  induction y using OnePoint.rec with
  | infty => exact absurd hy hA.2.2.2.2.2.2.2
  | coe z => exact ⟨z, hy, rfl⟩

theorem isCompact_preimage {X : Set Sph} (hX : IsCompact X) (hp : pole ∉ X) : IsCompact (pt ⁻¹' X) := by
  have hsub : X ⊆ range ((↑) : ℂ → Sph) := fun y hy => by
    induction y using OnePoint.rec with
    | infty => exact absurd hy hp
    | coe z => exact ⟨z, rfl⟩
  exact OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff hsub |>.2 hX

theorem mem_half {x : ℝ} (h : realPt x ∈ half) : False := by
  obtain ⟨z, hz, hzx⟩ := h
  have hzx' : z = (x : ℂ) := pt_injective hzx
  rw [hzx'] at hz
  exact lt_irrefl _ (show (0 : ℝ) < ((x : ℂ)).im from hz)

/-- The real points of the edge of a cap are its end points. -/
theorem real_edge {A : Cap} (hA : A.valid) {x : ℝ} (hx : realPt x ∈ A.edge.trace) : x = A.l ∨ x = A.r := by
  obtain ⟨⟨-, hopen, -, -⟩, -⟩ := hA.2.2.1
  obtain ⟨t, ht, htx⟩ := hx
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · left
    have h1 : A.edge.run 0 = realPt A.l := hA.2.2.2.1
    rw [← h0, h1] at htx
    exact (Complex.ofReal_injective (pt_injective htx)).symm
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · right
    have h1 : A.edge.run 1 = realPt A.r := hA.2.2.2.2.1
    rw [h2, h1] at htx
    exact (Complex.ofReal_injective (pt_injective htx)).symm
  · exact (mem_half (x := x) (htx ▸ hopen ⟨t, ⟨h0, h2⟩, rfl⟩)).elim

/-- The edge of a cap as a plane arc. -/
theorem exists_edge {A : Cap} (hA : A.valid) : ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
    γ 0 = A.l ∧ γ 1 = A.r ∧ A.edge.trace = pt '' (γ '' Icc 0 1) := by
  obtain ⟨-, γ, hγ, hγi, hc, -⟩ := hA.2.2.1
  have hcont : ContinuousOn (pt ∘ γ) unitInterval := OnePoint.continuous_coe.comp_continuousOn hγ
  refine ⟨γ, hγ, hγi, ?_, ?_, by rw [hc, N30_2Trace.trace_ofFun hcont, image_comp]⟩
  · have h1 := hA.2.2.2.1
    rw [hc, N4_3Rep.start_ofFun hcont] at h1
    exact pt_injective h1
  · have h1 := hA.2.2.2.2.1
    have h2 : (Curve.ofFun (pt ∘ γ)).finish = (pt ∘ γ) 1 := by
      show (Curve.ofRaw _).finish = _
      rw [N4_3Rep.finish_ofRaw]
      exact N1_2.ofFun_spec hcont 1
    rw [hc, h2] at h1
    exact pt_injective h1

theorem isCompact_clos {A : Cap} (hA : A.valid) : IsCompact (clos A) :=
  isCompact_preimage isClosed_closure.isCompact hA.2.2.2.2.2.2.2

theorem inside_sub {A : Cap} (hA : A.valid) : onSphere A.inside ⊆ half \ A.edge.trace := by
  obtain ⟨z₀, -, h⟩ := hA.2.2.2.2.2.1
  rw [h]; exact connectedComponentIn_subset _ _

theorem mem_onSphere {U : Window} {z : ℂ} : pt z ∈ onSphere U ↔ z ∈ points U :=
  ⟨fun ⟨_, hw, hwz⟩ => pt_injective hwz ▸ hw, fun h => ⟨z, h, rfl⟩⟩

/-- The closed cap is the open cap together with its boundary curve. -/
theorem clos_eq {A : Cap} (hA : A.valid) {γ : ℝ → ℂ} (hγ : A.edge.trace = pt '' (γ '' Icc 0 1)) :
    clos A = points A.inside ∪ (γ '' Icc 0 1 ∪ Complex.ofReal '' A.flat) := by
  have h1 : closure (onSphere A.inside) = onSphere A.inside ∪ frontier (onSphere A.inside) :=
    closure_eq_self_union_frontier _
  rw [frontier_of_valid hA, hγ] at h1
  have h2 : realPt '' A.flat = pt '' (Complex.ofReal '' A.flat) := by rw [image_image]; rfl
  rw [clos, h1, h2, onSphere, ← image_union, ← image_union, preimage_image_eq _ pt_injective]

theorem disjoint_boundary {A : Cap} (hA : A.valid) {γ : ℝ → ℂ} (hγ : A.edge.trace = pt '' (γ '' Icc 0 1)) :
    Disjoint (points A.inside) (γ '' Icc 0 1 ∪ Complex.ofReal '' A.flat) := by
  refine Set.disjoint_left.2 fun z hz hzb => ?_
  obtain ⟨h1, h2⟩ := inside_sub hA (mem_onSphere.2 hz)
  rcases hzb with h | ⟨x, -, rfl⟩
  · exact h2 (hγ ▸ mem_image_of_mem pt h)
  · exact mem_half (x := x) h1

section Launch

variable {N : Nest} (hN : N.valid) {T : Launch} (hT : T.valid N)

include hT in
theorem embed_eq {z : ℂ} (hz : z ∈ clos N.outer) : T.embed (pt z) = pt (localCoord T.embed z) :=
  embed_eq_pt_value hT hz

include hT in
theorem injOn_coord : InjOn (localCoord T.embed) (clos N.outer) := fun z hz w hw h =>
  pt_injective (hT.2.2.2.1 hz hw (by rw [embed_eq hT hz, embed_eq hT hw, h]))

include hT in
theorem continuousOn_coord : ContinuousOn (localCoord T.embed) (clos N.outer) := by
  intro z hz
  have h1 : ContinuousWithinAt (T.embed ∘ pt) (clos N.outer) z :=
    (hT.2.2.1 (pt z) hz).comp OnePoint.continuous_coe.continuousWithinAt fun _ hw => hw
  have h2 : ContinuousAt value (T.embed (pt z)) := by
    rw [embed_eq hT hz]; exact N1_1.continuousAt_value _
  exact ContinuousAt.comp_continuousWithinAt (f := fun w => T.embed (pt w)) (x := z) h2 h1

include hN in
theorem clos_inner_sub : clos N.inner ⊆ clos N.outer := fun _ hz => closure_inner_subset hN hz

include hN hT in
/-- **The complement of the image of the closed inner cap is connected.** -/
theorem isPreconnected_compl_image : IsPreconnected (localCoord T.embed '' clos N.inner)ᶜ := by
  have hA := hN.1
  obtain ⟨γ, hγc, hγi, hγ0, hγ1, htr⟩ := exists_edge hA
  have hlr : N.inner.l < N.inner.r := hA.1.trans hA.2.1
  have hsub := clos_inner_sub hN
  have hcl := clos_eq hA htr
  set e := localCoord T.embed with he
  have hec : ContinuousOn e (clos N.inner) := (continuousOn_coord hT).mono hsub
  have hei : InjOn e (clos N.inner) := (injOn_coord hT).mono hsub
  have hγK : MapsTo γ (Icc 0 1) (clos N.inner) := fun t ht => by
    rw [hcl]; exact Or.inr (Or.inl ⟨t, ht, rfl⟩)
  set β : ℝ → ℂ := fun t => ((N.inner.l + t * (N.inner.r - N.inner.l) : ℝ) : ℂ) with hβ
  have hβc : Continuous β := Complex.continuous_ofReal.comp (by fun_prop)
  have hd : 0 < N.inner.r - N.inner.l := sub_pos.2 hlr
  have hβr : β '' Icc 0 1 = Complex.ofReal '' N.inner.flat := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(x - N.inner.l) / (N.inner.r - N.inner.l), ⟨div_nonneg (by linarith [hx.1]) hd.le,
        (div_le_one hd).2 (by linarith [hx.2])⟩, ?_⟩
      simp only [hβ, div_mul_cancel₀ _ hd.ne']
      congr 1; ring
  have hβi : InjOn β (Icc 0 1) := fun s _ t _ h => by
    have h1 := Complex.ofReal_injective h
    exact mul_right_cancel₀ hd.ne' (by linarith)
  have hβK : MapsTo β (Icc 0 1) (clos N.inner) := fun t ht => by
    rw [hcl, ← hβr]; exact Or.inr (Or.inr ⟨t, ht, rfl⟩)
  have hu : IsArcFrom (e ∘ γ) (e N.inner.l) (e N.inner.r) :=
    ⟨hec.comp hγc hγK, hei.comp hγi hγK, by simp [hγ0], by simp [hγ1]⟩
  have hv : IsArcFrom (e ∘ β) (e N.inner.l) (e N.inner.r) :=
    ⟨hec.comp hβc.continuousOn hβK, hei.comp hβi hβK, by simp [hβ], by simp [hβ]⟩
  have huv : arc (e ∘ γ) ∩ arc (e ∘ β) ⊆ {e N.inner.l, e N.inner.r} := by
    rintro _ ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
    have h1 : β t = γ s := hei (hβK ht) (hγK hs) hst
    have h2 : realPt (N.inner.l + t * (N.inner.r - N.inner.l)) ∈ N.inner.edge.trace := by
      rw [htr]; exact ⟨γ s, ⟨s, hs, rfl⟩, by rw [← h1]; rfl⟩
    show e (γ s) ∈ _
    rw [← h1]
    rcases real_edge hA h2 with h3 | h3
    · left; simp only [hβ, h3]
    · right; simp only [hβ, h3]; rfl
  have hJ := isJordanCurve_arc_union hu hv huv
  have hE : e '' (γ '' Icc 0 1 ∪ Complex.ofReal '' N.inner.flat) = arc (e ∘ γ) ∪ arc (e ∘ β) := by
    rw [image_union, ← hβr, ← image_comp, ← image_comp]
  have hin : points N.inner.inside ⊆ points N.outer.inside := inner_subset_outer hN
  have hcon : IsConnected (points N.inner.inside) := by
    obtain ⟨z₀, hz₀, h⟩ := hA.2.2.2.2.2.1
    have h1 : IsConnected (onSphere N.inner.inside) := by
      rw [h]; exact isConnected_connectedComponentIn_iff.2 hz₀
    have h2 : points N.inner.inside = pt ⁻¹' onSphere N.inner.inside := (preimage_image_eq _ pt_injective).symm
    rw [h2]
    exact ⟨by rw [← h2]; exact h1.nonempty.of_image, h1.isPreconnected.preimage_of_isOpenMap pt_injective
      OnePoint.isOpenEmbedding_coe.isOpenMap (image_subset_range _ _)⟩
  refine compl_image_connected (isCompact_clos hA) hcl (disjoint_boundary hA htr) hcon.isPreconnected hcon.nonempty
    hec hei ?_ (hE ▸ hJ)
  exact SmallGammaGeodesics.CC.isOpen_image_conf N.inner.inside.2 (hT.2.2.2.2.2.2.1.mono hin)
    ((injOn_localCoord hT).mono hin)

end Launch

end IGBlueprint.Lib.N4_1Chain
