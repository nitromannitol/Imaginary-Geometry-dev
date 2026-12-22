import IGBlueprint.Lib.N28_2FinPerDef
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N5_3LiftTransport
import IGBlueprint.Lib.N37_3G1
import IGBlueprint.Lib.N6_4FinCouple

/-!
# Node 28.2, persistence: a landing seen through a conformal chart

`cell_pull`: the cell of a wall under the inverse of a conformal map. `lands_pull`: a landing in a domain in the
image of a conformal map `Φ` of the half-plane is a landing in the half-plane. `lift_pull`, `field_pull`: the lift
and the field in the pulled chart. `read_push`: a reading in the half-plane is a reading in the image.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2FinPer

open IGBlueprint IGBlueprint.Lib.N27_3Fin

/-- The inverse of `Φ` on the image of the half-plane. -/
def back (Φ : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn Φ H

variable {Φ : ℂ → ℂ}

theorem back_mem {p : ℂ} (hp : p ∈ Φ '' H) : back Φ p ∈ H := Function.invFunOn_mem hp
theorem back_eq {p : ℂ} (hp : p ∈ Φ '' H) : Φ (back Φ p) = p := Function.invFunOn_eq hp
theorem back_map (hi : InjOn Φ H) {w : ℂ} (hw : w ∈ H) : back Φ (Φ w) = w :=
  hi (back_mem ⟨w, hw, rfl⟩) hw (back_eq ⟨w, hw, rfl⟩)

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-- The inverse of a conformal map is conformal. -/
theorem back_diff (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) : DifferentiableOn ℂ (back Φ) (Φ '' H) := by
  rintro _ ⟨w, hw, rfl⟩
  have hne : deriv Φ w ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_H hd hi hw
  have hst : HasStrictDerivAt Φ (deriv Φ w) w :=
    (hd.analyticAt (isOpen_H.mem_nhds hw)).hasStrictDerivAt
  have h1 : HasDerivAt (hst.localInverse Φ _ _ hne) (deriv Φ w)⁻¹ (Φ w) := (hst.to_localInverse hne).hasDerivAt
  have h2 : ∀ᶠ p in 𝓝 (Φ w), hst.localInverse Φ _ _ hne p ∈ H := by
    have h3 := h1.continuousAt.tendsto
    rw [show hst.localInverse Φ _ _ hne (Φ w) = w from
      (hst.hasStrictFDerivAt_equiv hne).localInverse_apply_image] at h3
    exact h3.eventually (isOpen_H.mem_nhds hw)
  have h4 : back Φ =ᶠ[𝓝 (Φ w)] hst.localInverse Φ _ _ hne := by
    filter_upwards [h2, (hst.hasStrictFDerivAt_equiv hne).eventually_right_inverse] with p hp hq
    have hq' : Φ (hst.localInverse Φ _ _ hne p) = p := hq
    conv_lhs => rw [← hq']
    exact back_map hi hp
  exact (h4.differentiableAt_iff.2 h1.differentiableAt).differentiableWithinAt

theorem back_inj : InjOn (back Φ) (Φ '' H) := fun p hp q hq he => by
  rw [← back_eq hp, ← back_eq hq, he]

/-- The set `D` seen in the half-plane. -/
def pre (Φ : ℂ → ℂ) (D : Set ℂ) : Set ℂ := {w | w ∈ H ∧ Φ w ∈ D}

theorem isOpen_pre (hd : DifferentiableOn ℂ Φ H) {D : Set ℂ} (hD : IsOpen D) : IsOpen (pre Φ D) :=
  hd.continuousOn.isOpen_inter_preimage isOpen_H hD

/-- **Cells under the inverse chart.** -/
theorem cell_pull (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) {D W W' : Set ℂ} {p : ℂ} (hDΦ : D ⊆ Φ '' H)
    (hW : ∀ w ∈ H, Φ w ∈ D → (w ∈ W' ↔ Φ w ∈ W)) (hp : p ∈ D \ W) :
    cellOf (pre Φ D) W' (back Φ p) = back Φ '' cellOf D W p := by
  have hA : pre Φ D \ W' = back Φ '' (D \ W) := by
    ext w
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨Φ w, ⟨h2, fun h => h3 ((hW w h1 h2).2 h)⟩, back_map hi h1⟩
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      have h3 := back_mem (hDΦ h1)
      have h4 := back_eq (hDΦ h1)
      exact ⟨⟨h3, by rw [h4]; exact h1⟩, fun h => h2 (by
        have := (hW _ h3 (by rw [h4]; exact h1)).1 h
        rwa [h4] at this)⟩
  have hsub : D \ W ⊆ Φ '' H := sdiff_subset.trans hDΦ
  have hcb : ContinuousOn (back Φ) (D \ W) := (back_diff hd hi).continuousOn.mono hsub
  unfold cellOf
  rw [hA]
  have hmem : back Φ p ∈ back Φ '' (D \ W) := ⟨p, hp, rfl⟩
  apply Subset.antisymm
  · have hc : ContinuousOn Φ (connectedComponentIn (back Φ '' (D \ W)) (back Φ p)) := by
      refine hd.continuousOn.mono ((connectedComponentIn_subset _ _).trans ?_)
      rintro _ ⟨q, hq, rfl⟩; exact back_mem (hsub hq)
    have h1 : Φ '' connectedComponentIn (back Φ '' (D \ W)) (back Φ p) ⊆ connectedComponentIn (D \ W) p := by
      refine IsPreconnected.subset_connectedComponentIn (isPreconnected_connectedComponentIn.image _ hc)
        ⟨back Φ p, mem_connectedComponentIn hmem, back_eq (hsub hp)⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨q, hq, rfl⟩ := connectedComponentIn_subset _ _ hw
      rw [back_eq (hsub hq)]; exact hq
    intro w hw
    have h2 : w ∈ H := by
      obtain ⟨q, hq, rfl⟩ := connectedComponentIn_subset _ _ hw
      exact back_mem (hsub hq)
    exact ⟨Φ w, h1 ⟨w, hw, rfl⟩, back_map hi h2⟩
  · refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image _ (hcb.mono (connectedComponentIn_subset _ _)))
      ⟨p, mem_connectedComponentIn hp, rfl⟩ (image_mono (connectedComponentIn_subset _ _))

/-- Two paths with a common piece around the times `τ` and `σ`, seen through `Φ`. -/
structure Twin (Φ : ℂ → ℂ) (c b : ℝ → ℂ) (τ σ : ℝ) (T : ℝ → ℝ) : Prop where
  lt : Tendsto T (𝓝[<] τ) (𝓝[<] σ)
  gt : Tendsto T (𝓝[>] τ) (𝓝[>] σ)
  lt' : ∃ T', Tendsto T' (𝓝[<] σ) (𝓝[<] τ) ∧ ∀ᶠ v in 𝓝[<] σ, T (T' v) = v
  gt' : ∃ T', Tendsto T' (𝓝[>] σ) (𝓝[>] τ) ∧ ∀ᶠ v in 𝓝[>] σ, T (T' v) = v
  pos : ∀ᶠ t in 𝓝[≠] τ, b (T t) ∈ H ∧ Φ (b (T t)) = c t

/-- **A landing in the image is a landing in the half-plane.** -/
theorem lands_pull (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) {D W W' : Set ℂ} {p : ℂ} {N : Nest} {e : Side}
    {c b : ℝ → ℂ} {τ σ : ℝ} {T : ℝ → ℝ} {χ : ℂ → ℂ} (hDΦ : D ⊆ Φ '' H)
    (hW : ∀ w ∈ H, Φ w ∈ D → (w ∈ W' ↔ Φ w ∈ W)) (hN : N.valid) (hL : Lands D W p N e c τ χ)
    (hT : Twin Φ c b τ σ T) :
    Lands (pre Φ D) W' (back Φ p) N e b σ (back Φ ∘ χ) := by
  have hiH : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  have hcs : cellOf D W p ⊆ D \ W := connectedComponentIn_subset _ _
  have hp : p ∈ D \ W := hcs (hL.base ▸ hL.bij.mapsTo hiH)
  have hHD : MapsTo χ H D := fun w hw => (hcs (hL.bij.mapsTo hw)).1
  have hcell := cell_pull hd hi hDΦ hW hp
  have h1 : ∀ᶠ t in 𝓝[<] τ, b (T t) ∈ H ∧ Φ (b (T t)) = c t := hT.pos.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  have h2 : ∀ᶠ t in 𝓝[>] τ, b (T t) ∈ H ∧ Φ (b (T t)) = c t := hT.pos.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  refine ⟨(back_diff hd hi).comp hL.holo fun w hw => hDΦ (hHD hw), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcell]
    refine ⟨fun w hw => ⟨χ w, hL.bij.mapsTo hw, rfl⟩, fun w hw v hv he => hL.bij.injOn hw hv
      (back_inj (hDΦ (hHD hw)) (hDΦ (hHD hv)) he), ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hL.bij.surjOn hq
    exact ⟨w, hw, rfl⟩
  · show back Φ (χ Complex.I) = _; rw [hL.base]
  · exact (back_diff hd hi).continuousOn.comp hL.cont fun w hw => hDΦ (hL.maps hw)
  · exact fun w hw v hv he => hL.inj hw hv (back_inj (hDΦ (hL.maps hw)) (hDΦ (hL.maps hv)) he)
  · intro w hw
    have h3 := hDΦ (hL.maps hw)
    exact ⟨back_mem h3, by show Φ (back Φ (χ w)) ∈ D; rw [back_eq h3]; exact hL.maps hw⟩
  · intro x hx
    have h3 : (x : ℂ) ∈ closure (points N.outer.inside) :=
      N37_3.mem_closure_points hN.2.2.1 hx
    have h4 := hL.maps h3
    refine (hW _ (back_mem (hDΦ h4)) ?_).2 ?_
    · rw [back_eq (hDΦ h4)]; exact h4
    · rw [back_eq (hDΦ h4)]; exact hL.wall x hx
  · obtain ⟨x, hx, hx'⟩ := hL.back
    obtain ⟨T', hT', hT''⟩ := hT.lt'
    refine ⟨x ∘ T', hx.comp hT', ?_⟩
    filter_upwards [hT''.and (hT'.eventually (hx'.and h1))] with v ⟨a1, ⟨a2, a3⟩, a4, a5⟩
    refine ⟨a2, ?_⟩
    show back Φ (χ (x (T' v))) = b v
    rw [a3, ← a5, back_map hi a4, a1]
  · obtain ⟨y, hy, hy'⟩ := hL.fwd
    obtain ⟨T', hT', hT''⟩ := hT.gt'
    refine ⟨y ∘ T', hy.comp hT', ?_⟩
    filter_upwards [hT''.and (hT'.eventually (hy'.and h2))] with v ⟨a1, ⟨a2, a3⟩, a4, a5⟩
    refine ⟨a2, ?_⟩
    show back Φ (χ (y (T' v))) = b v
    rw [a3, ← a5, back_map hi a4, a1]
  · rw [hcell]
    refine hT.gt.frequently ?_
    refine (hL.enters.and_eventually h2).mono fun t ⟨a1, a2, a3⟩ => ?_
    exact ⟨c t, a1, by rw [← a3, back_map hi a2]⟩

/-- **The lift of the pulled chart.** -/
theorem lift_pull (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) {a : ℂ → ℝ} (ha : Lift H Φ a) {χ : ℂ → ℂ}
    {α : ℂ → ℝ} (hχ : DifferentiableOn ℂ χ H) (hm : MapsTo χ H (Φ '' H)) (hα : Lift H χ α) :
    Lift H (back Φ ∘ χ) fun u => α u - a (back Φ (χ u)) := by
  have hg : DifferentiableOn ℂ (back Φ ∘ χ) H := (back_diff hd hi).comp hχ hm
  have hgm : MapsTo (back Φ ∘ χ) H H := fun u hu => back_mem (hm hu)
  refine ⟨hα.1.sub (ha.1.comp hg.continuousOn hgm), fun u hu => ?_⟩
  have h1 : EqOn (Φ ∘ (back Φ ∘ χ)) χ H := fun v hv => back_eq (hm hv)
  have h2 : deriv χ u = deriv Φ (back Φ (χ u)) * deriv (back Φ ∘ χ) u := by
    rw [← h1.deriv isOpen_H hu]
    exact deriv_comp u (hd.differentiableAt (isOpen_H.mem_nhds (hgm hu))) (hg.differentiableAt (isOpen_H.mem_nhds hu))
  have h3 := N5_3LiftDivide.argOf_quotient (hα.2 u hu) (ha.2 _ (hgm hu))
  rw [h2] at h3
  have h4 : deriv Φ (back Φ (χ u)) * deriv (back Φ ∘ χ) u / deriv Φ ((back Φ ∘ χ) u) = deriv (back Φ ∘ χ) u :=
    mul_div_cancel_left₀ _ (ha.2 _ (hgm hu)).1
  rwa [h4] at h3

/-- **The field in the pulled chart.** -/
theorem field_pull (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) {a : ℂ → ℝ} (ha : Lift H Φ a) {χ : ℂ → ℂ}
    {α : ℂ → ℝ} (hχ : DifferentiableOn ℂ χ H) (hχi : InjOn χ H) (hα : Lift H χ α) {U Ob M : Window} {σ : ℝ}
    {h : Fld U} {h₀ : HField} (hOb : points Ob ⊆ H) (hOU : MapsTo Φ (points Ob) (points U))
    (he : coordField Ob Φ a σ h = restrictField Ob h₀) (hM : points M ⊆ H)
    (hm : MapsTo χ (points M) (Φ '' points Ob)) :
    coordField M (back Φ ∘ χ) (fun u => α u - a (back Φ (χ u))) σ h₀ = coordField M χ α σ h := by
  have hsub : Φ '' points Ob ⊆ Φ '' H := image_mono hOb
  have hg : DifferentiableOn ℂ (back Φ ∘ χ) (points M) :=
    (back_diff hd hi).comp (hχ.mono hM) fun u hu => hsub (hm hu)
  have hgm : MapsTo (back Φ ∘ χ) (points M) (points Ob) := fun u hu => by
    obtain ⟨w, hw, he⟩ := hm hu
    show back Φ (χ u) ∈ _
    rw [← he, back_map hi (hOb hw)]; exact hw
  have hgi : InjOn (back Φ ∘ χ) (points M) := fun u hu v hv he =>
    hχi (hM hu) (hM hv) (back_inj (hsub (hm hu)) (hsub (hm hv)) he)
  have hb : ContinuousOn (fun u => α u - a (back Φ (χ u))) (points M) :=
    (hα.1.mono hM).sub ((ha.1.mono hOb).comp hg.continuousOn hgm)
  rw [← N14_1.coordField_restrict_ambient (M := Ob) hOb σ hg hgi hgm hb h₀, ← he]
  exact N14_1.coordField_comp_on σ (hd.mono hOb) (hi.mono hOb) hOU (ha.1.mono hOb) hg hgi hgm hb
    (fun u hu => back_eq (hsub (hm hu))) (fun u _ => by show a (back Φ (χ u)) + _ = _; ring) h

/-- **A reading in the half-plane is a reading in the image.** -/
theorem read_push {k : ℝ} {N : Nest} {e : Side} {χ : ℂ → ℂ} {α ω : ℂ → ℝ} {U : Window} {h : Fld U} {h₀ : HField}
    {b c : ℝ → ℂ} {σ σ' τ τ' : ℝ} (hr : LandRead k N e (back Φ ∘ χ) ω h₀ b σ σ')
    (hf : coordField N.middle.inside (back Φ ∘ χ) ω (chi k) h₀ = coordField N.middle.inside χ α (chi k) h)
    (hχ : ∀ w ∈ closure (points N.inner.inside), χ w ∈ Φ '' H) {T : ℝ → ℝ} (hττ : τ < τ')
    (hT : ContinuousOn T (Icc τ τ')) (hTm : StrictMonoOn T (Icc τ τ')) (h0 : T τ = σ) (h1 : T τ' = σ')
    (hc : ∀ t ∈ Icc τ τ', c t = Φ (b (T t))) : LandRead k N e χ α h c τ τ' := by
  obtain ⟨v, κ, hv, hb, hR⟩ := hr
  rw [hf] at hb hR
  refine ⟨v, κ, hv, hb, ?_⟩
  obtain ⟨hlt, ⟨ρ, h2, h3, h4, h5, h6⟩, h7, h8⟩ := hR
  have hmap : MapsTo T (Icc τ τ') (Icc σ σ') := fun t ht => by
    rw [← h0, ← h1]
    exact ⟨hTm.monotoneOn (left_mem_Icc.2 hττ.le) ht ht.1, hTm.monotoneOn ht (right_mem_Icc.2 hττ.le) ht.2⟩
  refine ⟨hττ, ⟨ρ ∘ T, h2.comp hT hmap, fun x hx y hy hxy => h3 (hmap hx) (hmap hy) (hTm hx hy hxy),
    by show ρ (T τ) = 0; rw [h0, h4], by show ρ (T τ') = 1; rw [h1, h5], fun t ht => ?_⟩, h7, h8⟩
  rw [hc t ht, h6 _ (hmap ht)]
  have h9 : ρ (T t) ∈ Icc (0 : ℝ) 1 := by
    have h10 := hmap ht
    rw [← h4, ← h5]
    exact ⟨h3.monotoneOn (left_mem_Icc.2 hlt.le) h10 h10.1, h3.monotoneOn h10 (right_mem_Icc.2 hlt.le) h10.2⟩
  exact back_eq (hχ _ (h7 _ h9))

end IGBlueprint.Lib.N28_2FinPer
