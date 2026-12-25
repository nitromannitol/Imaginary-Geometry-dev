import MoT.S31T

/-!
# 16.C5a: beads shrink.

Text: `paper/parts/22-zip.tex`, lines 800 to 811.
Shorter than the text: the image of a continuous path is compact and locally connected, so 31.Top (`S31T.finite_large_comps`)
says that only finitely many components of its complement are large. The arcs of the banks are not needed. `beads_shrink` is the form without them.
-/

set_option autoImplicit false
noncomputable section

open Set Topology IGBlueprint

namespace MoT.S16C5

/-- The components of the complement of a continuous path on the sphere shrink. -/
theorem path_comps {p : ℝ → Sph} (hp : ContinuousOn p unitInterval) {ε : ℝ} (hε : 0 < ε) :
    {U | IsComp (p '' unitInterval)ᶜ U ∧ ε < sDiam U}.Finite := by
  have h1 : LocallyConnectedSpace unitInterval :=
    (isQuotientMap_projIcc (h := zero_le_one' ℝ)).isCoinducing.locallyConnectedSpace
  have h2 := S31T.locallyConnectedSpace_range_sph (continuousOn_iff_continuous_domRestrict.1 hp)
  rw [range_domRestrict] at h2
  exact S31T.finite_large_comps (isCompact_Icc.image_of_continuousOn hp) hε

/-- **Beads shrink**, without any hypothesis on the banks: conformal maps of the half-plane onto different components of the complement
of a continuous path. -/
theorem beads_shrink {p : ℝ → Sph} (hp : ContinuousOn p unitInterval) {I : Set ℕ} {G : ℕ → SphereMap}
    (hc : ∀ m ∈ I, ∃ U, IsComp (p '' unitInterval)ᶜ U ∧ IsUniformization (G m) half U)
    (hi : ∀ m ∈ I, ∀ m' ∈ I, G m '' half = G m' '' half → m = m') {ε : ℝ} (hε : 0 < ε) :
    {m | m ∈ I ∧ ε < sDiam (G m '' half)}.Finite := by
  refine Set.Finite.of_injOn (f := fun m => G m '' half) ?_ (fun m hm m' hm' h => hi m hm.1 m' hm'.1 h) (path_comps hp hε)
  rintro m ⟨hm, hd⟩
  obtain ⟨U, hU, hG⟩ := hc m hm
  refine ⟨?_, hd⟩
  show IsComp _ (G m '' half)
  rwa [hG.2.2.1.image_eq]

/-- **16.C5a, beads shrink** (general form, for the sample, for a competitor, and for 34.x). Let `p` be a continuous path on the sphere, `G m`
conformal maps of the half-plane onto different components of its complement, continuous up to the boundary, such that the bank `s` of `G m`
runs in the part of the path over an interval `J s m`, disjoint for different `m`. Then only finitely many images have diameter above `ε`.
Text: 22-zip 800 to 811. -/
theorem n16_C5a {p : ℝ → Sph} (hp : ContinuousOn p unitInterval) {I : Set ℕ} {G : ℕ → SphereMap}
    (_hG : ∀ m ∈ I, ContinuousOn (G m) (closure half))
    (hc : ∀ m ∈ I, ∃ U, IsComp (p '' unitInterval)ᶜ U ∧ IsUniformization (G m) half U)
    (hi : ∀ m ∈ I, ∀ m' ∈ I, G m '' half = G m' '' half → m = m') {J : Side → ℕ → Set ℝ}
    (_hJ : ∀ s, ∀ m ∈ I, J s m ⊆ unitInterval ∧ (J s m).OrdConnected) (_hd : ∀ s, I.PairwiseDisjoint (J s))
    (_hl : ∀ s, ∀ m ∈ I, ∀ x : ℝ, 0 < x → ∃ t ∈ J s m, G m (realPt (s.sign * x)) = p t) {ε : ℝ} (hε : 0 < ε) :
    {m | m ∈ I ∧ ε < sDiam (G m '' half)}.Finite :=
  beads_shrink hp hc hi hε

end MoT.S16C5
