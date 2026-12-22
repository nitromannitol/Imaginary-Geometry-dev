import IGBlueprint.Lib.N27_4FinFlat
import IGBlueprint.Lib.N29_1Y

/-!
# Node 29.13: straightening of a proper line

`exists_str`: a homeomorphism of the plane which carries a proper line to the real axis, one given side to the upper half plane
and the other side to the lower half plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open InteractingSLE InteractingSLE.Supp9B IGBlueprint IGBlueprint.Lib.N27_4Fin
open IGBlueprint.Lib.HydroBdry IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)

variable {f : ℝ → ℂ}

theorem exists_axis (hf : ProperLine f) : ∃ G : ℂ ≃ₜ ℂ, ∀ z, (G z).im = 0 ↔ z ∈ range f := by
  obtain ⟨-, -, -, hcov, -, -, ⟨Y, hY⟩, -⟩ := hf.sides
  set p : ℂ := (Y : ℂ) * Complex.I
  have hp : p ∉ range f := by
    have : p ∈ upSet f ∪ downSet f := Or.inl (hY Y le_rfl)
    rw [hcov] at this; exact this
  have hJ := isJordanCurve_inv_image (p := p) (g₁ := f) (g₂ := fun t => f (-t)) hf.cont.continuousOn
    (hf.cont.comp continuous_neg).continuousOn hf.inj.injOn (fun a _ b _ h => neg_injective (hf.inj h))
    hf.tendsto_norm_atTop (hf.tendsto_norm_atBot.comp tendsto_neg_atTop_atBot) (fun t _ h => hp ⟨t, h⟩)
    (fun t _ h => hp ⟨-t, h⟩) (by simp) (fun s t hs ht h => by have := hf.inj h; linarith)
  have hun : f '' Ici 0 ∪ (fun t => f (-t)) '' Ici 0 = range f := by
    ext z
    constructor
    · rintro (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩)
      · exact ⟨t, rfl⟩
      · exact ⟨-t, rfl⟩
    · rintro ⟨t, rfl⟩
      rcases le_total 0 t with h | h
      · exact Or.inl ⟨t, h, rfl⟩
      · exact Or.inr ⟨-t, neg_nonneg.2 h, by simp⟩
  rw [hun] at hJ
  obtain ⟨h, h1⟩ := InteractingSLE.Foundations.Schoenflies.schoenflies_plane' hJ
  set b := h.symm 0 with hb
  have hb1 : ‖b‖ = 1 := by
    have : (0 : ℂ) ∈ h '' Metric.sphere 0 1 := by rw [h1]; exact Or.inr rfl
    obtain ⟨u, hu, hu0⟩ := this
    have : b = u := by rw [hb, ← hu0, h.symm_apply_apply]
    rw [this]; simpa using hu
  have hb0 : Complex.I * b ≠ 0 := mul_ne_zero Complex.I_ne_zero (norm_pos_iff.1 (by rw [hb1]; norm_num))
  let G : Sph ≃ₜ Sph := ((toPole p).trans (h.symm.onePointCongr)).trans
    ((toPole b).trans ((mulH _ hb0).trans (shiftH (Complex.I / 2))))
  have hGpole : G pole = pole := by
    show shiftH _ (mulH _ hb0 (toPole b (h.symm.onePointCongr (toPole p pole)))) = pole
    rw [toPole_pole]
    show shiftH _ (mulH _ hb0 (toPole b (pt b))) = pole
    rw [toPole_self]; rfl
  obtain ⟨F, hF⟩ := exists_plane hGpole
  have hFz : ∀ z, z ≠ p → F z = Complex.I * b * (h.symm (inv p z) - b)⁻¹ + Complex.I / 2 := by
    intro z hz
    have hz' : z - p ≠ 0 := sub_ne_zero.2 hz
    have hw : h.symm (inv p z) - b ≠ 0 := by
      rw [sub_ne_zero, hb]
      exact fun he => inv_apply_ne_zero hz (h.symm.injective he)
    have : pt (F z) = pt (Complex.I * b * (h.symm (inv p z) - b)⁻¹ + Complex.I / 2) := by
      rw [← hF]
      show shiftH _ (mulH _ hb0 (toPole b (h.symm.onePointCongr (toPole p (pt z))))) = _
      rw [toPole_pt hz']
      show shiftH _ (mulH _ hb0 (toPole b (pt (h.symm (inv p z))))) = _
      rw [toPole_pt hw]; rfl
    exact OnePoint.coe_injective this
  refine ⟨F, fun z => ?_⟩
  by_cases hzp : z = p
  · rw [hzp]
    have : pt (F p) = pt (Complex.I / 2) := by
      rw [← hF]
      show shiftH _ (mulH _ hb0 (toPole b (h.symm.onePointCongr (toPole p (pt p))))) = _
      rw [toPole_self]
      show shiftH _ (mulH _ hb0 (toPole b pole)) = _
      rw [toPole_pole, mulH_pt, shiftH_pt, mul_zero, zero_add]
    have h2 : F p = Complex.I / 2 := OnePoint.coe_injective this
    rw [h2]
    exact ⟨fun h => absurd h (by norm_num), fun h => absurd h hp⟩
  have hw : h.symm (inv p z) ≠ b := fun he => inv_apply_ne_zero hzp (h.symm.injective (he.trans hb))
  have hpos : 0 < 2 * ‖h.symm (inv p z) - b‖ ^ 2 := by
    have : h.symm (inv p z) - b ≠ 0 := sub_ne_zero.2 hw
    positivity
  rw [hFz z hzp, mob_im hb1 hw, div_eq_zero_iff, or_iff_left hpos.ne']
  constructor
  · intro h3
    have h4 : ‖h.symm (inv p z)‖ = 1 := by
      have := norm_nonneg (h.symm (inv p z))
      nlinarith
    have h5 : inv p z ∈ h '' Metric.sphere 0 1 := ⟨h.symm (inv p z), by simpa using h4, h.apply_symm_apply _⟩
    rw [h1] at h5
    rcases h5 with ⟨z', hz', h6⟩ | h6
    · exact inv_injective p h6 ▸ hz'
    · exact absurd (mem_singleton_iff.1 h6) (inv_apply_ne_zero hzp)
  · intro h3
    have h5 : inv p z ∈ h '' Metric.sphere 0 1 := by rw [h1]; exact Or.inl ⟨z, h3, rfl⟩
    obtain ⟨u, hu, hu'⟩ := h5
    rw [← hu', h.symm_apply_apply, show ‖u‖ = 1 by simpa using hu]
    norm_num

/-- **Straightening of a proper line**, with a given side above. -/
theorem exists_str (hf : ProperLine f) {S S' : Set ℂ} (hS : SidePair f S S') :
    ∃ G : ℂ ≃ₜ ℂ, ∀ z, (z ∈ S ↔ 0 < (G z).im) ∧ (z ∈ S' ↔ (G z).im < 0) := by
  obtain ⟨G, hG⟩ := exists_axis hf
  obtain ⟨hSo, hS'o, hdis, hcov⟩ := hS.props hf
  have hne : S.Nonempty ∧ S'.Nonempty := by
    obtain ⟨-, -, -, -, -, -, ⟨Y, hY⟩, ⟨Y', hY'⟩⟩ := hf.sides
    rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨⟨_, hY Y le_rfl⟩, ⟨_, hY' Y' le_rfl⟩⟩
    · exact ⟨⟨_, hY' Y' le_rfl⟩, ⟨_, hY Y le_rfl⟩⟩
  let A : Set ℂ := {z | 0 < (G z).im}
  let B : Set ℂ := {z | (G z).im < 0}
  have hAB : A ∪ B = S ∪ S' := by
    rw [hcov]; ext z
    show 0 < (G z).im ∨ (G z).im < 0 ↔ ¬ z ∈ range f
    rw [← hG z]
    constructor
    · rintro (h | h)
      exacts [h.ne', h.ne]
    · exact fun h => (lt_or_gt_of_ne h).symm
  have hAp : IsPreconnected A := by
    have h1 : A = G ⁻¹' {w : ℂ | 0 < w.im} := rfl
    rw [h1, G.isPreconnected_preimage]
    exact (convex_halfSpace_im_gt 0).isPreconnected
  have hBp : IsPreconnected B := by
    have h1 : B = G ⁻¹' {w : ℂ | w.im < 0} := rfl
    rw [h1, G.isPreconnected_preimage]
    exact (convex_halfSpace_im_lt 0).isPreconnected
  have hABd : ∀ z, z ∈ A → z ∈ B → False := fun z (h1 : 0 < (G z).im) (h2 : (G z).im < 0) => lt_asymm h1 h2
  have hSS : ∀ z, z ∈ S → z ∈ S' → False := fun z h1 h2 => Set.disjoint_left.1 hdis h1 h2
  have key : (A ⊆ S ∧ B ⊆ S') ∨ (A ⊆ S' ∧ B ⊆ S) := by
    rcases hAp.subset_or_subset hSo hS'o hdis (hAB ▸ subset_union_left) with h1 | h1 <;>
      rcases hBp.subset_or_subset hSo hS'o hdis (hAB ▸ subset_union_right) with h2 | h2
    · obtain ⟨z, hz⟩ := hne.2
      have : z ∈ A ∪ B := hAB ▸ Or.inr hz
      exact (hSS z (this.elim (fun h => h1 h) fun h => h2 h) hz).elim
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · obtain ⟨z, hz⟩ := hne.1
      have : z ∈ A ∪ B := hAB ▸ Or.inl hz
      exact (hSS z hz (this.elim (fun h => h1 h) fun h => h2 h)).elim
  have hmem : ∀ z, z ∈ S ∨ z ∈ S' → z ∈ A ∨ z ∈ B := fun z hz => by
    have : z ∈ S ∪ S' := hz
    rw [← hAB] at this; exact this
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨G, fun z => ⟨⟨fun h => (hmem z (Or.inl h)).resolve_right fun h' => hSS z h (h2 h'), fun h => h1 h⟩,
      ⟨fun h => (hmem z (Or.inr h)).resolve_left fun h' => hSS z (h1 h') h, fun h => h2 h⟩⟩⟩
  · refine ⟨G.trans Complex.conjCLE.toHomeomorph, fun z => ?_⟩
    have e : ((G.trans Complex.conjCLE.toHomeomorph) z).im = -(G z).im := Complex.conj_im _
    rw [e, neg_pos, neg_neg_iff_pos]
    exact ⟨⟨fun h => (hmem z (Or.inl h)).resolve_left fun h' => hSS z h (h1 h'), fun h => h2 h⟩,
      ⟨fun h => (hmem z (Or.inr h)).resolve_right fun h' => hSS z (h2 h') h, fun h => h1 h⟩⟩

end IGBlueprint.Lib.N29_13Fin
