import IGBlueprint.Lib.RadSewB

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.RadSew

open IGBlueprint IGBlueprint.Lib

/-! # Sewing radial Loewner chains: generation

`diskGenerated_add`: if the chain of `W` is generated at `s` and the chain of `W' = shiftW W s`
is generated at every `ρ' ≤ ρ`, then the chain of `W` is generated at `s + ρ`. The tip image up to
`s + ρ` is the tip image up to `s` together with the `F_s`-image of the tip image of `W'`; the
domain at `s + ρ` is `F_s` of the domain of `W'` at `ρ`, which is the component of the center. -/

theorem radialDomain_subset_D {W : Angle} {T : ℝ≥0} {z : ℂ} (hz : z ∈ radialDomain W T) :
    z ∈ D := by
  obtain ⟨y, hy0, hyD, -⟩ := hz
  rw [← hy0]; exact hyD ⟨le_rfl, T.coe_nonneg⟩

variable {W : Angle} (hW : Continuous W)
include hW

theorem tip_image_add {s ρ : ℝ≥0} (h2 : ∀ ρ' ≤ ρ, diskGenerated (shiftW W s) ρ')
    (hcs : ContinuousOn (radialInv W s) (closure D)) :
    radialTip W '' Icc 0 (s + ρ) =
      radialTip W '' Icc 0 s ∪ radialInv W s '' (radialTip (shiftW W s) '' Icc 0 ρ) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases hts : t ≤ s
    · exact Or.inl ⟨t, ⟨bot_le, hts⟩, rfl⟩
    · right
      have hst : s ≤ t := (not_le.1 hts).le
      set ρ' := t - s
      have hρ' : ρ' ≤ ρ := by
        rw [tsub_le_iff_left]; exact ht.2
      have he : t = s + ρ' := (add_tsub_cancel_of_le hst).symm
      refine ⟨radialTip (shiftW W s) ρ', ⟨ρ', ⟨bot_le, hρ'⟩, rfl⟩, ?_⟩
      rw [he, radialTip_add hW hcs (h2 ρ' hρ').1]
  · rintro (⟨t, ht, rfl⟩ | ⟨_, ⟨ρ', hρ', rfl⟩, rfl⟩)
    · exact ⟨t, ⟨bot_le, ht.2.trans le_self_add⟩, rfl⟩
    · refine ⟨s + ρ', ⟨bot_le, add_le_add le_rfl hρ'.2⟩, ?_⟩
      exact radialTip_add hW hcs (h2 ρ' hρ'.2).1

theorem tip_mem_closure {T : ℝ≥0} (h : diskGenerated W T) : radialTip W T ∈ closure D :=
  radialInv_mem_closure hW h.1 (mem_closure_D_cis _)

theorem diskGenerated_add {s ρ : ℝ≥0} (h1 : diskGenerated W s)
    (h2 : ∀ ρ' ≤ ρ, diskGenerated (shiftW W s) ρ') : diskGenerated W (s + ρ) := by
  have hW' := continuous_shiftW hW s
  have hcs : ContinuousOn (radialInv W s) (closure D) := h1.1
  have hUs : radialDomain W s = connectedComponentIn (D \ radialTip W '' Icc 0 s) 0 :=
    h1.2.2.2.2.2
  have hcr : ContinuousOn (radialInv (shiftW W s) ρ) (closure D) := (h2 ρ le_rfl).1
  have hU' : radialDomain (shiftW W s) ρ =
      connectedComponentIn (D \ radialTip (shiftW W s) '' Icc 0 ρ) 0 := (h2 ρ le_rfl).2.2.2.2.2
  have hWs := contW hW s
  have hWsr := contW hW (s + ρ)
  set F := radialInv W s with hF
  set U' := radialDomain (shiftW W s) ρ with hU'def
  set K' := radialTip (shiftW W s) '' Icc 0 ρ with hK'
  set E := D \ (radialTip W '' Icc 0 s ∪ F '' K') with hE
  have hbij := RadGen.bijOn_radialInv hWs
  have hinv := RadGen.invOn_radial hWs
  have hFopen : ∀ S ⊆ D, IsOpen S → IsOpen (F '' S) := fun S hS hSo =>
    RadGen.isOpen_image_radialInv hWs hSo hS
  -- the domain at `s + ρ` is the image of the domain of `W'`
  have hdom : radialDomain W (s + ρ) = F '' U' := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzs, hz'⟩ := mem_radialDomain_add_iff.1 hz
      exact ⟨radialMap W s z, hz', radialInv_radialMap hzs⟩
    · rintro ⟨w, hw, rfl⟩
      have hwD : w ∈ D := radialDomain_subset_D hw
      exact mem_radialDomain_add_iff.2 ⟨hbij.mapsTo hwD, by rw [hinv.1 hwD]; exact hw⟩
  have hK'cl : ∀ k ∈ K', k ∈ closure D := by
    rintro _ ⟨ρ', hρ', rfl⟩
    exact tip_mem_closure hW' (h2 ρ' hρ'.2)
  -- (a) the image of the domain of `W'` avoids the slits
  have hFU'E : F '' U' ⊆ E := by
    rintro _ ⟨w, hw, rfl⟩
    have hwD : w ∈ D := radialDomain_subset_D hw
    have hws : F w ∈ radialDomain W s := hbij.mapsTo hwD
    rw [hUs] at hws
    have hws' := connectedComponentIn_subset _ _ hws
    refine ⟨hws'.1, ?_⟩
    rintro (h | ⟨k, hk, hFk⟩)
    · exact hws'.2 h
    · by_cases hkD : k ∈ D
      · have hkw : k = w := hbij.injOn hkD hwD hFk
        rw [hU'] at hw
        have := (connectedComponentIn_subset _ _ hw).2
        exact this (hkw ▸ hk)
      · exact not_mem_image_of_frontier hcs hbij.injOn hFopen (hK'cl k hk) hkD
          ⟨w, hwD, hFk.symm⟩
  have h0U' : (0 : ℂ) ∈ U' := RadGen.zero_mem_radialDomain (contW hW' ρ)
  have hF0 : F 0 = 0 := radialInv_zero hWs
  have h0E : (0 : ℂ) ∈ E := by
    have := hFU'E ⟨0, h0U', hF0⟩; exact this
  have hpre : IsPreconnected (F '' U') := by
    have hc : ContinuousOn F U' := (radialInv_differentiableOn hWs).continuousOn.mono
      fun w hw => radialDomain_subset_D hw
    rw [hU'] at hc ⊢
    exact isPreconnected_connectedComponentIn.image _ hc
  have ha : F '' U' ⊆ connectedComponentIn E 0 :=
    hpre.subset_connectedComponentIn ⟨0, h0U', hF0⟩ hFU'E
  -- (b) the component of the center lies in the image
  have hb : connectedComponentIn E 0 ⊆ F '' U' := by
    set Q := connectedComponentIn E 0 with hQ
    have hQs : Q ⊆ radialDomain W s := by
      rw [hUs]
      exact connectedComponentIn_mono _ fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩
    set g := radialMap W s
    have hgc : ContinuousOn g Q := (RadGen.continuousOn_radialMap hWs).mono hQs
    have hY : IsPreconnected (g '' Q) := isPreconnected_connectedComponentIn.image _ hgc
    have hg0 : g 0 = 0 := RadGen.radialMap_zero hWs
    have h0Q : (0 : ℂ) ∈ Q := mem_connectedComponentIn h0E
    have hYsub : g '' Q ⊆ D \ K' := by
      rintro _ ⟨q, hq, rfl⟩
      have hqs := hQs hq
      refine ⟨radialMap_mem hqs, fun hk => ?_⟩
      have hqE := connectedComponentIn_subset _ _ hq
      apply hqE.2
      right
      exact ⟨g q, hk, radialInv_radialMap hqs⟩
    have hYU : g '' Q ⊆ U' := by
      rw [hU']
      exact hY.subset_connectedComponentIn ⟨0, h0Q, hg0⟩ hYsub
    intro q hq
    exact ⟨g q, hYU ⟨q, hq, rfl⟩, radialInv_radialMap (hQs hq)⟩
  have htip := tip_image_add hW h2 hcs
  refine ⟨continuousOn_radialInv_add hW hcs hcr, radialInv_differentiableOn hWsr,
    RadGen.bijOn_radialInv hWsr, RadGen.invOn_radial hWsr, RadGen.deriv_radialMap_zero hWsr, ?_⟩
  show radialDomain W (s + ρ) = connectedComponentIn (D \ radialTip W '' Icc 0 (s + ρ)) 0
  rw [htip, hdom]
  exact Subset.antisymm ha hb

/-- The tip after `s` is `F_s` of the tip of `W'`, hence continuous when both are. -/
theorem continuousOn_tip_add {s ρ : ℝ≥0} (h1 : diskGenerated W s)
    (h2 : ∀ ρ' ≤ ρ, diskGenerated (shiftW W s) ρ')
    (h1c : ContinuousOn (radialTip W) (Icc 0 s))
    (h2c : ContinuousOn (radialTip (shiftW W s)) (Icc 0 ρ)) :
    ContinuousOn (radialTip W) (Icc 0 (s + ρ)) := by
  have hW' := continuous_shiftW hW s
  have hcs : ContinuousOn (radialInv W s) (closure D) := h1.1
  have hsub : ContinuousOn (fun t : ℝ≥0 => t - s) (Icc s (s + ρ)) :=
    (continuous_id.sub continuous_const).continuousOn
  have hmaps : MapsTo (fun t : ℝ≥0 => t - s) (Icc s (s + ρ)) (Icc 0 ρ) := fun t ht =>
    ⟨bot_le, by rw [tsub_le_iff_left]; exact ht.2⟩
  have h2' : ContinuousOn (fun t : ℝ≥0 => radialTip (shiftW W s) (t - s)) (Icc s (s + ρ)) :=
    h2c.comp hsub hmaps
  have h3 : ContinuousOn (fun t : ℝ≥0 => radialInv W s (radialTip (shiftW W s) (t - s)))
      (Icc s (s + ρ)) :=
    hcs.comp h2' fun t ht => tip_mem_closure hW' (h2 _ (hmaps ht).2)
  have h4 : ContinuousOn (radialTip W) (Icc s (s + ρ)) := by
    refine h3.congr fun t ht => ?_
    have he : t = s + (t - s) := (add_tsub_cancel_of_le ht.1).symm
    show radialTip W t = radialInv W s (radialTip (shiftW W s) (t - s))
    conv_lhs => rw [he]
    exact radialTip_add hW hcs (h2 _ (hmaps ht).2).1
  have hunion : Icc (0 : ℝ≥0) (s + ρ) = Icc 0 s ∪ Icc s (s + ρ) :=
    (Icc_union_Icc_eq_Icc bot_le le_self_add).symm
  rw [hunion]
  exact h1c.union_of_isClosed h4 isClosed_Icc isClosed_Icc

end IGBlueprint.Lib.RadSew
