import IGBlueprint.Lib.N44_2FinSid
import IGBlueprint.Lib.N44_2FinTwl

/-!
# Node 44.2, step `EdgeStep`: a chart of a part of the complement of an arc

`F` maps the half-plane into the complement of the arc `c`, `u` is a real point with `F u` on the arc, and `v` a real point with
`F v = e` real. `ζ = back Φ F` is the transition map to the slit chart. It has limits `u'`, `v'` at the two points.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
open scoped Real

namespace IGBlueprint.Lib.N44_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N43_3Fin.Rst
open QuantumZipper (Hbar)
open IGBlueprint.Lib.N29_8Fin (NearId SecArg)

variable {c : Curve} {z : ℂ} {x : ℝ} {Φ F : ℂ → ℂ} {τ : ℂ → ℝ} {op sd ot : ℝ}

theorem ofReal_mem (t : ℝ) : (t : ℂ) ∈ Hbar := by show 0 ≤ (t : ℂ).im; simp

/-- The transition map. -/
def back (Φ F : ℂ → ℂ) (w : ℂ) : ℂ := Function.invFunOn Φ H (F w)

/-- A univalent map into the complement of the arc. -/
structure Into (c : Curve) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F H
  inj : InjOn F H
  maps : MapsTo F H (H \ c.finiteTrace)

section Back

variable (P : PlnC c z x Φ τ op sd ot) (hF : Into c F)
include P hF

theorem back_mem {w : ℂ} (hw : w ∈ H) : back Φ F w ∈ H := Function.invFunOn_mem (P.conf.2.surjOn (hF.maps hw))

theorem back_fwd {w : ℂ} (hw : w ∈ H) : Φ (back Φ F w) = F w := Function.invFunOn_eq (P.conf.2.surjOn (hF.maps hw))

theorem back_diff : DifferentiableOn ℂ (back Φ F) H :=
  (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H P.conf).1.comp hF.diff hF.maps

theorem back_inj : InjOn (back Φ F) H := fun w hw v hv h => hF.inj hw hv (by rw [← back_fwd P hF hw, h, back_fwd P hF hv])

theorem back_hbar {w : ℂ} (hw : w ∈ H) : back Φ F w ∈ Hbar := le_of_lt (show 0 < (back Φ F w).im from back_mem P hF hw)

/-- **The limit at a point which is not on the arc.** -/
theorem back_out (hA : ArcC c z x) {v e : ℝ} (h : Tendsto F (𝓝[H] (v : ℂ)) (𝓝 (e : ℂ))) (he : e ≠ x) :
    ∃ v' : ℝ, Φ v' = e ∧ Tendsto (back Φ F) (𝓝[H] (v : ℂ)) (𝓝 (v' : ℂ)) := by
  obtain ⟨v', hv', -⟩ := exists_crd P he
  refine ⟨v', hv', crd_tendsto P (l := 𝓝[H] (v : ℂ)) (u := back Φ F) (p := e) (mem_of_superset self_mem_nhdsWithin fun w hw => back_hbar P hF hw) (h.congr' ?_) fun y hy h1 => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with w hw using (back_fwd P hF hw).symm
  · refine one_pre P hA (p := (e : ℂ)) (fun h2 => ?_) hy (ofReal_mem v') h1 hv'
    rcases hA.cases h2 with h3 | ⟨y, hy, h3⟩
    · exact absurd (Complex.ofReal_injective (OnePoint.coe_injective h3)) he
    · have h4 : 0 < y.im := hy
      rw [show y = (e : ℂ) from OnePoint.coe_injective h3] at h4; simp at h4

/-- **The limit at a point of the arc.** -/
theorem back_bank {u : ℝ} {b : ℂ} (h : Tendsto F (𝓝[H] (u : ℂ)) (𝓝 b)) (hb : b ∈ c.finiteTrace) (hb0 : 0 < b.im) :
    ∃ u' ∈ Ioo 0 ot, Φ u' = b ∧ Tendsto (back Φ F) (𝓝[H] (u : ℂ)) (𝓝 (u' : ℂ)) := by
  set ζ := back Φ F with hζ
  have o1 := P.sdp
  have o2 := P.otp
  have hK : IsCompact (Hbar ∩ Φ ⁻¹' closedBall b 1) := lift_compact P (isCompact_closedBall b 1)
  have hev : ∀ᶠ w in 𝓝[H] (u : ℂ), ζ w ∈ Hbar ∩ Φ ⁻¹' closedBall b 1 := by
    filter_upwards [self_mem_nhdsWithin, h.eventually (closedBall_mem_nhds b one_pos)] with w hw h2
    exact ⟨back_hbar P hF hw, by show Φ (ζ w) ∈ closedBall b 1; rw [back_fwd P hF hw]; exact h2⟩
  -- the possible limits
  have hreal : ∀ y ∈ Hbar, Φ y = b → ∃ t ∈ Ioo 0 ot, y = (t : ℝ) := fun y hy h1 => by
    rcases hbar_cases hy with h2 | ⟨t, rfl⟩
    · have h3 := P.conf.2.mapsTo h2; rw [h1] at h3; exact absurd hb h3.2
    · refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · by_contra h2; have h3 := (P.realL t (not_lt.1 h2)).1; rw [h1] at h3; exact hb0.ne' h3
      · by_contra h2; have h3 := (P.realR t (not_lt.1 h2)).1; rw [h1] at h3; exact hb0.ne' h3
  set S : Set ℂ := {y | y ∈ Hbar ∧ Φ y = b} with hS
  have hSf : S.Finite := by
    have h1 : S ⊆ (fun t : ℝ => (t : ℂ)) '' ({t ∈ Icc 0 sd | Φ t = b} ∪ {t ∈ Icc sd ot | Φ t = b}) := by
      rintro y ⟨hy, h1⟩
      obtain ⟨t, ht, rfl⟩ := hreal y hy h1
      rcases le_total t sd with h2 | h2
      · exact ⟨t, .inl ⟨⟨ht.1.le, h2⟩, h1⟩, rfl⟩
      · exact ⟨t, .inr ⟨⟨h2, ht.2.le⟩, h1⟩, rfl⟩
    refine (Finite.image _ (Finite.union ?_ ?_)).subset h1
    · exact Set.Subsingleton.finite fun s hs t ht => P.injL hs.1 ht.1 (hs.2.trans ht.2.symm)
    · exact Set.Subsingleton.finite fun s hs t ht => P.injR hs.1 ht.1 (hs.2.trans ht.2.symm)
  have hclu : ∀ y ∈ Hbar ∩ Φ ⁻¹' closedBall b 1, MapClusterPt y (𝓝[H] (u : ℂ)) ζ → y ∈ S := fun y hy hc => by
    refine ⟨hy.1, ?_⟩
    have h2 : ClusterPt y (map ζ (𝓝[H] (u : ℂ))) := hc
    have h3 : map ζ (𝓝[H] (u : ℂ)) ≤ 𝓟 Hbar := le_principal_iff.2 (hev.mono fun w hw => hw.1)
    have h4 : NeBot (𝓝 y ⊓ map ζ (𝓝[H] (u : ℂ))) := h2
    have h5 : Tendsto Φ (𝓝 y ⊓ map ζ (𝓝[H] (u : ℂ))) (𝓝 (Φ y)) := (P.cont y hy.1).mono_left (inf_le_inf_left _ h3)
    have h6 : Tendsto Φ (𝓝 y ⊓ map ζ (𝓝[H] (u : ℂ))) (𝓝 b) := by
      refine (tendsto_map'_iff.2 (h.congr' ?_)).mono_left inf_le_right
      filter_upwards [self_mem_nhdsWithin] with w hw using (back_fwd P hF hw).symm
    exact tendsto_nhds_unique h5 h6
  have hnb : (𝓝[H] (u : ℂ)).NeBot := nhds_H_neBot (by simp)
  obtain ⟨p, hp, hpc⟩ := hK.exists_mapClusterPt (f := 𝓝[H] (u : ℂ)) (u := ζ) (le_principal_iff.2 hev)
  have hpS := hclu p hp hpc
  obtain ⟨t, ht, rfl⟩ := hreal p hpS.1 hpS.2
  refine ⟨t, ht, hpS.2, hK.tendsto_nhds_of_unique_mapClusterPt hev fun y hy hc => ?_⟩
  have hyS := hclu y hy hc
  by_contra hne
  -- two disjoint open sets
  have hS' : IsClosed (S \ {(t : ℂ)}) := (hSf.subset sdiff_subset).isClosed
  obtain ⟨O₁, O₂, o1', o2', h1, h2, h3⟩ := normal_separation (isClosed_singleton (x := (t : ℂ))) hS' disjoint_sdiff_right
  have hev2 : ∀ᶠ w in 𝓝[H] (u : ℂ), ζ w ∈ O₁ ∪ O₂ := by
    by_contra hcon
    have h4 : ∃ᶠ w in 𝓝[H] (u : ℂ), ζ w ∈ (Hbar ∩ Φ ⁻¹' closedBall b 1) \ (O₁ ∪ O₂) :=
      ((not_eventually.1 hcon).and_eventually hev).mono fun w hw => ⟨hw.2, hw.1⟩
    obtain ⟨q, hq, hqc⟩ := (hK.diff (o1'.union o2')).exists_mapClusterPt_of_frequently h4
    have h5 := hclu q hq.1 hqc
    by_cases h6 : q = t
    · exact hq.2 (.inl (h1 h6))
    · exact hq.2 (.inr (h2 ⟨h5, h6⟩))
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev2
  have hcon : IsPreconnected (ζ '' (ball (u : ℂ) ε ∩ H)) :=
    ((convex_ball _ _).inter convex_H).isPreconnected.image _ ((back_diff P hF).continuousOn.mono inter_subset_right)
  have hsub : ζ '' (ball (u : ℂ) ε ∩ H) ⊆ O₁ ∪ O₂ := by rintro _ ⟨w, hw, rfl⟩; exact hεs hw
  have hmem : ball (u : ℂ) ε ∩ H ∈ 𝓝[H] (u : ℂ) := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)) self_mem_nhdsWithin
  rcases hcon.subset_or_subset o1' o2' h3 hsub with h4 | h4
  · have h5 := (mapClusterPt_iff_frequently.1 hc) O₂ (o2'.mem_nhds (h2 ⟨hyS, hne⟩))
    obtain ⟨w, hw, hw'⟩ := (h5.and_eventually hmem).exists
    exact disjoint_left.1 h3 (h4 ⟨w, hw', rfl⟩) hw
  · have h5 := (mapClusterPt_iff_frequently.1 hpc) O₁ (o1'.mem_nhds (h1 rfl))
    obtain ⟨w, hw, hw'⟩ := (h5.and_eventually hmem).exists
    exact disjoint_left.1 h3 hw (h4 ⟨w, hw', rfl⟩)

end Back

end IGBlueprint.Lib.N44_2Fin
