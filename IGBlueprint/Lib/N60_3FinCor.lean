import IGBlueprint.Lib.N60_3FinNea
import IGBlueprint.Lib.N60_3FinRun
import IGBlueprint.Lib.N60_1FinCol

/-!
# Node 60.3: an access of a smaller domain at the band, also over the real line

`access_core`: `ψ` is the chart of a slit, `Z` its two walks with the chord `Y` between them, and `Φ` the chart of a domain `U` off the band.
If near the real point `x` the boundary values of `Φ` are values of `ψ` on the chord, then near `x` they run along one of the walks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N47_2Fin (gaps side_free beside comp_right comp_left)
open IGBlueprint.Lib.N60_1Fin (side_pocket trace_band)

theorem access_core {Z : BankPair} {Y : Curve} (hZ : frontierOrder (Z .left) (Z .right) Y) {Φ ψ : SphereMap} {U : Region} {x δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hψc : ContinuousOn ψ (closure half)) (hψi : InjOn ψ half) (hψm : MapsTo ψ half half)
    (hψd : DifferentiableOn ℂ (localCoord ψ) H) (hΦ : Extended Φ half U) (hU : U ⊆ half)
    (hin : ∀ ζ ∈ half, ψ ζ ∈ U → ζ ∉ N60_1Fin.band Z)
    (hnear : ∃ V, IsOpen V ∧ Φ (realPt x) ∈ V ∧ V ∩ half ⊆ ψ '' half)
    (hbd : ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) δ₀ → ∀ ζ ∈ closure half, ψ ζ = Φ (realPt y) → ζ ∈ Y.trace) :
    ∃ s : Side, ∃ δ > 0, ∃ τ : ℝ → ℝ, (∀ y ∈ Ioo (x - δ) (x + δ), τ y ∈ Ioo (0 : ℝ) 1 ∧ ψ ((Z s).run (τ y)) = Φ (realPt y)) ∧
      StrictAntiOn (fun y => s.sign * τ y) (Ioo (x - δ) (x + δ)) := by
  obtain ⟨V, hV, hxV, hVs⟩ := hnear
  have hcw : ContinuousOn (fun z : ℂ => Φ (pt z)) (closure H) :=
    hΦ.2.comp OnePoint.continuous_coe.continuousOn fun z hz => N47_2Fin.mem_closure_pt.2 hz
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.mem_nhdsWithin_iff.1 (hcw _ (N60_1Fin.real_mem_half x) (hV.mem_nhds hxV))
  set δ := min δ₀ δ₁ with hδd
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  set B := ball (x : ℂ) δ with hB
  have hB0 : B ⊆ ball (x : ℂ) δ₀ := ball_subset_ball (min_le_left _ _)
  have hhalf : ∀ z ∈ H ∩ B, Φ (pt z) ∈ ψ '' half := fun z hz =>
    hVs ⟨hb₁ ⟨ball_subset_ball (min_le_right _ _) hz.2, subset_closure hz.1⟩, hU (hΦ.1.2.2.1.mapsTo ⟨z, hz.1, rfl⟩)⟩
  set J := InverseOn ψ half with hJ
  have hJs : ∀ y ∈ ψ '' half, J y ∈ half ∧ ψ (J y) = y := fun y hy => N14_1.inverseOn_spec hy
  have hval : ∀ q ∈ half, pt (value q) = q ∧ value q ∈ H := by rintro _ ⟨v, hv, rfl⟩; exact ⟨rfl, hv⟩
  set f := localCoord ψ with hf
  have hfv : ∀ z ∈ H, pt (f z) = ψ (pt z) ∧ f z ∈ H := fun z hz => hval _ (hψm ⟨z, hz, rfl⟩)
  have hfi : InjOn f H := fun z hz w hw e => OnePoint.coe_injective (hψi ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (by
    show ψ (pt z) = ψ (pt w); rw [← (hfv z hz).1, ← (hfv w hw).1, e]))
  have hinv := InteractingSLE.isConformalBijection_invFunOn (g := f) (D := H) (V := f '' H) QuantumZipper.isOpen_H ⟨hψd, hfi.bijOn_image⟩
  have hJf : ∀ q ∈ ψ '' half, J q = pt (Function.invFunOn f H (value q)) := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have h1 : value (ψ (pt z)) ∈ f '' H := ⟨z, hz, rfl⟩
    have h2 := Function.invFunOn_mem h1
    have h3 := Function.invFunOn_eq h1
    refine hψi (hJs _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩).1 ⟨_, h2, rfl⟩ ?_
    rw [(hJs _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩).2]
    show _ = ψ (pt _)
    rw [← (hfv _ h2).1, h3, (hval _ (hψm ⟨z, hz, rfl⟩)).1]
  have hvi : ∀ q ∈ ψ '' half, value q ∈ f '' H := by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
  set M : ℂ → Sph := fun z => J (Φ (pt z)) with hM
  have hMh : ∀ z ∈ H ∩ B, M z ∈ half ∧ ψ (M z) = Φ (pt z) := fun z hz => hJs _ (hhalf z hz)
  have hMe : ∀ z ∈ H ∩ B, M z = pt (Function.invFunOn f H (value (Φ (pt z)))) := fun z hz => hJf _ (hhalf z hz)
  have hMi : InjOn M (H ∩ B) := fun z hz w hw e => by
    have h1 : Φ (pt z) = Φ (pt w) := by rw [← (hMh z hz).2, ← (hMh w hw).2, e]
    exact OnePoint.coe_injective (hΦ.1.2.2.1.injOn ⟨z, hz.1, rfl⟩ ⟨w, hw.1, rfl⟩ h1)
  have hMd : DifferentiableOn ℂ (fun z => value (M z)) (H ∩ B) := by
    have h1 : DifferentiableOn ℂ (localCoord Φ) (H ∩ B) := fun z hz => by
      refine (hΦ.1.2.2.2.2 z ⟨z, hz.1, rfl⟩ ?_).differentiableWithinAt
      obtain ⟨_, hq, e⟩ := hhalf z hz
      rw [← e]; rintro h; have := hψm hq; rw [h] at this; exact N17_2Comp.pole_not_mem_half this
    refine (hinv.1.comp h1 fun z hz => hvi _ (hhalf z hz)).congr fun z hz => ?_
    show value (M z) = _
    rw [hMe z hz]; rfl
  have hMn : ∀ z ∈ H ∩ B, M z ∉ N60_1Fin.band Z := fun z hz => hin _ (hMh z hz).1 (by
    rw [(hMh z hz).2]; exact hΦ.1.2.2.1.mapsTo ⟨z, hz.1, rfl⟩)
  -- the pocket
  have hne : (H ∩ B).Nonempty := by
    refine ⟨x + (δ/2 : ℝ) * Complex.I, by show 0 < ((x : ℂ) + (δ/2 : ℝ) * Complex.I).im; simp [hδ], ?_⟩
    rw [hB, mem_ball, dist_eq_norm]; simp [abs_of_pos hδ]; linarith
  obtain ⟨z₀, hz₀⟩ := hne
  have hconn : IsPreconnected ((fun z : ℂ => value (M z)) '' (H ∩ B)) :=
    (((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected).image _ hMd.continuousOn
  have hz0h := hval _ (hMh z₀ hz₀).1
  have hbes := beside hZ hz0h.2 (by rw [hz0h.1]; exact fun h => hMn _ hz₀ (Or.inl h)) (by rw [hz0h.1]; exact fun h => hMn _ hz₀ (Or.inr h))
  have hgood : ∀ s, Good (Z s) := by rintro (_ | _); exacts [⟨hZ.1, hZ.2.2.1⟩, ⟨hZ.2.1, hZ.2.2.2.1⟩]
  have hpock : ∃ s : Side, ∃ p : Pocket, p.ofChord (Z s) ∧ p.side = s ∧
      onSphere p.dom = pt '' connectedComponentIn (QuantumZipper.H \ (Z s).finiteTrace) (value (M z₀)) ∧
      ∀ q ∈ onSphere p.dom, q ∉ N60_1Fin.band Z := by
    rcases hbes with h | h
    · obtain ⟨h1, y, hy, h2, h3⟩ := h
      obtain ⟨p, hp, hs, e⟩ := side_pocket (s := .right) (hgood .right) h1 (x := y) (by show 0 < Side.right.sign * y; simpa [Side.sign] using hy) h2 h3
      refine ⟨.right, p, hp, hs, e, ?_⟩
      rw [e]; rintro _ ⟨w, hw, rfl⟩
      exact side_free hZ (Or.inl (comp_right ⟨h1, y, hy, h2, h3⟩ hw))
    · obtain ⟨h1, y, hy, h2, h3⟩ := h
      obtain ⟨p, hp, hs, e⟩ := side_pocket (s := .left) (hgood .left) h1 (x := y) (by show 0 < Side.left.sign * y; simpa [Side.sign] using hy) h2 h3
      refine ⟨.left, p, hp, hs, e, ?_⟩
      rw [e]; rintro _ ⟨w, hw, rfl⟩
      exact side_free hZ (Or.inr (comp_left ⟨h1, y, hy, h2, h3⟩ hw))
  obtain ⟨s, p, hp, hps, hdom, hfree⟩ := hpock
  have hMin : ∀ z ∈ H ∩ B, M z ∈ onSphere p.dom := fun z hz => by
    rw [hdom, ← (hval _ (hMh z hz).1).1]
    refine mem_image_of_mem _ (hconn.subset_connectedComponentIn ⟨z₀, hz₀, rfl⟩ ?_ ⟨z, hz, rfl⟩)
    rintro _ ⟨w, hw, rfl⟩
    have h1 := hval _ (hMh w hw).1
    refine ⟨h1.2, fun h2 => hMn w hw (Or.inr ?_)⟩
    have h3 : M w ∈ (Z s).trace := by rw [← h1.1]; exact h2
    cases s; exacts [Or.inl h3, Or.inr h3]
  obtain ⟨τ, h1, h2⟩ := pocket_runs (hgood s) hp hδ hψc (hcw.mono inter_subset_left) (fun z hz => ⟨hMin z hz, (hMh z hz).2⟩) hMi hMd
    fun y hy ζ hζ e => by
      have h3 := hbd y (hB0 hy) ζ hζ e
      exact ⟨fun h4 => hfree _ h4 (trace_band hZ h3), fun h4 => base_free hZ hp hps h4 h3⟩
  exact ⟨s, δ, hδ, τ, fun y hy => ⟨⟨hp.1.trans_lt (h1 y hy).1.1, (h1 y hy).1.2.trans_le hp.2.2.1⟩, (h1 y hy).2⟩, hps ▸ h2⟩

end IGBlueprint.Lib.N60_3Fin
