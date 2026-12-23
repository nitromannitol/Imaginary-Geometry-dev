import IGBlueprint.Lib.N60_1FinRun
import IGBlueprint.Lib.N47_2FinBanPre
import IGBlueprint.Lib.N47_2FinBanFlo
import IGBlueprint.Lib.N6_5FinSide

/-!
# Node 60.1: an access of a smaller domain at the band of two walks

`collar_core`: `ψ` is a chart of a slit domain, `Z` two walks in its half-plane and `Φ` the chart of a domain off the band of the walks.
Near a real point which `Φ` sends to the band over the open half-plane, `Φ` runs along one of the two walks, in the right direction.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N5_3Fin (Good)
open IGBlueprint.Lib.N47_2Fin (gaps side_free beside comp_right comp_left)

/-- A component beside a ray is a pocket on this side. -/
theorem side_pocket {c : Curve} (hc : Good c) {z : ℂ} {s : Side} (hz : z ∈ QuantumZipper.H \ c.finiteTrace) {x : ℝ} (hx : x ∈ s.ray)
    (hxc : (x : ℂ) ∉ c.finiteTrace) (hcl : (x : ℂ) ∈ closure (connectedComponentIn (QuantumZipper.H \ c.finiteTrace) z)) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ onSphere p.dom = pt '' connectedComponentIn (QuantumZipper.H \ c.finiteTrace) z := by
  obtain ⟨p, hp⟩ := N6_5Fin.exists_pocket hc (x := x) hxc
  have hside : p.side = s := by
    have h1 := N6_6.ispec_sign hp
    have h2 : 0 < s.sign * x := hx
    revert h1 h2
    cases p.side <;> cases s <;> simp [Side.sign] <;> intros <;> linarith
  obtain ⟨U, hU, hxU, hsub⟩ := N6_6Region.half_near (N6_6Region.dom_region hp.1).1 (N6_6Region.dom_closed hp.1) hxc
    (N6_6Region.base_closure hp.1 hp.2.1) ((N6_6Region.dom_in hp.1).trans sdiff_subset)
  obtain ⟨w, hwU, hwC⟩ := mem_closure_iff.1 hcl (pt ⁻¹' U) (hU.preimage OnePoint.continuous_coe) hxU
  have hwA := connectedComponentIn_subset _ _ hwC
  obtain ⟨v, hv, e⟩ := hp.1.2.2.2.1
  have hwd : w ∈ points p.dom := by
    obtain ⟨w', hw', e'⟩ := hsub ⟨hwU, ⟨w, hwA.1, rfl⟩⟩
    rwa [← OnePoint.coe_injective e']
  refine ⟨p, hp.1, hside, ?_⟩
  show pt '' points p.dom = _
  rw [e] at hwd ⊢
  rw [show connectedComponentIn (QuantumZipper.H \ c.finiteTrace) z = connectedComponentIn (QuantumZipper.H \ c.finiteTrace) w from
    connectedComponentIn_eq hwC]
  exact congrArg _ (connectedComponentIn_eq hwd)

/-- The closed band of two walks. -/
def band (Z : BankPair) : Set Sph := (⋃ C ∈ gaps Z, C.U) ∪ Z.rim

theorem collar_core {Z : BankPair} {Y : Curve} (hZ : frontierOrder (Z .left) (Z .right) Y) {Φ ψ : SphereMap} {U : Region} {x δ : ℝ} (hδ : 0 < δ)
    (hψc : ContinuousOn ψ (closure half)) (hψi : InjOn ψ half) (hψm : MapsTo ψ half half)
    (hψd : DifferentiableOn ℂ (localCoord ψ) H) (hΦ : Extended Φ half U) (hU : U ⊆ half)
    (hin : ∀ ζ ∈ half, ψ ζ ∈ U → ζ ∉ band Z) (hhalf : ∀ z ∈ closure H ∩ ball (x : ℂ) δ, Φ (pt z) ∈ ψ '' half)
    (hbd : ∀ y : ℝ, (y : ℂ) ∈ ball (x : ℂ) δ → ∃ ζ ∈ half ∩ band Z, ψ ζ = Φ (realPt y)) :
    InjOn Φ (pt '' (closure H ∩ ball (x : ℂ) δ)) ∧ ∃ s : Side, ∀ ε ∈ Ioo 0 δ,
      ((linePiece (x + s.sign * ε) (x - s.sign * ε)).map Φ).subarc ((Z s).map ψ) := by
  set B := ball (x : ℂ) δ with hB
  have hho : IsOpen (half : Set Sph) := OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H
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
  set M : SphereMap := J ∘ Φ with hM
  have hMh : ∀ z ∈ closure H ∩ B, M (pt z) ∈ half ∧ ψ (M (pt z)) = Φ (pt z) := fun z hz => hJs _ (hhalf z hz)
  have hclo : ∀ z ∈ closure H, pt z ∈ closure half := fun z hz => N47_2Fin.mem_closure_pt.2 hz
  have hvc : ∀ v : ℂ, ContinuousAt value (pt v) := fun v => (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id
  have hΦv : ContinuousOn (fun z : ℂ => value (Φ (pt z))) (closure H ∩ B) := fun z hz => by
    have h1 : ContinuousWithinAt (fun z : ℂ => Φ (pt z)) (closure H ∩ B) z :=
      (hΦ.2.comp OnePoint.continuous_coe.continuousOn fun z hz => hclo z hz.1) z hz
    obtain ⟨_, hq, e⟩ := hhalf z hz
    exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => Φ (pt z)) (by
      show ContinuousAt value (Φ (pt z)); have h2 := (hval (Φ (pt z)) (e ▸ hψm hq)).1; rw [← h2]; exact hvc _) h1
  have hMe : ∀ z ∈ closure H ∩ B, M (pt z) = pt (Function.invFunOn f H (value (Φ (pt z)))) := fun z hz => hJf _ (hhalf z hz)
  have hMc : ContinuousOn (fun z : ℂ => M (pt z)) (closure H ∩ B) := by
    refine ContinuousOn.congr ?_ hMe
    exact OnePoint.continuous_coe.comp_continuousOn (hinv.1.continuousOn.comp hΦv fun z hz => hvi _ (hhalf z hz))
  have hsub : H ∩ B ⊆ closure H ∩ B := inter_subset_inter_left _ subset_closure
  have hMi : InjOn (fun z : ℂ => M (pt z)) (H ∩ B) := fun z hz w hw e => by
    have h1 : Φ (pt z) = Φ (pt w) := by
      rw [← (hMh z (hsub hz)).2, ← (hMh w (hsub hw)).2]; exact congrArg ψ e
    exact OnePoint.coe_injective (hΦ.1.2.2.1.injOn ⟨z, hz.1, rfl⟩ ⟨w, hw.1, rfl⟩ h1)
  have hMd : DifferentiableOn ℂ (localCoord M) (H ∩ B) := by
    have h1 : DifferentiableOn ℂ (localCoord Φ) (H ∩ B) := fun z hz => by
      refine (hΦ.1.2.2.2.2 z ⟨z, hz.1, rfl⟩ ?_).differentiableWithinAt
      obtain ⟨_, hq, e⟩ := hhalf z (hsub hz)
      rw [← e]; rintro h; have := hψm hq; rw [h] at this; exact N17_2Comp.pole_not_mem_half this
    refine (hinv.1.comp h1 fun z hz => hvi _ (hhalf z (hsub hz))).congr fun z hz => ?_
    show value (M (pt z)) = _
    rw [hMe z (hsub hz)]; rfl
  have hMn : ∀ z ∈ H ∩ B, M (pt z) ∉ band Z := fun z hz => hin _ (hMh z (hsub hz)).1 (by
    rw [(hMh z (hsub hz)).2]; exact hΦ.1.2.2.1.mapsTo ⟨z, hz.1, rfl⟩)
  -- the pocket
  have hne : (H ∩ B).Nonempty := by
    refine ⟨x + (δ/2 : ℝ) * Complex.I, by show 0 < ((x : ℂ) + (δ/2 : ℝ) * Complex.I).im; simp [hδ], ?_⟩
    rw [hB, mem_ball, dist_eq_norm]; simp [abs_of_pos hδ]; linarith
  obtain ⟨z₀, hz₀⟩ := hne
  have hconn : IsPreconnected ((fun z : ℂ => value (M (pt z))) '' (H ∩ B)) := by
    refine (((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected).image _ fun z hz => ?_
    refine ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z : ℂ => M (pt z)) ?_ ((hMc.mono hsub) z hz)
    show ContinuousAt value (M (pt z))
    rw [← (hval _ (hMh z (hsub hz)).1).1]; exact hvc _
  have hz0h := hval _ (hMh z₀ (hsub hz₀)).1
  have hbes := beside hZ hz0h.2 (by rw [hz0h.1]; exact fun h => hMn _ hz₀ (Or.inl h)) (by rw [hz0h.1]; exact fun h => hMn _ hz₀ (Or.inr h))
  have hgood : ∀ s, Good (Z s) := by rintro (_ | _); exacts [⟨hZ.1, hZ.2.2.1⟩, ⟨hZ.2.1, hZ.2.2.2.1⟩]
  have hpock : ∃ s : Side, ∃ p : Pocket, p.ofChord (Z s) ∧ p.side = s ∧
      onSphere p.dom = pt '' connectedComponentIn (QuantumZipper.H \ (Z s).finiteTrace) (value (M (pt z₀))) ∧
      ∀ q ∈ onSphere p.dom, q ∉ band Z := by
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
  have hMin : ∀ z ∈ H ∩ B, M (pt z) ∈ onSphere p.dom := fun z hz => by
    rw [hdom, ← (hval _ (hMh z (hsub hz)).1).1]
    refine mem_image_of_mem _ (hconn.subset_connectedComponentIn ⟨z₀, hz₀, rfl⟩ ?_ ⟨z, hz, rfl⟩)
    rintro _ ⟨w, hw, rfl⟩
    have h1 := hval _ (hMh w (hsub hw)).1
    refine ⟨h1.2, fun h2 => hMn w hw (Or.inr ?_)⟩
    have h3 : M (pt w) ∈ (Z s).trace := by rw [← h1.1]; exact h2
    cases s; exacts [Or.inl h3, Or.inr h3]
  have hreal : ∀ y : ℝ, (y : ℂ) ∈ B → M (realPt y) ∈ half ∧ M (realPt y) ∉ onSphere p.dom := fun y hy => by
    obtain ⟨h1, h2⟩ := hMh y ⟨real_mem_half y, hy⟩
    obtain ⟨ζ, hζ, e⟩ := hbd y hy
    refine ⟨h1, fun h3 => hfree _ h3 ?_⟩
    have : M (realPt y) = ζ := hψi h1 hζ.1 (h2.trans e.symm)
    rw [this]; exact hζ.2
  obtain ⟨h1, h2⟩ := runs_along (hgood s) hp hδ hMc hMi hMd hMin hreal
  constructor
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ e
    exact h1 ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (by show J (Φ (pt z)) = J (Φ (pt w)); rw [e])
  refine ⟨s, fun ε hε => ?_⟩
  have h3 := h2 ε hε
  rw [hps] at h3
  have hZc : (Z s).trace ⊆ closure half := (hgood s).2.2.2
  have h4 := subarc_map h3 (hψc.mono hZc)
  convert h4 using 1
  set a : ℝ → ℝ := fun t => x + s.sign * ε + t * ((x - s.sign * ε) - (x + s.sign * ε)) with ha
  have hac : Continuous a := by rw [ha]; fun_prop
  have hss : s.sign = 1 ∨ s.sign = -1 := by cases s <;> simp [Side.sign]
  have hat : ∀ t ∈ unitInterval, (a t : ℂ) ∈ B := fun t ht => by
    rw [hB, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    obtain ⟨h1, h2⟩ := ht
    obtain ⟨h3, h4⟩ := hε
    rcases hss with h | h <;> rw [ha] <;> simp only [h] <;> constructor <;> nlinarith
  have hpa : ContinuousOn (fun t => realPt (a t)) (Icc 0 1) :=
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp hac)).continuousOn
  have hmem : ∀ t ∈ Icc (0:ℝ) 1, (a t : ℂ) ∈ closure H ∩ B := fun t ht => ⟨real_mem_half _, hat t ht⟩
  have hMa : ContinuousOn (fun t => M (realPt (a t))) (Icc 0 1) :=
    hMc.comp (Complex.continuous_ofReal.comp hac).continuousOn hmem
  have hΦa : ContinuousOn (fun t => Φ (realPt (a t))) (Icc 0 1) :=
    hΦ.2.comp hpa fun t ht => hclo _ (hmem t ht).1
  have e1 : (linePiece (x + s.sign * ε) (x - s.sign * ε)).map M = Curve.ofFun fun t => M (realPt (a t)) :=
    N62_7Fin.map_ofFun (F := fun t => realPt (a t)) hpa hMa
  have e2 : (linePiece (x + s.sign * ε) (x - s.sign * ε)).map Φ = Curve.ofFun fun t => Φ (realPt (a t)) :=
    N62_7Fin.map_ofFun (F := fun t => realPt (a t)) hpa hΦa
  have e3 : ∀ t ∈ Icc (0:ℝ) 1, ψ (M (realPt (a t))) = Φ (realPt (a t)) := fun t ht => (hMh _ (hmem t ht)).2
  rw [e1, e2, N62_7Fin.map_ofFun hMa (hΦa.congr e3)]
  exact (N1_2.ofFun_congr e3).symm

end IGBlueprint.Lib.N60_1Fin
