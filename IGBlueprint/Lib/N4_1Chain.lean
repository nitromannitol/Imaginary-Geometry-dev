import IGBlueprint.Lib.N4_1ChainImg
import IGBlueprint.Lib.N4_1ChainSide

/-!
# Node 4.1: the image of a Loewner chain under the transition map of two launches

`main : N4_1Parts.ImageChain`. Let `A`, `B` be two launches of the nest `N` and `ψ` the transition map between their
local coordinates. The hulls `K t` of a stage `a` whose trace stays in the closed inner cap are fillings of pieces of
the trace; `ψ` maps them to hulls `ψ(K t)`, and the conjugated maps `f t = g_{ψ(K t)} ∘ ψ ∘ g_{K t}⁻¹` extend by Schwarz
reflection to rectangles of a fixed size around the image of `[l, r]`, with uniform bounds.

* `N4_1ChainBd`, `N4_1ChainClear`: boundary values of mapping-out functions, uniform clearance;
* `N4_1ChainTopo`: the abstract pictures `Side`, `Duo`, fillings and images of hulls;
* `N4_1ChainRefl`, `N4_1ChainPair`: reflection and the uniform constants (`Duo.frame`);
* `N4_1ChainFlow`, `N4_1ChainGrow`: continuity in time, growth of the image hulls;
* `N4_1ChainRate`, `N4_1ChainOde`: the first-order expansion, the clock and the flow equation;
* `N4_1ChainDrive`, `N4_1ChainStage`, `N4_1ChainImg`: the image stage and the abstract image chain (`Duo.stage`);
* `N4_1ChainJordan`, `N4_1ChainGeo`, `N4_1ChainSide`: two launches of a nest form a `Duo`.
-/

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped NNReal ENNReal
open QuantumZipper (H)
open IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts

namespace IGBlueprint.Lib.N4_1Chain

/-- The local chart in the vocabulary of `N4_1Parts`. -/
theorem Near.chartNear {N : Nest} {A : Launch} (hA : A.valid N) {l r : ℝ} {a : Stage} {S t₀ : ℝ≥0}
    {f : ℝ≥0 → ℂ → ℂ} (h : Near (dom N A) (A.wall l) (A.wall r) a S f t₀) : ChartNear N A l r a S f t₀ := by
  obtain ⟨O, δ, hO, hc, hδ, h1, h2, h3⟩ := h
  refine ⟨O, δ, hO, hc, hδ, fun t ht hd => ?_, h2, h3⟩
  obtain ⟨e1, e2, e3, e4, e5⟩ := h1 t ht hd
  refine ⟨e1, e2, e3, e4, fun y hy h0 => ?_⟩
  obtain ⟨z, hz, hzt, hzy⟩ := e5 y hy h0
  rw [dom_inter_H hA] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact ⟨w, hw, hzt, hzy⟩

/-- **The image of a Loewner chain under the transition map of two launches is a Loewner chain**, with uniform bounds. -/
theorem main : IGBlueprint.Lib.N4_1Parts.ImageChain := by
  intro N A B l r hN hA hB ho
  obtain ⟨Q, hQ, hst⟩ := (duo hN hA hB ho).stage (zero_mem_closure_cor hN hA)
  refine ⟨Q, hQ, fun a S hW hW0 hη hg hS hin => ?_⟩
  have hsub := clos_inner_sub hN
  have hcore : ∀ t ≤ S, ∃ z ∈ clos N.inner, a.η t = localCoord A.embed z := fun t ht => by
    obtain ⟨y, hy, hyt⟩ := hin t ht
    obtain ⟨z, hz, rfl⟩ := exists_pt hN.1 hy
    rw [embed_eq hA (hsub hz)] at hyt
    exact ⟨z, hz, (pt_injective hyt).symm⟩
  obtain ⟨b, s, f, hbW, hbW0, hbη, hbg, hI⟩ := hst a S hW hW0 hη hg hS fun t ht => by
    obtain ⟨z, hz, h⟩ := hcore t ht
    exact ⟨z, hz, h.symm⟩
  have hmid : ∀ t ≤ S, a.toDrive.hull t ⊆ localCoord A.embed '' points N.middle.inside := fun t ht z hz => by
    obtain ⟨⟨w, hw, rfl⟩, hzH⟩ := hI.sub t ht hz
    rcases clos_inner_middle hN hw with h | ⟨x, hx, rfl⟩
    · exact ⟨w, h, rfl⟩
    · rw [coord_real hA (Ioo_subset_Icc_self (middle_flat_sub hN hx))] at hzH
      exact absurd (show (0 : ℝ) < _ from hzH) (by rw [Complex.ofReal_im]; exact lt_irrefl 0)
  have hmo := middle_subset_outer hN
  have hpc := points_sub_clos N.outer
  refine ⟨b, s, f, hI.life', hbW, hbW0, hbη, hbg, ?_⟩
  exact
    { life := hS
      life' := hI.life'.ge
      zero := hI.zero
      mono := hI.mono
      cont := hI.cont
      trace := fun t ht => by
        obtain ⟨z, hz, h⟩ := hcore t ht
        refine ⟨pt z, hz, by rw [h, embed_eq hA (hsub hz)], ?_⟩
        rw [hI.trace t ht, h, trans_coord hA (hsub hz), embed_eq hB (hsub hz)]
      hull := fun t ht z hz => by
        rw [hI.hull t ht]
        constructor
        · intro h
          exact ⟨_, h, trans_coord hA (hpc hz)⟩
        · rintro ⟨_, hw, hwz⟩
          obtain ⟨y, hy, rfl⟩ := hmid t ht hw
          rw [trans_coord hA (hpc (hmo hy))] at hwz
          rwa [← injOn_localCoord hB (hmo hy) hz hwz]
      hull_sub := hmid
      hull_sub' := fun t ht => by
        rw [hI.hull t ht]
        rintro _ ⟨_, hw, rfl⟩
        obtain ⟨y, hy, rfl⟩ := hmid t ht hw
        exact ⟨y, hy, (trans_coord hA (hpc (hmo hy))).symm⟩
      chart := fun t ht z hz hzt => by
        rw [hI.chart t ht _ ⟨⟨z, Or.inl hz, rfl⟩, coord_im_pos hA hz⟩ hzt, trans_coord hA (hpc hz)]
      ends := by
        rintro x (rfl | rfl)
        · exact hI.endL
        · exact hI.endR
      near := fun t₀ ht₀ => (hI.near t₀ ht₀).chartNear hA
      driver := hI.driver
      clock := hI.clock
      bound := hI.bound
      gap := hI.gap
      size := hI.size }

end IGBlueprint.Lib.N4_1Chain
