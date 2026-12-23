import IGBlueprint.Lib.ExtWangWuLevelPaste

/-! # The scene from two walls

`W` is the wall on the side `s` of the chamber `C`, `V` the opposite wall. The holder `A` separates
them, and the chambers between `A` and `W` are given through a dense sequence `e`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint
open QuantumZipper (Hbar)
open InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N15_1 (chordOf)

/-- The two sides of a curve in the half-plane, as open sets closed under connection off the
curve. -/
structure Sides (A SA SO : Set ℂ) : Prop where
  openA : IsOpen SA
  openO : IsOpen SO
  disj : Disjoint SA SO
  connA : ∀ T : Set ℂ, IsPreconnected T → T ⊆ H \ A → (T ∩ SA).Nonempty → T ⊆ SA
  connO : ∀ T : Set ℂ, IsPreconnected T → T ⊆ H \ A → (T ∩ SO).Nonempty → T ⊆ SO

theorem isOpen_H' : IsOpen H := QuantumZipper.isOpen_H

section Image

variable {m : ℂ → ℂ} {C : Set ℂ} {A A' : ℝ≥0 → ℂ} {p : Pocket}

theorem image_dom_facts (room : Room m C) (rA : Reads m A A')
    (hp : p.ofChord (chordOf rA.proper)) :
    IsOpen (m '' points p.dom) ∧ IsPreconnected (m '' points p.dom) ∧ m '' points p.dom ⊆ C ∧
      Disjoint (m '' points p.dom) (range A) := by
  have hU := dom_subset_H hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact SmallGammaGeodesics.CC.isOpen_image_conf p.dom.isOpen (room.conf.1.mono hU)
      (room.conf.2.injOn.mono hU)
  · obtain ⟨z, -, hz⟩ := hp.2.2.2.1
    refine IsPreconnected.image ?_ m (room.cont.mono fun z hz => Hbar_sub_H (hU hz))
    rw [hz]; exact isPreconnected_connectedComponentIn
  · rintro _ ⟨z, hz, rfl⟩; exact room.conf.2.mapsTo (hU hz)
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzA
    have h1 := rA.full z (Hbar_sub_H (hU hz)) hzA
    have h2 := (N9_8.dom_subset hp hz).2
    rw [N15_1.chordOf_finiteTrace] at h2
    exact h2 h1

/-- A base point of a pocket, seen through the inverse chart. -/
theorem base_point (room : Room m C) (rA : Reads m A A')
    (hp : p.ofChord (chordOf rA.proper)) :
    ∃ y : ℝ, 0 < p.side.sign * y ∧ m y ∉ range A ∧ (m y : ℂ) ∈ closure (m '' points p.dom) := by
  have h1 : p.chart (realPt p.side.sign) ∈ p.base :=
    ⟨_, ⟨p.side.sign, show 0 < p.side.sign * p.side.sign by
      rw [N6_6Pocket.sign_mul_self]; exact one_pos, rfl⟩, rfl⟩
  obtain ⟨y, hy, hye⟩ := hp.2.2.2.2.2.1 h1
  have hycl : (y : ℂ) ∈ closure (points p.dom) := by
    have h2 : pt (y : ℂ) ∈ closure (onSphere p.dom) := by
      have := N6_6Region.base_closure hp h1
      rw [← hye] at this; exact this
    have h3 := OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image
      (points p.dom)
    rw [h3]; exact h2
  refine ⟨y, hy, fun hyA => ?_, ?_⟩
  · have h2 := rA.full y (real_mem_Hbar y) hyA
    have h3 : realPt y ∈ (chordOf rA.proper).trace := (mem_trace_chordOf rA.proper).2 h2
    rw [hye] at h3
    exact disjoint_left.1 hp.2.2.2.2.2.2.1 h1 h3
  · have hsub : points p.dom ⊆ Hbar := fun z hz => Hbar_sub_H (dom_subset_H hp hz)
    exact ((room.cont _ (real_mem_Hbar y)).mono hsub).mem_closure_image hycl

end Image

/-- **The scene of two ordered curves in a chamber.** -/
theorem scene_of {s : Side} {m : ℂ → ℂ} {C : Set ℂ} {A B A' B' : ℝ≥0 → ℂ} {W V SA SO : Set ℂ}
    {e : ℕ → ℂ} (he : DenseRange e) {M : ℕ → ℂ → ℂ} {D : ℕ → ℝ≥0 → ℂ}
    (room : Room m C) (rA : Reads m A A') (rB : Reads m B B') (injB : Function.Injective B)
    (contB : Continuous B) (goodA : N4_5I.Good (chordOf rA.proper))
    (goodB : N4_5I.Good (chordOf rB.proper))
    (hdens : ∀ u, B' u ∈ closure (range B' ∩ H)) (hS : Sides (range A) SA SO)
    (hC : ∃ z, C = connectedComponentIn (H \ (W ∪ V)) z)
    (hmW : ∀ x : ℝ, 0 < s.sign * x → m x ∈ W ∩ H) (hmV : ∀ x : ℝ, s.sign * x < 0 → m x ∈ V ∩ H)
    (hWA : W ∩ (H \ range A) ⊆ SA) (hVO : V ∩ (H \ range A) ⊆ SO)
    (hBO : Disjoint (range B) SO) (hWB : W ∩ range A ⊆ range B)
    (hNC : ∀ t : ℝ≥0, ∀ ε > 0, ∃ u, dist u t < ε ∧ B u ∉ range A)
    (inner : ∀ k, e k ∈ SA → e k ∈ C →
      Room (M k) (connectedComponentIn (H \ (W ∪ range A)) (e k)) ∧
      (∀ x : ℝ, 0 < s.sign * x → M k x ∉ range A) ∧
      (∀ x : ℝ, ¬ 0 < s.sign * x → M k x ∈ range A) ∧ Reads (M k) B (D k)) :
    Scene s m C A B A' B' M D := by
  obtain ⟨z₀, hz₀⟩ := hC
  have hCsub : C ⊆ H \ (W ∪ V) := hz₀ ▸ connectedComponentIn_subset _ _
  have hCo : IsOpen C := by
    rw [← room.conf.2.image_eq]
    exact SmallGammaGeodesics.CC.isOpen_image_conf isOpen_H' room.conf.1 room.conf.2.injOn
  have hinv : IsConformalBijection (Function.invFunOn m H) C H :=
    isConformalBijection_invFunOn isOpen_H' room.conf
  have hmN : ∀ w ∈ C, m (Function.invFunOn m H w) = w := fun w hw =>
    (Function.invFunOn_pos (room.conf.2.surjOn hw)).2
  have hNm : ∀ z ∈ H, Function.invFunOn m H (m z) = z := fun z hz =>
    room.conf.2.injOn.leftInvOn_invFunOn hz
  have hA'A : ∀ z, z ∈ range A' → m z ∈ range A := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨k, -, hk⟩ := rA.time
    rw [hk]; exact mem_range_self _
  -- the side of the image of a pocket
  have hsideA : ∀ p : Pocket, p.ofChord (chordOf rA.proper) → p.side = s →
      m '' points p.dom ⊆ SA := by
    intro p hp hps
    obtain ⟨-, hpc, hpC, hpA⟩ := image_dom_facts room rA hp
    obtain ⟨y, hy, hyA, hycl⟩ := base_point room rA hp
    rw [hps] at hy
    have h1 : m y ∈ SA := hWA ⟨(hmW y hy).1, (hmW y hy).2, hyA⟩
    refine hS.connA _ hpc (fun z hz => ⟨(hCsub (hpC hz)).1, fun h => disjoint_left.1 hpA hz h⟩) ?_
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hycl SA hS.openA h1
    exact ⟨z, hz2, hz1⟩
  have hsideO : ∀ p : Pocket, p.ofChord (chordOf rA.proper) → p.side ≠ s →
      m '' points p.dom ⊆ SO := by
    intro p hp hps
    obtain ⟨-, hpc, hpC, hpA⟩ := image_dom_facts room rA hp
    obtain ⟨y, hy, hyA, hycl⟩ := base_point room rA hp
    have hsg : p.side.sign = -s.sign := by
      revert hps
      cases p.side <;> cases s <;> simp [Side.sign]
    have hy' : s.sign * y < 0 := by rw [hsg] at hy; linarith
    have h1 : m y ∈ SO := hVO ⟨(hmV y hy').1, (hmV y hy').2, hyA⟩
    refine hS.connO _ hpc (fun z hz => ⟨(hCsub (hpC hz)).1, fun h => disjoint_left.1 hpA hz h⟩) ?_
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hycl SO hS.openO h1
    exact ⟨z, hz2, hz1⟩
  refine ⟨room, rA, rB, injB, goodA, goodB, fun x hx hxA => hWB ⟨(hmW x hx).1, hxA⟩,
    fun p hp hps => (hBO.mono_right (hsideO p hp hps)).symm, ?_, ?_⟩
  · -- density
    set T : Set ℂ := {z | z ∈ range B' ∧ z ∈ H ∧ z ∉ range A'} with hT
    have hsub : range B' ∩ H ⊆ closure T := by
      rintro _ ⟨⟨t, rfl⟩, hzH⟩
      obtain ⟨k, -, hk⟩ := rB.time
      have hw : m (B' t) ∈ C := room.conf.2.mapsTo hzH
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hcN : ContinuousAt (Function.invFunOn m H) (m (B' t)) :=
        (hinv.1.differentiableAt (hCo.mem_nhds hw)).continuousAt
      have hev : ∀ᶠ w in 𝓝 (m (B' t)), w ∈ C ∧ dist (Function.invFunOn m H w) (B' t) < ε := by
        have h1 := Metric.tendsto_nhds.1 hcN.tendsto ε hε
        rw [hNm _ hzH] at h1
        exact Filter.eventually_and.2 ⟨hCo.mem_nhds hw, h1⟩
      rw [hk] at hev
      have hev2 := contB.continuousAt.tendsto.eventually hev
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev2
      obtain ⟨u, hu, huA⟩ := hNC (k t) δ hδ
      obtain ⟨huC, hud⟩ := hball hu
      have hNH : Function.invFunOn m H (B u) ∈ H := hinv.2.mapsTo huC
      refine ⟨Function.invFunOn m H (B u), ⟨?_, hNH, fun h => ?_⟩, by rw [dist_comm]; exact hud⟩
      · exact rB.full _ (Hbar_sub_H hNH) (by rw [hmN _ huC]; exact mem_range_self _)
      · have := hA'A _ h
        rw [hmN _ huC] at this
        exact huA this
    intro u
    exact closure_minimal hsub isClosed_closure (hdens u)
  · -- the smaller chamber
    intro p hp hps
    obtain ⟨hpo, hpc, hpC, hpA⟩ := image_dom_facts room rA hp
    have hpS := hsideA p hp hps
    have hpne : (m '' points p.dom).Nonempty := by
      obtain ⟨y, -, -, hycl⟩ := base_point room rA hp
      exact closure_nonempty_iff.1 ⟨_, hycl⟩
    obtain ⟨k, hk⟩ := he.exists_mem_open hpo hpne
    refine ⟨k, ?_⟩
    have hkey : connectedComponentIn (H \ (W ∪ range A)) (e k) = m '' points p.dom := by
      have hkE : e k ∈ H \ (W ∪ range A) :=
        ⟨(hCsub (hpC hk)).1, fun h => h.elim (fun h => (hCsub (hpC hk)).2 (Or.inl h))
          fun h => disjoint_left.1 hpA hk h⟩
      refine Subset.antisymm ?_ (hpc.subset_connectedComponentIn hk fun z hz =>
        ⟨(hCsub (hpC hz)).1, fun h => h.elim (fun h => (hCsub (hpC hz)).2 (Or.inl h))
          fun h => disjoint_left.1 hpA hz h⟩)
      set T := connectedComponentIn (H \ (W ∪ range A)) (e k) with hT
      have hTsub : T ⊆ H \ (W ∪ range A) := connectedComponentIn_subset _ _
      have hTc : IsPreconnected T := isPreconnected_connectedComponentIn
      have hkT : e k ∈ T := mem_connectedComponentIn hkE
      have hTA : T ⊆ SA := hS.connA T hTc
        (fun z hz => ⟨(hTsub hz).1, fun h => (hTsub hz).2 (Or.inr h)⟩) ⟨e k, hkT, hpS hk⟩
      have hTWV : T ⊆ H \ (W ∪ V) := fun z hz => ⟨(hTsub hz).1, fun h => h.elim
        (fun h => (hTsub hz).2 (Or.inl h)) fun h => disjoint_left.1 hS.disj (hTA hz)
          (hVO ⟨h, (hTsub hz).1, fun h' => (hTsub hz).2 (Or.inr h')⟩)⟩
      have hTC : T ⊆ C := by
        have h1 := hTc.subset_connectedComponentIn hkT hTWV
        have h2 : e k ∈ connectedComponentIn (H \ (W ∪ V)) z₀ := hz₀ ▸ hpC hk
        rw [← connectedComponentIn_eq h2, ← hz₀] at h1
        exact h1
      have hNT : IsPreconnected (Function.invFunOn m H '' T) :=
        hTc.image _ (hinv.1.continuousOn.mono hTC)
      have hNsub : Function.invFunOn m H '' T ⊆ H \ (chordOf rA.proper).finiteTrace := by
        rintro _ ⟨w, hw, rfl⟩
        refine ⟨hinv.2.mapsTo (hTC hw), fun h => ?_⟩
        rw [N15_1.chordOf_finiteTrace] at h
        have := hA'A _ h
        rw [hmN _ (hTC hw)] at this
        exact (hTsub hw).2 (Or.inr this)
      obtain ⟨u, hu, hue⟩ := hk
      have huN : u ∈ Function.invFunOn m H '' T :=
        ⟨e k, hkT, by rw [← hue]; exact hNm u (dom_subset_H hp hu)⟩
      obtain ⟨z₁, -, hz₁⟩ := hp.2.2.2.1
      have h3 := hNT.subset_connectedComponentIn huN hNsub
      have h4 : u ∈ connectedComponentIn (H \ (chordOf rA.proper).finiteTrace) z₁ := hz₁ ▸ hu
      rw [← connectedComponentIn_eq h4, ← hz₁] at h3
      intro w hw
      exact ⟨_, h3 (mem_image_of_mem _ hw), hmN _ (hTC hw)⟩
    have := inner k (hpS hk) (hpC hk)
    rwa [hkey] at this

end IGBlueprint.Lib.ExtWangWuLevel
