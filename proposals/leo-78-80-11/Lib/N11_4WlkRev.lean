import IGBlueprint.Lib.N11_4WlkLib
import IGBlueprint.Lib.N11_4RdgRev

/-!
# Node 11.4, the departure of a walk: copies for `Fit`

Written by `scratch/F114K/gen.py` from `N11_4RdgRev`: the proofs are the same, with `Fit J` for `J.OK`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4Wlk

/-! ### From `N11_4RdgRev` -/

section

open IGBlueprint.Lib.N11_4Rdg

open Set Filter Topology Complex

open IGBlueprint.Lib.N14_1FinTrcInn IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre
open IGBlueprint.Lib.N11_4FrV

variable {J : Junction} {r : Side → ℝ} {r₀ : ℝ} {K₁ U₀ U S : Set Sph} {a : ChordData} {b : Side → ℝ}

/-- **R7**: the comparison of the reversed chord with the fixed one, with constants chosen before the domain. -/
theorem reverseStepG : ReverseStepG := by
  have h : GateStep := N11_4FrG.gateStep
  intro J hJ r₀ K₁ U₀ S D r
  have hbox := hJ.box
  have hin : Inner (J.box .free).F := hJ.inner
  have hv : N11_4R.boxValid (J.box .free).F J.N J.H := hbox.valid
  have hE : (J.box .free).F.box.valid := hv.1
  have hr := D.range
  have R := rc hr
  have hz0 : (pt 0 : Sph) ∉ half := by
    have := realPt_notMem 0
    simpa [realPt] using this
  have hpt : (J.box .free).F.point ∉ half := fun k => hz0 ((turn_mem_half _ _).1 k)
  have D₂ : Meet (J.box .free).F.box r₀ (J.box .free).F.fixed :=
    meet_fixed hE hr hv.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.1 D.launch D.goal D.region
  obtain ⟨m, m1, m2, m3, m4, m5⟩ := exists_mid hE R
  have M : Mid (J.box .free).F.box r₀ m := ⟨m1, m2, m3, m4, m5⟩
  obtain ⟨ℓ, hℓ, hseg, hend⟩ := exists_len hE R m1 m3 m4 m5
  obtain ⟨core, gate, δ, hδ, hQ, hT1, hT2, hfit, hpo, hcap, Z, hZh, hZc, hZg, hZd, hZe⟩ := h m m1 ℓ hℓ
    (fun s x hx hs => by
      refine absurd hx (notMem_marks (ray_ne hs) fun t p hp => ?_)
      rw [m2] at hp
      cases t <;> simp [Word.bare, Word.atSide, Side.select] at hp)
    _ (low_compact hE hr m1) (low_seg hE hr M hseg)
  obtain ⟨N₀, B₀, -, n0⟩ := exists_bounded m
  obtain ⟨N₁, B₁, n1⟩ := bounded_rev J r r₀
  obtain ⟨N₂, B₂, -, n2⟩ := exists_bounded (J.box .free).F.fixed
  set N := max N₀ (max N₁ N₂) with hN
  set B := max B₀ (max B₁ B₂) with hB
  have hQv := hQ N B (bounded_mono n0 (le_max_left _ _) (le_max_left _ _))
  set Q : Partition 1 := ⟨m, core, gate⟩ with hQd
  have hG : IsCompact (gate 0 '' transverse) :=
    isCompact_transverse.image_of_continuousOn ((hQv.2.2.1 0).1.mono transverse_subset_withRails)
  have hGs : gate 0 '' transverse ⊆ half ∪ seg ℓ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hfit (gate_mem_fitDom Q 0 (transverse_subset_withRails hz))
  -- one chord near the launch point
  have key : ∀ d : ChordData, Meet (J.box .free).F.box r₀ d → d.bounded N B → ∃ φ : SphereMap,
      Comparison.validW (pair d Q φ) N B δ ∧ InjOn φ (fitDom Q) ∧ (pull d Q φ).inCap 0 pole ∧
        (pair d Q φ).shieldsAll (J.box .free).F.rear := by
    intro d Dd hb
    obtain ⟨φ, hφ⟩ := exists_chg hE hr Dd M hℓ hseg
    have hc := cap_of hE hr Dd M hseg hend hφ hG hGs hZh hZc hZd hZe hZg
    obtain ⟨f1, f2, f3⟩ := fit_of m2 hQv hfit hpo hcap hφ hc
    exact ⟨φ, pair_validW hQv f2 hδ Dd.good hb, f1.inj, f3,
      shields_of hE hr Dd M hQv hT1 hT2 f1 fun c hc => rear_trace hv hin hc⟩
  refine ⟨N, B, δ, |level (m.f (gate 0 rCenter))|, hδ, fun U a b hUs hUi C => ?_⟩
  obtain ⟨φ₁, v1, -, c1, s1⟩ := key _ (meet_rev hE hpt D hUs hUi C)
    (bounded_mono (n1 U a b C) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨φ₂, v2, i2, c2, s2⟩ := key _ D₂
    (bounded_mono n2 ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨both a.reverse (J.box .free).F.fixed Q φ₁ φ₂, both_validW hQv v1 v2 i2 c1 c2, fun i => ?_, rfl, rfl, fun t => ?_⟩
  · rw [Subsingleton.elim i 0]
    have e : (pull a.reverse Q φ₁).place 0 rCenter = m.f (gate 0 rCenter) :=
      v1.2.2.2.2.1 0 (show rCenter ∈ withRails by refine ⟨?_, ?_, ?_⟩ <;> norm_num [rCenter])
    show |level ((pull a.reverse Q φ₁).place 0 rCenter)| ≤ _
    rw [e]
  · cases t
    · exact s1 false
    · exact s2 false

end

end IGBlueprint.Lib.N11_4Wlk
