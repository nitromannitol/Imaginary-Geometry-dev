import IGBlueprint.Lib.N56_4FinCut

/-!
# Node 56.4: later visits of an old point (`VisStep`)

The later visits of a point of the past are seen in the disk of the cut through one access, since the later sheets are on one side of the last old
wall; so they are visits of one circle point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N56_2Fin (Sh)
open IGBlueprint.Lib.N45_1Fin (drv spast)

/-- **Step 13.** -/
theorem visStep : VisStep := by
  intro K ρ a c d w H R A hJ m s t hm hs ht hpt hX0
  have bs := R.base
  have h0 : radialTip (drv w 0) 0 = cis (drv w 0 0) := N38_6Fin.tip_zero R.gen
  set i₁ : Fin m := ⟨0, by omega⟩
  set i₂ : Fin m := ⟨1, by omega⟩
  have h12 : t i₁ < t i₂ := ht (by simp [i₁, i₂, Fin.lt_def])
  set u := d.L s with hu
  have hXs : d.X s = Complex.exp u := (exp_L R.val s).symm
  choose l hl using fun i => sheet_at R.val ((hpt i).2.trans hXs)
  have hlS : ∀ i, l i ∈ Sh a c u := fun i => show deck (-l i) u ∈ Bd a c from hl i ▸ H.band _
  have d0 : deck (-0) u = u := by simp [deck]
  have hoS : (0:ℤ) ∈ Sh a c u := show deck (-0) u ∈ Bd a c by rw [d0]; exact H.band _
  have hnt : (Sh a c u).Nontrivial := by
    by_contra hc
    rw [Set.not_nontrivial_iff] at hc
    have e1 := hl i₁
    have e2 := hl i₂
    rw [hc (hlS i₁) hoS, d0] at e1
    rw [hc (hlS i₂) hoS, d0] at e2
    exact H.two s (t i₁) (t i₂) (hs.trans (NNReal.coe_pos.2 (hpt _).1)) (NNReal.coe_lt_coe.2 h12) (hu.symm.trans e1.symm) (e1.trans e2.symm)
  have hL0 : ∀ k, d.L 0 ≠ deck k u := fun k e => hX0 (by rw [← exp_L R.val, e, N29_5Fin.exp_deck, hXs])
  obtain ⟨g, b, S, later, Q, -⟩ := exists_sd H (j := 1) le_rfl hJ hnt hoS (hlS i₁) hs (NNReal.coe_pos.2 (hpt i₁).1) (hu.symm.trans d0.symm) (hl i₁) hL0
  obtain ⟨n₀, n₁, hn⟩ := N55_1Fin.exists_sheets H.str u
  have hfin : (Sh a c u).Finite := (Set.finite_Icc (-n₁) (-n₀)).subset fun m hm => by
    have := Finset.mem_Icc.1 ((hn (-m)).1 hm); exact ⟨by linarith [this.2], by linarith [this.1]⟩
  obtain ⟨F, ε, N⟩ := exists_nbh H R Q hnt.nonempty hfin
  have hcl : ∀ i, radialTip (drv w 0) (t i) ∈ closure (Ap (d.f 0) S F ε) := fun i => by
    refine Q.acl H R (v := u) (by rw [N.zero]; exact mem_ball_self N.pos) (k := l i) ?_ (hpt i).1 (hl i)
    by_contra h; exact Q.pre _ (hlS i) h ⟨_, (t i).2, hl i⟩
  have hval : ∀ i, d.f 0 (pt (radialTip (drv w 0) (t i))) = pt (Complex.exp u) := fun i => by rw [bs.val, (hpt i).2, hXs]
  have hcir : ∀ i, radialTip (drv w 0) (t i) ∈ circle := fun i => by
    refine (N38_6Fin.tip_closure' R.gen (t i)).resolve_left fun h => ?_
    have h7 := bs.ext.1.2.2.1.mapsTo ⟨_, h, rfl⟩
    rw [hval] at h7
    exact Set.disjoint_left.1 bs.dis h7 (.inr ⟨_, ⟨s, hs.le, rfl⟩, by rw [hXs]⟩)
  obtain ⟨δ, C⟩ := N.toNbh.exists_chart bs.ext bs.dis bs.rim bs.comp (hcir i₁) (hval i₁) (hcl i₁)
  refine ⟨radialTip (drv w 0) (t i₁), hcir _, fun e => ?_, t, ht, fun i => ?_⟩
  · have h1 := bs.val 0
    rw [h0, ← e, hval, ← hXs] at h1
    exact hX0 (OnePoint.coe_injective h1).symm
  · exact C.uniq _ ⟨hcir _, mem_ball_self C.pos⟩ _ (hcir i) (by rw [hval, hval]) (hcl i)

end IGBlueprint.Lib.N56_4Fin
