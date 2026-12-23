import IGBlueprint.Lib.N56_4FinCut

/-!
# Node 56.4: the local dimension in the disk (`LocStep`)

Near a circle point with `j ≥ 2` later visits the disk map of the cut `0` is a chart of the side of the last old wall, and the points with `j` later
visits are the contacts with the wall `j` turns further; the chart law gives the dimension.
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

/-- **Step 2.** -/
theorem locStep : LocStep := by
  intro K ρ a c d w H R A j hj hJ z hz
  have bs := R.base
  obtain ⟨hzc, hzs, t, ht, htz⟩ := hz
  have h0 : radialTip (drv w 0) 0 = cis (drv w 0 0) := N38_6Fin.tip_zero R.gen
  have hpos : ∀ i, 0 < t i := fun i => pos_iff_ne_zero.2 fun e => hzs (by rw [← htz i, e, h0])
  set i₁ : Fin j := ⟨0, by omega⟩
  set i₂ : Fin j := ⟨1, by omega⟩
  have h12 : t i₁ < t i₂ := ht (by simp [i₁, i₂, Fin.lt_def])
  have hX : ∀ i, d.f 0 (pt z) = pt (d.X (t i)) := fun i => by rw [← bs.val, htz i]
  set u := d.L (t i₁) with hu
  have hXu : ∀ i, d.X (t i) = Complex.exp u := fun i => by
    rw [hu, exp_L R.val]; exact OnePoint.coe_injective ((hX i).symm.trans (hX i₁))
  have hfz : d.f 0 (pt z) = pt (Complex.exp u) := by rw [hX i₁, hXu]
  have hX0 : d.X 0 ≠ Complex.exp u := fun e => hzs (by
    have := A z hzc (by rw [hfz, e])
    rw [this]; show cis (w 0) = cis (w (0 + ((0:ℝ≥0):ℝ))); simp)
  obtain ⟨s, hs, hsX⟩ : ∃ s : ℝ, s ≤ 0 ∧ d.X s = Complex.exp u := by
    rcases bs.rim z hzc with h | ⟨_, ⟨s, hs, rfl⟩, e⟩
    · rw [hfz] at h; exact absurd h (OnePoint.coe_ne_infty _)
    · exact ⟨s, hs, OnePoint.coe_injective (e.trans hfz)⟩
  have hs0 : s < 0 := lt_of_le_of_ne hs fun e => hX0 (e ▸ hsX)
  obtain ⟨k, hk⟩ := sheet_at R.val hsX
  obtain ⟨l, hl⟩ := sheet_at R.val (hXu i₂)
  have hkS : k ∈ Sh a c u := show deck (-k) u ∈ Bd a c from hk ▸ H.band s
  have hlS : l ∈ Sh a c u := show deck (-l) u ∈ Bd a c from hl ▸ H.band _
  have d0 : deck (-0) u = u := by simp [deck]
  have hoS : (0:ℤ) ∈ Sh a c u := show deck (-0) u ∈ Bd a c by rw [d0]; exact H.band _
  have hnt : (Sh a c u).Nontrivial := by
    by_contra hc
    rw [Set.not_nontrivial_iff] at hc
    have e1 := hc hkS hoS
    have e2 := hc hlS hoS
    rw [e1, d0] at hk
    rw [e2, d0] at hl
    exact H.two s (t i₁) (t i₂) (hs0.trans (NNReal.coe_pos.2 (hpos _))) (NNReal.coe_lt_coe.2 h12) hk (hu.symm.trans hl.symm)
  have hL0 : ∀ m, d.L 0 ≠ deck m u := fun m e => hX0 (by rw [← exp_L R.val, e, N29_5Fin.exp_deck])
  obtain ⟨g, b, S, later, Q, C⟩ := exists_sd H (by omega) hJ hnt hkS hlS hs0 (NNReal.coe_pos.2 (hpos i₂)) hk hl hL0
  obtain ⟨n₀, n₁, hn⟩ := N55_1Fin.exists_sheets H.str u
  have hfin : (Sh a c u).Finite := (Set.finite_Icc (-n₁) (-n₀)).subset fun m hm => by
    have := Finset.mem_Icc.1 ((hn (-m)).1 hm); exact ⟨by linarith [this.2], by linarith [this.1]⟩
  obtain ⟨F, ε, N⟩ := exists_nbh H R Q hnt.nonempty hfin
  have hll : later l := by
    by_contra h; exact Q.pre l hlS h ⟨_, (hpos i₂).le, hl⟩
  have hcl : z ∈ closure (Ap (d.f 0) S F ε) := by
    rw [← htz i₂]
    exact Q.acl H R (v := u) (by rw [N.zero]; exact mem_ball_self N.pos) hll (hpos i₂) hl
  obtain ⟨δ, hC⟩ := N.toNbh.exists_chart bs.ext bs.dis bs.rim bs.comp hzc hfz hcl
  have hθ : cis z.arg = z := (N45_1Fin.eq_cis_arg (mem_sphere_zero_iff_norm.1 hzc)).symm
  obtain ⟨I, hI, h1, h2, h3⟩ := hC.bank N.toNbh bs.ext bs.dif hθ
  refine ⟨z.arg, I, hI, h1, hθ, fun I' hI' ho => ?_⟩
  have e : {x ∈ I' | cis x ∈ Lv (drv w 0) j} = {x ∈ I' | lgm u (d.f 0 (pt (An (x:ℂ)))) ∈ range b} := by
    ext x
    refine and_congr_right fun hx => ?_
    rw [an_real]
    exact N.iff H R Q (by omega) hC (h2 x (hI' hx))
  rw [e]
  exact C I' ho _ (h3 I' hI')

end IGBlueprint.Lib.N56_4Fin
