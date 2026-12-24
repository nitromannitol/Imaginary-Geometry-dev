import IGBlueprint.Lib.N78_MziMea
import IGBlueprint.Lib.N78_MziHld

/-!
# Node 78.1, `cx_cond`: a landing of the held line with gap zero is one of the ray of the pocket

`GZ`: if the ray lands on the half line `pos`, then with the index of gap zero (`E3.GapZero` for one ray). **`backWall`**: the converse of `N78_Mzi.wallStep`: if the line of
the whole field lands on the wall with gap zero, the ray of the pocket has `GZ` on the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mzs
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Msm IGBlueprint.Lib.N78_Mzi
open IGBlueprint.Lib.N5_2Fin (pst pst_valid)

attribute [-instance] curveTopology

/-- Every landing on the half line `pos` has the index of gap zero. -/
def GZ (u : ℂ) (pos : Bool) (γ : Ray) : Prop :=
  ∀ y : ℝ, (if pos then 0 < y else y < 0) → Ray.lands hWin u γ (realPt y) → (Passage.ray hWin u γ 1 0).terminalIndex y (if 0 < y then 0 else 1)

/-- The terminal index is unique. -/
theorem index_unique {a : Passage} {x : ℝ} {i j : ℤ} [(late a.I).NeBot] (hi : a.terminalIndex x i) (hj : a.terminalIndex x j) : i = j := by
  obtain ⟨u, ⟨-, h1⟩, -, h2⟩ := (hi.2.and hj.2).exists
  have h3 := tendsto_nhds_unique h1 h2
  have hft : fullTurn ≠ 0 := Real.two_pi_pos.ne'
  have h4 : ((i : ℝ) - j) * fullTurn = 0 := by linarith
  have h5 := (mul_eq_zero.1 h4).resolve_right hft
  exact_mod_cast sub_eq_zero.1 h5

/-- A landing of the whole line with gap zero gives the index of the ray of the pocket. -/
def BackWall : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j n : Bool) (θ : ℝ) (z : ℂ), z ∈ H → AeGiven p j fun X h =>
    ∀ hc : (pocketOf X z).ofChord X, (∃ 𝔭, pocketAt X z 𝔭) → (onRight X z ↔ n = true) →
      (∃ y, GapLands z (seedLine p.q (movingWord p j) z θ h) y) → GZ (pocketSeed X z) n (wallRay p.q θ (movingWord p j) X z hc h)

/-- **The held line.** -/
theorem backWall : BackWall := by
  intro p hp j n θ z hz κ hκ hν hc
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hw := N78_Mpk.moving_legal hp j
  have hb := N7_1H.stepsOf_valid p.q (movingWord p j)
  have g1 := ae_gd hk hb hz θ
  have g2 := N62_2Fin.ae_wlk (θ := θ) hk hb hz
  rw [N43_2Fin.law_stepsOf] at g1 g2
  have h4 := g1.and (g2.and ((N78_Mpk.seed_good hk (movingWord p j) hz θ).1.and (N78_Mom.ae_chordX hk hw)))
  rw [hν] at h4
  filter_upwards [hc, Measure.ae_ae_of_ae_comp h4] with X a1 a2
  by_cases hof : (pocketOf X z).ofChord X
  swap
  · exact ae_of_all _ fun h h1 => absurd h1 hof
  by_cases he : ∃ 𝔭, pocketAt X z 𝔭
  swap
  · exact ae_of_all _ fun h _ h1 => absurd h1 he
  obtain ⟨-, hu, huz⟩ := N78_Mpk.at_spec he
  filter_upwards [a1.1, a2, ae_wall (θ := θ) hk hw hof hu hz huz a1.2] with h b1 b2 b3
  intro _ _ hs ⟨y', hy', hl', ht'⟩ y hy hland
  obtain ⟨c1, ⟨q', c2⟩, c3, c4⟩ := b2
  obtain ⟨d1, ⟨q, d2⟩, d4⟩ := b3
  rw [b1] at c4
  rw [seedLine_eq hz] at hl' ht'
  obtain ⟨hyr, x, hx, hcx⟩ := wall_point he hof hs hy
  have hfr : ∀ y : ℝ, realPt y ∈ frontier half := fun y => by rw [N17_2Far.isOpen_half.frontier_eq]; exact N4_5B.realPt_mem_frontier y
  have hq : q = realPt y := d2.finish.symm.trans (N43_2Fin.closeStep (pocketSeed X z) _ (realPt y) hu d1.fine (hfr y) hland).2.1
  rw [hq] at d2
  obtain ⟨f1, f2, -, -, -⟩ := N4_5J.pocket_facts hof
  obtain ⟨f6, f7, f8⟩ := chart_cl c4.1 c4.2.1 hof
  have hIH : Complex.I ∈ H := by show 0 < Complex.I.im; simp
  have hcal := hof.2.2.2.2.2.2.2.2.2
  obtain ⟨L, hL, hdg⟩ := N27_4.exists_pairLift_diag (U := H) N27_1Fin.isOpen_H (convex_halfSpace_im_gt 0) hIH f7 f8 f1 hcal.1
  -- the index of the landing of the pocket
  have hpos : Tendsto (Passage.ray hWin (pocketSeed X z) (wallRay p.q θ (movingWord p j) X z hof h) p.q θ).pos
      (late (Passage.ray hWin (pocketSeed X z) (wallRay p.q θ (movingWord p j) X z hof h) p.q θ).I) (𝓝 (y : ℂ)) := by
    have h1 := (N4_5.continuousAt_value (p := realPt y) (OnePoint.coe_ne_infty _)).tendsto.comp (N25_6Fin.tendsto_of_lands hland)
    exact h1.congr' (mem_of_superset (N25_6Fin.late_mem (N25_6Fin.endTime_alive 0)) fun t ht => (d1.fine.pos_eq ht.1).symm)
  obtain ⟨i, hi⟩ := exists_index (k := p.q) (θ := θ) d1.fine hu hpos
  obtain ⟨e1, e2⟩ := land_move (bS := N7_1H.stepsOf p.q (movingWord p j)) (z := z) (h := h) (L := L) hk hu hz d1 c1 d2 c2 (d4 c3) hof.2.2.2.2.1.1.1.2 hof.2.2.2.2.1.2 f6 f7 f1 f2
    hcal.1 hL hdg (hcal.2 y hyr) rfl hcx hi
  have hxy : x = y' := by
    have h1 := (N43_2Fin.closeStep z _ (realPt x) hz c1.fine (hfr x) e1).2.1
    have h2 := (N43_2Fin.closeStep z _ (realPt y') hz c1.fine (hfr y') hl').2.1
    exact Complex.ofReal_injective (OnePoint.coe_injective (h1.symm.trans h2))
  subst hxy
  have : (late (rayAt p.q θ (N7_1H.stepsOf p.q (movingWord p j)) z h).I).NeBot :=
    N43_2Fin.neBot_late ⟨_, N25_6Fin.endTime_alive 0⟩ (N28_2Fin.isOpen_alive c1.fine.walks)
  have e3 := index_unique e2 ht'
  have e4 : (if 0 < x then 0 else 1 : ℤ) = if 0 < y then 0 else 1 := by
    cases n
    · rw [ite_eq_right (not_lt.2 (le_of_lt (show x < 0 from hx))), ite_eq_right (not_lt.2 (le_of_lt (show y < 0 from hy)))]
    · rw [ite_eq_left (show 0 < x from hx), ite_eq_left (show 0 < y from hy)]
  rw [← e4, ← e3]; exact hi

end IGBlueprint.Lib.N78_Mzs
