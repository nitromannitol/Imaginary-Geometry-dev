import IGBlueprint.Lib.N36_2FinWidSwp
import IGBlueprint.Lib.N36_2FinWidDck
import IGBlueprint.Lib.N34_5FinSamWal
import IGBlueprint.Lib.N34_5FinAsm

/-!
# Node 36.2, step `WideStep`: the walls after the change of the colors

`Duo`: the walls `w` of the field, the walls `w'` of the field with the exchanged colors, and the two contours. The disk of the past
for `w` is the disk of the future for `w'` on another sheet (`left_of_right`, `right_of_left`). Each of `w`, `w'` is a function of the
other one (`flp`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr seeds Smp)
open IGBlueprint.Lib.N34_5Fin (wls wls_eq sheet_pos rel_index Open34_3)

/-! ### The sheets -/

section Sheets

variable {E E' : PlaneRay} {k : ℝ} {d : ℤ} {l : Lens}

theorem deck_line (E : PlaneRay) (i j n : ℤ) (h : i + j = n) : line E n = deck j ∘ line E i := by
  subst h
  funext t
  exact line_add E i j t

theorem sheet_I (h : Nice E) (p : Seed) (θ : ℝ) (n j : ℤ) : (sheets p θ (E.addIndex n).sequence j).I = univ :=
  N29_1.logLine_I (logProps h).toTipProps n j p θ

theorem sheet_arg (h : Nice E) (p : Seed) (θ : ℝ) (n j : ℤ) :
    (sheets p θ (E.addIndex n).sequence j).arg = logSecants univ E.tipLog := by
  show logSecants (sheets p θ (E.addIndex n).sequence j).I (sheets p θ (E.addIndex n).sequence j).pos = _
  rw [sheet_I h, sheet_pos h]
  exact N29_7Fin.logSecants_deck _ _ _

/-- The two walls of one side: a lens moves with the sheets. -/
theorem move {θ θ' φ φ' : ℝ} {n n' m m' i i' a a' j : ℤ} (hE : Nice E) (hE' : Nice E') (e : n + i + j = m + a)
    (e' : n' + i' + j = m' + a') {p : Seed}
    (h : l.incident (sheets p θ (E.addIndex n).sequence i) (sheets p θ' (E'.addIndex n').sequence i') ∧
      l.calibrated (sheets p θ (E.addIndex n).sequence i) (sheets p θ' (E'.addIndex n').sequence i')) :
    (dl l j).incident (sheets p φ (E.addIndex m).sequence a) (sheets p φ' (E'.addIndex m').sequence a') ∧
      (dl l j).calibrated (sheets p φ (E.addIndex m).sequence a) (sheets p φ' (E'.addIndex m').sequence a') := by
  have pr : ∀ {E : PlaneRay}, Nice E → ∀ θ n i, N29_1.ProperLine (sheets p θ (E.addIndex n).sequence i).pos := fun h θ n i => by
    rw [sheet_pos h]; exact properLine h _
  have q : (sheets p φ (E.addIndex m).sequence a).pos = deck j ∘ (sheets p θ (E.addIndex n).sequence i).pos := by
    rw [sheet_pos hE, sheet_pos hE]; exact deck_line E _ _ _ e
  have q' : (sheets p φ' (E'.addIndex m').sequence a').pos = deck j ∘ (sheets p θ' (E'.addIndex n').sequence i').pos := by
    rw [sheet_pos hE', sheet_pos hE']; exact deck_line E' _ _ _ e'
  obtain ⟨h1, h2⟩ := incident_dl (pr hE θ n i) (pr hE φ m a) (pr hE' θ' n' i') (pr hE' φ' m' a') q q' h.1
  exact ⟨h2, agrees_dl h1 q (by rw [sheet_I hE, sheet_I hE]) (by rw [sheet_arg hE, sheet_arg hE]) h.2.1,
    agrees_dl h1 q' (by rw [sheet_I hE', sheet_I hE']) (by rw [sheet_arg hE', sheet_arg hE']) h.2.2⟩

/-- **The disk of the future after the change of the colors is the disk of the past.** -/
theorem left_of_right (hE : Nice E) (hE' : Nice E') (h : l.atWalls k (E'.sequence, (E.addIndex (d - 1)).sequence) .right) :
    (dl l (1 - d)).atWalls k (E.sequence, (E'.addIndex (-d)).sequence) .left := by
  have e0 : E.sequence = (E.addIndex 0).sequence := by rw [N26_1Fin.addIndex_zero]
  have e0' : E'.sequence = (E'.addIndex 0).sequence := by rw [N26_1Fin.addIndex_zero]
  rw [e0'] at h
  rw [e0]
  exact move (j := 1 - d) (m := 0) (a := 0) (m' := -d) (a' := 1) hE hE' (by ring) (by ring) h

theorem right_of_left (hE : Nice E) (hE' : Nice E') (h : l.atWalls k (E.sequence, (E'.addIndex (-d)).sequence) .left) :
    (dl l (d - 1)).atWalls k (E'.sequence, (E.addIndex (d - 1)).sequence) .right := by
  have e0 : E.sequence = (E.addIndex 0).sequence := by rw [N26_1Fin.addIndex_zero]
  have e0' : E'.sequence = (E'.addIndex 0).sequence := by rw [N26_1Fin.addIndex_zero]
  rw [e0] at h
  rw [e0']
  exact move (j := d - 1) (m := d - 1) (a := 0) (m' := 0) (a' := 0) hE hE' (by ring) (by ring) h

/-- The walls after the change of the colors. -/
def flp (w : Walls) : Walls := (w.2.ground, w.1.addIndex (w.2.groundIndex - 1))

end Sheets

/-! ### The pair of contours -/

/-- The walls and the contours of a field and of the field with the exchanged colors. -/
structure Duo (k : ℝ) (z : ℂ) (w w' : Walls) (c c' : Contour) : Prop where
  ex : ∃ (E E' : PlaneRay) (d : ℤ), Nice E ∧ Nice E' ∧ w = (E.sequence, (E'.addIndex (-d)).sequence) ∧
    w' = (E'.sequence, (E.addIndex (d - 1)).sequence)
  one : c.singleDisk k w z
  two : c'.singleDisk k w' z
  rev : c'.side z .right = (c.side z .left).rev
  opn : c'.openSide z .right = c.openSide z .left

section Duo

variable {k : ℝ} {z : ℂ} {w w' : Walls} {c c' : Contour}

theorem Duo.flp (D : Duo k z w w' c c') : w' = flp w ∧ w = N36_2Fin.flp w' := by
  obtain ⟨E, E', d, hE, hE', rfl, rfl⟩ := D.ex
  constructor
  · refine Prod.ext (N29_7Fin.ground_sequence hE' (-d)).symm ?_
    show _ = Ray.addIndex E.sequence (Ray.groundIndex _ - 1)
    rw [N29_7Fin.groundIndex_sequence hE', neg_neg, PlaneTurn.sequence_addIndex]
  · refine Prod.ext (N29_7Fin.ground_sequence hE (d - 1)).symm ?_
    show _ = Ray.addIndex E'.sequence (Ray.groundIndex _ - 1)
    rw [N29_7Fin.groundIndex_sequence hE, PlaneTurn.sequence_addIndex, show -(d - 1) - 1 = -d by ring]

theorem alt_swap {E E' : PlaneRay} {d : ℤ} (hd : Alt E E' d) : Alt E' E (1 - d) := fun m => by
  have h1 := (hd (m - d)).2
  have h2 := (hd (m + 1 - d)).1
  rw [show m - d + d = m by ring] at h1
  rw [show m + 1 - d + d = m + 1 by ring] at h2
  rw [show m + (1 - d) = m - d + 1 by ring]
  refine ⟨h1, ?_⟩
  rwa [show m - d + 1 = m + 1 - d by ring]

/-- **Almost surely the pair of contours has all these properties.** -/
theorem duo_ae (h3 : Open34_3) (hk : flowing k) (hu : k ≤ 2) {L R : PlaneField → Ray} (hL : Smp k z (π / 2) L)
    (hR : Smp k z (-π / 2) R) : ∀ᵐ h ∂plaw (sd k),
      Duo k z (wls (L h) (R h)) (wls (L (swp k h)) (R (swp k h))) (ctr k h) (ctr k (swp k h)) := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hP := isProb_plaw (good hk)
  have g1 := (N32_3Fin.good_ctr hk hF z).and ((sample_ray hk hF (N32_3Fin.id_law k) (hL.ray hk)).and
    (sample_ray hk hF (N32_3Fin.id_law k) (hR.ray hk)))
  have g2 : ∀ᵐ h ∂plaw (sd k), (ctr k h).singleDisk k (wls (L h) (R h)) z :=
    (h3 k (plaw (sd k)) z id L R hk.1 hu hP hL hR).1.mono fun _ h => h.2
  have g3 := g1.and g2
  have g4 := g3
  rw [← law_swp hk] at g4
  filter_upwards [g3, ae_of_ae_map (measurable_swp hk).aemeasurable g4, side_swp hk hF z, open_swp hk hF z] with h
    ⟨⟨⟨W, F₁⟩, ⟨a, ha⟩, b, hb⟩, s1⟩ ⟨⟨⟨W', F₂⟩, ⟨a', ha'⟩, b', hb'⟩, s2⟩ e1 e2
  rw [id] at ha hb ha' hb'
  obtain ⟨r1, r2⟩ := ray_swp (F := F) hk h
  have hz : z ∈ seeds z := mem_insert _ _
  have nE : Nice (ray F (π / 2) z h) := W.nL z hz
  have nE' : Nice (ray F (-π / 2) z h) := W.nR z hz
  have w1 : wls (L h) (R h) = ((ray F (π / 2) z h).sequence, ((ray F (-π / 2) z h).addIndex (b - a)).sequence) := by
    rw [ha, hb]; exact wls_eq nE a b
  have w2 : wls (L (swp k h)) (R (swp k h)) = ((ray F (-π / 2) z h).sequence, ((ray F (π / 2) z h).addIndex (b' - a')).sequence) := by
    rw [ha', hb', show ray F (π / 2) z (swp k h) = _ from congrFun r1 z, show ray F (-π / 2) z (swp k h) = _ from congrFun r2 z]
    exact wls_eq nE' a' b'
  obtain ⟨d, hd⟩ := W.alt z hz
  have hu' : ¬ 2 < k := not_lt.2 hu
  obtain ⟨⟨l, hl, -⟩, -⟩ := id s1
  obtain ⟨⟨l', hl', -⟩, -⟩ := id s2
  have i1 : b - a = -d := rel_index W (N32_3Fin.dy_sub z) F₁ hz hd w1 (fun _ => s1) (fun h => absurd h hu') hl
  rw [r1, r2] at W' F₂
  have i2 : b' - a' = -(1 - d) := rel_index W' (N32_3Fin.dy_sub z) F₂ hz (alt_swap hd) w2 (fun _ => s2) (fun h => absurd h hu') hl'
  refine ⟨⟨_, _, d, nE, nE', by rw [w1, i1], by rw [w2, i2, neg_sub]⟩, s1, s2, e1, e2⟩

/-- The scaled disk of the past, from the scaled disk of the future for the exchanged colors. -/
theorem Duo.left (D : Duo k z w w' c c') : (∃ l : Lens, l.atWalls k w .left ∧ l.scaled) ∧
    ∀ l : Lens, l.atWalls k w .left → l.scaled → ∃ l' : Lens, l'.atWalls k w' .right ∧ l'.scaled ∧ l'.chartAt z = l.chartAt z := by
  obtain ⟨E, E', d, hE, hE', rfl, rfl⟩ := D.ex
  obtain ⟨⟨l, hl, hs⟩, -⟩ := D.two
  exact ⟨⟨_, left_of_right hE hE' hl, scaled_dl.2 hs⟩, fun l hl hs => ⟨_, right_of_left hE hE' hl, scaled_dl.2 hs, chartAt_dl _ _ _⟩⟩

end Duo

end IGBlueprint.Lib.N36_2Fin
