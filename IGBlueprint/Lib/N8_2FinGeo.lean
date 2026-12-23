import IGBlueprint.Lib.N8_1FinPay
import IGBlueprint.Lib.N8_2FinHgt
import IGBlueprint.Lib.N8_2FinUni

/-!
# Node 8.2: the end of the first pass

`fin_data`: the retained chart and the remaining wall of a pass, from the state before the last curve,
the chart beyond the last curve and the heights in this chart. `end_lim`: the case of the last curve
along the boundary. `end_one`: the case of a last curve from a remote mark that stays far away.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N17_2Chart (aff)

variable {k : ℝ}

/-- The values of a wall from the heights of its pass on the left. -/
theorem wall_of_left {P : Wall} (hk : 0 < k) (hP : P.valid) {B : ℝ → ℝ} {S : Set ℝ} (hS : S.Finite)
    (h : ∀ z ∉ S, (passWord k .left P).heights k z = B z) :
    ∃ S' : Set ℝ, S'.Finite ∧ ∀ r, 0 < r → r ∉ S' → P.val r = 1 - B (-r) / lam k := by
  refine ⟨(fun r : ℝ => -r) ⁻¹' S ∪ {r | r ∈ P.steps.map Prod.fst},
    (hS.preimage neg_injective.injOn).union (List.finite_toSet _), fun r hr hn => ?_⟩
  rw [mem_union, not_or] at hn
  have hl := lam_pos hk
  have h1 := (passWord_heights (k := k) (s := .left) hP (y := -r) (by linarith) (fun m hm e => hn.2 (by
    rw [abs_neg, abs_of_pos hr] at e
    exact List.mem_map.2 ⟨m, hm, e⟩))).1 (by simp only [Side.sign]; linarith)
  rw [h _ hn.1, abs_neg, abs_of_pos hr] at h1
  simp only [Side.sign] at h1
  rw [h1]
  field_simp
  ring

/-- The heights seen from a new root. -/
theorem heights_root (hk : 0 < k) (w : Word) (p : ℝ) : ∃ S : Set ℝ, S.Finite ∧ ∀ v ∉ S,
    (w.atNewRoot k p).heights k v = w.heights k (v + p) := by
  refine ⟨insert 0 ((fun y : ℝ => y + p) ⁻¹' (w.breaks : Set ℝ)),
    ((Finset.finite_toSet _).preimage (add_left_injective p).injOn).insert 0, fun v hv => ?_⟩
  rw [mem_insert_iff, not_or] at hv
  have h9 := N5_2Fin.heights_value hk (breaks_valid w k) p 0 hv.1 hv.2
  rw [zero_mul, add_zero] at h9
  exact h9

/-- Words with the same cumulatives before a remote mark have the same heights there. -/
theorem heights_far {w w' : Word} (hw : w.ordered) (hw' : w'.ordered) {Y : ℝ}
    (hR : ∀ r, 0 ≤ r → w'.cum .right r = w.cum .right r)
    (hL : ∀ r, 0 ≤ r → r < -Y → w'.cum .left r = w.cum .left r) :
    ∃ S : Set ℝ, S.Finite ∧ ∀ v ∉ S, Y < v → w'.heights k v = w.heights k v := by
  refine ⟨{0} ∪ ((spots w .left ∪ spots w .right) ∪ (spots w' .left ∪ spots w' .right) : Finset ℝ),
    (finite_singleton 0).union (Finset.finite_toSet _), fun v hv hYv => ?_⟩
  simp only [mem_union, mem_singleton_iff, Finset.mem_coe, Finset.mem_union, not_or] at hv
  obtain ⟨h0, ⟨h1, h2⟩, h3, h4⟩ := hv
  rcases lt_or_gt_of_ne h0 with h | h
  · have h5 : 0 < Side.left.sign * v := by simp only [Side.sign]; linarith
    rw [heights_cum hw .left h5 (not_spot h1), heights_cum hw' .left h5 (not_spot h3)]
    simp only [Side.sign, neg_mul, one_mul]
    rw [hL _ (by linarith) (by linarith)]
  · have h5 : 0 < Side.right.sign * v := by simp only [Side.sign]; linarith
    rw [heights_cum hw .right h5 (not_spot h2), heights_cum hw' .right h5 (not_spot h4)]
    simp only [Side.sign, one_mul]
    rw [hR _ h.le]

theorem fin_data (hk : ordinary k) {u : Wall} {x : St} (hI : Inv k .left u x) {θ : SphereMap} {c : Curve}
    (hl : Last .left θ c) {B : ℝ → ℝ} {J : Finset ℝ} (hJ : ∀ y ∉ J, ∀ᶠ z in 𝓝 y, B z = B y)
    (hB : Hgt k .left u (ch x ∘ θ) B)
    (hlow : ∃ S : Set ℝ, S.Finite ∧ ∀ y ∉ S, (ch x ∘ θ) (realPt y) ∉ Side.left.opp.physicalRay →
      seen .left u (ch x ∘ θ) y ≤ 0)
    (hA : ∃ h, (upPass k .left u h).arc = arcOf x c) :
    (remOf .left u (arcOf x c)).valid ∧ (∀ i, (remOf .left u (arcOf x c)).diff i ≠ 0) ∧
      Emb (ret .left (arcOf x c)) ∧ ret .left (arcOf x c) (pt 0) = pt 0 ∧
      ret .left (arcOf x c) (realPt 1) = realPt 1 ∧ ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
        EqOn (ret .left (arcOf x c)) (ch x ∘ θ ∘ aff a b) (closure half) ∧
        ∃ S : Set ℝ, S.Finite ∧ ∀ r, 0 < r → r ∉ S →
          (remOf .left u (arcOf x c)).val r = 1 - B (a * -r + b) / lam k := by
  obtain ⟨h, hh⟩ := hA
  obtain ⟨-, -, -, -, -, g6, g7, g8, g9, a, b, ha, hb, he, S, hS, hSv⟩ :=
    pass_end (p := upPass k .left u h) hk.1 hI.trav hl hh hJ hB hlow
  have e0 : (upPass k .left u h).remaining = remOf .left u (arcOf x c) := by rw [remOf_eq, hh]; rfl
  have c0 : (upPass k .left u h).retained.chart = ret .left (arcOf x c) := by
    unfold Pass.retained ret; rw [hh]; rfl
  rw [e0] at g6 hSv
  have h1 := g8.2.2.1
  rw [g9.side] at h1
  have h2 := g9.ends.1
  have h3 := g9.emb
  rw [c0] at h1 h2 h3 he
  refine ⟨g6.1, g6.2.1, h3, h2, h1, a, b, ha, ?_, he, ?_⟩
  · have : Side.left.sign * b ≤ 0 := hb
    simp only [Side.sign] at this
    linarith
  · exact wall_of_left hk.1 g6.1 (B := fun z => B (a * z + b)) hS hSv

/-- **The end along the boundary.** -/
theorem end_lim (hk : ordinary k) {u : Wall} {x : St} (hI : Inv k .left u x) (hr : ¬ x.2.1.ready)
    (hE : sit .left x.2.1 = ∅) (hA : ∃ h, (upPass k .left u h).arc = arcOf x (alongRay .left)) :
    (remOf .left u (arcOf x (alongRay .left))).valid ∧
      (∀ i, (remOf .left u (arcOf x (alongRay .left))).diff i ≠ 0) ∧
      Emb (ret .left (arcOf x (alongRay .left))) ∧ ret .left (arcOf x (alongRay .left)) (pt 0) = pt 0 ∧
      ret .left (arcOf x (alongRay .left)) (realPt 1) = realPt 1 ∧ ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧
        EqOn (ret .left (arcOf x (alongRay .left))) (ch x ∘ aff a b) (closure half) ∧
        ∃ S : Set ℝ, S.Finite ∧ ∀ r, 0 < r → r ∉ S →
          (remOf .left u (arcOf x (alongRay .left))).val r = 1 - x.2.1.heights k (a * -r + b) / lam k :=
  fin_data hk hI (last_alongRay .left) (breaks_valid x.2.1 k) hI.hgt (low_ray hk hI.ord hI.hgt hr hE) hA

end IGBlueprint.Lib.N8_2Fin
