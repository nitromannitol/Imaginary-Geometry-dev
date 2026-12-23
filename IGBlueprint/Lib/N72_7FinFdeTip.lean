import IGBlueprint.Lib.N72_7FinFdeWlk
import IGBlueprint.Lib.N72_7FinFplTip
import IGBlueprint.Lib.N59_1FinTrkFre

/-!
# Node 72.7, `EndStep`: the visit to the line beyond the target

`cum_end`: seen from `m`, the sum of the outgoing word beyond `-e/κ` is `-2`. `tip_left`: at a visit to `x' < -e/κ` all points of the line to the left of the tip are the
points before `x'`, and there is no site there. `end_ready`: so the word at the tip is dead on the left side only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N7_4Fin (Aeq sgn_fin)

variable {k θ m e κ : ℝ}

theorem chi_lam (hk : 0 < k) : 2 * π * chi k = lam k * (4 - k) := by
  show 2 * π * (2 / √k - √k / 2) = π / √k * (4 - k)
  have h1 : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have h2 : √k * √k = k := Real.mul_self_sqrt hk.le
  field_simp
  nlinarith

/-- **Beyond the target the sum is `-2`.** -/
theorem cum_end (hk : 0 < k) {c c' : SwitchState} (hl : Lnk k θ m c c' e κ) (ho : c'.w.ordered) {x : ℝ} (hx : e + κ * x < 0) :
    (c'.turn k θ).cum .left |x| = -2 := by
  have he := hl.pe
  have hκ := hl.pk
  have hx0 : x < 0 := by nlinarith
  obtain ⟨E, hE, h1⟩ := hl.word
  obtain ⟨E', hE', h2⟩ := hl.far
  have h3 := fin_mr he hκ hE'
  have ho' : (c'.turn k θ).ordered := turnW_ordered ho _
  obtain ⟨z, ⟨h4, h5⟩, h6⟩ := ((N72_5Fin.cum_near hk ho' (Aeq.refl _) .left (abs_nonneg x)).and (sgn_fin .left 0 |x| (hE.union h3))).and self_mem_nhdsWithin |>.exists
  have h7 : |x| < z := h6
  rw [abs_of_neg hx0] at h7
  rw [add_zero, mem_union, not_or, mem_insert_iff, not_or] at h5
  have h8 : Side.left.sign * z = -z := by simp [Side.sign]
  rw [h8] at h4 h5
  have h9 : e + κ * -z < 0 := by nlinarith
  have h10 : (c'.turn k θ).heights k (-z) = lam k := by
    rw [turn_eq, turnW_heights hk _ _ (by linarith), h1 _ h5.1, ite_eq_left h9, h2 _ h5.2.2 (mr_gt he hκ h9), hl.last, chi_lam hk]; ring
  have h11 := (lam_pos hk).ne'
  rw [h4, h10]
  simp only [Side.sign]
  field_simp; norm_num

variable {v : Word} {a : Stage} {T : ℝ≥0} {x : ℝ}

theorem seg_fin (h : Reg v a) (T : ℝ≥0) : (a.segment T).finish = pt (a.η T) := by
  obtain ⟨R, hR, hRu⟩ := h.segment_eq T
  rw [hR, N4_3Rep.finish_ofRaw, hRu]; simp

/-- **To the left of the tip.** -/
theorem tip_left (hk : flowing k) (hv : v.ordered) (h : Reg v a) (h0 : 0 < T) (ht : (T : ℝ≥0∞) ≤ a.life) (hx : x < 0) (he : a.η T = (x : ℂ))
    (hs : ∀ u ∈ v.sites .left, x ≤ u) : ∀ r ∈ Side.left.ray, r ∉ (a.reword v T).sites .left ∧ ∃ u < x, a.zipChart T (realPt r) = realPt u := by
  intro r hr
  have hx' : x ∈ Side.left.ray := show 0 < (-1 : ℝ) * x by linarith
  have hfree := N59_1Fin.record_free h h0 ht hx' he
  have g := h.geo h0 ht
  have key : ∃ u < x, a.zipChart T (realPt r) = realPt u := by
    obtain ⟨p, hp, h1, y, h2, h3⟩ := N59_1Fin.record_near h h0 ht hx' he (ε := Side.left.sign * r) hr
    obtain ⟨u, h4, -, h5⟩ := g.mono .left p hp r h1 y h2 (h2 ▸ hfree p hp)
    simp only [Side.sign] at h3 h5
    exact ⟨u, by linarith, h4⟩
  refine ⟨fun hm => ?_, key⟩
  obtain ⟨u, h1, h2⟩ := key
  have hP := h.piece hk hv h0 ht
  have h3 : r ∈ (a.reword v T).marks := (N7_1H.mem_marks _ _).2 (Or.inr (Or.inl (by obtain ⟨ρ, h⟩ := hm; exact ⟨_, h, rfl⟩)))
  have h4 := hP.mrk .left r hr h3 u h2 (h2 ▸ hfree r hr)
  exact absurd (hs u (site_of_mark hv (show 0 < (-1 : ℝ) * u by linarith) h4)) (not_le.2 h1)

/-- **The word at the tip is dead on the left side**, and the walk along the line has no end. -/
theorem end_ready (hv : v.ordered) (h : Reg v a) (h0 : 0 < T) (ht : (T : ℝ≥0∞) ≤ a.life) (hx : x < 0) (he : a.η T = (x : ℂ))
    (hc : v.cum .left |x| = -2) (hs : ∀ r ∈ Side.left.ray, r ∉ (a.reword v T).sites .left) (s : Side) :
    (turnW k (a.reword v T) 0).cum .left 0 = -2 ∧ Outward.forward (turnW k (a.reword v T) 0) s = .left ∧
      Outward.lengthToVertex (turnW k (a.reword v T) 0) .left = ⊤ := by
  have h1 := Fpl.cum_tip h hv h0 ht (s := .left) (show 0 < (-1 : ℝ) * x by linarith) he
  have h2 := Fpl.cum_off (s := .right) h hv h0 ht fun y hy h' => by
    have h3 : x = y := Complex.ofReal_injective (he.symm.trans h')
    have h4 : 0 < (1 : ℝ) * y := hy
    linarith
  have h3 : ∀ s, (turnW k (a.reword v T) 0).cum s 0 = (a.reword v T).cum s 0 := fun s => by
    rw [N65_4Fin.turnW_cum _ _ _ _ le_rfl]; simp
  refine ⟨by rw [h3, h1, hc], ?_, ?_⟩
  · unfold Outward.forward
    cases s
    · rw [h3, h1, hc, ite_eq_left le_rfl]
    · rw [h3, h2, ite_eq_right (by norm_num)]; rfl
  · unfold Outward.lengthToVertex
    have h4 : (turnW k (a.reword v T) 0).sites .left ∩ Side.left.ray = ∅ := by
      ext r
      refine iff_of_false (fun ⟨h5, h6⟩ => hs r h6 ((turn_sites _ _ (ray_ne h6)).1 h5)) (notMem_empty _)
    rw [h4, image_empty, sInf_empty]

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde
