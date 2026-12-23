import IGBlueprint.Lib.N72_7FinFdeMap
import IGBlueprint.Lib.N65_4FinVis

/-!
# Node 72.7, `WalkStep`: the length of a stage on the line

`len_tr`: the distance to the next vertex, seen from the two targets. `cv_le`: `cv e κ s` keeps the order with the distance. `walk_len`: the time of the stage.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin

variable {k θ m e κ : ℝ} {s : Side}

/-- The length in the other coordinate. -/
def gl (e κ : ℝ) (s : Side) (r : ℝ) : ℝ := r * e / (κ * (e - s.sign * r))

theorem gl_le (he : 0 < e) (hκ : 0 < κ) {a b : ℝ} (ha : s.sign * a < e) (hb : s.sign * b < e) : gl e κ s a ≤ gl e κ s b ↔ a ≤ b := by
  have h1 : 0 < e - s.sign * a := by linarith
  have h2 : 0 < e - s.sign * b := by linarith
  unfold gl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : b * e * (κ * (e - s.sign * a)) - a * e * (κ * (e - s.sign * b)) = (e * e * κ) * (b - a) := by ring
  have h4 : 0 < e * e * κ := by positivity
  constructor
  · intro h; by_contra hn; nlinarith
  · intro h; nlinarith

theorem gl_lt (he : 0 < e) (hκ : 0 < κ) {a b : ℝ} (ha : s.sign * a < e) (hb : s.sign * b < e) : gl e κ s a < gl e κ s b ↔ a < b := by
  rw [← not_le, ← not_le, gl_le he hκ hb ha]

theorem gl_end (e κ : ℝ) (s : Side) (r : ℝ) : s.sign * gl e κ s r = e * (s.sign * r) / (κ * (e - s.sign * r)) := by
  unfold gl; ring

theorem cv_fin {t : ℝ≥0∞} (ht : t < ⊤) (h : s.sign * t.toReal < e) : cv e κ s t = ENNReal.ofReal (gl e κ s t.toReal) :=
  ite_eq_right (not_or.2 ⟨ht.ne, not_le.2 h⟩)

theorem cv_top {t : ℝ≥0∞} (h : t = ⊤ ∨ e ≤ s.sign * t.toReal) : cv e κ s t = ⊤ := ite_eq_left h

/-! ### The next vertex -/

theorem len_le {w : Word} {r : ℝ} : Outward.lengthToVertex w s ≤ ENNReal.ofReal r ↔ ∃ x ∈ w.sites s ∩ s.ray, |x| ≤ r := by
  have hfin : (w.sites s ∩ s.ray).Finite := by
    refine Finite.subset (((w.atSide s).map Prod.fst).toFinset.finite_toSet) ?_
    rintro x ⟨⟨r, hr⟩, -⟩
    simp only [List.coe_toFinset, List.mem_map, mem_ofPred_eq]
    exact ⟨_, hr, rfl⟩
  have hp : ∀ x ∈ w.sites s ∩ s.ray, (ENNReal.ofReal |x| ≤ ENNReal.ofReal r ↔ |x| ≤ r) := fun x hx => by
    have h1 : 0 < |x| := abs_pos.2 (ray_ne hx.2)
    constructor
    · intro h
      by_contra hn
      exact absurd h (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff h1).2 (not_le.1 hn)))
    · exact fun h => ENNReal.ofReal_le_ofReal h
  constructor
  · intro h
    rcases (w.sites s ∩ s.ray).eq_empty_or_nonempty with h2 | h2
    · unfold Outward.lengthToVertex at h
      rw [h2, image_empty, sInf_empty] at h
      exact absurd h (not_le.2 ENNReal.ofReal_lt_top)
    · obtain ⟨x, hx, hx'⟩ := (h2.image (ENNReal.ofReal ∘ abs)).csInf_mem (hfin.image _)
      have h3 : ENNReal.ofReal |x| = Outward.lengthToVertex w s := hx'
      exact ⟨x, hx, (hp x hx).1 (h3.le.trans h)⟩
  · rintro ⟨x, hx, h⟩
    have h1 : Outward.lengthToVertex w s ≤ ENNReal.ofReal |x| := sInf_le ⟨x, hx, rfl⟩
    exact h1.trans ((hp x hx).2 h)

theorem len_lt {w : Word} {r : ℝ} : Outward.lengthToVertex w s < ENNReal.ofReal r ↔ ∃ x ∈ w.sites s ∩ s.ray, |x| < r := by
  unfold Outward.lengthToVertex
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg x)).1 h)⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨ENNReal.ofReal |x|, ⟨x, hx, rfl⟩, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg x)).2 h⟩

/-- The sites on a ray do not change with a turn. -/
theorem turn_sites (w : Word) (δ : ℝ) {x : ℝ} (hx : x ≠ 0) : x ∈ (turnW k w δ).sites s ↔ x ∈ w.sites s := by
  cases s
  · constructor
    · rintro ⟨r, hr⟩
      rcases List.mem_cons.1 (show (x, r) ∈ _ :: w.left from hr) with h | h
      · exact absurd (congrArg Prod.fst h) hx
      · exact ⟨r, h⟩
    · rintro ⟨r, hr⟩; exact ⟨r, List.mem_cons_of_mem _ hr⟩
  · constructor
    · rintro ⟨r, hr⟩
      rcases List.mem_cons.1 (show (x, r) ∈ _ :: w.right from hr) with h | h
      · exact absurd (congrArg Prod.fst h) hx
      · exact ⟨r, h⟩
    · rintro ⟨r, hr⟩; exact ⟨r, List.mem_cons_of_mem _ hr⟩

/-- Sites of the two words within a distance. -/
theorem site_tr {w w' : Word} (he : 0 < e) (hκ : 0 < κ)
    (hs : ∀ s : Side, ∀ x ∈ s.ray, 0 < e + κ * x → (x ∈ w'.sites s ↔ mr e κ x ∈ w.sites s)) (hn : ∀ y ∈ w.sites .right, y < e)
    {r : ℝ} (hr : s.sign * r < e) (R : ℝ → ℝ → Prop) (hR : ∀ a, s.sign * a < e → (R (gl e κ s a) (gl e κ s r) ↔ R a r))
    (hRle : ∀ a b, R a b → a ≤ b) : (∃ x ∈ w'.sites s ∩ s.ray, R |x| (gl e κ s r)) ↔ ∃ x ∈ w.sites s ∩ s.ray, R |x| r := by
  -- a point of the old line in the new coordinate
  have key : ∀ z ∈ s.ray, z < e → rt e κ z ∈ s.ray ∧ 0 < e + κ * rt e κ z ∧ mr e κ (rt e κ z) = z ∧ |rt e κ z| = gl e κ s |z| := by
    intro z hz hze
    have h1 := mr_inv he hκ hze.ne
    have h2 : 0 < e - z := by linarith
    have h3 : e + κ * rt e κ z = e ^ 2 / (e - z) := by unfold rt; field_simp; ring
    have h4 : 0 < e + κ * rt e κ z := by rw [h3]; positivity
    have h5 : rt e κ z ∈ s.ray := (mr_ray he hκ h4).1 (by rw [show mr e κ (rt e κ z) = z from h1.2]; exact hz)
    refine ⟨h5, h4, h1.2, ?_⟩
    rw [abs_ray h5, abs_ray hz]
    unfold gl rt
    have h6 : s.sign * (s.sign * z) = z := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
    rw [h6]; ring
  have habs : ∀ z ∈ s.ray, s.sign * |z| = z := fun z hz => by rw [abs_ray hz, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, h⟩
    have hp : 0 < e + κ * x := by
      cases s
      · have h1 := hRle _ _ h
        have h2 : x < 0 := by have : 0 < (-1 : ℝ) * x := hx'; linarith
        rw [abs_of_neg h2] at h1
        have hr' : 0 < e + r := by have : (-1 : ℝ) * r < e := hr; linarith
        have h3 : gl e κ .left r < e / κ := by
          unfold gl Side.sign
          rw [show e - -1 * r = e + r by ring, div_lt_div_iff₀ (by positivity) hκ]
          have : 0 < e * e * κ := by positivity
          nlinarith
        have h5 : -x < e / κ := by linarith
        rw [lt_div_iff₀ hκ] at h5; linarith
      · have h2 : 0 < (1 : ℝ) * x := hx'
        have : 0 < x := by linarith
        positivity
    have h1 := (hs s x hx' hp).1 hx
    have h2 : mr e κ x ∈ s.ray := (mr_ray he hκ hp).2 hx'
    have h3 := mr_lt he hκ hp
    have h4 : rt e κ (mr e κ x) = x := (inv_mr he hκ hp.ne').2
    have h5 := (key _ h2 h3).2.2.2
    rw [h4] at h5
    rw [h5] at h
    exact ⟨_, ⟨h1, h2⟩, (hR _ (by rw [habs _ h2]; exact h3)).1 h⟩
  · rintro ⟨x, ⟨hx, hx'⟩, h⟩
    have hxe : x < e := by
      cases s
      · have : 0 < (-1 : ℝ) * x := hx'; linarith
      · exact hn x hx
    obtain ⟨a1, a2, a3, a4⟩ := key x hx' hxe
    refine ⟨_, ⟨(hs s _ a1 a2).2 (by rw [a3]; exact hx), a1⟩, ?_⟩
    rw [a4]
    exact (hR _ (by rw [habs _ hx']; exact hxe)).2 h

theorem len_tr {w w' : Word} (he : 0 < e) (hκ : 0 < κ)
    (hs : ∀ s : Side, ∀ x ∈ s.ray, 0 < e + κ * x → (x ∈ w'.sites s ↔ mr e κ x ∈ w.sites s)) (hn : ∀ y ∈ w.sites .right, y < e)
    {t : ℝ≥0∞} (ht : t < ⊤) (hr : s.sign * t.toReal < e) :
    (Outward.lengthToVertex w' s ≤ cv e κ s t ↔ Outward.lengthToVertex w s ≤ t) ∧ (Outward.lengthToVertex w' s < cv e κ s t ↔ Outward.lengthToVertex w s < t) := by
  rw [cv_fin ht hr]
  conv => enter [1, 2, 2]; rw [← ENNReal.ofReal_toReal ht.ne]
  conv => enter [2, 2, 2]; rw [← ENNReal.ofReal_toReal ht.ne]
  rw [len_le, len_le, len_lt, len_lt]
  exact ⟨site_tr he hκ hs hn hr (· ≤ ·) (fun a ha => gl_le he hκ ha hr) fun _ _ h => h, site_tr he hκ hs hn hr (· < ·) (fun a ha => gl_lt he hκ ha hr) fun _ _ h => h.le⟩

/-- **The time of a stage on the line**, seen from the two targets. -/
theorem walk_len {w w' : Word} (he : 0 < e) (hκ : 0 < κ)
    (hs : ∀ s : Side, ∀ x ∈ s.ray, 0 < e + κ * x → (x ∈ w'.sites s ↔ mr e κ x ∈ w.sites s)) (hn : ∀ y ∈ w.sites .right, y < e)
    {t : ℝ≥0∞} (h1 : min t (Outward.lengthToVertex w s) < ⊤) (h2 : s.sign * (min t (Outward.lengthToVertex w s)).toReal < e) :
    min (cv e κ s t) (Outward.lengthToVertex w' s) = cv e κ s (min t (Outward.lengthToVertex w s)) ∧
    (Outward.lengthToVertex w' s ≤ cv e κ s t ↔ Outward.lengthToVertex w s ≤ t) ∧ (cv e κ s t ≤ Outward.lengthToVertex w' s ↔ t ≤ Outward.lengthToVertex w s) := by
  set l := Outward.lengthToVertex w s
  set l' := Outward.lengthToVertex w' s
  -- the length itself
  have hl : l < ⊤ → s.sign * l.toReal < e → l' = cv e κ s l := fun a b => by
    have h := len_tr he hκ hs hn a b
    exact le_antisymm (h.1.2 le_rfl) (not_lt.1 fun h' => lt_irrefl _ (h.2.1 h'))
  by_cases hc : t = ⊤ ∨ e ≤ s.sign * t.toReal
  · have hlt : l < t := by
      by_contra hn'
      rw [min_eq_left (not_lt.1 hn')] at h1 h2
      rcases hc with hc | hc
      · exact h1.ne hc
      · exact absurd h2 (not_lt.2 hc)
    rw [min_eq_right hlt.le] at h1 h2 ⊢
    have h3 := hl h1 h2
    have h4 : l' < ⊤ := by rw [h3, cv_fin h1 h2]; exact ENNReal.ofReal_lt_top
    rw [cv_top hc, min_eq_right le_top]
    exact ⟨h3, ⟨fun _ => hlt.le, fun _ => le_top⟩, ⟨fun h => absurd h (not_le.2 h4), fun h => absurd h (not_le.2 hlt)⟩⟩
  · rw [not_or, not_le] at hc
    have ht : t < ⊤ := lt_top_iff_ne_top.2 hc.1
    have h := len_tr he hκ hs hn ht hc.2
    have h3 : cv e κ s t ≤ l' ↔ t ≤ l := by rw [← not_lt, ← not_lt, h.2]
    refine ⟨?_, h.1, h3⟩
    rcases le_total t l with h4 | h4
    · rw [min_eq_left h4, min_eq_left (h3.2 h4)]
    · rw [min_eq_right h4] at h1 h2 ⊢
      rw [min_eq_right (h.1.2 h4)]
      exact hl h1 h2

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Fde
