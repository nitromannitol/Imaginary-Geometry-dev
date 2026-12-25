import IGBlueprint.Lib.N60_3FinWor
import MoT.S12GDef

/-!
# 12-G, part A: the shape of one component of a simple chord (deterministic)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (shore contacts left_contacts contact_order height_inj shore_cases shore_subset height_base left_base left_limits times_of_dom dom_of_overlap)
open IGBlueprint.Lib.N3_2 (heightOf height_infty real_height_lt height_real)
open IGBlueprint.Lib.N6_6Region (closed_cases dom_in dom_region run_mem base_closure)

namespace MoT.S12G

variable {c : Curve} {p q : Pocket} {s : Side}

theorem abs_side {x : ℝ} (hx : 0 ≤ s.sign * x) : |x| = s.sign * x := by
  cases s
  · simp only [Side.sign, neg_mul, one_mul] at hx ⊢
    exact abs_of_nonpos (by linarith)
  · simp only [Side.sign, one_mul] at hx ⊢
    exact abs_of_nonneg hx

theorem side_inj {x y : ℝ} (h : s.sign * x = s.sign * y) : x = y :=
  mul_left_cancel₀ (N4_5G.sign_ne s) h

theorem height_iff {x y : ℝ} : heightOf (realPt x) < heightOf (realPt y) ↔ |x| < |y| := by
  rw [height_real, height_real, sub_lt_sub_iff_left,
    one_div_lt_one_div (by positivity) (by positivity), add_lt_add_iff_right, sq_lt_sq]

theorem height_side {x y : ℝ} (hx : 0 ≤ s.sign * x) (hy : 0 ≤ s.sign * y) :
    heightOf (realPt x) < heightOf (realPt y) ↔ s.sign * x < s.sign * y := by
  rw [height_iff, abs_side hx, abs_side hy]

theorem ray_shore {x : ℝ} (hx : 0 ≤ s.sign * x) : realPt x ∈ shore s := by
  rcases hx.eq_or_lt with h | h
  · have : x = 0 := side_inj (s := s) (by rw [← h, mul_zero])
    rw [this]
    exact N14_1.zero_mem_closure_ray s
  · exact subset_closure ⟨x, h, rfl⟩

/-- The arc and the base of a pocket: the base is the open interval between the two marks. -/
theorem base_eq (hc : N5_3Fin.Good c) (hp : p.ofChord c) :
    ∃ x : ℝ, 0 ≤ p.side.sign * x ∧ c.run p.first = realPt x ∧
      ((p.last = 1 ∧ c.run p.last = pole ∧
          p.base = realPt '' {z | p.side.sign * x < p.side.sign * z}) ∨
        (p.last < 1 ∧ ∃ y : ℝ, p.side.sign * x < p.side.sign * y ∧ c.run p.last = realPt y ∧
          p.base = realPt '' {z | p.side.sign * x < p.side.sign * z ∧
            p.side.sign * z < p.side.sign * y})) := by
  obtain ⟨hf, hl⟩ := left_contacts hp rfl
  have hord : heightOf (c.run p.first) < heightOf (c.run p.last) :=
    contact_order hc hf hl hp.2.1
  have hB := height_base hc hp rfl
  have h1 : c.run 1 = pole := hc.2.2.1
  have key : ∀ z : ℝ, 0 ≤ p.side.sign * z →
      (realPt z ∈ p.base ↔ heightOf (realPt z) ∈
        Ioo (heightOf (c.run p.first)) (heightOf (c.run p.last))) := fun z hz => by
    rw [← hB]
    refine ⟨fun h => mem_image_of_mem _ h, ?_⟩
    rintro ⟨w, hw, he⟩
    rwa [← height_inj (left_base hp rfl hw) (ray_shore hz) he]
  have hray : ∀ w ∈ p.base, ∃ z : ℝ, 0 < p.side.sign * z ∧ realPt z = w := fun w hw =>
    hp.2.2.2.2.2.1 hw
  rcases shore_cases hf.2 with h | ⟨x, hx, h⟩
  · exfalso
    rw [h, height_infty] at hord
    rcases shore_cases hl.2 with h' | ⟨y, -, h'⟩
    · rw [h', height_infty] at hord; exact lt_irrefl _ hord
    · rw [h'] at hord; exact lt_asymm hord (real_height_lt y)
  refine ⟨x, hx, h, ?_⟩
  rcases shore_cases hl.2 with h' | ⟨y, hy, h'⟩
  · refine Or.inl ⟨hc.1 hl.1 ⟨zero_le_one, le_rfl⟩ (h'.trans h1.symm), h', ?_⟩
    rw [h, h', height_infty] at key
    ext w
    constructor
    · intro hw
      obtain ⟨z, hz, rfl⟩ := hray w hw
      exact ⟨z, (height_side hx hz.le).1 ((key z hz.le).1 hw).1, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : 0 ≤ p.side.sign * z := hx.trans (le_of_lt hz)
      exact (key z hz').2 ⟨(height_side hx hz').2 hz, real_height_lt z⟩
  · refine Or.inr ⟨lt_of_le_of_ne hp.2.2.1 fun he => ?_, y, ?_, h', ?_⟩
    · rw [he, h1] at h'
      exact OnePoint.coe_ne_infty _ h'.symm
    · rw [h, h'] at hord
      exact (height_side hx hy).1 hord
    rw [h, h'] at key
    ext w
    constructor
    · intro hw
      obtain ⟨z, hz, rfl⟩ := hray w hw
      have hk := (key z hz.le).1 hw
      exact ⟨z, ⟨(height_side hx hz.le).1 hk.1, (height_side hz.le hy).1 hk.2⟩, rfl⟩
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      have hz' : 0 ≤ p.side.sign * z := hx.trans hz1.le
      exact (key z hz').2 ⟨(height_side hx hz').2 hz1, (height_side hz' hy).2 hz2⟩

theorem closure_base (hp : p.ofChord c) :
    closure p.base = insert (c.run p.first) (insert (c.run p.last) p.base) := by
  have hch := hp.2.2.2.2.1.1
  have hcont : ContinuousOn p.chart (closure p.side.physicalRay) := hch.1.2.mono shore_subset
  refine Subset.antisymm ?_ ?_
  · refine (closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn hcont).isClosed).trans ?_
    rintro _ ⟨z, hz, rfl⟩
    rcases shore_cases hz with rfl | ⟨x, hx, rfl⟩
    · exact Or.inr (Or.inl hch.2.2)
    · rcases hx.eq_or_lt with h | h
      · have : x = 0 := side_inj (s := p.side) (by rw [← h, mul_zero])
        subst this
        refine Or.inl (Eq.trans ?_ hch.2.1)
        simp [realPt]
      · exact Or.inr (Or.inr ⟨_, ⟨x, h, rfl⟩, rfl⟩)
  · obtain ⟨h0, h1⟩ := left_limits hp rfl
    exact insert_subset h0 (insert_subset h1 subset_closure)

theorem jordan_pocket (hp : p.ofChord c) : JordanDisk (onSphere p.dom) := by
  have hf := hp.2.2.2.2.1
  refine ⟨p.chart ∘ HydroBdry.T.symm, N46_2Fin.disc_ext hf.1.1, fun a ha b hb e => ?_⟩
  have h : ∀ {a : Sph}, a ∈ closure disc → HydroBdry.T.symm a ∈ closure half := fun {a} ha => by
    rw [← HydroBdry.T_image_half, ← HydroBdry.T.image_closure] at ha
    obtain ⟨w, hw, rfl⟩ := ha
    rw [Homeomorph.symm_apply_apply]; exact hw
  exact HydroBdry.T.symm.injective (hf.2 (h ha) (h hb) e)

theorem shore_not_half {z : Sph} (hz : z ∈ shore s) : z ∉ half := by
  rcases shore_cases hz with rfl | ⟨x, -, rfl⟩
  · rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty _ hw
  · exact (N4_5B.realPt_mem_frontier x).2

theorem frontier_pocket (hs : c.Simple) (hp : p.ofChord c) :
    frontier (onSphere p.dom) = c.run '' Icc p.first p.last ∪ closure p.base := by
  rw [(dom_region hp).1.frontier_eq]
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro z ⟨hz, hn⟩
    rcases closed_cases hp hz with h | h | h
    · exact (hn h).elim
    · exact Or.inr (subset_closure h)
    · exact Or.inl h
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨(run_mem hp hs ⟨hp.1.trans ht.1, ht.2.trans hp.2.2.1⟩).2 ht,
      fun h => (dom_in hp h).2 (N9_8.run_mem_trace c t)⟩
  · intro z hz
    refine ⟨closure_minimal (fun w hw => base_closure hp hw) isClosed_closure hz, fun h => ?_⟩
    exact shore_not_half (closure_minimal (left_base hp rfl) isClosed_closure hz) (dom_in hp h).1

theorem pocket_shape (hc : N5_3Fin.Good c) (hp : p.ofChord c) : PocketShape c p where
  jordan := jordan_pocket hp
  times _ ht := run_mem hp hc.1 ht
  marks h := hp.2.1.ne (hc.1 ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩ ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩ h)
  front := frontier_pocket hc.1 hp
  interval := by
    have hcl := closure_base hp
    obtain ⟨x, hx, h, h' | ⟨h1, y, hxy, hy, hb⟩⟩ := base_eq hc hp
    · obtain ⟨h1, h2, hb⟩ := h'
      refine ⟨x, hx, h, Or.inl ⟨h1, hb, ?_⟩⟩
      rw [hcl, h, h2, hb]
      ext w
      constructor
      · rintro (rfl | rfl | ⟨z, hz, rfl⟩)
        · exact Or.inr ⟨x, le_refl (p.side.sign * x), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨z, (show p.side.sign * x < p.side.sign * z from hz).le, rfl⟩
      · rintro (rfl | ⟨z, hz, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · rcases (show p.side.sign * x ≤ p.side.sign * z from hz).eq_or_lt with e | e
          · exact Or.inl (by rw [side_inj e])
          · exact Or.inr (Or.inr ⟨z, e, rfl⟩)
    · refine ⟨x, hx, h, Or.inr ⟨h1, y, hxy, hy, hb, ?_⟩⟩
      rw [hcl, h, hy, hb]
      ext w
      constructor
      · rintro (rfl | rfl | ⟨z, hz, rfl⟩)
        · exact ⟨x, ⟨le_rfl, hxy.le⟩, rfl⟩
        · exact ⟨y, ⟨hxy.le, le_rfl⟩, rfl⟩
        · exact ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        rcases hz1.eq_or_lt with e | e
        · exact Or.inl (by rw [side_inj e])
        · rcases hz2.eq_or_lt with e' | e'
          · exact Or.inr (Or.inl (by rw [side_inj e']))
          · exact Or.inr (Or.inr ⟨z, ⟨e, e'⟩, rfl⟩)

end MoT.S12G
