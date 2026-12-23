import IGBlueprint.Lib.N48_4FinGat
import IGBlueprint.Lib.N32_3FinSi

/-!
# Node 48.4: the two rays from a point of a lens pass each outer lens along its two sides

`ray_up`, `ray_dn`: the lift of a ray from a point between the two lines of `v`. `both_sides`: if the two rays from a point of an inner lens do
not enter an outer lens, then they cover the boundary of the outer lens.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric Bornology

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {u v : ℂ} {d m : ℤ} {b : ℝ → ℂ} {D : Set ℂ} {α : ℂ}

theorem lift_in (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (hp : prj v b = pth e u) (hst : ∀ r, b r ∈ Strip (e v) m)
    (hD : IsOpen D) (hDG : D ⊆ N31_6Fin.Gap (e v) m) (hα : α ∈ D) (hαu : Complex.exp α + v = u) : ∃ r₀, b r₀ ∈ D := by
  have hO := (open_shift v D hD).mem_nhds ⟨α, hα, hαu⟩
  obtain ⟨r, w, hw, h⟩ := ((W.ridge hu).bot.eventually hO).exists
  have h1 : Complex.exp (b r) + v = pth e u r := congrFun hp r
  obtain ⟨n, hn⟩ := exists_turn (add_right_cancel (h1.trans h.symm))
  have h2 := gapOnce _ _ (W.hub hv) m w n (hDG hw) (hn ▸ hst r)
  refine ⟨r, ?_⟩
  rw [hn, h2, turn_zero, add_zero]; exact hw

theorem lift_top (W : World k e e' S) (hu : u ∈ S) (hp : prj v b = pth e u) : Tendsto (Complex.re ∘ b) atTop atTop := by
  have h1 : Tendsto (fun r => ‖pth e u r - v‖) atTop atTop := by
    have := tendsto_norm_atTop_iff_cobounded.2 (W.ridge hu).top
    refine tendsto_atTop_mono (fun r => ?_) (tendsto_atTop_add_const_right _ (-‖v‖) this)
    have := norm_sub_norm_le (pth e u r) v
    linarith
  refine (Real.tendsto_log_atTop.comp h1).congr fun r => ?_
  have h2 : pth e u r - v = Complex.exp (b r) := by rw [← hp]; simp [prj]
  show Real.log ‖pth e u r - v‖ = (b r).re
  rw [h2, Complex.norm_exp, Real.log_exp]

/-- The lift of the first ray in the lower part of a strip. -/
theorem ray_dn (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hd : Alt (e v) (e' v) d) (hD : IsOpen D)
    (hDs : D ⊆ upSet (line (e v) m) ∩ downSet (line (e' v) (m + 1 - d))) (hα : α ∈ D) (hαu : Complex.exp α + v = u) :
    ∃ b r₀, Continuous b ∧ prj v b = pth e u ∧ b r₀ ∈ D ∧ (∀ r, b r ∉ downSet (line (e v) m)) ∧
      (∀ r, b r ∉ upSet (line (e' v) (m + 1 - d))) ∧ Tendsto (Complex.re ∘ b) atTop atTop := by
  obtain ⟨lo, up⟩ := sand hd m
  obtain ⟨_, b, hb, hp, hst, -, -, h1, -⟩ := idx_side W hu hv huv hd ((region W hu hv huv hd m).1.2 ⟨α, hDs hα, hαu⟩)
  obtain ⟨r₀, hr₀⟩ := lift_in W hu hv hp hst hD (fun w hw => ⟨(hDs hw).1, up (hDs hw).2⟩) hα hαu
  exact ⟨b, r₀, hb, hp, hr₀, fun r h => not_down_up (W.nL v hv) h (hst r).1,
    fun r h => not_up_down (W.nR v hv) h ((h1 rfl).2 (mem_range_self r)), lift_top W hu hp⟩

/-- The lift of the first ray in the upper part of a strip. -/
theorem ray_up (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hd : Alt (e v) (e' v) d) (hD : IsOpen D)
    (hDs : D ⊆ upSet (line (e' v) (m + 1 - d)) ∩ downSet (line (e v) (m + 1))) (hα : α ∈ D) (hαu : Complex.exp α + v = u) :
    ∃ b r₀, Continuous b ∧ prj v b = pth e u ∧ b r₀ ∈ D ∧ (∀ r, b r ∉ downSet (line (e' v) (m + 1 - d))) ∧
      (∀ r, b r ∉ upSet (line (e v) (m + 1))) ∧ Tendsto (Complex.re ∘ b) atTop atTop := by
  obtain ⟨lo, up⟩ := sand hd m
  obtain ⟨_, b, hb, hp, hst, -, -, -, h1⟩ := idx_side W hu hv huv hd ((region W hu hv huv hd m).2.2 ⟨α, hDs hα, hαu⟩)
  obtain ⟨r₀, hr₀⟩ := lift_in W hu hv hp hst hD
    (fun w hw => ⟨up_sub (properLine (W.nL v hv) m) (properLine (W.nR v hv) _) lo (hDs hw).1, (hDs hw).2⟩) hα hαu
  exact ⟨b, r₀, hb, hp, hr₀, fun r h => not_down_up (W.nR v hv) h ((h1 rfl).2 (mem_range_self r)),
    fun r h => not_up_down (W.nL v hv) h (hst r).2, lift_top W hu hp⟩

/-- A lift of a ray does not run over an arc of a line of the opposite angle. -/
theorem no_cover (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (hb : Continuous b) (hp : prj v b = pth e u)
    (ht : Tendsto (Complex.re ∘ b) atTop atTop) {r₀ x₁ x₂ : ℝ} (hx : x₁ < x₂)
    (h : ∀ x ∈ Icc x₁ x₂, ∃ r ≥ r₀, b r = line (e' v) m x) : False := by
  have hl := properLine (W.nR v hv) m
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x₁) (b := x₂)).bddAbove_image (Complex.continuous_re.comp hl.cont).continuousOn
  obtain ⟨R, hR⟩ := (ht.eventually_gt_atTop M).exists_forall_of_atTop
  obtain ⟨p, q, hpq, hsub⟩ := run_of_cover hb hl.cont hl.inj (fun t => by
    obtain ⟨δ, hδ, -, hi⟩ := (W.ridge hu).arc t
    refine ⟨δ, hδ, fun r hr r' hr' e => hi hr hr' ?_⟩
    rw [← congrFun hp r, ← congrFun hp r']; exact congrArg (fun z => Complex.exp z + v) e) (r₀ := r₀) (R := R) hx fun x hx => by
      obtain ⟨r, hr, e⟩ := h x hx
      refine ⟨r, ⟨hr, not_lt.1 fun h' => ?_⟩, e⟩
      have h1 := hR r h'.le
      have h2 : (line (e' v) m x).re ≤ M := hM ⟨x, hx, rfl⟩
      rw [← e] at h2
      exact absurd h1 (not_lt.2 h2)
  exact W.sw.noRun hu hv b hb hp m p q hpq hsub

/-- **The two rays from a point of an inner lens cover the boundary of an outer lens which they do not enter.** -/
theorem both_sides (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (hd : Alt (e v) (e' v) d) {a c : Passage} (H : Str a c)
    (ha : a.pos = line (e v) 0) (hc : c.pos = line (e' v) (0 + 1 - d)) {s₀ s₁ t₀ t₁ s₀' s₁' t₀' t₁' : ℝ}
    (C : Cell a.pos c.pos s₀ s₁ t₀ t₁) (C' : Cell a.pos c.pos s₀' s₁' t₀' t₁') (hs : s₁ ≤ s₀') {T : Set ℂ}
    (h1 : ∀ r, pth e u r ∈ T) (h2 : ∀ r, pth e' u r ∈ T)
    (hT : ∀ w, pk w ∈ jordanIn (loop a.pos c.pos s₀' s₁' t₀' t₁') → Complex.exp w + v ∉ T)
    (hα : pk α ∈ jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) (hαu : Complex.exp α + v = u) :
    (∀ y ∈ Ioo s₀' s₁', Complex.exp (a.pos (lt y)) + v ∈ T) ∧ ∀ x ∈ Ioo t₀' t₁', Complex.exp (c.pos (lt x)) + v ∈ T := by
  have hDo : IsOpen (pk ⁻¹' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) :=
    (InteractingSLE.WangWu.isOpen_jordanIn (H.jor C)).preimage continuous_pk
  have hDs : pk ⁻¹' jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁) ⊆ upSet a.pos ∩ downSet c.pos := fun w hw =>
    pk_image_iff.1 (C.inside_gap H.la H.lc H.h1 hw)
  have mono : ∀ {p q x x' : ℝ}, 0 ≤ p → q ≤ 1 → x ∈ Ioo p q → x' ∈ Ioo p q → x < x' → lt x < lt x' := fun h0 h1 hx hx' h =>
    lt_strictMono ⟨h0.trans_lt hx.1, hx.2.trans_le h1⟩ ⟨h0.trans_lt hx'.1, hx'.2.trans_le h1⟩ h
  -- an interval of the logarithmic parameter in the cell
  have hint : ∀ {p q : ℝ}, 0 ≤ p → q ≤ 1 → p < q → ∃ x₁ x₂, x₁ < x₂ ∧ ∀ x ∈ Icc x₁ x₂, ∃ y ∈ Ioo p q, lt y = x := by
    intro p q h0 h1 hpq
    obtain ⟨y₁, h3, h4⟩ := exists_between hpq
    obtain ⟨y₂, h5, h6⟩ := exists_between h4
    refine ⟨lt y₁, lt y₂, mono h0 h1 ⟨h3, h4⟩ ⟨h3.trans h5, h6⟩ h5, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := N29_5Fin.exists_lt x
    have i1 : y₁ ∈ Ioo (0:ℝ) 1 := ⟨h0.trans_lt h3, h4.trans_le h1⟩
    have i2 : y₂ ∈ Ioo (0:ℝ) 1 := ⟨h0.trans_lt (h3.trans h5), h6.trans_le h1⟩
    exact ⟨y, ⟨h3.trans_le ((lt_strictMono.le_iff_le i1 hy).1 hx.1), ((lt_strictMono.le_iff_le hy i2).1 hx.2).trans_lt h6⟩, rfl⟩
  constructor
  · obtain ⟨b, r₀, hb, hp, h0, h3, h4, ht⟩ := ray_dn (m := 0) W hu hv huv hd hDo (by rw [← ha, ← hc]; exact hDs) hα hαu
    rw [← ha] at h3
    rw [← hc] at h4
    have hbT : ∀ r, Complex.exp (b r) + v ∈ T := fun r => by have := h1 r; rw [← hp] at this; exact this
    rcases H.pass C C' hs hb h0 (fun r _ => h4 r) (fun r _ => h3 r) ht (fun r _ h => hT _ h (hbT r)) with h | h
    · intro y hy
      obtain ⟨r, -, e⟩ := h y hy
      rw [← e]; exact hbT r
    · obtain ⟨x₁, x₂, hx, hxy⟩ := hint C'.t0 C'.t1 C'.tlt
      refine (no_cover W hu hv hb hp ht (r₀ := r₀) (m := 0 + 1 - d) hx fun x hx => ?_).elim
      obtain ⟨y, hy, rfl⟩ := hxy x hx
      rw [← hc]; exact h y hy
  · obtain ⟨b, r₀, hb, hp, h0, h3, h4, ht⟩ := ray_up (m := -d) W.sw hu hv huv (alt_symm hd) hDo (by
      rw [show -d + 1 - (1 - d) = 0 by ring, show -d + 1 = 0 + 1 - d by ring, ← ha, ← hc]; exact hDs) hα hαu
    rw [show -d + 1 - (1 - d) = 0 by ring, ← ha] at h3
    rw [show -d + 1 = 0 + 1 - d by ring, ← hc] at h4
    have hbT : ∀ r, Complex.exp (b r) + v ∈ T := fun r => by have := h2 r; rw [← hp] at this; exact this
    rcases H.pass C C' hs hb h0 (fun r _ => h4 r) (fun r _ => h3 r) ht (fun r _ h => hT _ h (hbT r)) with h | h
    · obtain ⟨x₁, x₂, hx, hxy⟩ := hint C'.s0 C'.s1 C'.slt
      refine (no_cover W.sw hu hv hb hp ht (r₀ := r₀) (m := 0) hx fun x hx => ?_).elim
      obtain ⟨y, hy, rfl⟩ := hxy x hx
      rw [← ha]; exact h y hy
    · intro y hy
      obtain ⟨r, -, e⟩ := h y hy
      rw [← e]; exact hbT r

end IGBlueprint.Lib.N48_4Fin
