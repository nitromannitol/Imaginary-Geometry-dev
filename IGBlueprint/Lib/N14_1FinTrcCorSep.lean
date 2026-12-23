import IGBlueprint.Lib.N14_1FinTrcCorArc
import IGBlueprint.Lib.N37_4FinTop
import LQGMetric.Papers.CONF.S3T39K8L1
import LQGMetric.Papers.DG.S3P9Top

/-!
# The way to one place of a curve without returns

`Path0 g a τ₁ τ₂`: a simple curve `g` across the levels from `-17 a / 16` to `17 a / 16`, without returns near `± 15 a / 16`, which has small
levels between the times `τ₁` and `τ₂`. `Bad`: the curve before `τ₁` and after `τ₂` and the levels beyond `± 17 a / 16`.

* **`nonsep`**: `Bad` does not separate points of small levels (Janiszewski).
* `cross`: no path from the angles `≤ 0` to the angles `≥ π` between these levels avoids the curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrcCor

/-- A curve in the strip without returns, and two times around its passage at the level `0`. -/
structure Path0 (g : ℝ → ℂ) (a τ₁ τ₂ : ℝ) : Prop where
  pos : 0 < a
  cont : ContinuousOn g (Icc 0 1)
  inj : InjOn g (Icc 0 1)
  im : ∀ s ∈ Icc (0 : ℝ) 1, (g s).im ∈ Icc 0 Real.pi
  start : (g 0).re ≤ -(17 * a / 16)
  stop : 17 * a / 16 ≤ (g 1).re
  up : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → a < (g u).re → 7 * a / 8 ≤ (g v).re
  down : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → -(7 * a / 8) < (g u).re → -a ≤ (g v).re
  t0 : 0 ≤ τ₁
  t1 : τ₁ < τ₂
  t2 : τ₂ ≤ 1
  mid : ∀ s ∈ Icc τ₁ τ₂, |(g s).re| < 7 * a / 8

/-- The part of the curve before `τ₁` and after `τ₂`, and the levels outside. -/
def Bad (g : ℝ → ℂ) (a τ₁ τ₂ : ℝ) : Set ℂ := {z | 17 * a / 16 ≤ |z.re|} ∪ (g '' Icc 0 τ₁ ∪ g '' Icc τ₂ 1)

variable {g : ℝ → ℂ} {a τ₁ τ₂ : ℝ}

/-- A piece of the curve does not separate the plane. -/
theorem piece_not_sep (hc : ContinuousOn g (Icc 0 1)) (hi : InjOn g (Icc 0 1)) {α β : ℝ} (h0 : 0 ≤ α) (h1 : α < β) (h2 : β ≤ 1) {z w : ℂ}
    (hz : z ∉ g '' Icc α β) (hw : w ∉ g '' Icc α β) : w ∈ connectedComponentIn (g '' Icc α β)ᶜ z := by
  have hm : MapsTo (fun s : ℝ => α + (β - α) * s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩
  have e : g '' Icc α β = (fun s => g (α + (β - α) * s)) '' Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      have : 0 < β - α := by linarith
      refine ⟨(s - α) / (β - α), ⟨div_nonneg (by linarith [hs.1]) this.le, (div_le_one this).2 (by linarith [hs.2])⟩, ?_⟩
      show g _ = g s; congr 1; field_simp; ring
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩, rfl⟩
  rw [e] at hz hw ⊢
  refine LQGMetric.CONF.k8l_arc_not_sep (hc.comp (by fun_prop) hm) (fun s hs t ht h => ?_) hz hw
  have := hi (hm hs) (hm ht) h
  have h3 : β - α ≠ 0 := by linarith
  exact mul_left_cancel₀ h3 (add_left_cancel this)

theorem piece_closed (hc : ContinuousOn g (Icc 0 1)) {α β : ℝ} (h0 : 0 ≤ α) (h2 : β ≤ 1) : IsCompact (g '' Icc α β) :=
  isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc h0 h2))

theorem Path0.bad_closed (h : Path0 g a τ₁ τ₂) : IsClosed (Bad g a τ₁ τ₂) :=
  (isClosed_le continuous_const Complex.continuous_re.abs).union ((piece_closed h.cont le_rfl (h.t1.le.trans h.t2)).isClosed.union
    (piece_closed h.cont (h.t0.trans h.t1.le) le_rfl).isClosed)

/-- **The outer parts do not separate the small levels.** -/
theorem Path0.nonsep (h : Path0 g a τ₁ τ₂) {z w : ℂ} (hz : |z.re| < 7 * a / 8) (hw : |w.re| < 7 * a / 8)
    (hz' : z ∉ Bad g a τ₁ τ₂) (hw' : w ∉ Bad g a τ₁ τ₂) : w ∈ connectedComponentIn (Bad g a τ₁ τ₂)ᶜ z := by
  have ha := h.pos
  have a1 : τ₁ ≤ 1 := h.t1.le.trans h.t2
  have a2 : 0 ≤ τ₂ := h.t0.trans h.t1.le
  have rc : ContinuousOn (fun s => (g s).re) (Icc 0 1) := Complex.continuous_re.comp_continuousOn h.cont
  have m1 := abs_lt.1 (h.mid τ₁ ⟨le_rfl, h.t1.le⟩)
  have m2 := abs_lt.1 (h.mid τ₂ ⟨h.t1.le, le_rfl⟩)
  -- the last visit of the low levels before `τ₁`
  obtain ⟨σ, ⟨hσ, hσl⟩, hσm⟩ := (isCompact_Icc.of_isClosed_subset ((rc.mono (Icc_subset_Icc le_rfl a1)).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_Iic (a := -(17 * a / 16)))) inter_subset_left).exists_isGreatest ⟨0, ⟨le_rfl, h.t0⟩, h.start⟩
  obtain ⟨ρ, ⟨hρ, hρl⟩, hρm⟩ := (isCompact_Icc.of_isClosed_subset ((rc.mono (Icc_subset_Icc a2 le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_Ici (a := 17 * a / 16))) inter_subset_left).exists_isLeast ⟨1, ⟨h.t2, le_rfl⟩, h.stop⟩
  have hσl : (g σ).re ≤ -(17 * a / 16) := hσl
  have hρl : 17 * a / 16 ≤ (g ρ).re := hρl
  have hστ : σ < τ₁ := lt_of_le_of_ne hσ.2 fun e => by rw [e] at hσl; linarith
  have hρτ : τ₂ < ρ := lt_of_le_of_ne hρ.1 fun e => by rw [← e] at hρl; linarith
  let H : Set ℂ := {z | 17 * a / 16 ≤ |z.re|}
  let Z : Set ℂ := H ∪ (g '' Icc 0 σ ∪ g '' Icc ρ 1)
  have hZc : IsClosed Z := (isClosed_le continuous_const Complex.continuous_re.abs).union
    ((piece_closed h.cont le_rfl (hσ.2.trans a1)).isClosed.union (piece_closed h.cont (a2.trans hρ.1) le_rfl).isClosed)
  have hZ : ∀ z ∈ Z, 7 * a / 8 ≤ |z.re| := by
    rintro _ (h1 | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · have h1 : 17 * a / 16 ≤ |_| := h1
      linarith
    · by_contra hn
      have h1 := abs_lt.1 (not_le.1 hn)
      rcases hs.2.eq_or_lt with e | e
      · rw [e] at h1; linarith
      · have := h.down s σ hs.1 e (hσ.2.trans a1) h1.1; linarith
    · refine le_trans ?_ (le_abs_self _)
      rcases hs.1.eq_or_lt with e | e
      · rw [← e]; linarith
      · exact h.up ρ s (a2.trans hρ.1) e hs.2 (by linarith)
  have s0 : w ∈ connectedComponentIn (univ \ Z) z := by
    have hconv : Convex ℝ {z : ℂ | |z.re| < 7 * a / 8} := by
      have e : {z : ℂ | |z.re| < 7 * a / 8} = {z : ℂ | -(7 * a / 8) < z.re} ∩ {z : ℂ | z.re < 7 * a / 8} := by
        ext q; simp only [mem_setOf_eq, mem_inter_iff, abs_lt]
      rw [e]; exact (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
    have hsub : {z : ℂ | |z.re| < 7 * a / 8} ⊆ univ \ Z := fun q hq => ⟨trivial, fun hqZ => (hZ q hqZ).not_gt hq⟩
    exact hconv.isPreconnected.subset_connectedComponentIn hz hsub hw
  have inI : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → s ∈ Icc (0 : ℝ) 1 := fun h1 h2 => ⟨h1, h2⟩
  -- the piece before `τ₁`
  let X₁ := g '' Icc σ τ₁
  let X₂ := g '' Icc τ₂ ρ
  have e1 : X₁ ⊆ g '' Icc 0 τ₁ := image_mono (Icc_subset_Icc_left hσ.1)
  have e2 : X₂ ⊆ g '' Icc τ₂ 1 := image_mono (Icc_subset_Icc_right hρ.2)
  have notH1 : ∀ s ∈ Icc σ τ₁, g s ∈ H → s = σ := fun s hs hH => by
    rcases le_abs.1 (show 17 * a / 16 ≤ |(g s).re| from hH) with h1 | h1
    · exfalso
      rcases hs.2.eq_or_lt with e | e
      · rw [e] at h1; linarith
      · have := h.up s τ₁ (hσ.1.trans hs.1) e a1 (by linarith); linarith
    · exact le_antisymm (hσm ⟨⟨hσ.1.trans hs.1, hs.2⟩, show (g s).re ≤ _ by linarith⟩) hs.1
  have notH2 : ∀ s ∈ Icc τ₂ ρ, g s ∈ H → s = ρ := fun s hs hH => by
    rcases le_abs.1 (show 17 * a / 16 ≤ |(g s).re| from hH) with h1 | h1
    · exact le_antisymm hs.2 (hρm ⟨⟨hs.1, hs.2.trans hρ.2⟩, h1⟩)
    · exfalso
      rcases hs.1.eq_or_lt with e | e
      · rw [← e] at h1; linarith
      · have := h.down τ₂ s a2 e (hs.2.trans hρ.2) (by linarith); linarith
  have p1 : X₁ ∩ Z = {g σ} := by
    apply Subset.antisymm
    · rintro _ ⟨⟨s, hs, rfl⟩, h1 | ⟨t, ht, e⟩ | ⟨t, ht, e⟩⟩
      · rw [notH1 s hs h1]; rfl
      · have := h.inj (inI ht.1 (ht.2.trans (hσ.2.trans a1))) (inI (hσ.1.trans hs.1) (hs.2.trans a1)) e
        rw [show s = σ from le_antisymm (this ▸ ht.2) hs.1]; rfl
      · have := h.inj (inI (a2.trans (hρ.1.trans ht.1)) ht.2) (inI (hσ.1.trans hs.1) (hs.2.trans a1)) e
        linarith [hs.2, ht.1, h.t1]
    · rintro _ rfl
      exact ⟨⟨σ, ⟨le_rfl, hστ.le⟩, rfl⟩, Or.inr (Or.inl ⟨σ, ⟨hσ.1, le_rfl⟩, rfl⟩)⟩
  have p2 : X₂ ∩ (X₁ ∪ Z) = {g ρ} := by
    apply Subset.antisymm
    · rintro _ ⟨⟨s, hs, rfl⟩, ⟨t, ht, e⟩ | h1 | ⟨t, ht, e⟩ | ⟨t, ht, e⟩⟩
      · have := h.inj (inI (hσ.1.trans ht.1) (ht.2.trans a1)) (inI (a2.trans hs.1) (hs.2.trans hρ.2)) e
        linarith [ht.2, hs.1, h.t1]
      · rw [notH2 s hs h1]; rfl
      · have := h.inj (inI ht.1 (ht.2.trans (hσ.2.trans a1))) (inI (a2.trans hs.1) (hs.2.trans hρ.2)) e
        linarith [ht.2, hs.1, h.t1]
      · have := h.inj (inI (a2.trans (hρ.1.trans ht.1)) ht.2) (inI (a2.trans hs.1) (hs.2.trans hρ.2)) e
        rw [show s = ρ from le_antisymm hs.2 (this ▸ ht.1)]; rfl
    · rintro _ rfl
      exact ⟨⟨ρ, ⟨hρτ.le, le_rfl⟩, rfl⟩, Or.inr (Or.inr (Or.inr ⟨ρ, ⟨le_rfl, hρ.2⟩, rfl⟩))⟩
  have nz : ∀ q, q ∉ Bad g a τ₁ τ₂ → q ∉ X₁ ∧ q ∉ X₂ := fun q hq => ⟨fun h1 => hq (Or.inr (Or.inl (e1 h1))), fun h1 => hq (Or.inr (Or.inr (e2 h1)))⟩
  have s1 := N37_4Fin.sep (piece_closed h.cont hσ.1 a1) (subset_univ X₁) (by rwa [compl_univ, empty_union]) (p1 ▸ isPreconnected_singleton)
    (piece_not_sep h.cont h.inj hσ.1 hστ a1 (nz z hz').1 (nz w hw').1) s0
  have s2 := N37_4Fin.sep (piece_closed h.cont a2 hρ.2) (subset_univ X₂)
    (by rw [compl_univ, empty_union]; exact (piece_closed h.cont hσ.1 a1).isClosed.union hZc) (p2 ▸ isPreconnected_singleton)
    (piece_not_sep h.cont h.inj a2 hρτ hρ.2 (nz z hz').2 (nz w hw').2) s1
  have e3 : Bad g a τ₁ τ₂ ⊆ X₂ ∪ (X₁ ∪ Z) := by
    rintro _ (h1 | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h1))
    · rcases le_total s σ with h1 | h1
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, ⟨hs.1, h1⟩, rfl⟩)))
      · exact Or.inr (Or.inl ⟨s, ⟨h1, hs.2⟩, rfl⟩)
    · rcases le_total s ρ with h1 | h1
      · exact Or.inl ⟨s, ⟨hs.1, h1⟩, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s, ⟨h1, hs.2⟩, rfl⟩)))
  have e4 : univ \ (X₂ ∪ (X₁ ∪ Z)) ⊆ (Bad g a τ₁ τ₂)ᶜ := fun q hq h1 => hq.2 (e3 h1)
  exact connectedComponentIn_mono z e4 s2

/-- The points between the levels `± 17 a / 16` off the curve. -/
def Free (g : ℝ → ℂ) (a : ℝ) : Set ℂ := {z | |z.re| < 17 * a / 16 ∧ z ∉ g '' Icc 0 1}

/-- **The curve separates the two walls.** -/
theorem Path0.cross (h : Path0 g a τ₁ τ₂) {z w : ℂ} (hz : z.im ≤ 0) (hw : Real.pi ≤ w.im) : ¬ JoinedIn (Free g a) z w := by
  intro hj
  have hp : JoinedIn (g '' Icc 0 1) (g 0) (g 1) := JoinedIn.ofLine h.cont rfl rfl Subset.rfl
  obtain ⟨q, ⟨s, e1⟩, ⟨t, e2⟩⟩ := LQGMetric.DG.p39_cross hp.somePath hj.somePath (a := -(17 * a / 16)) (a' := 17 * a / 16)
    (by linarith [h.pos]) Real.pi_pos.le h.start h.stop (fun t => by
      obtain ⟨s, hs, e⟩ := hp.somePath_mem t; rw [← e]; exact h.im s hs) hz hw
    fun t => abs_le.1 (hj.somePath_mem t).1.le
  exact (hj.somePath_mem t).2 (by rw [e2, ← e1]; exact hp.somePath_mem s)

end IGBlueprint.Lib.N14_1FinTrcCor
