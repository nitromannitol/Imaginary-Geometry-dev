import IGBlueprint.Lib.N11_4RmtHed

/-! # Node 11.4: matching of two joined paths with a common first part inside the window

`drop_common`: if `c · m` and `c · m'` match in an open window which holds the end of `c`, and `m`, `m'` do not come back to `c`, then `m` and `m'` match.
(`N11_4Rmt.drop_head` is the case of a first part off the window.) -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Rtw
open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdp IGBlueprint.Lib.N11_4Rmt

local notation "I" => unitInterval

/-- A stretch after the first part, whose points in the window are all in the first part, is trivial. -/
theorem stick {Z : Set Sph} (hZ : IsOpen Z) {c m : Curve} (hc : c.finish ∈ Z) (h : c.finish = m.start) {β : ℝ → ℝ} (hβ : Along (c.join m) m β)
    (b1 : β 1 = 1) (hm : ∀ s ∈ Ioc (0 : ℝ) 1, m.run s ∉ c.trace) {r : ℝ} (hr : r ≤ 1)
    (H : ∀ t ∈ Icc (β 0) r, (c.join m).run t ∈ Z → (c.join m).run t ∈ c.trace) : r ≤ β 0 := by
  by_contra hlt
  rw [not_le] at hlt
  have b0 : β 0 ∈ I := hβ.maps 0 ⟨le_rfl, zero_le_one⟩
  have e0 : (c.join m).run (β 0) ∈ Z := by
    rw [← hβ.run 0 ⟨le_rfl, zero_le_one⟩, show m.run 0 = c.finish from h.symm]; exact hc
  have cc : Continuous (c.join m).run := N17_2Window.continuous_run _
  have ev : ∀ᶠ t in 𝓝[>] (β 0), (c.join m).run t ∈ Z := nhdsWithin_le_nhds (cc.continuousAt.eventually_mem (hZ.mem_nhds e0))
  obtain ⟨t, h1, h2⟩ := (ev.and (Ioo_mem_nhdsGT hlt)).exists
  have h3 := H t ⟨h2.1.le, h2.2.le⟩ h1
  have h4 : t ∈ β '' I := by
    rw [along_image hβ, b1]; exact ⟨h2.1.le, h2.2.le.trans hr⟩
  obtain ⟨s, hs, rfl⟩ := h4
  have s0 : 0 < s := hs.1.lt_of_ne fun e => by rw [← e] at h2; exact lt_irrefl _ h2.1
  rw [← hβ.run s hs] at h3
  exact hm s ⟨s0, hs.2⟩ h3

/-- **The second parts match after a common first part.** -/
theorem drop_common {Z : Region} (hZ : IsOpen Z) {c m m' : Curve} (hc : c.finish ∈ Z) (hs : m.Simple) (hs' : m'.Simple) (h : c.finish = m.start)
    (h' : c.finish = m'.start) (hm : ∀ s ∈ Ioc (0 : ℝ) 1, m.run s ∉ c.trace) (hm' : ∀ s ∈ Ioc (0 : ℝ) 1, m'.run s ∉ c.trace)
    (H : OrderedMatch Z (c.join m) (c.join m')) : OrderedMatch Z m m' := by
  obtain ⟨β, hβ, b1, b2⟩ := join_tail h hs
  obtain ⟨β', hβ', b1', b2'⟩ := join_tail h' hs'
  have i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have B := hβ.maps 0 i0
  have B' := hβ'.maps 0 i0
  obtain ⟨r, hr, M, -, a2⟩ := mat_tail (mat_of_ordered H) zero_le_one B
  have r1 : r ≤ β' 0 := by
    by_contra hlt
    exact hlt (stick hZ hc h' hβ' b1' hm' hr.2 fun t ht hz => by
      obtain ⟨s, h1, h2⟩ := a2 t ⟨B'.1.trans ht.1, ht.2⟩ hz
      rw [h2]; exact b2 s h1)
  obtain ⟨r₂, hr₂, M₂, -, a3⟩ := mat_tail (mat_symm M) hr.2 ⟨r1, B'.2⟩
  have r2 : r₂ ≤ β 0 := stick hZ hc h hβ b1 hm hr₂.2 fun t ht hz => by
    obtain ⟨s, h1, h2⟩ := a3 t ht hz
    rw [h2]; exact b2' s ⟨hr.1.trans h1.1, h1.2⟩
  have e : r₂ = β 0 := le_antisymm r2 hr₂.1
  subst e
  have m1 := mat_along (Z := Z) hβ i0
  have m2 := mat_along (Z := Z) hβ' i0
  rw [b1] at m1
  rw [b1'] at m2
  exact (mat_trans (mat_trans m1 (mat_symm M₂)) (mat_symm m2)).ordered

end IGBlueprint.Lib.N11_4Rtw
