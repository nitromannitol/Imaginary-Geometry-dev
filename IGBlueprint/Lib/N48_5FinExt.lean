import IGBlueprint.Lib.N58_1FinSkp

/-!
# Node 48.5: a boundary point between two lines stays free

`line_ext`: a line of the boundary flow which is alive before the time `T` and which is, near `T`, between two functions off the driver is alive at `T`.
`keep_low`, `keep_high`: a circle point between a free point and the closing mark is free as long as the gap of the mark is inside the sheet.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N48_5Fin.Ext

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N49_3Fin IGBlueprint.Lib.N38_3Fin IGBlueprint.Lib.N58_1Fin
open IGBlueprint.Lib.GapPath
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.RadialChordal (MarkFlow)

variable {W V : Angle}

/-- `θ` starts at `α` and keeps off the driver on `[0, T]`. -/
structure Line (W : Angle) (T : ℝ) (α : ℝ) (θ : ℝ → ℝ) : Prop where
  zero : θ 0 = α
  flow : MarkFlow W T θ
  gap : ∀ r ∈ Icc (0 : ℝ) T, θ r - W r.toNNReal ∈ Ioo 0 (2 * π)

theorem Line.toFlow {T α : ℝ} {θ : ℝ → ℝ} (h : Line W T α θ) (hW : Continuous W) (hT : 0 ≤ T) :
    Flow (fun r => W r.toNNReal) θ T := flow_of_deriv hT (hW.comp continuous_real_toNNReal).continuousOn h.flow h.gap

theorem Line.mono {S T α : ℝ} {θ : ℝ → ℝ} (h : Line W T α θ) (hS : S ≤ T) : Line W S α θ :=
  ⟨h.zero, fun r hr => (h.flow r ⟨hr.1, hr.2.trans hS⟩).mono (Icc_subset_Icc_right hS), fun r hr => h.gap r ⟨hr.1, hr.2.trans hS⟩⟩

/-- A free point has a line. -/
theorem line_of_free (hA : AllGen W) {t : ℝ≥0} {α : ℝ} (hα : α - W 0 ∈ Ioo 0 (2 * π)) (h : Free W t α) : ∃ θ, Line W t α θ := by
  obtain ⟨θ, h0, hd, hs⟩ := alive_of_closure hA h.1 h.2
  have hw : Continuous fun r : ℝ => W r.toNNReal := hA.cont.comp continuous_real_toNNReal
  exact ⟨θ, h0, hd, gap_sheet (g := fun r => θ r - W r.toNNReal) (ContinuousOn.sub (fun r hr => (hd r hr).continuousWithinAt) hw.continuousOn)
    (by simpa [h0] using hα) hs⟩

theorem Line.free (hA : AllGen W) {t : ℝ≥0} {α : ℝ} {θ : ℝ → ℝ} (h : Line W t α θ) : Free W t α := by
  have := free_of_mark hA le_rfl h.flow h.gap; rwa [h.zero] at this

/-- Two lines keep their order. -/
theorem flow_le {w x y : ℝ → ℝ} {T : ℝ} (hx : Flow w x T) (hy : Flow w y T) (h : x 0 ≤ y 0) {r : ℝ} (hr : r ∈ Icc 0 T) : x r ≤ y r := by
  by_contra! hn
  exact absurd (start_lt hr.1 (hy.mono hr) (hx.mono hr) hn) (not_lt.2 h)

/-- **Continuation up to the time `T`.** -/
theorem line_ext (hW : Continuous W) {T α : ℝ} (hT : 0 < T) {l u : ℝ → ℝ} (hl : ContinuousWithinAt l (Icc 0 T) T)
    (hu : ContinuousWithinAt u (Icc 0 T) T) (hlT : 0 < l T - W T.toNNReal) (huT : u T - W T.toNNReal < 2 * π)
    (h : ∀ t ∈ Ico 0 T, ∃ θ, Line W t α θ ∧ ∀ r ∈ Icc 0 t, l r ≤ θ r ∧ θ r ≤ u r) : ∃ θ, Line W T α θ := by
  have hpi := Real.pi_gt_three
  have hw : Continuous fun r : ℝ => W r.toNNReal := hW.comp continuous_real_toNNReal
  set e := min ((l T - W T.toNNReal) / 2) ((2 * π - (u T - W T.toNNReal)) / 2) with he
  have he0 : 0 < e := lt_min (by linarith) (by linarith)
  have e1 : e ≤ (l T - W T.toNNReal) / 2 := min_le_left _ _
  have e2 : e ≤ (2 * π - (u T - W T.toNNReal)) / 2 := min_le_right _ _
  have n1 : ∀ᶠ r in 𝓝[Icc 0 T] T, e < l r - W r.toNNReal :=
    (hl.sub hw.continuousWithinAt).eventually (lt_mem_nhds (by show e < l T - W T.toNNReal; linarith))
  have n2 : ∀ᶠ r in 𝓝[Icc 0 T] T, u r - W r.toNNReal < 2 * π - e :=
    (hu.sub hw.continuousWithinAt).eventually (gt_mem_nhds (by show u T - W T.toNNReal < 2 * π - e; linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (n1.and n2)
  set s := max 0 (T - δ / 2) with hs
  have hs0 : 0 ≤ s := le_max_left _ _
  have hsT : s < T := max_lt hT (by linarith)
  have hin : ∀ r ∈ Icc s T, e < l r - W r.toNNReal ∧ u r - W r.toNNReal < 2 * π - e := fun r hr => by
    refine hball ⟨?_, hs0.trans hr.1, hr.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    have := (le_max_right 0 (T - δ / 2)).trans hr.1
    constructor <;> linarith [hr.2]
  obtain ⟨θ₀, hθ₀, -⟩ := h s ⟨hs0, hsT⟩
  obtain ⟨ε', hε', hg'⟩ := gap_unif (g := fun r => θ₀ r - W r.toNNReal) hs0 ((hθ₀.toFlow hW hs0).cont.sub hw.continuousOn) hθ₀.gap
  set ε := min e ε' with hε
  have hε0 : 0 < ε := lt_min he0 hε'.1
  have hεπ : ε < π := (min_le_right _ _).trans_lt hε'.2
  have i1 : ε ≤ e := min_le_left _ _
  have i2 : ε ≤ ε' := min_le_right _ _
  have hb : Admissible (gDrift 1 0 ε) := admissible_gDrift zero_le_one hε0 hεπ
  have hneg : Continuous fun r : ℝ => -W r.toNNReal := hw.neg
  set X := uncSol (gDrift 1 0 ε) α (fun r => -W r.toNNReal) with hX
  have hX0 : X 0 = α := uncSol_zero hb hneg
  have hXd : ∀ r ∈ Icc 0 T, HasDerivWithinAt X (gDrift 1 0 ε (X r + -W r.toNNReal)) (Icc 0 T) r := uncSol_hasDerivWithinAt hb hneg hT.le
  have hdr : ∀ z, gDrift 1 0 ε z = Real.cot (clampE ε z / 2) := fun z => by unfold gDrift; ring
  have hXc : ContinuousOn X (Icc 0 T) := fun r hr => (hXd r hr).continuousWithinAt
  -- before `T` the bounded solution is the line
  have key : ∀ r ∈ Ico 0 T, X r - W r.toNNReal ∈ Icc ε (2 * π - ε) := fun r hr => by
    set t := max r s with ht
    have htI : t ∈ Ico 0 T := ⟨hs0.trans (le_max_right _ _), max_lt hr.2 hsT⟩
    obtain ⟨θ, hθ, hlu⟩ := h t htI
    have hF := hθ.toFlow hW htI.1
    have hF₀ := hθ₀.toFlow hW hs0
    have hg : ∀ x ∈ Icc 0 t, θ x - W x.toNNReal ∈ Icc ε (2 * π - ε) := fun x hx => by
      rcases le_total x s with h1 | h1
      · have hxs : x ∈ Icc 0 s := ⟨hx.1, h1⟩
        have hst : s ∈ Icc 0 t := ⟨hs0, le_max_right _ _⟩
        have e3 : θ x = θ₀ x := le_antisymm (flow_le (hF.mono hst) hF₀ (by rw [hθ.zero, hθ₀.zero]) hxs)
          (flow_le hF₀ (hF.mono hst) (by rw [hθ.zero, hθ₀.zero]) hxs)
        have := hg' x hxs
        rw [e3]; exact ⟨i2.trans this.1, this.2.trans (by linarith)⟩
      · obtain ⟨a1, a2⟩ := hin x ⟨h1, hx.2.trans htI.2.le⟩
        obtain ⟨b1, b2⟩ := hlu x hx
        constructor <;> linarith
    have hr' : r ∈ Icc 0 t := ⟨hr.1, le_max_left _ _⟩
    have e4 : X r = θ r := uncSol_eq_of_sol hb hneg hθ.zero (fun x hx => by
      have h5 := hθ.flow x hx
      rw [hdr, ← sub_eq_add_neg, clampE_of_mem (hg x hx)]; exact h5) r hr'
    rw [e4]; exact hg r hr'
  have key' : ∀ r ∈ Icc 0 T, X r - W r.toNNReal ∈ Icc ε (2 * π - ε) := fun r hr => by
    have hcl : r ∈ closure (Ico 0 T) := by rw [closure_Ico hT.ne]; exact hr
    have hc : ContinuousWithinAt (fun r => X r - W r.toNNReal) (Ico 0 T) r := ((hXc.sub hw.continuousOn) r hr).mono Ico_subset_Icc_self
    exact isClosed_Icc.closure_subset (hc.mem_closure hcl key)
  refine ⟨X, hX0, fun r hr => ?_, fun r hr => ?_⟩
  · have := hXd r hr
    rwa [hdr, ← sub_eq_add_neg, clampE_of_mem (key' r hr)] at this
  · have := key' r hr
    constructor <;> linarith [this.1, this.2]

/-- **Below the closing mark**: the point `α` is between the free point `β` and the mark. -/
theorem keep_low (hA : AllGen W) {T : ℝ≥0} (hT : 0 < T) (hF : Flow (fun r => W r.toNNReal) (fun r => V r.toNNReal) T) {α β : ℝ}
    (hβ : 0 < β - W 0) (h1 : β ≤ α) (h2 : α ≤ V 0) (h3 : α - W 0 < 2 * π) (hb : Free W T β) (ha : ∀ t < T, Free W t α)
    (hg : V T - W T < 2 * π) : Free W T α := by
  obtain ⟨θ, hθ⟩ := line_of_free hA ⟨hβ, by linarith⟩ hb
  have hθF := hθ.toFlow hA.cont T.2
  have hTm : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨T.2, le_rfl⟩
  obtain ⟨ξ, hξ⟩ := line_ext hA.cont (α := α) (NNReal.coe_pos.2 hT) (hθF.cont _ hTm) (hF.cont _ hTm) (hθ.gap _ hTm).1
    (by simp only [Real.toNNReal_coe]; exact hg) fun t ht => by
      lift t to ℝ≥0 using ht.1
      obtain ⟨ξ, hξ⟩ := line_of_free hA ⟨by linarith, h3⟩ (ha t (NNReal.coe_lt_coe.1 ht.2))
      have hξF := hξ.toFlow hA.cont t.2
      have htm : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.2, ht.2.le⟩
      exact ⟨ξ, hξ, fun r hr => ⟨flow_le (hθF.mono htm) hξF (by rw [hθ.zero, hξ.zero]; exact h1) hr,
        flow_le hξF (hF.mono htm) (by simpa [hξ.zero] using h2) hr⟩⟩
  exact hξ.free hA

/-- **Above the closing mark.** -/
theorem keep_high (hA : AllGen W) {T : ℝ≥0} (hT : 0 < T) (hF : Flow (fun r => W r.toNNReal) (fun r => V r.toNNReal) T) {α β : ℝ}
    (hβ : β - W 0 < 2 * π) (h1 : α ≤ β) (h2 : V 0 ≤ α) (h3 : 0 < α - W 0) (hb : Free W T β) (ha : ∀ t < T, Free W t α)
    (hg : 0 < V T - W T) : Free W T α := by
  obtain ⟨θ, hθ⟩ := line_of_free hA ⟨by linarith, hβ⟩ hb
  have hθF := hθ.toFlow hA.cont T.2
  have hTm : (T : ℝ) ∈ Icc (0 : ℝ) T := ⟨T.2, le_rfl⟩
  obtain ⟨ξ, hξ⟩ := line_ext hA.cont (α := α) (NNReal.coe_pos.2 hT) (hF.cont _ hTm) (hθF.cont _ hTm)
    (by simp only [Real.toNNReal_coe]; exact hg) (hθ.gap _ hTm).2 fun t ht => by
      lift t to ℝ≥0 using ht.1
      obtain ⟨ξ, hξ⟩ := line_of_free hA ⟨h3, by linarith⟩ (ha t (NNReal.coe_lt_coe.1 ht.2))
      have hξF := hξ.toFlow hA.cont t.2
      have htm : (t : ℝ) ∈ Icc (0 : ℝ) T := ⟨t.2, ht.2.le⟩
      exact ⟨ξ, hξ, fun r hr => ⟨flow_le (hF.mono htm) hξF (by simpa [hξ.zero] using h2) hr,
        flow_le hξF (hθF.mono htm) (by rw [hθ.zero, hξ.zero]; exact h1) hr⟩⟩
  exact hξ.free hA

end IGBlueprint.Lib.N48_5Fin.Ext
