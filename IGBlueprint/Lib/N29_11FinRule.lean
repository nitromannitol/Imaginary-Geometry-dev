import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.Lib.ArcTurn
import IGBlueprint.Lib.N27_5FinGap

/-!
# Node 29.11: the contact rule for two angles which are not congruent

`NR k D x y s t`: at the common point `x s = y t` of two paths whose height difference is `D`
modulo the period, there is no common arc in either direction, and the second path can only change
sides in a direction allowed by `D` (`Dir`). There is at most one such direction (`Dir.unique`).
`nr_of_rule`: this is contained in the frozen `LocalRule` when `D` is not a multiple of the period.
`NR.germ`: it only depends on the two germs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_11Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin

variable {k D : ℝ} {x y x' y' : ℝ → ℂ} {s t s' t' : ℝ} {e e' : Side}

/-- The directions of crossing allowed by a height difference. -/
def Dir (k D : ℝ) (e : Side) : Prop := ∃ m : ℤ, e.sign * (D + m * period k) ∈ Ioo (-π * chi k) 0

theorem Dir.unique (h : Dir k D e) (h' : Dir k D e') : e = e' := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  exact N29_1.same_direction hm hn

/-- The rule at a contact of paths with different angles. -/
structure NR (k D : ℝ) (x y : ℝ → ℂ) (s t : ℝ) : Prop where
  out : ¬ Co x y s t
  rev : ¬ Co x (neg y) s (-t)
  dir : ∀ e (f : Flattening), f.straight (pass x) s → f.switched e (pass y) t → Dir k D e

/-- Equal heights along a common arc give congruent offsets. -/
theorem raises_of_out {a b : Passage} (ha : a.localArc s) (hb : b.localArc t)
    (h : OutT a b k s t) : a.raises b k 0 := by
  obtain ⟨u, hu, σ, h0, hσ⟩ := h
  have hu : s < u := hu
  obtain ⟨d, hd, -, -, -, -, hA⟩ := ha
  obtain ⟨d', hd', -, -, -, -, hB⟩ := hb
  have hI : Icc s u ∈ 𝓝[≥] s := Icc_mem_nhdsGE hu
  have hc : Tendsto σ (𝓝[>] s) (𝓝 t) := by
    have h1 := hσ.cont s ⟨le_rfl, hu.le⟩
    rw [ContinuousWithinAt, h0] at h1
    exact h1.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioc_mem_nhdsGT hu) Ioc_subset_Icc_self))
  have h1 : ∀ᶠ r in 𝓝[>] s, r ∈ Ioc s u ∧ r < s + d ∧ σ r < t + d' ∧
      (s ∈ Icc s u → r ∈ Icc s u → s < r → hgt a k s r = hgt b k (σ s) (σ r)) := by
    have h4 : ∀ᶠ r in 𝓝[>] s, r ∈ Ioc s u := Ioc_mem_nhdsGT hu
    have h5 : ∀ᶠ r in 𝓝[>] s, r < s + d := nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
    refine h4.and (h5.and ((hc.eventually (gt_mem_nhds (by linarith))).and ?_))
    have h2 : Tendsto (fun r : ℝ => (s, r)) (𝓝[>] s) (𝓝 (s, s)) :=
      ((continuous_const.prodMk continuous_id).tendsto s).mono_left nhdsWithin_le_nhds
    exact h2.eventually (hσ.hgt s ⟨le_rfl, hu.le⟩)
  obtain ⟨r, hr, hrd, hrd', hh⟩ := h1.exists
  have hsr : σ s < σ r := hσ.mono ⟨le_rfl, hu.le⟩ ⟨hr.1.le, hr.2⟩ hr.1
  have e1 := hh ⟨le_rfl, hu.le⟩ ⟨hr.1.le, hr.2⟩ hr.1
  rw [h0] at e1 hsr
  have a1 := hA (s, r) ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hr.1], hrd.le⟩, hr.1⟩
  have a2 := hB (t, σ r) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hrd'.le⟩, hsr⟩
  have p1 := hσ.pos r ⟨hr.1.le, hr.2⟩
  have p2 := hσ.pos s ⟨le_rfl, hu.le⟩
  rw [h0] at p2
  change ArgOf (a.arg s r) (a.pos r - a.pos s) at a1
  change ArgOf (b.arg t (σ r)) (b.pos (σ r) - b.pos t) at a2
  rw [p1, p2] at a2
  obtain ⟨n, hn⟩ := ArcTurn.argOf_sub a1 a2
  refine ⟨-n, ?_⟩
  unfold hgt at e1
  unfold period
  unfold fullTurn at hn
  push_cast
  linear_combination e1 - chi k * hn

/-- **The rule for incongruent heights**, from the frozen `LocalRule`. -/
theorem nr_of_rule {T : GatePair → Set HField} {O : Window} {H : Fld O} {a b : Passage}
    (ha : IsPath a) (hb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I)
    (hD : ¬ a.raises b k 0) (h0 : a.pos s = b.pos t) (h : LocalRule k T H a b s t) :
    NR k (b.offset - a.offset) a.pos b.pos s t := by
  have la := ha.arc s hs
  have lb := hb.arc t ht
  have hp : a.pairedAt b s t := ⟨la, lb, h0⟩
  have hout : ¬ a.matchedOut b k s t := fun h1 =>
    hD (raises_of_out la lb ((matchedOut_iff ha hb hs ht).1 h1))
  have hin : ¬ a.sameIn b s t := fun h1 => hout (h.1 h1).2
  obtain ⟨-, ⟨e, d, hd⟩, h2, -⟩ := h.2.1 hin
  obtain ⟨-, h3, h4, h5, h6⟩ := h2 e d hd
  refine ⟨fun h1 => ?_, fun h1 => h.2.2.2 ((against_iff ha hb hs ht).2 h1), fun e' f hf hsw => ?_⟩
  · rcases lt_trichotomy (e.sign * d) 0 with h7 | h7 | h7
    · -- after a crossing the second path is off the first one
      obtain ⟨-, f, hf, -, hsw⟩ := h4.1 h7
      obtain ⟨u, hu, σ, h8, hσ⟩ := h1.symm
      obtain ⟨-, -, N, hN, -, hr⟩ := hf
      have hc : Tendsto σ (𝓝[>] t) (𝓝 s) := by
        have h9 := hσ.cont t ⟨le_rfl, le_of_lt hu⟩
        rw [ContinuousWithinAt, h8] at h9
        exact h9.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioc_mem_nhdsGT hu)
          Ioc_subset_Icc_self))
      refine hsw ?_
      filter_upwards [hc hN, Ioc_mem_nhdsGT hu] with r h9 h10
      have h11 : f.height e.opp b r = 0 := by
        unfold Flattening.height
        rw [← hσ.pos r ⟨h10.1.le, h10.2⟩, hr _ h9, mul_zero]
      rw [h11]; exact lt_irrefl _
    · exact hout (h5.1 h7)
    · exact N27_5Fin.not_sameOut (h6.1 h7).2 ((sameOut_iff ha hb hs ht).2 h1)
  · exact N29_1.crossing_window h hin ⟨hp, f, hf, hsw⟩

theorem Germ.tendsto_left (h : Germ y y' t t') {p : ℂ → Prop} (hp : ∃ᶠ r in 𝓝[<] t, p (y r)) :
    ∃ᶠ r in 𝓝[<] t', p (y' r) := by
  obtain ⟨ε, hε, σ, h0, hσ⟩ := h
  have hJ : Icc (t - ε) (t + ε) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hc : Tendsto σ (𝓝[<] t) (𝓝[<] t') := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hσ.cont.continuousAt hJ
      rw [ContinuousAt, h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds hJ, self_mem_nhdsWithin] with r h1 h2
      rw [mem_Iio, ← h0]
      exact hσ.mono h1 ⟨by linarith, by linarith⟩ h2
  refine hc.frequently (hp.mp ?_)
  filter_upwards [nhdsWithin_le_nhds hJ] with r h1 h2
  rwa [hσ.pos r h1]

theorem Germ.tendsto_right (h : Germ y y' t t') {p : ℂ → Prop} (hp : ∃ᶠ r in 𝓝[>] t, p (y r)) :
    ∃ᶠ r in 𝓝[>] t', p (y' r) := by
  obtain ⟨ε, hε, σ, h0, hσ⟩ := h
  have hJ : Icc (t - ε) (t + ε) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hc : Tendsto σ (𝓝[>] t) (𝓝[>] t') := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hσ.cont.continuousAt hJ
      rw [ContinuousAt, h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds hJ, self_mem_nhdsWithin] with r h1 h2
      rw [mem_Ioi, ← h0]
      exact hσ.mono ⟨by linarith, by linarith⟩ h1 h2
  refine hc.frequently (hp.mp ?_)
  filter_upwards [nhdsWithin_le_nhds hJ] with r h1 h2
  rwa [hσ.pos r h1]

theorem switched_germ {f : Flattening} (h : Germ y y' t t') (hf : f.switched e (pass y) t) :
    f.switched e (pass y') t' :=
  ⟨Germ.tendsto_left h (p := fun w => 0 < -e.sign * (f.F w).im) hf.1,
    Germ.tendsto_right h (p := fun w => 0 < -e.opp.sign * (f.F w).im) hf.2⟩

theorem Germ.symm (h : Germ x y s t) : Germ y x t s := by
  obtain ⟨u, hu, σ, h1, hσ⟩ := h.co.symm
  obtain ⟨u', hu', τ, h2, hτ⟩ := h.co_neg.symm
  have hu : t < u := hu
  have hu' : -t < u' := hu'
  have hτ' : Fol y x (-u') t fun r => -τ (-r) := by
    have h3 := fol_neg hτ
    have en : ∀ v : ℝ → ℂ, neg (neg v) = v := fun v => by funext r; simp [neg]
    rwa [en, en, neg_neg] at h3
  have hgl := N28_4Fin.Fol.glue hτ' hσ (by linarith) hu.le (by rw [h1, h2, neg_neg])
  refine ⟨min (u - t) (u' + t), lt_min (by linarith) (by linarith), _, ?_,
    hgl.mono' (by linarith [min_le_right (u - t) (u' + t)])
      (by linarith [min_le_left (u - t) (u' + t)])⟩
  simp [h2]

/-- The rule is a property of the two germs. -/
theorem NR.germ (hx : Germ x x' s s') (hy : Germ y y' t t') (h : NR k D x' y' s' t') :
    NR k D x y s t := by
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun e f hf hsw => ?_⟩
  · exact h.out ((hx.co.symm.trans h1).trans hy.co)
  · exact h.rev ((hx.co.symm.trans h1).trans hy.co_neg)
  · exact h.dir e f ((Germ.symm hx).straight hf) (switched_germ hy hsw)

end IGBlueprint.Lib.N29_11Fin
