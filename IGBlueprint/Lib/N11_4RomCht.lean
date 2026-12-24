import IGBlueprint.Lib.N11_4RomFar
import IGBlueprint.Lib.N11_4RomTrl
import IGBlueprint.Lib.N11_4RgaZp
import IGBlueprint.Lib.N10_4FinChart

/-!
# Node 11.4, the room lemma for a chart between two banks

`Reads`: the two halves of the line in the chart, in the frame of the tube `S` of nominal level `n`. The side `s` is not beyond
`n + 3/2` up to `z s`, beyond `n + 5/8` from `y s ≤ z s` on, in the closed set `Lo s` up to `y s` and in `Hi s` from `z s` on.
(A bank in a tube has `y s = z s`, the first visit beyond `n + 5/4`; a wall is monotone and has `y s < z s`.)

`chart_room`: a lane up to a point beyond `n + 7/4`, such readings with `Hi s` and `Lo s'` apart for the two different
sides, and the clause `stay` for `S` give `Tube.room`, with one `δ` for all charts, for every `L ≥ 64`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.R11w.Rom

open IGBlueprint.Lib
open IGBlueprint.Lib.N10_7Fin (Zp)

theorem zp_turn (e : End) {Φ : SphereMap} (h : Zp Φ) : Zp (e.turn ∘ Φ) := by
  cases e
  · exact h
  · exact N10_4Fin.zp_comp N9_3Fin.cht_exchange h

structure Reads (e : End) (L n : ℝ) (Hi Lo : Side → Set Sph) (d : ChordData) (r : Side → ℝ) (y z : Side → ℝ) : Prop where
  pos : ∀ s, 0 < y s ∧ y s ≤ z s
  below : ∀ s x, 0 ≤ x → x < z s → high (-((n + 3 / 2) * L)) (e.turn (d.f (realPt (s.sign * x))))
  above : ∀ s x, y s < x → d.f (realPt (s.sign * x)) ∈ e.near ((n + 5 / 8) * L)
  low : ∀ s x, 0 ≤ x → x < y s → d.f (realPt (s.sign * x)) ∈ Lo s
  high : ∀ s x, z s < x → d.f (realPt (s.sign * x)) ∈ Hi s
  marks : ∀ s x, y s < x → d.w.cum s x = r s

/-- A patch which meets the levels beyond `(n + 1/2) L` is followed only by patches beyond `n L`. -/
def Stay (e : End) (L n : ℝ) (S : Tube) : Prop :=
  ∀ k l, k ≤ l → l + 1 < S.n → (S.patch k ∩ e.near ((n + 1 / 2) * L)).Nonempty → S.patch l ⊆ e.near (n * L)

theorem exp_small {L : ℝ} (hL : 64 ≤ L) : Real.exp (-(L / 16)) ≤ 1 / 16 := by
  have h1 : Real.exp (-(L / 16)) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
  refine h1.trans ?_
  have h2 : Real.exp (-4) = (Real.exp 1 ^ 4)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
  rw [h2, one_div]
  refine inv_anti₀ (by norm_num) ?_
  have h3 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  calc (16:ℝ) = 2 ^ 4 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) h3 4

/-- **Room in a chart between two banks.** -/
theorem chart_room {e : End} {L n : ℝ} (hL : 64 ≤ L) {S : Tube} (hS : e.near (n * L) ⊆ S.patch (S.n - 1)) (hst : Stay e L n S)
    {Hi Lo : Side → Set Sph} (hHi : ∀ s, IsClosed (Hi s)) (hLo : ∀ s, IsClosed (Lo s))
    (hd : ∀ s : Side, Disjoint (Hi s) (Lo s.opp)) {η K : ℝ} (hη : 0 < η) (hK : 0 < K) :
    ∃ δ > 0, ∀ (d : ChordData) (r : Side → ℝ) (γ : ℝ → ℂ) (al : ℕ → ℝ) (y z : Side → ℝ), d.good →
      Lane₀ S d η K γ al → Reads e L n Hi Lo d r y z → d.f (pt (γ 1)) ∈ e.near ((n + 7 / 4) * L) →
      d.f pole ∈ e.near (n * L) → S.room d r δ := by
  choose Cs hCs1 hCs using fun s => sep_ratio (hHi s) (hLo s.opp) (hd s)
  set C := max (Cs .left) (Cs .right) with hC
  have hCsle : ∀ s, Cs s ≤ C := fun s => by cases s; exacts [le_max_left _ _, le_max_right _ _]
  have hC1 : 1 ≤ C := (hCs1 .left).trans (hCsle _)
  set η' := η / 8 with hη'
  obtain ⟨δ, hδ, hroom⟩ := room_of_lane (η := η') (K := K) (C := 16 * C) (by positivity) hK (by positivity)
  refine ⟨δ, hδ, fun d r γ al y z hgood h hR htip hgoal => ?_⟩
  have hzp := N11_4Rga.zp_of_good hgood
  have hzt := zp_turn e hzp
  have hg := exp_small hL
  have hL0 : 0 < L := by linarith
  set ζ := γ 1 with hζ
  have hζim : 0 < ζ.im := h.up 1 ⟨one_pos, le_rfl⟩
  have hb0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun e => by rw [e] at hζim; simp at hζim
  have hz0 : ∀ s, 0 < z s := fun s => (hR.pos s).1.trans_le (hR.pos s).2
  have hr : ∀ s : Side, y s.opp ≤ C * z s := fun s =>
    (hCs s d.f hzp s (y s.opp) (z s) (hz0 s) (fun x hx _ => hR.high s x hx)
      (fun x hx hxy => hR.low s.opp x ((hz0 s).trans hx).le hxy)).trans (mul_le_mul_of_nonneg_right (hCsle s) (hz0 s).le)
  have h01 : (n + 1 / 2) * L + 2 * (L / 16) ≤ (n + 5 / 8) * L := by linarith
  have h23 : (n + 3 / 2) * L + 2 * (L / 16) ≤ (n + 7 / 4) * L := by linarith
  have hcore : ∀ w : ℂ, 0 < w.im → (16 * C * ‖ζ‖ ≤ ‖w‖ ∨ ∃ t : ℝ, 1 ≤ t ∧ ‖w - t * ζ‖ ≤ (t * ζ : ℂ).im / 8) →
      d.f (pt w) ∈ e.near ((n + 1 / 2) * L) := fun w hw h1 =>
    core hzt hg h01 h23 hR.pos hR.below hR.above hC1 hr hζim htip hw h1
  have hy := (core_y hzt hg h23 hR.pos hR.below hC1 hr hζim htip).2
  have m1 : e.near ((n + 1 / 2) * L) ⊆ e.near (n * L) := N10_9Fin.near_mono (by linarith)
  have m2 : e.near ((n + 5 / 8) * L) ⊆ e.near (n * L) := N10_9Fin.near_mono (by linarith)
  have hcone : ∀ t : ℝ, 1 ≤ t → ∀ w : ℂ, ‖w - t * ζ‖ ≤ η' * ‖ζ‖ → ‖w - t * ζ‖ ≤ (t * ζ : ℂ).im / 8 := fun t ht w hw => by
    refine hw.trans ?_
    rw [im_ofReal_mul, hη']
    have := h.cone
    nlinarith
  have hrayt : ∀ t : ℝ, 1 ≤ t → ∀ w : ℂ, ‖w - t * ζ‖ ≤ η' * ‖ζ‖ → d.f (pt w) ∈ e.near ((n + 1 / 2) * L) := fun t ht w hw => by
    have h1 := hcone t ht w hw
    have h2 : 0 < (t * ζ : ℂ).im := by rw [im_ofReal_mul]; exact mul_pos (by linarith) hζim
    exact hcore w (ang_near h2 h1 (a := 0) (b := 0) (by simp)).1 (Or.inr ⟨t, ht, h1⟩)
  have hη'' : η' * ‖ζ‖ ≤ η * ‖ζ‖ := mul_le_mul_of_nonneg_right (by rw [hη']; linarith) hb0.le
  refine hroom S d r γ al ⟨⟨h.two, h.cont, h.inj, h.zero, h.up, h.first, h.last, h.mono,
    fun i hi u hu w hw hd => h.patch i hi u hu w hw (hd.trans hη''), h.bound, hη''.trans h.cone,
    fun s x hx hlt => h.near s x hx (hlt.trans_le hη'')⟩, ?_⟩ ⟨hS hgoal, ?_, fun t ht w _ hw => hS (m1 (hrayt t ht w hw)), ?_⟩
  · -- after a visit to the ray
    intro u hu t ht hut v hv w hw hd
    have h2n := h.two
    have huv : u ≤ v := hv.1
    have hfind : ∀ v ∈ Icc (0:ℝ) 1, ∃ i < S.n - 1, v ∈ Icc (al i) (al (i + 1)) := by
      intro v hv
      have key : ∀ j ≤ S.n - 1, al j ≤ v ∨ ∃ i < S.n - 1, v ∈ Icc (al i) (al (i + 1)) := by
        intro j
        induction j with
        | zero => exact fun _ => Or.inl (by rw [h.first]; exact hv.1)
        | succ j ih =>
          intro hj
          rcases ih (by omega) with h1 | h1
          · rcases le_total (al (j + 1)) v with h2 | h2
            · exact Or.inl h2
            · exact Or.inr ⟨j, by omega, h1, h2⟩
          · exact Or.inr h1
      rcases key _ le_rfl with h1 | h1
      · rw [h.last] at h1
        have e1 : v = 1 := le_antisymm hv.2 h1
        refine ⟨S.n - 2, by omega, ?_⟩
        have e2 : S.n - 2 + 1 = S.n - 1 := by omega
        have := h.mono (S.n - 2) (by omega)
        rw [e2, h.last] at this ⊢
        exact ⟨by rw [e1]; exact this, hv.2⟩
      · exact h1
    obtain ⟨l, hl, hvl⟩ := hfind v ⟨hu.1.trans huv, hv.2⟩
    -- an earlier piece which contains `u`
    obtain ⟨k, hkl, hk, huk⟩ : ∃ k ≤ l, k < S.n - 1 ∧ u ∈ Icc (al k) (al (k + 1)) := by
      obtain ⟨k, hk, huk⟩ := hfind u hu
      rcases le_total k l with h1 | h1
      · exact ⟨k, h1, hk, huk⟩
      · refine ⟨l, le_rfl, hl, ?_, huv.trans hvl.2⟩
        have hm : ∀ m, l + m ≤ S.n - 1 → al l ≤ al (l + m) := by
          intro m
          induction m with
          | zero => exact fun _ => le_rfl
          | succ m ih => exact fun hm => (ih (by omega)).trans (h.mono (l + m) (by omega))
        have := hm (k - l) (by omega)
        rw [Nat.add_sub_cancel' h1] at this
        exact this.trans huk.1
    have hup : 0 ≤ (γ u).im := by
      rcases hu.1.eq_or_lt with h1 | h1
      · rw [← h1, h.zero]; simp
      · exact (h.up u ⟨h1, hu.2⟩).le
    have hP : (S.patch k ∩ e.near ((n + 1 / 2) * L)).Nonempty := by
      refine ⟨d.f (pt (γ u)), h.patch k hk u huk _ hup ?_, hrayt t ht _ ?_⟩
      · rw [sub_self, norm_zero]; positivity
      · rw [hut, sub_self, norm_zero]; positivity
    exact hS (hst k l hkl (by omega) hP (h.patch l hl v hvl w hw (hd.trans hη'')))
  · -- far away
    intro w hw hfar
    rcases hw.eq_or_lt with h0 | h0
    · have hw' : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [← h0])
      have hn : ‖w‖ = |w.re| := by rw [hw', Complex.norm_real, Real.norm_eq_abs, ofReal_re]
      rw [hn] at hfar
      have big : ∀ s, y s < |w.re| := fun s => by
        have := hy s
        have h3 : 0 < C * ‖ζ‖ := by positivity
        nlinarith
      rw [hw']
      rcases le_total 0 w.re with h1 | h1
      · have := hR.above .right |w.re| (big _)
        rw [abs_of_nonneg h1] at this
        have h5 : d.f (realPt w.re) ∈ e.near ((n + 5 / 8) * L) := by simpa [Side.sign] using this
        exact hS (m2 h5)
      · have := hR.above .left |w.re| (big _)
        rw [abs_of_nonpos h1] at this
        have h5 : d.f (realPt w.re) ∈ e.near ((n + 5 / 8) * L) := by simpa [Side.sign] using this
        exact hS (m2 h5)
    · exact hS (m1 (hcore w h0 (Or.inl hfar)))
  · intro s x hx
    refine hR.marks s x ?_
    have := hy s
    have h3 : 0 < C * ‖ζ‖ := by positivity
    have h4 : 16 * C * ‖ζ‖ ≤ x := hx
    nlinarith

end IGBlueprint.R11w.Rom
