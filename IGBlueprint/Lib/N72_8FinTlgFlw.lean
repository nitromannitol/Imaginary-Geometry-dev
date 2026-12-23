import IGBlueprint.Lib.N65_1FinSam
import IGBlueprint.Lib.N7_4FinC
import IGBlueprint.Lib.N6_3FinKer
import IGBlueprint.Lib.N62_8FinStDet
import IGBlueprint.Lib.N42_1FinCum

/-!
# Node 72.8, `Tsn.LocalGo`: reading the facts of the marked windows

`no_shift`: if both words have no weight at the root on one side, the shift between the two fields is zero.
`follow_pts`: the relation `Follow` on capacity times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_8Fin.Tlg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N63_6Fin (Sym Follow lft hd of_sym lft_cont hd_ball)

variable {w v : Word} {L θ L' θ' : ℂ → ℂ} {s : Side}

/-- A real chart goes to the root from one side, on that side. -/
theorem side_tends (S : Sym L θ) (s : Side) : Tendsto (fun u : ℝ => (L u).re) (𝓝[s.ray] 0) (𝓝[s.ray] 0) := by
  have Q := of_sym S
  have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
  have hz : (L ((0 : ℝ) : ℂ)).re = 0 := by rw [h0, S.zero]; rfl
  have hc : ContinuousAt L ((0 : ℝ) : ℂ) := (S.hol.differentiableAt (isOpen_ball.mem_nhds (by rw [h0]; exact mem_ball_self one_pos))).continuousAt
  have h1 : Tendsto (fun u : ℝ => (L u).re) (𝓝 0) (𝓝 0) := by
    have h2 : ContinuousAt (fun u : ℝ => (L u).re) 0 :=
      Complex.continuous_re.continuousAt.comp (ContinuousAt.comp (g := L) (f := fun u : ℝ => (u : ℂ)) hc Complex.continuous_ofReal.continuousAt)
    have := h2.tendsto
    rwa [hz] at this
  refine tendsto_nhdsWithin_iff.2 ⟨h1.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)] with u hu hu1
  have m0 : (0 : ℝ) ∈ {x : ℝ | |x| < 1} := by simp
  have m1 : u ∈ {x : ℝ | |x| < 1} := abs_lt.2 hu1
  have hu' : 0 < s.sign * u := hu
  show 0 < s.sign * (L u).re
  cases s <;> simp only [Side.sign] at hu' ⊢
  · have := Q.strictMono m1 m0 (by linarith)
    simp only [hz] at this; linarith
  · have := Q.strictMono m0 m1 (by linarith)
    simp only [hz] at this; linarith

/-- The heights next to the root on a side without weight at the root. -/
theorem near_heights (hw : w.ordered) (h : w.cum s 0 = 0) (k : ℝ) : ∀ᶠ x in 𝓝[s.ray] (0 : ℝ), x ∉ w.marks ∧ w.heights k x = s.sign * lam k := by
  have h1 : ∀ᶠ x in 𝓝[s.ray] (0 : ℝ), x ∉ w.marks := by
    have h2 : IsClosed (w.marks \ {0}) := ((N4_1.marks_finite w).subset sdiff_subset).isClosed
    filter_upwards [nhdsWithin_le_nhds (h2.isOpen_compl.mem_nhds (fun h => h.2 rfl)), self_mem_nhdsWithin] with x h3 h4 h5
    refine h3 ⟨h5, fun h6 => ?_⟩
    have h7 : (0 : ℝ) < s.sign * x := h4
    rw [show x = 0 from h6, mul_zero] at h7; exact lt_irrefl _ h7
  have h2 : Tendsto (fun x : ℝ => |x|) (𝓝[s.ray] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := s.ray)); rwa [abs_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with x hx
      refine (abs_pos (a := x)).2 fun h6 => ?_
      have h7 : (0 : ℝ) < s.sign * x := hx
      rw [h6, mul_zero] at h7; exact lt_irrefl _ h7
  filter_upwards [h1, self_mem_nhdsWithin, h2.eventually (N14_1.eventually_cum_zero w s)] with x a b c
  refine ⟨a, ?_⟩
  rw [heights_cum hw b a, c, h]; ring

theorem side_neBot (s : Side) : (𝓝[s.ray] (0 : ℝ)).NeBot := by
  have h1 : s.ray = if s = .left then Iio 0 else Ioi 0 := by
    cases s <;> ext x <;> simp [Side.ray, Side.sign]
  rw [h1]; split_ifs <;> infer_instance

/-- **No shift.** -/
theorem no_shift {k c : ℝ} (hw : w.ordered) (hv : v.ordered) (h1 : w.cum s 0 = 0) (h2 : v.cum s 0 = 0) (S : Sym L θ) (S' : Sym L' θ')
    (h : ∀ u ∈ Ioo (-1 : ℝ) 1, (L u).re ∉ w.marks → (L' u).re ∉ v.marks → w.heights k (L u).re = v.heights k (L' u).re + c) : c = 0 := by
  have := side_neBot s
  obtain ⟨u, ⟨a1, a2⟩, ⟨b1, b2⟩, hu⟩ := (((side_tends S s).eventually (near_heights hw h1 k)).and (((side_tends S' s).eventually (near_heights hv h2 k)).and
    (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)))).exists
  have := h u hu a1 b1
  rw [a2, b2] at this; linarith

variable {A B : Stage}

/-- **The second path carries the images of the points of the first.** -/
theorem follow_pts (hA : Reg w A) (lA : 0 < A.life) (hB : Reg v B) (lB : 0 < B.life) (hL : ContinuousOn L (ball 0 1)) (hL' : ContinuousOn L' (ball 0 1)) {r : ℝ} (hr : r < 1)
    (hF : Follow L L' A.path B.path r) {q₀ : ℝ≥0} (hq : (q₀ : ℝ≥0∞) < A.life) (hin : ∀ q ≤ q₀, ∃ u ∈ hd r, A.η q = L u) :
    ∃ Q : ℝ≥0, (Q : ℝ≥0∞) ≤ B.life ∧ ∀ q ≤ q₀, ∃ u ∈ hd r, A.η q = L u ∧ ∃ q' ≤ Q, B.η q' = L' u := by
  obtain ⟨τ, D, hτ⟩ := N62_8Fin.stage_clock hA lA 0
  obtain ⟨τ', D', hτ'⟩ := N62_8Fin.stage_clock hB lB 0
  obtain ⟨t, ht, et⟩ := D.surj q₀ hq
  have hsub : Icc 0 t ⊆ Ico (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.trans_lt ht.2⟩
  obtain ⟨d, d1, -, d3, t', ht', d4⟩ := hF t ⟨ht.1, ht.2.le⟩ (by
    rintro _ ⟨x, hx, rfl⟩
    rw [hτ x (hsub hx)]
    obtain ⟨u, hu, e⟩ := hin (τ x) (by rw [← et]; exact D.mono.monotoneOn (hsub hx) ht hx.2)
    exact ⟨u, hu, by rw [e]⟩)
  have e1 : lft L '' d.trace = A.path.run '' Icc 0 t := by
    rw [← (N7_4Fin.map_facts' (c := d) ((lft_cont hL hr).mono d1)).2.2, d3, N15_1.trace_part _ le_rfl ht.1 ht.2.le]
  have e2 : lft L' '' d.trace = B.path.run '' Icc 0 t' := by
    rw [← (N7_4Fin.map_facts' (c := d) ((lft_cont hL' hr).mono d1)).2.2, d4, N15_1.trace_part _ le_rfl ht'.1 ht'.2]
  obtain ⟨Q, hQ, key⟩ : ∃ Q : ℝ≥0, (Q : ℝ≥0∞) ≤ B.life ∧ ∀ z : ℂ, pt z ∈ B.path.run '' Icc 0 t' → ∃ q' ≤ Q, B.η q' = z := by
    have hfin : B.path.run 1 = B.endPoint := N6_3Fin.path_finish_eq hB.gen
    by_cases hlf : B.life = ⊤
    · have hx1 : ∀ x ∈ Icc 0 t', ∀ z : ℂ, B.path.run x = pt z → x ∈ Ico (0 : ℝ) 1 := fun x hx z e => ⟨hx.1, lt_of_le_of_ne (hx.2.trans ht'.2) fun h1 => by
        rw [h1, hfin, Stage.endPoint, if_pos hlf] at e
        exact OnePoint.infty_ne_coe _ e⟩
      rcases ht'.2.lt_or_eq with h1 | h1
      · refine ⟨τ' t', (D'.lt t' ⟨ht'.1, h1⟩).le, ?_⟩
        rintro z ⟨x, hx, e⟩
        have hx' := hx1 x hx z e
        rw [hτ' x hx'] at e
        exact ⟨τ' x, D'.mono.monotoneOn hx' ⟨ht'.1, h1⟩ hx.2, OnePoint.coe_injective e⟩
      · have h2 : B.path.run t' ∈ lft L' '' d.trace := by rw [e2]; exact ⟨t', ⟨ht'.1, le_rfl⟩, rfl⟩
        obtain ⟨p, -, e⟩ := h2
        exact absurd h1 (hx1 t' ⟨ht'.1, le_rfl⟩ _ e.symm).2.ne
    · refine ⟨B.life.toNNReal, (ENNReal.coe_toNNReal hlf).le, ?_⟩
      rintro z ⟨x, hx, e⟩
      rcases (hx.2.trans ht'.2).lt_or_eq with h1 | h1
      · rw [hτ' x ⟨hx.1, h1⟩] at e
        exact ⟨τ' x, (ENNReal.le_toNNReal_of_coe_le (D'.lt x ⟨hx.1, h1⟩).le hlf), OnePoint.coe_injective e⟩
      · rw [h1, hfin, Stage.endPoint, if_neg hlf] at e
        exact ⟨_, le_rfl, OnePoint.coe_injective e⟩
  refine ⟨Q, hQ, fun q hq' => ?_⟩
  obtain ⟨x, hx, ex⟩ := D.surj q ((ENNReal.coe_le_coe.2 hq').trans_lt hq)
  have hxt : x ∈ Icc 0 t := ⟨hx.1, (D.mono.le_iff_le hx ht).1 (by rw [ex, et]; exact hq')⟩
  have h1 : A.path.run x ∈ lft L '' d.trace := by rw [e1]; exact mem_image_of_mem _ hxt
  obtain ⟨p, hp, h2⟩ := h1
  obtain ⟨u, hu, rfl⟩ := d1 hp
  have h3 : lft L' (pt u) ∈ B.path.run '' Icc 0 t' := by rw [← e2]; exact mem_image_of_mem _ hp
  obtain ⟨q', h5, h6⟩ := key _ h3
  rw [hτ x hx, ex] at h2
  exact ⟨u, hu, (OnePoint.coe_injective h2).symm, q', h5, h6⟩

end IGBlueprint.Lib.N72_8Fin.Tlg
