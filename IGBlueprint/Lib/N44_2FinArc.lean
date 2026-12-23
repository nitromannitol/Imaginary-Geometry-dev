import IGBlueprint.Lib.N44_2FinIdt
import IGBlueprint.Lib.N44_2FinOdr
import IGBlueprint.Lib.N44_2FinVlr

/-!
# Node 44.2, step `EdgeStep`: the value on a first arc in the chart of the target

`arc_lim`: where the chart of the unswallowed part runs on the first arc of an earlier seed, the mean of this arc has the value of the colour. The
anchor of `ArcVal` is a point of the line far away, where the chart is near the target.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.N33_1FinBd (turnAt)

variable {X : HalfPath} {t : ℝ≥0} {e : ℝ}

/-- The turn of the chart far away. -/
theorem Th_far (ha : X.valid) (he : e ≠ 0) (s : Side) {v r : ℝ} (hv : (s.opp).sign * X.edge s.opp t < s.opp.sign * v) (hn : Fi X t v ≠ -e)
    (hr : Fe X t e v = r) (hs : 0 < s.opp.sign * (e - r)) :
    Tendsto (Th X t e) (𝓝[H] (v : ℂ)) (𝓝 (s.select (2 * sg e) (-(2 * sg (-e))))) := by
  obtain ⟨x, -, hx, -⟩ := Fi_out ha hv
  have hxe : x ≠ -e := fun h => hn (by rw [hx, h]; push_cast; rfl)
  have h1 : Tendsto (Fi X t) (𝓝[H] (v : ℂ)) (𝓝[H] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨by rw [← hx]; exact Fi_lim ha t v, by filter_upwards [self_mem_nhdsWithin] with w hw using (Fi_H ha hw).1⟩
  have h2 := ((targ_lim hxe).comp h1).add (al_free ha hv).neg
  have h3 : r = e * x / (e + x) := by
    have h4 := (Fe_val ha (y := (v : ℂ)) (by simp) hn).2
    rw [hr, hx, psi_real hxe] at h4
    exact_mod_cast h4
  have h0 : e + x ≠ 0 := fun h => hxe (by linarith)
  have h5 : e - r = e ^ 2 / (e + x) := by rw [h3]; field_simp; ring
  have h6 : 0 < e ^ 2 := by positivity
  have h7 : -turnAt e x + -0 = s.select (2 * sg e) (-(2 * sg (-e))) := by
    rw [h5] at hs
    unfold turnAt sg
    cases s
    · have h8 : 0 < e + x := by
        have : 0 < e ^ 2 / (e + x) := by simpa [Side.opp, Side.sign] using hs
        by_contra hn
        exact absurd this (not_lt.2 (div_nonpos_of_nonneg_of_nonpos h6.le (not_lt.1 hn)))
      have h9 : ¬ x + e < 0 := by linarith
      simp only [h9, Side.select, ite_true, ite_false]; ring
    · have h8 : e + x < 0 := by
        have : e ^ 2 / (e + x) < 0 := by simpa [Side.opp, Side.sign] using hs
        by_contra hn
        exact absurd this (not_lt.2 (div_nonneg h6.le (not_lt.1 hn)))
      have h9 : x + e < 0 := by linarith
      have h10 : (Side.right = Side.left) = False := by simp
      simp only [h9, Side.select, h10, ite_true, ite_false]
      rcases lt_or_gt_of_ne he with h | h
      · have h11 : ¬ -e < 0 := by linarith
        simp only [h, h11, ite_true, ite_false]; ring
      · have h11 : ¬ e < 0 := by linarith
        have h12 : -e < 0 := by linarith
        simp only [h11, h12, ite_true, ite_false]; ring
  rw [h7] at h2
  exact h2

variable {K : ℝ} {z : ℂ} {L R c : Curve} {p p' : ℝ} {T : HField}

/-- **The value on the first arc.** -/
theorem arc_lim (ha : X.valid) (he : e ≠ 0) (hp : L.finish = realPt p) (hp' : R.finish = realPt p') (hout : e < p ∨ p' < e)
    (hL : realPt e ∉ L.trace) (hR : realPt e ∉ R.trace) (hsub : Ve X t e ⊆ off2 L R) {s : Side} {u : ℝ}
    (hu : ∀ᶠ y : ℝ in 𝓝 u, Fi X t y ≠ -e ∧ pt (Fe X t e y) ∈ c.trace ∧ pt (Fe X t e y) ∈ half) (hb : Fe X t e u ≠ z) (hA : ArcVal K s z L R c T) :
    Tendsto (word (Fe X t e) (Th X t e) (chi K) T) (𝓝[H] (u : ℂ)) (𝓝 (s.select (-lam K) (lam K))) := by
  have hconf := Fe_conf (X := X) (t := t) ha he
  -- the target is away from the arms and from the origin
  have hcl : IsClosed (L.finiteTrace ∪ R.finiteTrace ∪ {0}) := ((ChartChoice.isClosed_finiteTrace L).union (ChartChoice.isClosed_finiteTrace R)).union isClosed_singleton
  have hem : (e : ℂ) ∈ (L.finiteTrace ∪ R.finiteTrace ∪ {0})ᶜ := by
    rintro ((h | h) | h)
    · exact hL h
    · exact hR h
    · exact he (Complex.ofReal_eq_zero.1 h)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hem
  have hin : ∀ r : ℝ, |r - e| < ρ → (r : ℂ) ∉ L.finiteTrace ∧ (r : ℂ) ∉ R.finiteTrace ∧ r ≠ 0 := fun r hr => by
    have h1 : (r : ℂ) ∈ (L.finiteTrace ∪ R.finiteTrace ∪ {0})ᶜ := hball (by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]; exact hr)
    exact ⟨fun h => h1 (.inl (.inl h)), fun h => h1 (.inl (.inr h)), fun h => h1 (.inr (by rw [h]; simp))⟩
  -- the anchor
  have key : ∃ v : ℝ, s.select (u < v) (v < u) ∧ s.opp.sign * X.edge s.opp t < s.opp.sign * v ∧
      ∀ᶠ y : ℝ in 𝓝 v, Fi X t y ≠ -e ∧ ∃ r : ℝ, Fe X t e y = r ∧ |r - e| < ρ ∧ 0 < s.opp.sign * (e - r) := by
    cases s
    · obtain ⟨T₀, h0⟩ := eventually_atTop.1 (far_right (X := X) (t := t) ha he hρ)
      refine ⟨max (max T₀ u) (X.edge .right t) + 1, ?_, ?_, ?_⟩
      · show u < _
        linarith [le_max_left (max T₀ u) (X.edge .right t), le_max_right T₀ u]
      · show (1:ℝ) * X.edge .right t < 1 * _
        linarith [le_max_right (max T₀ u) (X.edge .right t)]
      · filter_upwards [lt_mem_nhds (show max (max T₀ u) (X.edge .right t) < max (max T₀ u) (X.edge .right t) + 1 by linarith)] with y hy
        obtain ⟨h1, r, h2, h3, h4⟩ := h0 y (by linarith [le_max_left (max T₀ u) (X.edge .right t), le_max_left T₀ u])
        exact ⟨h1, r, h2, by rw [abs_lt]; constructor <;> linarith, by show 0 < (1:ℝ) * _; linarith⟩
    · obtain ⟨T₀, h0⟩ := eventually_atBot.1 (far_left (X := X) (t := t) ha he hρ)
      refine ⟨min (min T₀ u) (X.edge .left t) - 1, ?_, ?_, ?_⟩
      · show _ < u
        linarith [min_le_left (min T₀ u) (X.edge .left t), min_le_right T₀ u]
      · show (-1:ℝ) * X.edge .left t < -1 * _
        linarith [min_le_right (min T₀ u) (X.edge .left t)]
      · filter_upwards [gt_mem_nhds (show min (min T₀ u) (X.edge .left t) - 1 < min (min T₀ u) (X.edge .left t) by linarith)] with y hy
        obtain ⟨h1, r, h2, h3, h4⟩ := h0 y (by linarith [min_le_left (min T₀ u) (X.edge .left t), min_le_left T₀ u])
        exact ⟨h1, r, h2, by rw [abs_lt]; constructor <;> linarith, by show 0 < (-1:ℝ) * _; linarith⟩
  obtain ⟨v, hv1, hv2, hv3⟩ := key
  obtain ⟨hn, r, hr, hr1, hr2⟩ := hv3.self_of_nhds
  obtain ⟨r1, r2, r3⟩ := hin r hr1
  obtain ⟨u1, u2, u3⟩ := hu.self_of_nhds
  have hsg : sg r = sg e ∧ sg (-r) = sg (-e) := by
    have h1 : ∀ x : ℝ, |x - e| < ρ → x ≠ 0 := fun x hx => (hin x hx).2.2
    have h2 : (r < 0 ↔ e < 0) := by
      by_contra hne
      have h3 : (r < 0 ∧ 0 ≤ e) ∨ (0 ≤ r ∧ e < 0) := by
        rcases lt_or_ge r 0 with a | a <;> rcases lt_or_ge e 0 with b | b
        · exact absurd (iff_of_true a b) hne
        · exact .inl ⟨a, b⟩
        · exact .inr ⟨a, b⟩
        · exact absurd (iff_of_false (not_lt.2 a) (not_lt.2 b)) hne
      refine h1 0 ?_ rfl
      rw [abs_lt] at hr1 ⊢
      rcases h3 with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith [hr1.1, hr1.2]
    have h3 : (-r < 0 ↔ -e < 0) := by
      have a1 := h2
      constructor <;> intro h4
      · rcases lt_or_gt_of_ne he with h5 | h5
        · linarith [a1.2 h5]
        · linarith
      · rcases lt_or_gt_of_ne r3 with h5 | h5
        · linarith [a1.1 h5]
        · linarith
    unfold sg; simp only [h2, h3]; exact ⟨trivial, trivial⟩
  have hTh := Th_far ha he s hv2 hn hr hr2
  rw [← hsg.1, ← hsg.2] at hTh
  have hval : ∀ q : Curve, ∀ x : ℝ, q.finish = realPt x → (x : ℂ) ∈ q.finiteTrace := fun q x h => ⟨1, ⟨zero_le_one, le_rfl⟩, h⟩
  have hout' : r < p ∨ p' < r := by
    have hnp : ¬ |p - e| < ρ := fun h => (hin p h).1 (hval L p hp)
    have hnp' : ¬ |p' - e| < ρ := fun h => (hin p' h).2.1 (hval R p' hp')
    rw [abs_lt] at hr1 hnp hnp'
    rcases hout with h | h
    · left; by_contra h2; exact hnp ⟨by linarith, by linarith [hr1.2]⟩
    · right; by_contra h2; exact hnp' ⟨by linarith [hr1.1], by linarith⟩
  refine hA (Fe X t e) (Th X t e) u v r p p' (Fe X t e u) hp hp' ⟨hconf.1, hconf.2.injOn, fun w hw => hsub (hconf.2.mapsTo hw), ?_,
    Fe_lim ha u1, u2, N6_6.mem_of_pt_mem_half u3⟩ ⟨?_, by rw [← hr]; exact Fe_lim ha hn, r1, r2⟩ hv1 hb hout' (Th_lift ha he) hTh
  · filter_upwards [hu] with y ⟨y1, y2, y3⟩
    exact ⟨_, y2, N6_6.mem_of_pt_mem_half y3, Fe_lim ha y1⟩
  · filter_upwards [hv3] with y ⟨y1, x, y2, y3, y4⟩
    obtain ⟨x1, x2, x3⟩ := hin x y3
    exact ⟨x, x3, x1, x2, by rw [← y2]; exact Fe_lim ha y1⟩

/-- Near such a point the chart is a bank chart off the arc. -/
theorem arc_bank (ha : X.valid) (he : e ≠ 0) (hsub : Ve X t e ⊆ off c) {u : ℝ} (hu : ∀ᶠ y : ℝ in 𝓝 u, Fi X t y ≠ -e ∧ pt (Fe X t e y) ∈ c.trace) :
    ∃ r, bankChart (off c) r fun w => Fe X t e (w + u) := by
  have hconf := Fe_conf (X := X) (t := t) ha he
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 hu
  have hsh : ∀ w ∈ halfDisk r, w + (u : ℂ) ∈ H := fun w hw => by
    show 0 < (w + (u : ℂ)).im
    have : 0 < w.im := hw.1
    simpa using this
  refine ⟨r, hr, ?_, fun x hx y hy h => ?_, fun w hw => hsub (hconf.2.mapsTo (hsh w hw)), fun x hx C hC hCc => ?_⟩
  · exact hconf.1.comp (by fun_prop) hsh
  · exact add_right_cancel (hconf.2.injOn (hsh x hx) (hsh y hy) h)
  · have h1 : x + u ∈ ball u r := by rw [mem_ball, Real.dist_eq]; simpa [abs_lt] using hx
    obtain ⟨h2, h3⟩ := hb h1
    have h4 : Fe X t e ((x + u : ℝ) : ℂ) ∉ C := fun h => (hC h).2 h3
    have h5 : Tendsto (fun w : ℂ => w + (u : ℂ)) (𝓝[halfDisk r] (x : ℂ)) (𝓝[H] ((x + u : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using hsh w hw⟩
      push_cast
      exact ((continuous_id.add continuous_const).tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
    exact ((Fe_lim ha h2).comp h5).eventually (hCc.isClosed.isOpen_compl.mem_nhds h4)

end IGBlueprint.Lib.N44_2Fin
