import IGBlueprint.Lib.N72_0FinRnd

/-!
# Node 72.0: sets which are the same near `-∞`

`Same A B`: the two sets have the same points with small real part. `on_same`: if a line lies near `-∞` on a simple line then the two are the
same near `-∞`. `Same.image`: `Same` passes through a chart of the past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_0Fin.Loc

open IGBlueprint IGBlueprint.Lib

/-- The same points near `-∞`. -/
def Same (A B : Set ℂ) : Prop := ∃ R : ℝ, ∀ v : ℂ, v.re < R → (v ∈ A ↔ v ∈ B)

variable {A B C : Set ℂ} {E : ℂ → ℂ} {L L' : ℝ → ℂ} {T T' : ℝ}

theorem Same.refl (A : Set ℂ) : Same A A := ⟨0, fun _ _ => Iff.rfl⟩
theorem Same.symm (h : Same A B) : Same B A := let ⟨R, hR⟩ := h; ⟨R, fun v hv => (hR v hv).symm⟩
theorem Same.trans (h : Same A B) (h' : Same B C) : Same A C := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨R', hR'⟩ := h'
  exact ⟨min R R', fun v hv => (hR v (hv.trans_le (min_le_left _ _))).trans (hR' v (hv.trans_le (min_le_right _ _)))⟩

/-- A simple line from `-∞`. -/
structure Lin (L : ℝ → ℂ) (T : ℝ) : Prop where
  cont : ContinuousOn L (Iic T)
  inj : InjOn L (Iic T)
  low : Tendsto (Complex.re ∘ L) atBot atBot

/-- Cutting a line does not change it near `-∞`. -/
theorem Lin.cut (h : Lin L T) {S : ℝ} (hS : S ≤ T) : Same (L '' Iic S) (L '' Iic T) := by
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn (Complex.continuous_re.comp_continuousOn (h.cont.mono (Icc_subset_Iic_self (a := S))))).bddBelow
  refine ⟨R, fun v hv => ⟨fun ⟨s, hs, e⟩ => ⟨s, le_trans hs hS, e⟩, ?_⟩⟩
  rintro ⟨s, hs, rfl⟩
  refine ⟨s, ?_, rfl⟩
  by_contra h1
  exact absurd (hR ⟨s, ⟨(not_le.1 h1).le, hs⟩, rfl⟩) (not_le.2 hv)

/-- A line which lies on another line near `-∞` is this line near `-∞`. -/
theorem lin_same (h : Lin L T) (h' : Lin L' T') {t₀ : ℝ} (h0 : t₀ ≤ T') (hs : ∀ t ≤ t₀, ∃ s ≤ T, L' t = L s) : Same (L' '' Iic T') (L '' Iic T) := by
  choose! σ hσT hσ using hs
  -- the time on the second line is continuous
  have hσc : ContinuousOn σ (Iic t₀) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hK : IsClosed (L '' (Iic T \ Metric.ball (σ t) ε)) := by
      refine isClosed_of_closure_subset fun z hz => ?_
      obtain ⟨a, ha⟩ := eventually_atBot.1 (h.low.eventually (eventually_lt_atBot (z.re - 1)))
      have h1 : z ∈ closure (L '' (Icc a T \ Metric.ball (σ t) ε)) := by
        rw [Metric.mem_closure_iff] at hz ⊢
        intro δ hδ
        obtain ⟨w, ⟨s, hs, rfl⟩, hw⟩ := hz (min δ 1) (lt_min hδ one_pos)
        refine ⟨L s, ⟨s, ⟨⟨?_, hs.1⟩, hs.2⟩, rfl⟩, hw.trans_le (min_le_left _ _)⟩
        by_contra h2
        have h3 : (L s).re < z.re - 1 := ha s (not_le.1 h2).le
        have h4 := Complex.abs_re_le_norm (z - L s)
        rw [← dist_eq_norm, Complex.sub_re] at h4
        have h5 := hw.trans_le (min_le_right _ _)
        linarith [le_abs_self (z.re - (L s).re)]
      have h2 : IsClosed (L '' (Icc a T \ Metric.ball (σ t) ε)) :=
        ((isCompact_Icc.diff Metric.isOpen_ball).image_of_continuousOn (h.cont.mono fun s hs => hs.1.2)).isClosed
      rw [h2.closure_eq] at h1
      have h3 : Icc a T \ Metric.ball (σ t) ε ⊆ Iic T \ Metric.ball (σ t) ε := fun s hs => ⟨hs.1.2, hs.2⟩
      exact image_mono h3 h1
    have h1 : L' t ∉ L '' (Iic T \ Metric.ball (σ t) ε) := by
      rintro ⟨s, hs, e⟩
      rw [hσ t ht] at e
      have := h.inj hs.1 (hσT t ht) e
      exact hs.2 (by rw [this]; exact Metric.mem_ball_self hε)
    have h2 : ContinuousWithinAt L' (Iic t₀) t := (h'.cont t (le_trans ht h0)).mono (Iic_subset_Iic.2 h0)
    obtain ⟨δ, hδ, h3⟩ := Metric.mem_nhdsWithin_iff.1 (h2 (hK.isOpen_compl.mem_nhds h1))
    refine ⟨δ, hδ, fun u hu hut => ?_⟩
    by_contra h4
    have h5 : u ∈ Metric.ball t δ ∩ Iic t₀ := ⟨hut, hu⟩
    exact h3 h5 ⟨σ u, ⟨hσT u hu, h4⟩, (hσ u hu).symm⟩
  have hσb : ∀ S : ℝ, ∃ t ≤ t₀, σ t < S := by
    intro S
    obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn (Complex.continuous_re.comp_continuousOn (h.cont.mono (Icc_subset_Iic_self (a := S))))).bddBelow
    obtain ⟨t, ht, ht0⟩ := ((h'.low.eventually (eventually_lt_atBot R)).and (eventually_le_atBot t₀)).exists
    refine ⟨t, ht0, ?_⟩
    by_contra h1
    have h2 : (L' t).re < R := ht
    rw [hσ t ht0] at h2
    exact absurd (hR ⟨σ t, ⟨not_lt.1 h1, hσT t ht0⟩, rfl⟩) (not_le.2 h2)
  have hcov : ∀ s ≤ σ t₀, ∃ t ≤ t₀, σ t = s := by
    intro s hs
    obtain ⟨t, ht, hts⟩ := hσb s
    have h1 := intermediate_value_Icc ht (hσc.mono Icc_subset_Iic_self)
    obtain ⟨u, hu, e⟩ := h1 ⟨hts.le, hs⟩
    exact ⟨u, hu.2, e⟩
  refine (h'.cut h0).symm.trans ((?_ : Same _ (L '' Iic (σ t₀))).trans (h.cut (hσT t₀ le_rfl)))
  obtain ⟨R, hR⟩ := h.cut (hσT t₀ le_rfl)
  refine ⟨R, fun v hv => ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht, rfl⟩
    exact (hR _ hv).2 ⟨σ t, hσT t ht, (hσ t ht).symm⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨t, ht, e⟩ := hcov s hs
    exact ⟨t, ht, by rw [hσ t ht, e]⟩

/-- A map of logarithms which can be inverted. -/
structure Li (E : ℂ → ℂ) : Prop extends Lm E where
  inj : InjOn E {v | v.re < 0}
  up : ∀ R : ℝ, ∃ R' : ℝ, ∀ v : ℂ, v.re < 0 → (E v).re < R' → v.re < R

theorem Same.image (hE : Li E) (h : Same A B) (hA : ∀ v ∈ A, v.re < 0) (hB : ∀ v ∈ B, v.re < 0) : Same (E '' A) (E '' B) := by
  obtain ⟨R, hR⟩ := h
  obtain ⟨R', hR'⟩ := hE.up R
  refine ⟨R', fun v hv => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, (hR w (hR' w (hA w hw) hv)).1 hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, (hR w (hR' w (hB w hw) hv)).2 hw, rfl⟩

theorem on_same (hE : Li E) (h : Lin L T) (hn : ∀ s ≤ T, (L s).re < 0) (h' : Lin L' T') (hO : On E L L' T T') :
    Same (L' '' Iic T') (E '' (L '' Iic T)) := by
  obtain ⟨t₀, h0, h1⟩ := hO
  obtain ⟨c1, c2⟩ := line_map hE.toLm h.cont h.low hn
  have h2 : Lin (fun s => E (L s)) T := ⟨c1, fun s hs t ht e => h.inj hs ht (hE.inj (hn s hs) (hn t ht) e), c2⟩
  rw [image_image]
  exact lin_same h2 h' h0 h1

theorem Ln.lin {p : Seed} {V : Window} {e : PlaneRay} (h : Ln p V e) : Lin e.tipLog (e.exitTime V) := ⟨h.cont, h.inj, h.low⟩

theorem Dat.Good.li {d : Dat} {U : Window} (h : d.Good U) (hU : Metric.ball (0 : ℂ) 1 ⊆ points U) : Li d.E := by
  have hexp : ∀ v : ℂ, v.re < 0 → Complex.exp v ∈ points U := fun v hv => hU (by
    rw [mem_ball_zero_iff, Complex.norm_exp]; exact (Real.exp_lt_exp.2 hv).trans_eq Real.exp_zero)
  have hE : ∀ v : ℂ, v.re < 0 → Complex.exp (d.E v) = d.f (Complex.exp v) := fun v hv => by
    show Complex.exp (v + d.ℓ (Complex.exp v)) = _
    rw [Complex.exp_add]; exact h.tw.exp _ (hexp v hv)
  refine ⟨h.lm hU, fun v hv w hw e => ?_, fun R => ?_⟩
  · have h1 : Complex.exp v = Complex.exp w := h.ch.bij.injOn (hexp v hv) (hexp w hw) (by rw [← hE v hv, ← hE w hw, e])
    have h2 : v + d.ℓ (Complex.exp v) = w + d.ℓ (Complex.exp w) := e
    rw [h1] at h2
    exact add_right_cancel h2
  · have hg : ContinuousAt d.g 0 := (h.ch.gd.continuousOn 0 h.ch.zV).continuousAt (h.ch.oV.mem_nhds h.ch.zV)
    have hg0 : d.g 0 = 0 := by
      have := h.ch.inv.1 h.ch.zU
      rwa [h.ch.f0] at this
    obtain ⟨δ, hδ, h1⟩ := Metric.continuousAt_iff.1 hg (Real.exp R) (Real.exp_pos R)
    refine ⟨Real.log δ, fun v hv h2 => ?_⟩
    have h3 : ‖d.f (Complex.exp v)‖ < δ := by
      rw [← hE v hv, Complex.norm_exp]
      exact (Real.exp_lt_exp.2 h2).trans_eq (Real.exp_log hδ)
    have h4 := h1 (x := d.f (Complex.exp v)) (by rwa [dist_zero_right])
    rw [hg0, dist_zero_right, h.ch.inv.1 (hexp v hv), Complex.norm_exp] at h4
    exact Real.exp_lt_exp.1 h4

end IGBlueprint.Lib.N72_0Fin.Loc
