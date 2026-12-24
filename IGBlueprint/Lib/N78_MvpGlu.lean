import IGBlueprint.Lib.N78_MvcTxt
import IGBlueprint.Lib.N62_6FinGlu

/-!
# Node 78.1, `PathSidesStep`: two runs with a common end point

`glue_run`. Taken with unchanged proofs from `N78_MvcRun`, whose other imports reach `Steps79` and `GaLines79`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvp

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva

/-- `φ` sends `(s, t)` along `γ` at the times `τ` in `I`. -/
def GRun (φ : ℂ → ℂ) (γ : ℝ → Sph) (I : Set ℝ) (τ : ℝ → ℝ) (s t : ℝ) : Prop :=
  ContinuousOn τ (Ioo s t) ∧ ∀ x ∈ Ioo s t, τ x ∈ I ∧ pt (φ x) = γ (τ x)

theorem GRun.sub {φ : ℂ → ℂ} {γ : ℝ → Sph} {I : Set ℝ} {τ : ℝ → ℝ} {s t u v : ℝ} (h : GRun φ γ I τ s t) (hu : s ≤ u) (hv : v ≤ t) : GRun φ γ I τ u v :=
  ⟨h.1.mono (Ioo_subset_Ioo hu hv), fun x hx => h.2 x ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩⟩

theorem GRun.neg {φ : ℂ → ℂ} {c : Curve} {τ : ℝ → ℝ} {s t : ℝ} (h : GRun φ c.run (Icc 0 1) τ s t) :
    GRun φ (fun r => c.run (-r)) (Icc (-1) 0) (fun x => -τ x) s t :=
  ⟨h.1.neg, fun x hx => ⟨⟨neg_le_neg (h.2 x hx).1.2, by linarith [(h.2 x hx).1.1]⟩, by show _ = c.run (- -τ x); rw [neg_neg]; exact (h.2 x hx).2⟩⟩

theorem GRun.neg' {φ : ℂ → ℂ} {c : Curve} {τ : ℝ → ℝ} {s t : ℝ} (h : GRun φ (fun r => c.run (-r)) (Icc (-1) 0) τ s t) :
    GRun φ c.run (Icc 0 1) (fun x => -τ x) s t :=
  ⟨h.1.neg, fun x hx => ⟨⟨by linarith [(h.2 x hx).1.2], by linarith [(h.2 x hx).1.1]⟩, (h.2 x hx).2⟩⟩

variable {φ : ℂ → ℂ} {γ : ℝ → Sph} {a b s t : ℝ} {τ : ℝ → ℝ}

theorem real_right (hφ : ContinuousOn φ (H ∪ bar s t)) {x0 v : ℝ} (h1 : s < x0) (h2 : x0 < v) (h3 : v ≤ t) :
    Tendsto (fun x : ℝ => φ (x : ℂ)) (𝓝[Ioo x0 v] x0) (𝓝 (φ (x0 : ℂ))) := by
  refine (hφ (x0 : ℂ) (.inr ⟨x0, ⟨h1, h2.trans_le h3⟩, rfl⟩)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact (Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx using .inr ⟨x, ⟨h1.trans hx.1, hx.2.trans_le h3⟩, rfl⟩

theorem real_left (hφ : ContinuousOn φ (H ∪ bar s t)) {x0 u : ℝ} (h1 : x0 < t) (h2 : u < x0) (h3 : s ≤ u) :
    Tendsto (fun x : ℝ => φ (x : ℂ)) (𝓝[Ioo u x0] x0) (𝓝 (φ (x0 : ℂ))) := by
  refine (hφ (x0 : ℂ) (.inr ⟨x0, ⟨h3.trans_lt h2, h1⟩, rfl⟩)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact (Complex.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx using .inr ⟨x, ⟨h3.trans_lt hx.1, hx.2.trans h1⟩, rfl⟩

/-- The time at the left end of a run in the sense of `γ`. -/
theorem end_right (hγ : Continuous γ) {x0 v : ℝ} (h2 : x0 < v) (h : GRun φ γ (Icc a b) τ x0 v) (hm : StrictMonoOn τ (Ioo x0 v))
    (hφ : Tendsto (fun x : ℝ => φ (x : ℂ)) (𝓝[Ioo x0 v] x0) (𝓝 (φ (x0 : ℂ)))) :
    ∃ r ∈ Icc a b, Tendsto τ (𝓝[Ioo x0 v] x0) (𝓝 r) ∧ pt (φ x0) = γ r ∧ ∀ x ∈ Ioo x0 v, r < τ x := by
  have hbd : BddBelow (τ '' Ioo x0 v) := ⟨a, by rintro _ ⟨x, hx, rfl⟩; exact (h.2 x hx).1.1⟩
  have hne : NeBot (𝓝[Ioo x0 v] x0) := left_nhdsWithin_Ioo_neBot h2
  have hlim : Tendsto τ (𝓝[Ioo x0 v] x0) (𝓝 (sInf (τ '' Ioo x0 v))) := by
    have := hm.monotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 h2) hbd
    exact this.mono_left (nhdsWithin_mono _ fun x hx => hx.1)
  have hr : sInf (τ '' Ioo x0 v) ∈ Icc a b := isClosed_Icc.mem_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with x hx using (h.2 x hx).1)
  refine ⟨_, hr, hlim, ?_, fun x hx => ?_⟩
  · refine tendsto_nhds_unique ((OnePoint.continuous_coe.tendsto _).comp hφ) (((hγ.tendsto _).comp hlim).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx using (h.2 x hx).2.symm
  · obtain ⟨x', h3, h4⟩ := exists_between hx.1
    exact (csInf_le hbd ⟨x', ⟨h3, h4.trans hx.2⟩, rfl⟩).trans_lt (hm ⟨h3, h4.trans hx.2⟩ hx h4)

/-- The time at the right end. -/
theorem end_left (hγ : Continuous γ) {x0 u : ℝ} (h2 : u < x0) (h : GRun φ γ (Icc a b) τ u x0) (hm : StrictMonoOn τ (Ioo u x0))
    (hφ : Tendsto (fun x : ℝ => φ (x : ℂ)) (𝓝[Ioo u x0] x0) (𝓝 (φ (x0 : ℂ)))) :
    ∃ r ∈ Icc a b, Tendsto τ (𝓝[Ioo u x0] x0) (𝓝 r) ∧ pt (φ x0) = γ r ∧ ∀ x ∈ Ioo u x0, τ x < r := by
  have hbd : BddAbove (τ '' Ioo u x0) := ⟨b, by rintro _ ⟨x, hx, rfl⟩; exact (h.2 x hx).1.2⟩
  have hne : NeBot (𝓝[Ioo u x0] x0) := right_nhdsWithin_Ioo_neBot h2
  have hlim : Tendsto τ (𝓝[Ioo u x0] x0) (𝓝 (sSup (τ '' Ioo u x0))) := by
    have := hm.monotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 h2) hbd
    exact this.mono_left (nhdsWithin_mono _ fun x hx => hx.2)
  have hr : sSup (τ '' Ioo u x0) ∈ Icc a b := isClosed_Icc.mem_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with x hx using (h.2 x hx).1)
  refine ⟨_, hr, hlim, ?_, fun x hx => ?_⟩
  · refine tendsto_nhds_unique ((OnePoint.continuous_coe.tendsto _).comp hφ) (((hγ.tendsto _).comp hlim).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx using (h.2 x hx).2.symm
  · obtain ⟨x', h3, h4⟩ := exists_between hx.2
    exact (hm hx ⟨hx.1.trans h3, h4⟩ h3).trans_le (le_csSup hbd ⟨x', ⟨hx.1.trans h3, h4⟩, rfl⟩)

/-- **Two runs with a common end point are one run.** -/
theorem glue_run (hγ : Continuous γ) (hi : InjOn γ (Icc a b)) (hφ : ContinuousOn φ (H ∪ bar s t)) {x0 : ℝ} (h1 : s < x0) (h2 : x0 < t) {τ₁ τ₂ : ℝ → ℝ}
    (hr₁ : GRun φ γ (Icc a b) τ₁ s x0) (hm₁ : StrictMonoOn τ₁ (Ioo s x0)) (hr₂ : GRun φ γ (Icc a b) τ₂ x0 t) (hm₂ : StrictMonoOn τ₂ (Ioo x0 t)) :
    ∃ τ, GRun φ γ (Icc a b) τ s t ∧ StrictMonoOn τ (Ioo s t) := by
  obtain ⟨r, r1, r2, r3, r4⟩ := end_left hγ h1 hr₁ hm₁ (real_left hφ h2 h1 le_rfl)
  obtain ⟨r', r1', r2', r3', r4'⟩ := end_right hγ h2 hr₂ hm₂ (real_right hφ h1 h2 le_rfl)
  obtain rfl : r = r' := hi r1 r1' (r3.symm.trans r3')
  let τ : ℝ → ℝ := fun x => if x < x0 then τ₁ x else if x0 < x then τ₂ x else r
  have e1 : ∀ x < x0, τ x = τ₁ x := fun x hx => ite_eq_left hx
  have e2 : ∀ x, x0 < x → τ x = τ₂ x := fun x hx => by show ite _ _ _ = _; rw [ite_eq_right (not_lt.2 hx.le), ite_eq_left hx]
  have e3 : τ x0 = r := by show ite _ _ _ = _; rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
  refine ⟨τ, ⟨fun x hx => ContinuousAt.continuousWithinAt ?_, fun x hx => ?_⟩, fun x hx x' hx' hlt => ?_⟩
  · rcases lt_trichotomy x x0 with h | rfl | h
    · exact ((hr₁.1.continuousAt (Ioo_mem_nhds hx.1 h))).congr (by filter_upwards [Iio_mem_nhds h] with x' h' using (e1 x' h').symm)
    · refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩
      · show Tendsto τ (𝓝[<] x) (𝓝 (τ x))
        rw [e3, ← nhdsWithin_Ioo_eq_nhdsLT h1]
        exact r2.congr' (by filter_upwards [self_mem_nhdsWithin] with x' h' using (e1 x' h'.2).symm)
      · show Tendsto τ (𝓝[>] x) (𝓝 (τ x))
        rw [e3, ← nhdsWithin_Ioo_eq_nhdsGT h2]
        exact r2'.congr' (by filter_upwards [self_mem_nhdsWithin] with x' h' using (e2 x' h'.1).symm)
    · exact ((hr₂.1.continuousAt (Ioo_mem_nhds h hx.2))).congr (by filter_upwards [Ioi_mem_nhds h] with x' h' using (e2 x' h').symm)
  · rcases lt_trichotomy x x0 with h | rfl | h
    · rw [e1 x h]; exact hr₁.2 x ⟨hx.1, h⟩
    · rw [e3]; exact ⟨r1, r3⟩
    · rw [e2 x h]; exact hr₂.2 x ⟨h, hx.2⟩
  · rcases lt_trichotomy x x0 with h | rfl | h
    · rw [e1 x h]
      rcases lt_trichotomy x' x0 with h' | rfl | h'
      · rw [e1 x' h']; exact hm₁ ⟨hx.1, h⟩ ⟨hx'.1, h'⟩ hlt
      · rw [e3]; exact r4 x ⟨hx.1, h⟩
      · rw [e2 x' h']; exact (r4 x ⟨hx.1, h⟩).trans (r4' x' ⟨h', hx'.2⟩)
    · rw [e3, e2 x' hlt]; exact r4' x' ⟨hlt, hx'.2⟩
    · rw [e2 x h, e2 x' (h.trans hlt)]; exact hm₂ ⟨h, hx.2⟩ ⟨h.trans hlt, hx'.2⟩ hlt

end IGBlueprint.Lib.N78_Mvp
