import IGBlueprint.Lib.N78_MvcLim
import IGBlueprint.Lib.N78_MccTrn

/-!
# Node 78.1, `ContSidesStep`: the times of a run in the slit

`times`: a run of the image of `c` under the slit chart, with the times of `c`. `half_time`: `c` is in the open half plane at some time of each interval.
`end_right`, `end_left`: the time at the end of a run. `glue_run`: two runs with a common end point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mvc

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Moc
open IGBlueprint.Lib.N62_7Fin (Slit)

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

/-! ### The image of the chord -/

variable {L : Curve} {z : ℂ} {x p : ℝ} {e : Side → ℝ}

/-- The clock of the image is strictly increasing. -/
theorem clk_strict (S : Slit L z x e p) (y : ℝ) {c : Curve} (hc : c.trace ⊆ closure half) (hs : c.Simple) :
    ∃ κ : ℝ → ℝ, κ 0 = 0 ∧ StrictMonoOn κ (Icc 0 1) ∧ ContinuousOn κ (Icc 0 1) ∧ SurjOn κ (Icc 0 1) (Icc 0 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, (c.map (Fy L y)).run (κ s) = Fy L y (c.run s) := by
  obtain ⟨κ, k0, k1, k2, k3, k4, k5, -⟩ := N78_Mcc.clk_lk (A := c) (F := Fy L y) ((Fy_cont S y).mono hc)
  refine ⟨κ, k0, fun a ha b hb hab => lt_of_le_of_ne (k2 ha hb hab.le) fun h => ?_, k4, fun t ht => ?_, k5⟩
  · have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc ha.1 hb.2
    have hcst : ∀ s ∈ Icc a b, Fy L y (c.run s) = Fy L y (c.run a) := fun s h1 => by
      rw [← k5 s (hsub h1), ← k5 a ha]
      exact congrArg _ (le_antisymm (h ▸ k2 (hsub h1) hb h1.2) (k2 ha (hsub h1) h1.1))
    have hinf : (c.run '' Icc a b).Infinite := (Icc_infinite hab).image (hs.mono hsub)
    refine hinf ?_
    by_cases hp : Fy L y (c.run a) = pole
    · refine (finite_singleton pole).subset ?_
      rintro _ ⟨s, h1, rfl⟩
      have h2 := (hcst s h1).trans hp
      rcases N7_3Fin.closed_cases (hc ⟨s, hsub h1, rfl⟩) with ⟨v, hv, e⟩ | e | ⟨r, e⟩
      · rw [← e, Fy_pt S y hv] at h2; exact absurd h2 (OnePoint.coe_ne_infty _)
      · exact e
      · rw [e, Fy_real S y] at h2; exact absurd h2 (OnePoint.coe_ne_infty _)
    · refine (fib_fin S y hp).subset ?_
      rintro _ ⟨s, h1, rfl⟩
      exact ⟨hc ⟨s, hsub h1, rfl⟩, hcst s h1⟩
  · rw [← k0, ← k1] at ht
    exact intermediate_value_Icc zero_le_one k4 ht

/-- **The times of the chord.** -/
theorem times (S : Slit L z x e p) (y : ℝ) {c : Curve} (hc : c.trace ⊆ closure half) (hs : c.Simple) {φ : ℂ → ℂ} {ρ : ℝ → ℝ} {u v : ℝ}
    (h : OnLine φ (c.map (Fy L y)) ρ u v) : ∃ τ : ℝ → ℝ, ContinuousOn τ (Ioo u v) ∧
      (∀ x ∈ Ioo u v, τ x ∈ Icc (0:ℝ) 1 ∧ pt (φ x) = Fy L y (c.run (τ x))) ∧ (StrictMonoOn ρ (Ioo u v) → StrictMonoOn τ (Ioo u v)) ∧
      (StrictAntiOn ρ (Ioo u v) → StrictAntiOn τ (Ioo u v)) := by
  obtain ⟨κ, -, k2, k3, k4, k5⟩ := clk_strict S y hc hs
  have hex : ∀ x : ℝ, ∃ r, x ∈ Ioo u v → r ∈ Icc (0:ℝ) 1 ∧ κ r = ρ x := fun x => by
    by_cases hx : x ∈ Ioo u v
    · obtain ⟨r, hr, e⟩ := k4 (h.2 x hx).2.1
      exact ⟨r, fun _ => ⟨hr, e⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose τ hτ using hex
  have hcp : CompactSpace (Icc (0:ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hemb : IsEmbedding ((Icc (0:ℝ) 1).domRestrict κ) :=
    ((continuousOn_iff_continuous_domRestrict.1 k3).isClosedEmbedding (injOn_iff_injective.1 k2.injOn)).isEmbedding
  refine ⟨τ, ?_, fun x hx => ⟨(hτ x hx).1, ?_⟩, fun hm x hx x' hx' hlt => ?_, fun hm x hx x' hx' hlt => ?_⟩
  · have h1 : Continuous fun x : Ioo u v => (⟨τ x, (hτ x x.2).1⟩ : Icc (0:ℝ) 1) := by
      refine hemb.continuous_iff.2 ((continuousOn_iff_continuous_domRestrict.1 h.1).congr fun x => ?_)
      exact ((hτ x x.2).2).symm
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h1)
  · rw [(h.2 x hx).2.2, ← (hτ x hx).2]; exact k5 _ (hτ x hx).1
  · refine (k2.lt_iff_lt (hτ x hx).1 (hτ x' hx').1).1 ?_
    rw [(hτ x hx).2, (hτ x' hx').2]; exact hm hx hx' hlt
  · refine (k2.lt_iff_lt (hτ x' hx').1 (hτ x hx).1).1 ?_
    rw [(hτ x hx).2, (hτ x' hx').2]; exact hm hx hx' hlt

/-- **The chord is in the open half plane at some time of each run.** -/
theorem half_time {c : Curve} (hc : Inn c) {τ : ℝ → ℝ} {u v : ℝ} (huv : u < v) (hτ : ContinuousOn τ (Ioo u v)) (hi : InjOn τ (Ioo u v))
    (hm : ∀ x ∈ Ioo u v, τ x ∈ Icc (0:ℝ) 1) : ∃ x ∈ Ioo u v, c.run (τ x) ∈ half := by
  obtain ⟨u', h1, h2⟩ := exists_between huv
  obtain ⟨v', h3, h4⟩ := exists_between h2
  have hu' : u' ∈ Ioo u v := ⟨h1, h2⟩
  have hv' : v' ∈ Ioo u v := ⟨h1.trans h3, h4⟩
  have hne : τ u' ≠ τ v' := fun h => h3.ne (hi hu' hv' h)
  have hsub : uIcc (τ u') (τ v') ⊆ τ '' Ioo u v := by
    refine (intermediate_value_uIcc (hτ.mono ?_)).trans (image_mono ?_) <;>
    · rw [uIcc_of_le h3.le]; exact Icc_subset_Ioo h1 h4
  -- an open interval of times
  set α := min (τ u') (τ v')
  set β := max (τ u') (τ v')
  have hab : α < β := min_lt_max.2 hne
  obtain ⟨r, r1, r2⟩ := exists_between hab
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨(le_min (hm _ hu').1 (hm _ hv').1).trans r1.le, r2.le.trans (max_le (hm _ hu').2 (hm _ hv').2)⟩
  have hK : IsClosed (c.run '' (Icc (0:ℝ) 1 \ Ioo α β)) := ((isCompact_Icc.diff isOpen_Ioo).image (N62_6Fin.run_c c)).isClosed
  have hrK : c.run r ∈ (c.run '' (Icc (0:ℝ) 1 \ Ioo α β))ᶜ := by
    rintro ⟨r', ⟨h5, h6⟩, e⟩
    exact h6 (hc.1 h5 hr e ▸ ⟨r1, r2⟩)
  obtain ⟨p, hp1, ⟨r', h5, rfl⟩, h6⟩ := mem_closure_iff.1 (hc.2.2 ⟨r, hr, rfl⟩) _ hK.isOpen_compl hrK
  have h7 : r' ∈ Ioo α β := by
    by_contra h; exact hp1 ⟨r', ⟨h5, h⟩, rfl⟩
  obtain ⟨x, hx, e⟩ := hsub (show r' ∈ Icc α β from Ioo_subset_Icc_self h7)
  exact ⟨x, hx, e ▸ h6⟩

/-! ### The ends of a run -/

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

end IGBlueprint.Lib.N78_Mvc
