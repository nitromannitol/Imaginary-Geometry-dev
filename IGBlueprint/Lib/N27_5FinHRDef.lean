import IGBlueprint.Lib.N27_5FinHRBank
import IGBlueprint.Lib.N27_5FinMark
import IGBlueprint.Lib.N27_3FinFam
import IGBlueprint.Lib.N27_4FinClock
import IGBlueprint.Lib.N4_6LaunchLift

/-!
# Node 27.5, the heights read from the field: the relation

At a fresh point `T` of a passage the component of a small disc without the past is mapped by the half-plane, with
`i` sent to a rational point and the origin to the tip (`NChart`). `Rd` says: the field, read in this chart, has a
boundary value at the origin, and the heights of the passage after `T` are this value plus the turning of the arc in
the chart. `Run.exists_run`, `Run.exists_secants`: an arc in the chart has a run from the origin with normalized
secants.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5FinHR

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N27_3Fin (rb)

/-- A rational point. -/
def rp (w : ℚ × ℚ) : ℂ := ⟨(w.1 : ℝ), (w.2 : ℝ)⟩

/-- The component of the disc without the past at a base point. -/
def Rg (a : Passage) (T : ℝ) (c : ℚ × ℚ × ℚ) (w : ℂ) : Set ℂ := connectedComponentIn (rb c \ a.earlier T) w

/-- The normalized chart of a component `R`: it sends `i` to `w` and the origin to the end of the arc `γ` at `T`. -/
structure NChart (R : Set ℂ) (w : ℂ) (γ : ℝ → ℂ) (T : ℝ) (Φ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ Φ IGBlueprint.H
  bij : BijOn Φ IGBlueprint.H R
  base : Φ Complex.I = w
  tip : Tendsto (fun t => Function.invFunOn Φ IGBlueprint.H (γ t)) (𝓝[>] T) (𝓝 0)

/-- An arc `γ` after `T`, run in a chart from the origin. -/
structure Run (Φ : ℂ → ℂ) (γ : ℝ → ℂ) (T t₁ : ℝ) (q : ℝ → ℂ) : Prop where
  lt : T < t₁
  cont : ContinuousOn q (Icc T t₁)
  inj : InjOn q (Icc T t₁)
  zero : q T = 0
  up : ∀ t ∈ Ioc T t₁, q t ∈ IGBlueprint.H
  read : ∀ t ∈ Ioc T t₁, Φ (q t) = γ t

/-- The passage leaves the disc `rb b` at `T` for the first time after a rational time, at a fresh point in the disc
`rb c`, which does not contain the start `z`, and it goes on next to the base point. -/
structure Exit (a : Passage) (O : Window) (z : ℂ) (T : ℝ) (q : ℚ) (b c : ℚ × ℚ × ℚ) (w : ℚ × ℚ) : Prop where
  lt : (q : ℝ) < T
  stay : ∀ t ∈ Ico (q : ℝ) T, a.pos t ∈ rb b
  leave : a.pos T ∉ rb b
  sub : closure (rb c) ⊆ points O
  start : z ∉ rb c
  mem : a.pos T ∈ rb c
  fresh : a.fresh T
  next : ∃ᶠ t in 𝓝[>] T, a.pos t ∈ Rg a T c (rp w)

/-- **The heights after `T`, read in a chart.** -/
def Reads (k : ℝ) (O : Window) (h : Fld O) (a : Passage) (β T : ℝ) (Φ : ℂ → ℂ) (A : ℂ → ℝ) (V : ℝ) : Prop :=
  Val (coordField hWin Φ A (chi k) h) V ∧
    ∀ t : ℂ → ℂ → ℝ, PairLift IGBlueprint.H Φ t → (∀ u ∈ IGBlueprint.H, Tendsto (t u) (𝓝[≠] u) (𝓝 (A u))) →
      ∀ (t₁ : ℝ) (q : ℝ → ℂ) (S : ℝ → ℝ → ℝ), t₁ < β → Run Φ a.pos T t₁ q → liftedSecants (Icc T t₁) q S →
        (∀ w ∈ Ioc T t₁, S T w = (q w).arg) → ∀ r ∈ Ioc T t₁, ∀ᶠ y in 𝓝 (r, r), y.1 ∈ Ioc T t₁ → y.2 ∈ Ioc T t₁ →
          y.1 < y.2 → hgt a k y.1 y.2 = V - val0 k + chi k * (S y.1 y.2 + t (q y.1) (q y.2))

/-- **The relation.** -/
def Rd (k : ℝ) (O : Window) (h : Fld O) (a : Passage) (α β : ℝ) : Prop :=
  a.pos '' Icc α β ⊆ points O ∧ ∃ z : ℂ, (∀ t ∈ a.I, a.pos t ≠ z) ∧
    ∀ (T : ℝ) (q : ℚ) (b c : ℚ × ℚ × ℚ) (w : ℚ × ℚ), α < T → T < β → Exit a O z T q b c w →
      (∃ Φ, NChart (Rg a T c (rp w)) (rp w) a.pos T Φ) ∧
        ∀ Φ, NChart (Rg a T c (rp w)) (rp w) a.pos T Φ → ∀ A, Lift IGBlueprint.H Φ A → ∃ V, Reads k O h a β T Φ A V

/-! ### Runs -/

variable {R : Set ℂ} {w : ℂ} {γ : ℝ → ℂ} {T t₁ : ℝ} {Φ : ℂ → ℂ} {q : ℝ → ℂ}

theorem zero_notMem : (0 : ℂ) ∉ IGBlueprint.H := fun h => lt_irrefl (0 : ℝ) h

theorem NChart.inv_mem (h : NChart R w γ T Φ) {z : ℂ} (hz : z ∈ R) :
    Function.invFunOn Φ IGBlueprint.H z ∈ IGBlueprint.H ∧ Φ (Function.invFunOn Φ IGBlueprint.H z) = z :=
  ⟨Function.invFunOn_mem (h.bij.surjOn hz), Function.invFunOn_eq (h.bij.surjOn hz)⟩

theorem NChart.inv_cont (h : NChart R w γ T Φ) : ContinuousOn (Function.invFunOn Φ IGBlueprint.H) R := by
  have := SmallGammaGeodesics.CC.differentiableOn_leftInv (show IsOpen IGBlueprint.H from QuantumZipper.isOpen_H) h.diff h.bij.injOn
    (fun u hu => h.bij.injOn.leftInvOn_invFunOn hu)
  rw [h.bij.image_eq] at this
  exact this.continuousOn

/-- **An arc in the chart runs from the origin.** -/
theorem NChart.exists_run (h : NChart R w γ T Φ) (h1 : T < t₁) (hc : ContinuousOn γ (Ioc T t₁))
    (hi : InjOn γ (Ioc T t₁)) (hR : ∀ t ∈ Ioc T t₁, γ t ∈ R) : ∃ q, Run Φ γ T t₁ q := by
  classical
  let q : ℝ → ℂ := fun t => if t ≤ T then 0 else Function.invFunOn Φ IGBlueprint.H (γ t)
  have q0 : q T = 0 := ite_eq_left le_rfl
  have q1 : ∀ t ∈ Ioc T t₁, q t = Function.invFunOn Φ IGBlueprint.H (γ t) := fun t ht => ite_eq_right (not_le.2 ht.1)
  have hup : ∀ t ∈ Ioc T t₁, q t ∈ IGBlueprint.H := fun t ht => by rw [q1 t ht]; exact (h.inv_mem (hR t ht)).1
  have hrd : ∀ t ∈ Ioc T t₁, Φ (q t) = γ t := fun t ht => by rw [q1 t ht]; exact (h.inv_mem (hR t ht)).2
  refine ⟨q, h1, fun t ht => ?_, fun s hs t ht he => ?_, q0, hup, hrd⟩
  · rcases ht.1.eq_or_lt with rfl | h0
    · have h2 : ContinuousWithinAt q (Ioi T) T := by
        show Tendsto _ _ _
        rw [q0]
        refine h.tip.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht using (ite_eq_right (not_le.2 ht)).symm
      have h3 : ContinuousWithinAt q (Ici T) T := by
        rw [← Ioi_insert]; exact continuousWithinAt_insert_self.2 h2
      exact h3.mono Icc_subset_Ici_self
    · have h2 : ContinuousWithinAt (fun t => Function.invFunOn Φ IGBlueprint.H (γ t)) (Ioc T t₁) t :=
        (h.inv_cont _ (hR t ⟨h0, ht.2⟩)).comp (hc t ⟨h0, ht.2⟩) hR
      have h3 : ContinuousWithinAt q (Ioc T t₁) t := h2.congr q1 (q1 t ⟨h0, ht.2⟩)
      refine h3.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h0)] with x hx hx' using
        ⟨hx', hx.2⟩
  · have key : ∀ t ∈ Icc T t₁, T < t → q t ≠ 0 := fun t ht h0 he => zero_notMem (he ▸ hup t ⟨h0, ht.2⟩)
    rcases hs.1.eq_or_lt with rfl | a1 <;> rcases ht.1.eq_or_lt with rfl | a2
    · rfl
    · exact absurd (he.symm.trans q0) (key t ht a2)
    · exact absurd (he.trans q0) (key s hs a1)
    · exact hi ⟨a1, hs.2⟩ ⟨a2, ht.2⟩ (by rw [← hrd s ⟨a1, hs.2⟩, ← hrd t ⟨a2, ht.2⟩, he])

theorem Run.sub (h : Run Φ γ T t₁ q) {t₂ : ℝ} (h1 : T < t₂) (h2 : t₂ ≤ t₁) : Run Φ γ T t₂ q :=
  ⟨h1, h.cont.mono (Icc_subset_Icc_right h2), h.inj.mono (Icc_subset_Icc_right h2), h.zero,
    fun t ht => h.up t ⟨ht.1, ht.2.trans h2⟩, fun t ht => h.read t ⟨ht.1, ht.2.trans h2⟩⟩

/-- **Normalized secants of a run.** -/
theorem Run.exists_secants (h : Run Φ γ T t₁ q) {t₂ : ℝ} (h2 : t₂ < t₁) :
    ∃ S : ℝ → ℝ → ℝ, liftedSecants (Icc T t₂) q S ∧ ∀ w ∈ Ioc T t₂, S T w = (q w).arg := by
  set d := t₁ - T with hd
  have hd0 : 0 < d := sub_pos.2 h.lt
  have hm : ∀ x ∈ Ico (0 : ℝ) 1, T + d * x ∈ Icc T t₁ := fun x hx =>
    ⟨by have := mul_nonneg hd0.le hx.1; linarith, by
      have := mul_le_mul_of_nonneg_left hx.2.le hd0.le; linarith⟩
  obtain ⟨S, ⟨s1, s2⟩, s3⟩ := N27_4Fin.exists_secants (v := fun x => q (T + d * x))
    (h.cont.comp (by fun_prop) hm) (fun x hx y hy he => by
      have := h.inj (hm x hx) (hm y hy) he
      exact mul_left_cancel₀ hd0.ne' (add_left_cancel this)) (fun x hx => by
      simp only [mul_zero, add_zero, h.zero, sub_zero]
      rcases hx.1.eq_or_lt with rfl | h0
      · simp [h.zero]
      · exact (h.up _ ⟨by have := mul_pos hd0 h0; linarith, (hm x hx).2⟩).le)
  have hi : ∀ t ∈ Icc T t₂, (t - T) / d ∈ Ico (0 : ℝ) 1 := fun t ht =>
    ⟨div_nonneg (sub_nonneg.2 ht.1) hd0.le, (div_lt_one hd0).2 (by have := ht.2; linarith)⟩
  have he : ∀ t, T + d * ((t - T) / d) = t := fun t => by rw [mul_div_cancel₀ _ hd0.ne']; ring
  have hm2 : ∀ p ∈ secantDomain (Icc T t₂), ((p.1 - T) / d, (p.2 - T) / d) ∈ secantDomain (Ico (0 : ℝ) 1) :=
    fun p hp => ⟨hi _ hp.1, hi _ hp.2.1, by
      have := hp.2.2
      show (p.1 - T) / d < (p.2 - T) / d
      gcongr⟩
  refine ⟨fun x y => S ((x - T) / d) ((y - T) / d), ⟨s1.comp (f := fun p : ℝ × ℝ => ((p.1 - T) / d, (p.2 - T) / d))
    (by fun_prop) hm2, fun p hp => ?_⟩, fun w hw => ?_⟩
  · have := s2 _ (hm2 p hp)
    beta_reduce at this
    rwa [he, he] at this
  · have h3 := s3 ((w - T) / d) ⟨div_pos (sub_pos.2 hw.1) hd0, (hi w (Ioc_subset_Icc_self hw)).2⟩
    beta_reduce at h3
    rw [he, mul_zero, add_zero, h.zero, sub_zero] at h3
    show S ((T - T) / d) _ = _
    rw [sub_self, zero_div]; exact h3

end IGBlueprint.Lib.N27_5FinHR
