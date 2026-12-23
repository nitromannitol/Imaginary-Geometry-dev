import IGBlueprint.Lib.N29_12FinExt

/-!
# Node 29.12: existence of the regular continuation

`exists_reg`: a chain of travel discs gives a path which follows ordinary rays, begins with the ray
from the regular point, and moves by the scale of its position in every unit of time (`Pace`).
`cont_of_reg`: such a path is a continuation in the sense of the frozen definition.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w u₀ : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

/-- The path moves by the scale of its position. -/
def Pace (U : Window) (y : ℝ → ℂ) : Prop :=
  ∀ m : ℕ, scl U (Complex.exp (y (m + 1))) / 16 ≤
    dist (Complex.exp (y (m + 1))) (Complex.exp (y (m + 2)))

theorem continuous_scl : Continuous (scl U) :=
  continuous_const.min (Metric.continuous_infDist_pt _)

theorem Pace.nolim {y : ℝ → ℂ} (H : Pace U y) {z : ℂ} (hz : z ∈ points U \ {0}) :
    ¬Tendsto (fun r => Complex.exp (y r)) atTop (𝓝 z) := fun hT => by
  have h1 : Tendsto (fun m : ℕ => Complex.exp (y (m + 1))) atTop (𝓝 z) :=
    hT.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun m : ℕ => Complex.exp (y (m + 2))) atTop (𝓝 z) :=
    hT.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h3 := ((continuous_scl (U := U)).tendsto z).comp h1 |>.div_const 16
  have h4 := h1.dist h2
  rw [dist_self] at h4
  have h5 := le_of_tendsto_of_tendsto' h3 h4 H
  linarith [scl_pos hz.1 hz.2]

theorem exists_reg (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) (hU : w ∈ points U)
    (hw : Complex.exp u₀ = w) :
    ∃ y : ℝ → ℂ, Reg hk hG F φ w h u₀ y ∧ Beg hk hG F φ w h u₀ y ∧ Pace U y := by
  obtain ⟨y₀, a0, a1, a2, a3, a4⟩ := first_step (hk := hk) (hG := hG) hv hh hU hw
  let P : ℕ → (ℝ → ℂ) → Prop := fun m y => (∀ t ≤ (m : ℝ) + 1, ContinuousAt y t) ∧
    (∀ t ∈ Ioc 0 ((m : ℝ) + 1), Fl hk hG F φ w p h y t) ∧
    (∀ t ≤ (m : ℝ) + 1, Complex.exp (y t) ∈ points U) ∧ ∀ t ≤ 1, y t = y₀ t
  have hstep : ∀ m y, P m y → ∃ y', P (m + 1) y' ∧ (∀ t ≤ (m : ℝ) + 1, y' t = y t) ∧
      scl U (Complex.exp (y (m + 1))) / 16 <
        dist (Complex.exp (y (m + 1))) (Complex.exp (y' (m + 2))) := by
    rintro m y ⟨b1, b2, b3, b4⟩
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    obtain ⟨y', c1, c2, c3, c4⟩ := extend (hk := hk) (hG := hG) hv hh b1 (b3 _ le_rfl)
      (b2 _ ⟨by linarith, le_rfl⟩)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    refine ⟨y', ⟨?_, ?_, ?_, fun t ht => (c1 t (by linarith)).trans (b4 t ht)⟩, c1, ?_⟩
    · rw [hcast]; exact c2
    · rw [hcast]
      intro t ht
      rcases lt_or_ge t ((m : ℝ) + 1) with h | h
      · refine (b2 t ⟨ht.1, h.le⟩).congr ?_
        filter_upwards [Iio_mem_nhds h] with r hr using c1 r (le_of_lt hr)
      · exact (c3 t ⟨h, ht.2⟩).1
    · rw [hcast]
      intro t ht
      rcases lt_or_ge t ((m : ℝ) + 1) with h | h
      · rw [c1 t h.le]; exact b3 t h.le
      · exact (c3 t ⟨h, ht⟩).2
    · rwa [show (m : ℝ) + 1 + 1 = m + 2 by ring] at c4
  choose! N hN1 hN2 hN3 using hstep
  let Y : ℕ → ℝ → ℂ := fun m => Nat.rec y₀ (fun i y => N i y) m
  have hY : ∀ m, Y (m + 1) = N m (Y m) := fun m => rfl
  have hP : ∀ m, P m (Y m) := fun m => by
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, fun _ _ => rfl⟩
      · intro t ht; exact a1 t (by simpa using ht)
      · intro t ht; exact a2 t ⟨ht.1, by simpa using ht.2⟩
      · intro t ht; exact a3 t (by simpa using ht)
    | succ m ih => rw [hY]; exact hN1 m _ ih
  have hstab : ∀ m i : ℕ, ∀ t ≤ (m : ℝ) + 1, Y (m + i) t = Y m t := fun m i => by
    induction i with
    | zero => intro t _; rfl
    | succ i ih =>
      intro t ht
      rw [← add_assoc, hY, hN2 _ _ (hP _) t (by push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])]
      exact ih t ht
  let y : ℝ → ℂ := fun t => Y ⌈t⌉₊ t
  have hy : ∀ (m : ℕ) (t : ℝ), t ≤ (m : ℝ) + 1 → y t = Y m t := fun m t ht => by
    have h1 : t ≤ (⌈t⌉₊ : ℝ) + 1 := (Nat.le_ceil t).trans (by linarith)
    rcases le_total m ⌈t⌉₊ with h | h
    · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h
      show Y ⌈t⌉₊ t = _
      rw [hi]; exact hstab m i t ht
    · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h
      show Y ⌈t⌉₊ t = _
      conv_rhs => rw [hi]
      exact (hstab ⌈t⌉₊ i t h1).symm
  have hnear : ∀ t, ∃ m : ℕ, t < (m : ℝ) + 1 ∧ ∀ᶠ r in 𝓝 t, y r = Y m r := fun t => by
    refine ⟨⌈t⌉₊, by linarith [Nat.le_ceil t], ?_⟩
    filter_upwards [Iio_mem_nhds (show t < (⌈t⌉₊ : ℝ) + 1 by linarith [Nat.le_ceil t])] with r hr
      using hy _ r (le_of_lt hr)
  have hpace : Pace U y := fun m => by
    have h1 := hN3 m _ (hP m)
    rw [← hY] at h1
    rw [hy m _ le_rfl, hy (m + 1) (m + 2) (by push_cast; linarith)]
    exact h1.le
  have hy0 : ∀ t ≤ 1, y t = y₀ t := fun t ht => hy 0 t (by simpa using ht)
  refine ⟨y, ⟨?_, ?_, ?_, ?_, fun z hz => hpace.nolim hz⟩, a4 y hy0, hpace⟩
  · refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨m, h1, h2⟩ := hnear t
    exact ((hP m).1 t h1.le).congr (h2.mono fun _ h => h.symm)
  · intro t ht; rw [hy0 t (by linarith), a0 t ht]
  · intro t
    obtain ⟨m, h1, h2⟩ := hnear t
    rw [h2.self_of_nhds]; exact (hP m).2.2.1 t h1.le
  · intro t ht
    obtain ⟨m, h1, h2⟩ := hnear t
    exact ((hP m).2.1 t ⟨ht, h1.le⟩).congr h2

/-- **The path is a continuation.** -/
theorem cont_of_reg (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) (hw : Complex.exp u₀ = w)
    {y : ℝ → ℂ} (hy : Reg hk hG F φ w h u₀ y) (hb : Beg hk hG F φ w h u₀ y) :
    (⟨y⟩ : OffRay).continuation p u₀ v h := by
  subst hw
  refine ⟨⟨hy.cont, hy.zero, ?_, offRay_localArc hy.cont fun s hs => (hy.fl s hs).locArc, hy.nolim⟩,
    fun d hd hin l hl0 hl hlog => front_read hv hh hy rfl hb hd hin hl0 hl hlog,
    fun t ht => cover_of_fl hv hh hy.cont ht (hy.mem t) (hy.fl t ht)⟩
  rintro _ ⟨t, rfl⟩
  exact ⟨hy.mem t, Complex.exp_ne_zero _⟩

end IGBlueprint.Lib.N29_12Fin
