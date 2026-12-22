import IGBlueprint.Lib.N29_12FinExist

/-!
# Node 29.13: a flow path goes on for ever

`grow`: a path which is a flow path at the time `1` goes on as a flow path for all later times, and it does not end at a point
of the domain other than the cone. The proof is that of `exists_reg` of node 29.12, from a given first piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay}
  {φ v : ℝ} {w : ℂ} {U : Window} {h : Fld U} {y₀ : ℝ → ℂ}

theorem grow (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) (a1 : ∀ t ≤ 1, ContinuousAt y₀ t)
    (a2 : Fl hk hG F φ w p h y₀ 1) (a3 : Complex.exp (y₀ 1) ∈ points U) :
    ∃ y : ℝ → ℂ, Continuous y ∧ (∀ t ≤ 1, y t = y₀ t) ∧ (∀ t ≥ 1, Fl hk hG F φ w p h y t) ∧ Pace U y := by
  let P : ℕ → (ℝ → ℂ) → Prop := fun m y => (∀ t ≤ (m : ℝ) + 1, ContinuousAt y t) ∧
    (∀ t ∈ Icc 1 ((m : ℝ) + 1), Fl hk hG F φ w p h y t) ∧
    (∀ t ∈ Icc 1 ((m : ℝ) + 1), Complex.exp (y t) ∈ points U) ∧ ∀ t ≤ 1, y t = y₀ t
  have hstep : ∀ m y, P m y → ∃ y', P (m + 1) y' ∧ (∀ t ≤ (m : ℝ) + 1, y' t = y t) ∧
      scl U (Complex.exp (y (m + 1))) / 16 <
        dist (Complex.exp (y (m + 1))) (Complex.exp (y' (m + 2))) := by
    rintro m y ⟨b1, b2, b3, b4⟩
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    obtain ⟨y', c1, c2, c3, c4⟩ := extend (hk := hk) (hG := hG) hv hh b1 (b3 _ ⟨by linarith, le_rfl⟩)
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
      · rw [c1 t h.le]; exact b3 t ⟨ht.1, h.le⟩
      · exact (c3 t ⟨h, ht.2⟩).2
    · rwa [show (m : ℝ) + 1 + 1 = m + 2 by ring] at c4
  choose! N hN1 hN2 hN3 using hstep
  let Y : ℕ → ℝ → ℂ := fun m => Nat.rec y₀ (fun i y => N i y) m
  have hY : ∀ m, Y (m + 1) = N m (Y m) := fun m => rfl
  have hP : ∀ m, P m (Y m) := fun m => by
    induction m with
    | zero =>
      have e : ∀ t : ℝ, t ∈ Icc 1 (((0 : ℕ) : ℝ) + 1) → t = 1 := fun t ht =>
        le_antisymm (by simpa using ht.2) ht.1
      refine ⟨?_, ?_, ?_, fun _ _ => rfl⟩
      · intro t ht; exact a1 t (by simpa using ht)
      · intro t ht; rw [e t ht]; exact a2
      · intro t ht; rw [e t ht]; exact a3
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
  have hy0 : ∀ t ≤ 1, y t = y₀ t := fun t ht => hy 0 t (by simpa using ht)
  refine ⟨y, continuous_iff_continuousAt.2 fun t => ?_, hy0, fun t ht => ?_, fun m => ?_⟩
  · obtain ⟨m, h1, h2⟩ := hnear t
    exact ((hP m).1 t h1.le).congr (h2.mono fun _ h => h.symm)
  · obtain ⟨m, h1, h2⟩ := hnear t
    exact ((hP m).2.1 t ⟨ht, h1.le⟩).congr h2
  · have h1 := hN3 m _ (hP m)
    rw [← hY] at h1
    rw [hy m _ le_rfl, hy (m + 1) (m + 2) (by push_cast; linarith)]
    exact h1.le

/-- A change of time. -/
theorem Fl.comp {σ : ℝ → ℝ} (hσ : Continuous σ) (hm : StrictMono σ) {u : ℝ → ℂ} {x : ℝ}
    (hu : Fl hk hG F φ w p h u (σ x)) : Fl hk hG F φ w p h (u ∘ σ) x := by
  obtain ⟨L, g, j, s, s', b1, b2, b3, b4, b5, b6, b7, b8⟩ := hu
  exact ⟨L, g, j, s, s', b1, b2, b3, b4, b5, b6, b7,
    Germ.trans ⟨1, one_pos, σ, rfl, hσ.continuousOn, hm.strictMonoOn _, fun _ _ => rfl⟩ b8⟩

end IGBlueprint.Lib.N29_13Fin
