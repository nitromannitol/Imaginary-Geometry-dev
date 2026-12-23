import IGBlueprint.Lib.N59_2FinShift
import IGBlueprint.S59Deck

/-!
# Node 59.2: at most one deck translate is calibrated
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N59_2Fin


variable {A : Curve}

theorem reads_unique (hA : Stem A) {k : ℝ} {P : SphereMap} {α : ℂ → ℝ} {h : HField} {b b' : Side → ℝ}
    (h1 : A.readsAtTip k P α h b) (h2 : A.readsAtTip k P α h b') (s : Side) : b s = b' s := by
  obtain ⟨-, ε, hε, h3⟩ := (readsAtTip_iff hA.trace_sub hA.start_im).1 h1
  obtain ⟨-, ε', hε', h4⟩ := (readsAtTip_iff hA.trace_sub hA.start_im).1 h2
  exact read_unique hε hε' h3 h4 s

theorem map_shift_shift (A : Curve) (m n : ℤ) :
    (A.map (coverShift n)).map (coverShift m) = A.map (coverShift (n + m)) := by
  have hK : IsCompact A.trace := isCompact_Icc.image (continuous_run A)
  have hc := continuous_coverShift n
  rw [N17_2Chart.map_map hK (hK.image hc) Subset.rfl hc.continuousOn (mapsTo_image _ _)
    (continuous_coverShift m).continuousOn]
  congr 1
  exact funext fun x => coverShift_add m n x

theorem period_pos {k : ℝ} (hk : flowing k) : 0 < period k := by
  obtain ⟨h0, h4⟩ := hk
  have h1 : 0 < Real.sqrt k := Real.sqrt_pos.2 h0
  have h2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt h0.le
  have h3 : 0 < chi k := by
    show 0 < 2 / Real.sqrt k - Real.sqrt k / 2
    have : Real.sqrt k < 2 := by nlinarith
    rw [sub_pos, div_lt_div_iff₀ two_pos h1]
    nlinarith
  unfold period; positivity

/-- **59.2, part 1, second clause.** -/
theorem calibrated_unique (hA : Stem A) {k φ : ℝ} (hk : flowing k) {u : ℂ} (hu : u ∈ H) (h : HField) :
    {n : ℤ | (A.map (coverShift n)).calibratedAt k φ u h}.Subsingleton := by
  intro n hn m hm
  have h1 := shift_read (hA.map n) (m - n) hu hn
  rw [map_shift_shift, add_sub_cancel] at h1
  have h2 := reads_unique (hA.map m) h1 hm .right
  have h3 : ((m - n : ℤ) : ℝ) * period k = 0 := by linarith
  have h4 : ((m - n : ℤ) : ℝ) = 0 := (mul_eq_zero.1 h3).resolve_right (period_pos hk).ne'
  have h5 : m - n = 0 := by exact_mod_cast h4
  omega

end IGBlueprint.Lib.N59_2Fin
