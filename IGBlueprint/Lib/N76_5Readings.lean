import IGBlueprint.S76WeldingData

/-! The boundary length readings of the beads of a quantum wedge, from the disk readings of 76.3. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N76_5Tail

theorem readings_of_wedge {γ W : ℝ} (hd : DiskReadings γ W) {M : Measure BeadSequence}
    (hM : quantumWedge γ W M) : ∀ᵐ D ∂M, ∀ n, StripReadings γ (D n).2.field := by
  obtain ⟨hP, N, hN, hinj, hpois⟩ := hM
  obtain ⟨hσ, hr⟩ := hd.2.2.2 N hN
  set bad := toMeasurable N {k : Fld quantumStrip | ¬ StripReadings γ k} with hbad
  have h0 : N bad = 0 := by
    rw [hbad, measure_toMeasurable]
    exact ae_iff.1 (hr.mono fun k hk => hk.2)
  have key : ∀ k : ℕ, ∀ᵐ D ∂M,
      {n | ((D n).1, (D n).2.field) ∈ Ioo (0:ℝ) (k+1) ×ˢ bad} = ∅ := by
    intro k
    set A : Set (ℝ × Fld quantumStrip) := Ioo (0:ℝ) (k+1) ×ˢ bad with hA
    have hAm : MeasurableSet A := measurableSet_Ioo.prod (measurableSet_toMeasurable _ _)
    have hI : ((volume.restrict (Ioi 0)).prod N) A = 0 := by
      rw [hA, Measure.prod_prod, h0, mul_zero]
    obtain ⟨hfin, -, hlaw⟩ := hpois 1 (fun _ => A) (fun _ => hAm)
      (fun i k h => absurd (Subsingleton.elim i k) h) (fun _ => by rw [hI]; exact ENNReal.zero_lt_top)
    obtain ⟨hme, hmap⟩ := hlaw 0
    rw [hI, ENNReal.toNNReal_zero] at hmap
    have h1 : ∀ᵐ c ∂poissonMeasure 0, c = 0 := by
      refine (mem_ae_iff_prob_eq_one (measurableSet_singleton 0)).2 ?_
      rw [poissonMeasure_singleton]
      simp
    rw [← hmap] at h1
    filter_upwards [ae_of_ae_map hme h1, hfin] with D h2 h3
    have h4 := h3 0
    rcases ENat.toNat_eq_zero.1 h2 with h5 | h5
    · exact encard_eq_zero.1 h5
    · exact absurd h4 (encard_eq_top_iff.1 h5)
  filter_upwards [ae_all_iff.2 key, hinj] with D h1 h2 n
  by_contra hn
  obtain ⟨k, hk⟩ := exists_nat_gt (D n).1
  have hmem : n ∈ {n | ((D n).1, (D n).2.field) ∈ Ioo (0:ℝ) (k+1) ×ˢ bad} :=
    ⟨⟨h2.2 n, hk.trans (lt_add_one _)⟩, subset_toMeasurable _ _ hn⟩
  rw [h1 k] at hmem
  exact hmem

end IGBlueprint.Lib.N76_5Tail
