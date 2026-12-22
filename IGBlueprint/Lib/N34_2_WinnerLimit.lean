import IGBlueprint.Lib.N34_2_VisitLevels

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- 34.2/12. -/
theorem WinnerLimit (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (j : ℕ) (t : ℝ≥0) :
    let E := fun n i : ℕ => {x | x ∈ d.active j ∧ x ∈ d.active i ∧ d.s j x + t < d.s i x ∧
        ∀ l ≤ n, x ∈ d.active l → d.s j x + t < d.s l x →
          d.time i x < d.time l x ∨ (d.time i x = d.time l x ∧ i ≤ l)}
    ∀ᵐ x ∂d.law P j, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∃! i, i ≤ n ∧ x ∈ E n i ∧ d.s i x < d.s j x + t + ε := by
  intro E
  have h04 : ∀ᵐ x ∂d.law P j, ∀ s t : ℝ, s < t →
      ∃ i, (d.e x).occurs (d.labels i) ∧ (d.e x).level (d.labels i) ∈ Ioo s t := by
    filter_upwards [ae_restrict_of_ae (s := d.active j) hd.2.1] with x hx s t hst
    exact VisitLevels (d.e x) hx.1 d.labels hx.2 s t hst
  have hact : ∀ᵐ x ∂d.law P j, x ∈ d.active j := ae_restrict_mem₀ (hd.2.2 j).1
  filter_upwards [h04, hact, ae_restrict_of_ae (s := d.active j) hd.2.1] with x hx4 hxj hx
  intro ε hε
  obtain ⟨k, hk, hkl⟩ := hx4 (d.s j x + t) (d.s j x + t + ε) (by linarith)
  filter_upwards [eventually_ge_atTop k] with n hn
  set S := (Finset.range (n+1)).filter (fun l => x ∈ d.active l ∧ d.s j x + t < d.s l x)
    with hS
  have hmemS : ∀ l, l ∈ S ↔ l ≤ n ∧ x ∈ d.active l ∧ d.s j x + t < d.s l x := by
    intro l
    rw [hS, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  have hkS : k ∈ S := (hmemS k).2 ⟨hn, hk, hkl.1⟩
  obtain ⟨m, hm, hmin⟩ := S.exists_min_image (fun l => d.time l x) ⟨k, hkS⟩
  set S' := S.filter (fun l => d.time l x = d.time m x) with hS'
  have hne : S'.Nonempty := ⟨m, Finset.mem_filter.2 ⟨hm, rfl⟩⟩
  set i := S'.min' hne with hi
  have hiS' : i ∈ S' := S'.min'_mem hne
  obtain ⟨hiS, hit⟩ := Finset.mem_filter.1 hiS'
  obtain ⟨hin, hia, his⟩ := (hmemS i).1 hiS
  have hE : x ∈ E n i := by
    refine ⟨hxj, hia, his, fun l hl hla hls => ?_⟩
    have hlS : l ∈ S := (hmemS l).2 ⟨hl, hla, hls⟩
    have hle : d.time i x ≤ d.time l x := hit.le.trans (hmin l hlS)
    rcases hle.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, S'.min'_le l (Finset.mem_filter.2 ⟨hlS, h.symm.trans hit⟩)⟩
  have hmono : MonotoneOn (d.e x).A (d.e x).I := hx.1.1.2.2.2.2.2.1
  have hiI : d.time i x ∈ (d.e x).I := (show (d.e x).occurs (d.labels i) from hia).1.1
  have hkI : d.time k x ∈ (d.e x).I := (show (d.e x).occurs (d.labels k) from hk).1.1
  have hik : d.time i x ≤ d.time k x := hit.le.trans (hmin k hkS)
  have hsik : d.s i x ≤ d.s k x := hmono hiI hkI hik
  refine ⟨i, ⟨hin, hE, hsik.trans_lt hkl.2⟩, ?_⟩
  rintro i' ⟨hin', hE', -⟩
  have h1 := hE.2.2.2 i' hin' hE'.2.1 hE'.2.2.1
  have h2 := hE'.2.2.2 i hin hia his
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact absurd h1 (lt_asymm h2)
  · exact absurd h1 h2.symm.not_lt
  · exact absurd h2 h1.symm.not_lt
  · exact le_antisymm h2' h1'

end IGBlueprint.Lib.N34_2
