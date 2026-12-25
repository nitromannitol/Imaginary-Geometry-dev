import MoT.S06P5B
import MoT.S06P4B
import MoT.S06P5A
import MoT.S06P4BR

/-!
# P5, part C: both ends of every gap (text 09-marks 151 to 194)

The trials of the level `ε` in one increasing sequence of stopping times (`S06P5V`); the bound of `S06P5A.n6_P5a` with the constant of `S06P4B.packing_of` does
not depend on `ε`; Fatou. So almost surely it does not happen that for every `n` all small `ε` have `n` trials in a block.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P5

open Anc6 Sk06 S06P2

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- Fatou for events, with no measurability. -/
theorem measure_eventually_le {E : ℕ → Set Ω} {c : ℝ≥0∞} (h : ∀ l, P (E l) ≤ c) : P {ω | ∀ᶠ l in atTop, ω ∈ E l} ≤ c := by
  have e : {ω | ∀ᶠ l in atTop, ω ∈ E l} = ⋃ L : ℕ, ⋂ l, ⋂ _ : L ≤ l, E l := by
    ext ω; simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
  have hm : Monotone fun L : ℕ => ⋂ l, ⋂ _ : L ≤ l, E l := fun L L' hL =>
    iInter_mono fun l => iInter_mono' fun hl => ⟨hL.trans hl, subset_rfl⟩
  rw [e, hm.measure_iUnion]
  exact iSup_le fun L => (measure_mono (iInter₂_subset L le_rfl)).trans (h L)

/-- The number of trials in a block does not grow without bound as `ε ↓ 0`. -/
theorem ae_not_many (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos) (r : ℝ) (j : ℕ) :
    ∀ᵐ ω ∂P, ¬ ∀ n : ℕ, ∀ᶠ l in atTop, ∃ f : Fin n → ℝ≥0, Function.Injective f ∧
      ∀ i, f i ∈ vals (trials γ D S H pos r (eps l)) ω ∧ f i < S j ω := by
  obtain ⟨Z, hZ0, hZ⟩ := S06P3.uniform_mass hγ (1 / 2) (by norm_num)
  obtain ⟨b, hb0, hb⟩ := S06P4B.packing_of (w := w) hγ hZ0 hZ
  have h1 : ∀ (l : ℕ) (q : ℕ × ℕ), StopAE P 𝒢 (trials γ D S H pos r (eps l) q) := fun l q =>
    trial_stop E r (obs_stop E (eps_pos l) q.1) q.2
  choose τ hτ hτ' using h1
  let σ : ℕ → ℕ → Ω → WithTop ℝ≥0 := fun l m ω => nthTime (vals (τ l) ω) m
  have hσ : ∀ l m, IsStoppingTime (plus P 𝒢) (σ l m) := fun l m => stop_nth (hτ l) m
  have hv : ∀ᵐ ω ∂P, ∀ l, vals (τ l) ω = vals (trials γ D S H pos r (eps l)) ω := by
    filter_upwards [ae_all_iff.2 fun l => ae_all_iff.2 (hτ' l)] with ω h l
    unfold vals
    simp only [h]
  have hR := S06P4B.right_end hw' hγ E
  -- the bound, uniform in `ε`
  have hbd : ∀ (n M l : ℕ), P {ω | (∀ m < n, σ l m ω < S j ω) ∧ blockArea D S H γ j ω ≤ ENNReal.ofReal M} ≤
      ENNReal.ofReal ((3 / 4) ^ n * 2 ^ ((M : ℝ) / (b * Real.exp (γ * r)))) := fun n M l => by
    refine S06P5A.n6_P5a E hb0 (fun ρ hρ A hA => hb Ω mΩ P inferInstance 𝒢 D S H pos E ρ hρ r A hA) (hσ l) ?_ ?_ n j M.cast_nonneg
    · filter_upwards [ae_path E, hv, hR] with ω p h hlim m hm
      have hA := trials_finite p hlim (eps_pos l) r
      rw [← h l] at hA
      obtain ⟨t, ht, ht'⟩ := nth_mem hA hm
      rw [h l] at ht
      obtain ⟨h2, h3, h4⟩ := trials_legal p ht
      have e : σ l m ω = t := ht'
      exact ⟨legal_coe e h2 h3, by rw [tm_eq e]; exact h4⟩
    · filter_upwards [ae_path E, hv, hR] with ω p h hlim m hm
      have hA := trials_finite p hlim (eps_pos l) r
      rw [← h l] at hA
      have hm' : σ l m ω ≠ ⊤ := ne_top_of_le_ne_top hm (nth_mono hA m.le_succ)
      have hlt : σ l m ω < σ l (m + 1) ω := nth_lt_succ hA hm'
      refine ⟨hlt, ?_⟩
      obtain ⟨t, ht, ht'⟩ := nth_mem hA hm'
      obtain ⟨u, hu, hu'⟩ := nth_mem hA hm
      have e : σ l m ω = t := ht'
      have e' : σ l (m + 1) ω = u := hu'
      rw [tm_eq e, tm_eq e']
      rw [e, e'] at hlt
      rw [h l] at ht hu
      exact trials_sep p (eps_pos l) ht hu (WithTop.coe_lt_coe.1 hlt)
  -- Fatou
  have h0 : ∀ M : ℕ, P {ω | (∀ n : ℕ, ∀ᶠ l in atTop, ∀ m < n, σ l m ω < S j ω) ∧ blockArea D S H γ j ω ≤ ENNReal.ofReal M} = 0 := fun M => by
    refine le_antisymm ?_ bot_le
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal ((3 / 4) ^ n * 2 ^ ((M : ℝ) / (b * Real.exp (γ * r))))) atTop (𝓝 0) := by
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_const
        ((2 : ℝ) ^ ((M : ℝ) / (b * Real.exp (γ * r))))
      rw [zero_mul] at h2
      have h3 := ENNReal.tendsto_ofReal h2
      rwa [ENNReal.ofReal_zero] at h3
    refine ge_of_tendsto' hlim fun n => ?_
    refine (measure_mono ?_).trans (measure_eventually_le (hbd n M))
    exact fun ω hω => (hω.1 n).mono fun l hl => ⟨hl, hω.2⟩
  filter_upwards [ae_path E, hv, hR, ae_all_iff.2 fun M => measure_eq_zero_iff_ae_notMem.1 (h0 M)] with ω p h hlim hM hbad
  obtain ⟨M, hM'⟩ := ENNReal.exists_nat_gt (p.finite j).ne
  refine hM M ⟨fun n => ?_, by rw [ENNReal.ofReal_natCast]; exact hM'.le⟩
  filter_upwards [hbad n] with l hl m hm
  obtain ⟨f, hf, hf'⟩ := hl
  have hA := trials_finite p hlim (eps_pos l) r
  show nthTime (vals (τ l) ω) m < S j ω
  rw [h l]
  exact nth_lt_of_many hA f hf hf' hm

/-- **6.P5, both ends, and finitely many components above a level** (09-marks 156 to 194). -/
theorem n6_P5 : ∀ {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E : Exploration γ w P 𝒢 D S H pos),
    ∀ᵐ ω ∂P, (∀ g : Gap D S ω, Tendsto (mode 0 (H g.mid ω)) atTop atBot ∧ Tendsto (mode 0 (H g.mid ω)) atBot atBot) ∧
      ∀ (r : ℝ) (j : ℕ), {g : Gap D S ω | g.1.2 ≤ S j ω ∧ ∃ x, r ≤ mode 0 (H g.mid ω) x}.Finite := by
  intro γ w Ω mΩ P _ 𝒢 D S H pos hγ hw hw' E
  filter_upwards [ae_path E, S06P4B.right_end hw' hγ E, ae_all_iff.2 fun q : ℕ => ae_all_iff.2 fun j => ae_not_many hγ hw hw' E (-(q : ℝ)) j]
    with ω p hR hN
  refine ⟨fun g => ⟨hR g, ?_⟩, fun r j => ?_⟩
  · refine tendsto_atBot.2 fun c => ?_
    by_contra hn
    obtain ⟨q, hq⟩ := exists_nat_ge (-c)
    obtain ⟨j, hj⟩ := p.exhaust g.1.2
    refine hN q j (many_left p g hj ((not_eventually.1 hn).mono fun x hx => ?_))
    linarith [not_le.1 hx]
  · by_contra hn
    obtain ⟨q, hq⟩ := exists_nat_ge (-r)
    refine hN q j (many_gaps p (Set.Infinite.mono ?_ hn))
    rintro g ⟨h1, x, hx⟩
    exact ⟨h1, x, by linarith⟩

end MoT.S06P5
