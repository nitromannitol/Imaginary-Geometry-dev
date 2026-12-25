import MoT.S06P5AC
import MoT.S06P2

/-!
# P5a: at most geometrically many trials in a block of small area (text Theorem 6.3, proof, "Finiteness and entrance", `09-marks.tex` lines 160 to 183)

6.P1b is not used: the area of the band in front of a trial is the left
area two units later less the left area one unit later; these are known at the stopping times `S06P2.wait`, which come before the next trial.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P5A

open Anc6 Sk06 S06P2

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}

/-! ## The bound -/

/-- **6.P5a, successive conditioning** (165 to 183). `σ 0 < σ 1 < …` are legal cuts with radial coordinate at least `r`, and in one gap they are three units apart. If `n` of
them come before the block end `S j` and the components completed there have total area at most `M`, then at most `M/(b e^{γ r})` of the disjoint bands are large; so this has
probability at most `(3/4)ⁿ 2^{M/(b e^{γ r})}`. -/
theorem n6_P5a (E : Exploration γ w P 𝒢 D S H pos) {b r : ℝ} (hb0 : 0 < b)
    (hb : ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime (plus P 𝒢) σ) (A : Set Ω), MeasurableSet[hσ.measurableSpace] A →
      P (A ∩ Legal D S σ ∩ {ω | r ≤ a0 H (tm σ ω) ω}) ≤ 2 * P (A ∩ Legal D S σ ∩ {ω | r ≤ a0 H (tm σ ω) ω} ∩
        {ω | ENNReal.ofReal (b * Real.exp (γ * r)) ≤ qArea γ (cutField H σ ω) packBand}))
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : ∀ m, IsStoppingTime (plus P 𝒢) (σ m))
    (hl : ∀ᵐ ω ∂P, ∀ m, σ m ω ≠ ⊤ → ω ∈ Legal D S (σ m) ∧ r ≤ a0 H (tm (σ m) ω) ω)
    (hs : ∀ᵐ ω ∂P, ∀ m, σ (m + 1) ω ≠ ⊤ → σ m ω < σ (m + 1) ω ∧
      (Together D S ω (tm (σ m) ω) (tm (σ (m + 1)) ω) → pos (tm (σ m) ω) ω + 3 ≤ pos (tm (σ (m + 1)) ω) ω))
    (n j : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    P {ω | (∀ m < n, σ m ω < S j ω) ∧ blockArea D S H γ j ω ≤ ENNReal.ofReal M} ≤
      ENNReal.ofReal ((3 / 4) ^ n * 2 ^ (M / (b * Real.exp (γ * r)))) := by
  have hc : 0 < b * Real.exp (γ * r) := by positivity
  generalize b * Real.exp (γ * r) = c at hb hc ⊢
  cases n with
  | zero =>
    refine prob_le_one.trans ?_
    rw [pow_zero, one_mul, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow one_le_two (by positivity))
  | succ n =>
  choose u hu hu' using fun m => wait_stop E 1 ⟨σ m, hσ m, Eventually.of_forall fun _ => rfl⟩
  choose v hv hv' using fun m => wait_stop E 2 ⟨σ m, hσ m, Eventually.of_forall fun _ => rfl⟩
  choose α hα hα' using fun m => exists_area E (hu m)
  choose β hβ hβ' using fun m => exists_area E (hv m)
  let T : ℕ → Set Ω := fun m => {ω | σ m ω < S j ω}
  let I : ℕ → Set Ω := fun m => {ω | ENNReal.ofReal c + α m ω ≤ β m ω}
  have hI : ∀ m, MeasurableSet (I m) := fun m =>
    measurableSet_le (((hα m).mono (hu m).measurableSpace_le le_rfl).const_add _) ((hβ m).mono (hv m).measurableSpace_le le_rfl)
  have hTF : ∀ m, MeasurableSet[(hσ m).measurableSpace] (T m) := fun m => lt_block E (hσ m) j
  have hT : ∀ m, MeasurableSet (T m) := fun m => (hσ m).measurableSpace_le _ (hTF m)
  -- one good path
  have good : ∀ᵐ ω ∂P, Path γ D S H pos ω ∧ (∀ m, σ m ω ≠ ⊤ → r ≤ a0 H (tm (σ m) ω) ω ∧ ω ∈ Legal D S (σ m) ∧
        (ω ∈ I m ↔ ENNReal.ofReal c ≤ qArea γ (cutField H (σ m) ω) packBand)) ∧
      ∀ m k, m < k → σ k ω ≠ ⊤ → σ m ω ≠ ⊤ ∧ u m ω ≤ σ k ω ∧ v m ω ≤ σ k ω ∧ σ m ω < σ k ω ∧
        (Together D S ω (tm (σ m) ω) (tm (σ k) ω) → pos (tm (σ m) ω) ω + 2 < pos (tm (σ k) ω) ω) := by
    filter_upwards [ae_path E, wait_spec E, hl, hs, ae_all_iff.2 hu', ae_all_iff.2 hv', ae_all_iff.2 hα', ae_all_iff.2 hβ']
      with ω p hw hl hs hu' hv' hα' hβ'
    obtain ⟨h1, h2⟩ := path_facts p (fun l h0 m => (hw l h0 (σ m)).2) hu' hv' (fun m hm => (hl m hm).1) hs
    refine ⟨p, fun m hm => ⟨(hl m hm).2, (hl m hm).1, ?_⟩, fun m k hmk hk => ?_⟩
    · obtain ⟨h3, h4, h5⟩ := h1 m hm
      have hf : leftArea H γ (tm (u m) ω) ω ≠ ⊤ := by
        obtain ⟨g, hg⟩ := p.exists_gap h3.2.1 h3.2.2
        exact ((p.left_le g hg).trans_lt (p.area_lt_top g)).ne
      change ENNReal.ofReal c + α m ω ≤ β m ω ↔ _
      rw [hα' m h3, hβ' m h4, ← h5, add_comm]
      exact ENNReal.add_le_add_iff_left hf
    · obtain ⟨h3, h4, h5, h6⟩ := h2 m k hmk hk
      refine ⟨h3, h4, h5, lt_of_lt_of_le ?_ h5, h6⟩
      have h7 := (hw 2 zero_le_two (σ m)).2 (hl m h3).1
      refine lt_of_le_of_ne (h7.2.1.trans_eq (hv' m)) fun h => ?_
      have h8 := h7.2.2.2
      rw [show tm (wait D S pos 2 (σ m)) ω = tm (σ m) ω by unfold tm; rw [hv' m, h], sub_self] at h8
      norm_num at h8
  have W := weights (P := P) (fun m => (hσ m).measurableSpace_le) hT hI (fun m => ?_) (fun m k hmk => ?_) (fun m A hA => ?_) n
  · -- from the weights to the probability
    have hEv : P {ω | (∀ m < n + 1, σ m ω < S j ω) ∧ blockArea D S H γ j ω ≤ ENNReal.ofReal M} ≤
        (P.restrict (T n)) {ω | ENNReal.ofReal (2 ^ (-(M / c))) ≤ ∏ m ∈ Finset.range (n + 1), wt (I m) ω} := by
      rw [Measure.restrict_apply (measurableSet_le measurable_const (measurable_wts _ fun m _ => hI m))]
      refine measure_mono_ae ?_
      filter_upwards [good] with ω ⟨p, h1, h2⟩ ⟨h3, h4⟩
      have ht : ∀ m < n + 1, σ m ω ≠ ⊤ := fun m hm => (h3 m hm).ne_top
      refine ⟨weight_ge (f := fun m => qArea γ (cutField H (σ m) ω) packBand) hc hM (fun m hm h => (h1 m (ht m hm)).2.2.1 h)
        ((sum_band p (s := fun m => tm (σ m) ω) (fun m hm => (h1 m (ht m hm)).2.1.2) (fun m hm => ?_)
          fun m k hmk hk => (h2 m k hmk (ht k hk)).2.2.2.2).trans h4), h3 n n.lt_succ_self⟩
      rw [← WithTop.coe_lt_coe]
      exact (coe_tm (ht m hm)).trans_lt (h3 m hm)
    have h1 := (mul_meas_ge_le_lintegral (μ := P.restrict (T n)) (measurable_wts (n + 1) fun m _ => hI m)
      (ENNReal.ofReal (2 ^ (-(M / c))))).trans W
    have h2 : ENNReal.ofReal (2 ^ (M / c)) * ENNReal.ofReal (2 ^ (-(M / c))) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
    have h3 : ENNReal.ofReal ((3 / 4) ^ (n + 1)) = (3 / 4) ^ (n + 1) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    refine hEv.trans ?_
    rw [ENNReal.ofReal_mul (by positivity), h3, mul_comm]
    calc _ = ENNReal.ofReal (2 ^ (M / c)) * (ENNReal.ofReal (2 ^ (-(M / c))) * _) := by rw [← mul_assoc, h2, one_mul]
      _ ≤ _ := by gcongr
  · filter_upwards [good] with ω ⟨_, _, h⟩ (h1 : σ (m + 1) ω < S j ω)
    exact (h m (m + 1) m.lt_succ_self h1.ne_top).2.2.2.1.trans h1
  · refine ⟨{ω | ENNReal.ofReal c + {ω | u m ω ≤ σ k ω}.indicator (α m) ω ≤ {ω | v m ω ≤ σ k ω}.indicator (β m) ω},
      measurableSet_le (Measurable.const_add (known (hu m) (hσ k) (hα m)) _) (known (hv m) (hσ k) (hβ m)), ?_⟩
    filter_upwards [good] with ω ⟨_, _, h⟩ (h1 : σ k ω < S j ω)
    obtain ⟨-, h2, h3, -⟩ := h m k hmk h1.ne_top
    simp only [mem_ofPred_eq, indicator, h2, h3, ite_true, I]
  · refine le_trans (measure_mono_ae ?_) ((hb (σ m) (hσ m) (A ∩ T m) (MeasurableSet.inter hA (hTF m))).trans (mul_le_mul_right (measure_mono_ae ?_) 2))
    · filter_upwards [good] with ω ⟨_, h, _⟩ h1
      have h2 := h m (show σ m ω < S j ω from h1.2).ne_top
      exact ⟨⟨h1, h2.2.1⟩, h2.1⟩
    · filter_upwards [good] with ω ⟨_, h, _⟩ h1
      exact ⟨h1.1.1.1, (h m (show σ m ω < S j ω from h1.1.1.1.2).ne_top).2.2.2 h1.2⟩

end MoT.S06P5A
