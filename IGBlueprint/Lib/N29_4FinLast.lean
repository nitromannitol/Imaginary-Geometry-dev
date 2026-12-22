import IGBlueprint.Lib.N29_4FinSetup
import IGBlueprint.Lib.N29_4FinEvol
import IGBlueprint.Lib.N29_4FinNext

/-! # Node 29.4: the shift vanishes, and the mean process at every time -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {ω : Ω} {t : ℝ≥0} {q b p : ℝ}
  {hf : Ω → HField} {Mf : ChordMeans Ω} {S : Ω → Set ℝ≥0} {W : Ω → ℝ≥0 → ℝ} {n : Ω → ℝ≥0 → ℤ}
  {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {a : HalfPath} {φ : HTest}

/-- **The shift vanishes and the path is a full Loewner chain.** -/
theorem exists_glob [IsProbabilityMeasure P] (hc : Core P F X q w b G Wb e) (hfl : FlatW X G Wb)
    (hR : ∀ ω ∈ G, Rd (X ω) q w b p (Mf ω) (S ω) (W ω) (n ω) (Wb ω) (e ω))
    (hw : w.legal) (hq : 0 < q) (hF : F.IsRightContinuous) (hp : AllowedShifts P F X w S W n p) :
    ∃ G' ⊆ G, Glob P F X q w b G' Wb ∧ ∀ ω ∈ G', e ω = 0 := by
  obtain ⟨G₁, hs₁, hc₁, hf₁, hch₁⟩ := exists_chain hc hfl hw hq
  have h1 : ∀ᵐ ω ∂P, ω ∈ G₁ → (∃ t, 0 < (X ω).cap t) → e ω = 0 := by
    rcases hp with ⟨rfl, -⟩ | ⟨hp, hcum, -⟩
    · refine ae_of_all _ fun ω hω _ => ?_
      obtain ⟨ν, h, -⟩ := (hR ω (hs₁ hω)).shift
      rw [h, mul_zero]
    · have h2 : ∀ᵐ ω ∂P, ∀ ν : ℤ, ν ≠ 0 → ω ∈ G₁ → (∃ t, 0 < (X ω).cap t) → e ω ≠ ν * p := by
        refine ae_all_iff.2 fun ν => ?_
        by_cases hν : ν = 0
        · exact ae_of_all _ fun ω h => absurd hν h
        · have h3 : p ≤ |(ν : ℝ) * p| := by
            rw [abs_mul, abs_of_pos hp]
            have : (1 : ℝ) ≤ |(ν : ℝ)| := by exact_mod_cast Int.one_le_abs hν
            nlinarith
          filter_upwards [shift_zero hc₁ hf₁ hch₁ hw hq hF hp hcum h3] with ω h _ using h
      filter_upwards [h2] with ω h hω hcap
      obtain ⟨ν, h3, -⟩ := (hR ω (hs₁ hω)).shift
      by_cases hν : ν = 0
      · rw [h3, hν, Int.cast_zero, zero_mul]
      · exact absurd h3 (h ν hν hω hcap)
  obtain ⟨G₂, hs₂, hc₂, h2⟩ := hc₁.refine hw h1
  have hc₂' : Core P F X q w b G₂ Wb fun _ => 0 := hc₂.congr_e fun ω hω h => h2 ω hω (hs₂ hω) h
  have hch₂ : Chain X G₂ Wb := fun ω hω => hch₁ ω (hs₂ hω)
  obtain ⟨G₃, hs₃, hc₃, h3⟩ := hc₂'.refine hw (cap_unbdd hc₂' hch₂ hw hq)
  refine ⟨G₃, hs₃.trans (hs₂.trans hs₁), ⟨hc₃, hf₁.sub (hs₃.trans hs₂), fun ω hω => hch₂ ω (hs₃ hω),
    isUpperSet_empty, fun ω hω u => (h3 ω hω u).imp fun t h => Or.inl h⟩, fun ω hω => ?_⟩
  obtain ⟨t, ht⟩ := h3 ω hω 0
  exact h2 ω (hs₃ hω) (hs₂ (hs₃ hω)) ⟨t, ht⟩

theorem int_eq (ha : a.valid) (hs : a.survives φ t) (W e : ℝ) :
    ∫ z, a.forceMean q w b t W e z * φ z = ∫ z, Nz a q w b t W e z * φ z := by
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ tsupport φ
  · simp only [forceMean_eq ha q w b W e (hs hz)]
  · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]

theorem surv_anti (ha : a.valid) {s : ℝ≥0} (hst : s ≤ t) (hs : a.survives φ t) : a.survives φ s := by
  unfold HalfPath.survives at hs ⊢
  rw [ext_eq ha] at hs ⊢
  exact hs.trans (ext_anti hst)

/-- **The driven mean agrees with the mean process at every time** at which the test function survives. -/
theorem mean_eq {u : ℝ → ℝ} {S : Set ℝ≥0} {W Wb : ℝ≥0 → ℝ} {n : ℝ≥0 → ℤ} {m : ℝ≥0 → HTest → ℝ}
    (h : ∀ T, Drv a u Wb T) (hw : w.legal) (hR : Rd a q w b p m S W n Wb 0)
    (hm : ContinuousOn (fun t => m t φ) {t | (t : WithTop ℝ≥0) < a.lifetime φ φ}) (hs : a.survives φ t) :
    ∫ z, a.forceMean q w b t (Wb t) 0 z * φ z = m t φ := by
  have ha := (h t).val
  obtain ⟨t', ht', hs'⟩ := surv_next h hs
  have hS : ∀ s < t', (s : WithTop ℝ≥0) < a.lifetime φ φ := fun s hs => lt_lifetime hs fun r hr =>
    ⟨surv_anti ha hr.le hs', surv_anti ha hr.le hs'⟩
  have h1 := hm.mono (t := Iio t') hS
  have h2 := (mean_cont (q := q) (b := b) (e := 0) (h t') hw hs').mono (Iio_subset_Iic_self)
  have h3 : EqOn (fun s => ∫ z, Nz a q w b s (Wb s) 0 z * φ z) (fun s => m s φ) (Iio t' ∩ S) := by
    rintro s ⟨hst, hsS⟩
    have h4 := (hR.form s hsS).2 φ (surv_anti ha (le_of_lt hst) hs')
    simp only
    rw [h4, int_eq ha (surv_anti ha (le_of_lt hst) hs'), hR.eq s hsS]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rcases eq_or_ne (a.cap s) 0 with h5 | h5
    · rw [Nz_flat ha h5 0]
    · rw [hR.hs s hsS (pos_iff_ne_zero.2 h5)]
  have hcl : t ∈ closure (Iio t' ∩ S) := hR.dense.open_subset_closure_inter isOpen_Iio ht'
  rw [int_eq ha hs]
  have hne : (𝓝[Iio t' ∩ S] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine tendsto_nhds_unique (l := 𝓝[Iio t' ∩ S] t) ((h2 t ht').mono inter_subset_left)
    (((h1 t ht').mono inter_subset_left).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs using (h3 hs).symm

end IGBlueprint.Lib.N29_4Fin
