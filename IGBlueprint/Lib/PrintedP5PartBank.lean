import IGBlueprint.Lib.PrintedP5A4Joint

/-!
# IG IV, Theorem 1.7: a local set and a larger one

A local record `(R, A, M)` contains a smaller one `(R₁, A₁, M₁)`: `R₁` is read from `R`, and the set of `R₁` is a part of the
set of `R`. If the smaller set is connected, then `M` and `M₁` agree at its banks, as seen from the complement of the larger
set (`part_bank`). The larger set need not be connected: for two stopped lines it is their union.

The smaller record, with its mean up to the gauge, is known from the germ of the field at the larger set
(`record_le_germ`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin

variable {p : Seed} {b : Background} {X X₁ : Type} [MeasurableSpace X] [MeasurableSpace X₁]
  {R : Fld b.U → X} {R₁ : Fld b.U → X₁} {A A₁ : Fld b.U → Window} {M M₁ : Fld b.U → Fld b.U}

/-- The smaller record and its mean are known from the germ at the larger set. -/
theorem record_le_germ (hb : offCoreFits b p) (hk : flowing p.q) {prj : X → X₁} (hπ : Measurable prj)
    (hπR : ∀ h, prj (R h) = R₁ h) (hle : ∀ h, A h ≤ A₁ h) (m₁ : LocalRecord b R₁ A₁ M₁) :
    (readSigma b.law fun h => (R₁ h, b.gauge.pin (M₁ h))) ≤ germSigma b R A := by
  have hbv := valid_core hb hk
  have hplane := plane_core hb hk
  obtain ⟨-, f, hf, hA'f⟩ := m₁.reads
  have hsub : ∀ h, b.wall (A₁ h) ⊆ b.wall (A h) := fun h => diff_subset_diff_right (hle h)
  have hs := m₁.germ
  unfold germSigma
  refine le_iInf fun n => ?_
  have hle' : readSigma b.law (fun h => (R₁ h, germPatch b (A₁ h) n h)) ≤
      readSigma b.law (fun h => (R h, germPatch b (A h) n h)) := by
    have := germ_le hbv hplane (Z := R) (prj := prj) hπ (A := A) (A' := A₁) hf
      (hA'f.mono fun h hh => by rw [hπR]; exact hh.symm) hsub n
    simpa only [hπR] using this
  have hpinM := hs.2.2.1
  have hG' : (⨅ n : ℕ, readSigma b.law fun h => (R₁ h, germPatch b (A₁ h) n h)) ≤
      readSigma b.law (fun h => (R h, germPatch b (A h) n h)) := (iInf_le _ n).trans hle'
  refine MeasurableSpace.generateFrom_le fun S hS => ?_
  obtain ⟨hSm, C, ⟨D, hD, rfl⟩, hSC⟩ := hS
  refine MeasurableSpace.measurableSet_generateFrom ⟨hSm, ?_⟩
  have h1 : @Measurable _ _ (knownSigma b.law (observed fun h => (R h, germPatch b (A h) n h))) _ R₁ := by
    intro B hB
    refine ⟨(fun h => (R h, germPatch b (A h) n h)) ⁻¹' ((fun z => prj z.1) ⁻¹' B),
      ⟨_, (hπ.comp measurable_fst) hB, rfl⟩, ae_of_all _ fun h => ?_⟩
    show R₁ h ∈ B ↔ prj (R h) ∈ B
    rw [hπR]
  have h2 : @Measurable _ _ (knownSigma b.law (observed fun h => (R h, germPatch b (A h) n h))) _
      fun h => b.gauge.pin (M₁ h) := by
    intro B hB
    obtain ⟨E, hE, hEe⟩ := hpinM.2 B hB
    have hk' : readSigma b.law (fun h => (R h, germPatch b (A h) n h)) ≤
        knownSigma b.law (observed fun h => (R h, germPatch b (A h) n h)) :=
      MeasurableSpace.generateFrom_le fun _ h => h.2
    obtain ⟨W, hW, hEW⟩ := hk' E (hG' E hE)
    refine ⟨W, hW, ?_⟩
    filter_upwards [hEe, hEW] with x a c
    exact a.trans c
  have h3 := (h1.prodMk h2) hD
  obtain ⟨F, hF, hFe⟩ := h3
  exact ⟨F, hF, by filter_upwards [hSC, hFe] with x a c using a.trans c⟩

/-- **The banks of a part.** At the banks of the smaller set, seen from the complement of the larger one, the two means
agree. -/
theorem part_bank (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) (m₁ : LocalRecord b R₁ A₁ M₁)
    (m : LocalRecord b R A M)
    (h₁ : ∀ᵐ h ∂b.law, b.allowed (A₁ h) ∧ IsCompact (b.wall (A₁ h)) ∧ IsConnected (b.wall (A₁ h)))
    {prj : X → X₁} (hπ : Measurable prj) (hπR : ∀ h, prj (R h) = R₁ h) (hle : ∀ h, A h ≤ A₁ h) :
    ∀ᵐ h ∂b.law, ∀ (f : ℂ → ℂ) (r : ℝ), N30_4Fin.Chart f r →
      (∀ y ∈ Ioo (-r) r, f (y : ℂ) ∈ b.wall (A₁ h)) → MapsTo f (halfDisk r) (points (A h)) → ∀ y ∈ Ioo (-r) r,
        Tendsto (fun x => hvalue (M h) (f x) - hvalue (M₁ h) (f x)) (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 0) := by
  have : IsProbabilityMeasure b.law := prob_core hb hp hk
  obtain ⟨hR, f₁, hf₁, hfR⟩ := m₁.reads
  have hpin : AEMeasurable (fun h => b.gauge.pin (M₁ h)) b.law := m₁.mean.2.2.1.1
  have hG : SplitMean b b.law (germSigma b R A) id A M := m.germ
  have hm : SplitMean b b.law (germSigma b R A) id (fun h => A₁ h ⊓ A h) M := by
    rw [show (fun h => A₁ h ⊓ A h) = A from funext fun h => inf_eq_right.2 (hle h)]
    exact hG
  have k := N30_4Fin.core_conf (P := b.law) (b := b) (h := id) (M₁ := M₁) (M' := M) (M := M) (A₁ := A₁) (A := A)
    (R₁ := fun h => (R₁ h, b.gauge.pin (M₁ h))) (G := germSigma b R A) (germSigma_le b R A)
    (record_le_germ hb hk hπ hπR hle m₁) aemeasurable_id m₁.mean hm (ae_of_all _ fun _ _ => rfl) (hR.prodMk hpin)
    (a := fun r => f₁ r.1) (hf₁.comp measurable_fst) hfR (h₁.mono fun _ h => h.1.1)
    (h₁.mono fun _ h => ⟨h.2.1.isClosed, h.2.2.isPreconnected⟩)
  filter_upwards [k, m.mean.2.2.2.1, m₁.mean.2.2.2.1, h₁] with h a hMh hM₁ hh
  intro f r hc hw hmaps y hy
  have hsub : points (A h) ⊆ points (A₁ h) := hle h
  refine (a hsub f r hc hw hmaps y hy).congr' ?_
  have hO : IsOpen (points (A h)) := (A h).isOpen
  have hOU : points (A h) ⊆ points b.U := fun z hz => hh.1.1 (hsub hz)
  obtain ⟨g, hg, hr⟩ := hMh
  obtain ⟨g', hg', hr'⟩ := hM₁
  have hg'' := hg'.mono hsub
  have hr'' : Represents (M₁ h) (points (A h)) g' := fun φ hφ => hr' φ (hφ.trans hsub)
  filter_upwards [N30_2Fin.halfDisk_mem_nhdsWithin hy] with w hw'
  have hfw := hmaps hw'
  rw [N27_3K1.hvalue_sub hO hOU hg hg'' hr hr'' hfw, N26_2.hvalue_eq hO hOU hg hr hfw,
    N26_2.hvalue_eq hO hOU hg'' hr'' hfw]

end IGBlueprint.PrintedP5
