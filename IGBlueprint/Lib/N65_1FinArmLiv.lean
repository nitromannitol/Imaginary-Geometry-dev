import IGBlueprint.Lib.N62_6FinLin
import IGBlueprint.Lib.N65_1FinSam

/-!
# Node 65.1, `ArmStep`: lines with a finite lifetime

`Liv A Γ ζ τ`: the curve `A` is the path `Γ` with the lifetime `ζ`, read in the clock `τ`. `Liv.tails`: paths which agree after a contact give curves
which run together. (`N62_6Fin.Lin` with a lifetime.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N62_6Fin

/-- The curve `A` is the path `Γ` with the lifetime `ζ`, read in the clock `τ`. -/
structure Liv (A : Curve) (Γ : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) (τ : ℝ → ℝ≥0) : Prop where
  mono : StrictMonoOn τ (Ico 0 1)
  surj : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → ∃ u ∈ Ico (0:ℝ) 1, τ u = t
  lt : ∀ u ∈ Ico (0:ℝ) 1, (τ u : ℝ≥0∞) < ζ
  run : ∀ u ∈ Ico (0:ℝ) 1, A.run u = pt (Γ (τ u))

theorem exists_liv {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : N5_2.Regular Γ ζ) (hi : InjOn Γ {t | (t : ℝ≥0∞) < ζ}) (hl : 0 < ζ) (h0 : (Γ 0).im = 0)
    (him : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ → 0 ≤ (Γ t).im) : ∃ τ, Liv (completedTrace Γ ζ) Γ ζ τ := by
  obtain ⟨τ, H⟩ := N27_4Fin.rides_ct hr hi hl h0 him 1 0
  obtain ⟨φ, hm, hs, -, hrun, hlt⟩ := N27_4Fin.ct_clock hr hi hl
  have hpos : ∀ u ∈ Ico (0:ℝ) 1, (completedTrace Γ ζ).run u ≠ pole := by
    intro u hu
    obtain ⟨w, hw⟩ := hs ⟨u, hu.1, hu.2.le⟩
    have hw' : (φ w : ℝ) = u := congrArg Subtype.val hw
    obtain ⟨h4, h5⟩ := (hlt w).1 (hw' ▸ hu.2)
    have h6 := hrun w
    rw [hw'] at h6
    rw [h6, N5_2.ctFun, ite_eq_left h4]
    exact OnePoint.coe_ne_infty _
  refine ⟨τ, H.mono, H.surj, H.lt, fun u hu => ?_⟩
  have h2 : value ((completedTrace Γ ζ).run u) = Γ (τ u) := H.pos u hu
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hpos u hu)
  rw [← hz] at h2 ⊢
  exact congrArg pt h2

namespace Liv

variable {A B : Curve} {Γ Δ : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞} {τ σ : ℝ → ℝ≥0}

theorem image (h : Liv A Γ ζ τ) {s s' : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ s') (h2 : s' < 1) :
    A.run '' Icc s s' = (fun t => pt (Γ t)) '' Icc (τ s) (τ s') := by
  have hs : s ∈ Ico (0:ℝ) 1 := ⟨h0, h1.trans_lt h2⟩
  have hs' : s' ∈ Ico (0:ℝ) 1 := ⟨h0.trans h1, h2⟩
  ext p; constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : u ∈ Ico (0:ℝ) 1 := ⟨h0.trans hu.1, hu.2.trans_lt h2⟩
    exact ⟨τ u, ⟨h.mono.monotoneOn hs hu' hu.1, h.mono.monotoneOn hu' hs' hu.2⟩, (h.run u hu').symm⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨u, hu, rfl⟩ := h.surj t ((ENNReal.coe_le_coe.2 ht.2).trans_lt (h.lt s' hs'))
    exact ⟨u, ⟨(h.mono.le_iff_le hs hu).1 ht.1, (h.mono.le_iff_le hu hs').1 ht.2⟩, h.run u hu⟩

/-- One curve runs along the other up to its end. -/
theorem along (hA : Liv A Γ ζ τ) (hB : Liv B Δ ξ σ) (iA : A.Simple) (iB : B.Simple) {s r : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (hr : r ∈ Ico (0:ℝ) 1)
    {c : ℝ≥0∞} (hc : c ≤ ξ) (e : {t : ℝ≥0 // τ s ≤ t ∧ (t : ℝ≥0∞) ≤ ζ} ≃o {t : ℝ≥0 // σ r ≤ t ∧ (t : ℝ≥0∞) ≤ c}) (he : ∀ t, Δ (e t) = Γ t) :
    ∃ t' ∈ Icc r 1, Lk A.run B.run s r 1 t' := by
  have iA' : InjOn A.run (Icc 0 1) := iA
  have iB' : InjOn B.run (Icc 0 1) := iB
  have hts : (τ s : ℝ≥0∞) ≤ ζ := (hA.lt s hs).le
  have e0 : (e ⟨τ s, le_rfl, hts⟩ : ℝ≥0) = σ r := by
    refine le_antisymm ?_ (e ⟨τ s, le_rfl, hts⟩).2.1
    have h1 : (σ r : ℝ≥0∞) ≤ c := by
      have := (e ⟨τ s, le_rfl, hts⟩).2
      exact (ENNReal.coe_le_coe.2 this.1).trans this.2
    have h2 : (⟨τ s, le_rfl, hts⟩ : {t : ℝ≥0 // τ s ≤ t ∧ (t : ℝ≥0∞) ≤ ζ}) ≤ e.symm ⟨σ r, le_rfl, h1⟩ := (e.symm ⟨σ r, le_rfl, h1⟩).2.1
    have h3 := e.monotone h2
    rw [e.apply_symm_apply] at h3
    exact h3
  have h1 : ∀ s' ∈ Ioo s 1, ∃ t < 1, Lk A.run B.run s r s' t := fun s' hs' => by
    have hs'1 : s' ∈ Ico (0:ℝ) 1 := ⟨hs.1.trans hs'.1.le, hs'.2⟩
    have h2 : τ s ≤ τ s' := hA.mono.monotoneOn hs hs'1 hs'.1.le
    have hts' : (τ s' : ℝ≥0∞) ≤ ζ := (hA.lt s' hs'1).le
    -- the image is before the end of `B`
    have hlt : ((e ⟨τ s', h2, hts'⟩ : ℝ≥0) : ℝ≥0∞) < ξ := by
      obtain ⟨s'', h3, h4⟩ := exists_between hs'.2
      have hs''1 : s'' ∈ Ico (0:ℝ) 1 := ⟨hs'1.1.trans h3.le, h4⟩
      have h5 : τ s' < τ s'' := hA.mono hs'1 hs''1 h3
      have h6 : (⟨τ s', h2, hts'⟩ : {t : ℝ≥0 // τ s ≤ t ∧ (t : ℝ≥0∞) ≤ ζ}) < ⟨τ s'', h2.trans h5.le, (hA.lt s'' hs''1).le⟩ := h5
      have h7 : (e ⟨τ s', h2, hts'⟩ : ℝ≥0) < e ⟨τ s'', h2.trans h5.le, (hA.lt s'' hs''1).le⟩ := e.strictMono h6
      exact (ENNReal.coe_lt_coe.2 h7).trans_le ((e ⟨τ s'', h2.trans h5.le, (hA.lt s'' hs''1).le⟩).2.2.trans hc)
    obtain ⟨t, ht, h3⟩ := hB.surj (e ⟨τ s', h2, hts'⟩) hlt
    have h4 : r ≤ t := (hB.mono.le_iff_le hr ht).1 (by rw [h3]; exact (e ⟨τ s', h2, hts'⟩).2.1)
    refine ⟨t, ht.2, hs'.1.le, h4, ?_, ?_, ?_⟩
    · rw [hA.run s hs, hB.run r hr, ← he ⟨τ s, le_rfl, hts⟩, e0]
    · rw [hA.run s' hs'1, hB.run t ht, ← he ⟨τ s', h2, hts'⟩, h3]
    · rw [hA.image hs.1 hs'.1.le hs'.2, hB.image hr.1 h4 ht.2, h3]
      ext p; constructor
      · rintro ⟨w, hw, rfl⟩
        have hw' : (w : ℝ≥0∞) ≤ ζ := (ENNReal.coe_le_coe.2 hw.2).trans hts'
        refine ⟨e ⟨w, hw.1, hw'⟩, ⟨(e ⟨w, hw.1, hw'⟩).2.1,
          e.monotone (show (⟨w, hw.1, hw'⟩ : {t : ℝ≥0 // τ s ≤ t ∧ (t : ℝ≥0∞) ≤ ζ}) ≤ ⟨τ s', h2, hts'⟩ from hw.2)⟩, ?_⟩
        show pt (Δ _) = pt (Γ _)
        rw [he]
      · rintro ⟨w, hw, rfl⟩
        have h5 : σ r ≤ w := hw.1
        have h6 : (w : ℝ≥0∞) ≤ c := (ENNReal.coe_le_coe.2 hw.2).trans (e ⟨τ s', h2, hts'⟩).2.2
        have h7 : e.symm ⟨w, h5, h6⟩ ≤ ⟨τ s', h2, hts'⟩ := by
          rw [e.symm_apply_le]; exact hw.2
        refine ⟨e.symm ⟨w, h5, h6⟩, ⟨(e.symm ⟨w, h5, h6⟩).2.1, h7⟩, ?_⟩
        show pt (Γ _) = pt (Δ _)
        rw [← he, e.apply_symm_apply]
  obtain ⟨t, ht, h2⟩ := Lk.closed' (run_c A).continuousOn (iA'.mono (Icc_subset_Icc hs.1 le_rfl)) (run_c B).continuousOn
    (iB'.mono (Ico_subset_Icc_self.trans (Icc_subset_Icc hr.1 le_rfl))) hs.2 h1
  exact ⟨t, ⟨h2.let_, ht⟩, h2⟩

/-- **Paths which agree after a contact** give curves which run together. -/
theorem tails (hA : Liv A Γ ζ τ) (hB : Liv B Δ ξ σ) (iA : A.Simple) (iB : B.Simple) {s r : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (hr : r ∈ Ico (0:ℝ) 1)
    (h : AgreeAsCurvesAfter Γ ζ (τ s) Δ ξ (σ r)) : Tails A B s r := by
  obtain ⟨a, c, h1, h2, h3, h4, h5, e, he⟩ := h
  rcases h5 with rfl | rfl
  · exact Or.inl (hA.along hB iA iB hs hr h4 e he)
  · obtain ⟨t, ht, k⟩ := hB.along hA iB iA hr hs h2 e.symm (fun t => by rw [← he (e.symm t), e.apply_symm_apply])
    exact Or.inr ⟨t, ht, k.symm⟩

end Liv

end IGBlueprint.Lib.N65_1Fin.ArmS
