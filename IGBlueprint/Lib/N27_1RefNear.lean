import IGBlueprint.Lib.N27_1RefLaw
import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N2_3Restrict

/-! Node 27.1 (board draft, igc-c2): **Part B, the analytic half of the local equivalence
(better/27.1 step 4).**

* `nearFld_le_comap_restrict`: if `closure R ∩ H` lies in an observation window `Ob`, the field
  near `R` is a function of the restriction of the field to `Ob`.
* `null_near_of_ac_restrict`: so absolute continuity of the restricted laws gives absolute
  continuity on `nearFld R`.
* **`equivalent_restrict_of_shift`**: two half-plane laws `gffLaw hWin s₁`, `gffLaw hWin s₂` are
  equivalent when observed in `Ob`, if `s₁ − s₂` is harmonic on a window `O ⊇ Ob` and tends to zero
  at the bank near `closure Ob` (node 4.1's corridor comparison, `N4_1.equivalent_restrict_half`
  and `N4_1.equivalent_ref_shift`).
* **`null_near_of_shift`**: hence `gffLaw hWin s₂ B = 0 → gffLaw hWin s₁ B = 0` for events `B`
  of the field near `R`. With `s₂` the constant bank mean `eλ`, this is the local equivalence
  clause of `CollarLaw` for one law of the collar field; what remains of step 4 is that, given
  the marked record, the collar field has such a law. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint

namespace RefNear

open LQGMetric RefLaw

/-- a test on the half-plane supported in `Ob`, as a test on `Ob` -/
def toObs {Ob : Window} (ψ : Test hWin) (h : tsupport ψ ⊆ Ob) : Test Ob where
  toFun := ψ
  contDiff' := ψ.contDiff
  hasCompactSupport' := ψ.hasCompactSupport
  tsupport_subset' := h

theorem tsupport_subset_of_vanish {R : Set ℂ} {Ob : Window}
    (hR : ∀ z ∈ closure R, z ∈ (hWin : Set ℂ) → z ∈ points Ob) {ψ : Test hWin}
    (hψ : ∀ x, x ∉ R → ψ x = 0) : tsupport ψ ⊆ Ob := by
  intro z hz
  have hsub : Function.support ψ ⊆ R := fun x (hx : x ∈ Function.support ψ) =>
    by_contra fun h => (Function.mem_support.1 hx) (hψ x h)
  have h1 : z ∈ closure R := closure_mono hsub hz
  exact hR z h1 (ψ.tsupport_subset hz)

/-- **The field near `R` is read from the restriction to `Ob`.** -/
theorem nearFld_le_comap_restrict {R : Set ℂ} {Ob : Window} (hOb : Ob ≤ hWin)
    (hR : ∀ z ∈ closure R, z ∈ (hWin : Set ℂ) → z ∈ points Ob) :
    nearFld R ≤ MeasurableSpace.comap (restrictField (U := hWin) Ob) inferInstance := by
  refine iSup₂_le fun ψ hψ => ?_
  set ψ' := toObs ψ (tsupport_subset_of_vanish hR hψ) with hψ'
  have hval : ∀ z, asTest hWin ψ' z = ψ' z :=
    Classical.epsilon_spec (p := fun φ : Test hWin => ∀ z, φ z = ψ' z) ⟨ψ, fun _ => rfl⟩
  have e : asTest hWin ψ' = ψ := by
    ext z
    exact hval z
  have hT : ∀ T : Fld hWin, T ψ = restrictField Ob T ψ' := fun T => by
    rw [N2_3R.restrictField_apply hOb, e]
  rintro _ ⟨A, hA, rfl⟩
  refine ⟨(fun k : Fld Ob => k ψ') ⁻¹' A, measurable_distOn_apply ψ' hA, ?_⟩
  ext T
  simp only [mem_preimage, hT]

/-- **Absolute continuity of the restricted laws gives it near `R`.** -/
theorem null_near_of_ac_restrict {R : Set ℂ} {Ob : Window} (hOb : Ob ≤ hWin)
    (hR : ∀ z ∈ closure R, z ∈ (hWin : Set ℂ) → z ∈ points Ob) {μ ν : Measure (Fld hWin)}
    (hac : μ.map (restrictField Ob) ≪ ν.map (restrictField Ob)) :
    ∀ B, MeasurableSet[nearFld R] B → ν B = 0 → μ B = 0 := by
  intro B hB hν
  obtain ⟨B', hB', rfl⟩ := nearFld_le_comap_restrict hOb hR B hB
  have hm := N2_3R.measurable_restrictField (U := hWin) hOb
  rw [← Measure.map_apply hm hB'] at hν ⊢
  exact hac hν

/-- **Two half-plane laws whose means differ by a harmonic function vanishing at the bank are
equivalent in an observation window** (node 4.1's corridor comparison). -/
theorem equivalent_restrict_of_shift {O Ob : Window} {s₁ s₂ : ℂ → ℝ}
    (hs₁l : LocallyIntegrableOn s₁ (points hWin)) (hs₂l : LocallyIntegrableOn s₂ (points hWin))
    (hOH : points O ⊆ H) (hObO : points Ob ⊆ points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob) ∩ H ⊆ points O)
    (hne : (points Ob).Nonempty) (hs₁ : ContinuousOn s₁ (points Ob))
    (hs₂ : ContinuousOn s₂ (points Ob))
    (hd : InnerProductSpace.HarmonicOnNhd (fun z => s₁ z - s₂ z) (points O))
    (hloc : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points O ∧
      ∀ t ∈ Ioo (x - r) (x + r), Tendsto (fun z => s₁ z - s₂ z) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    Equivalent ((gffLaw hWin s₁).map (restrictField Ob))
      ((gffLaw hWin s₂).map (restrictField Ob)) := by
  have hcon : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points O := fun x hx => by
    obtain ⟨r, hr, hb, -⟩ := hloc x hx
    exact ⟨r, hr, hb⟩
  have h1 := N4_1.equivalent_restrict_half hs₁l hOH hObO hObc hclO hne hcon
  have h3 := N4_1.equivalent_restrict_half hs₂l hOH hObO hObc hclO hne hcon
  have h2 := N4_1.equivalent_ref_shift hOH hObO hObc hclO (hne.mono hObO) hs₁ hs₂ hd hloc
  exact ⟨h1.1.trans (h2.1.trans h3.2), h3.1.trans (h2.2.trans h1.2)⟩

/-- **The local equivalence near `R` for one law of the collar field.** -/
theorem null_near_of_shift {O Ob : Window} {s₁ s₂ : ℂ → ℝ}
    (hs₁l : LocallyIntegrableOn s₁ (points hWin)) (hs₂l : LocallyIntegrableOn s₂ (points hWin))
    (hOH : points O ⊆ H) (hObO : points Ob ⊆ points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob) ∩ H ⊆ points O)
    (hne : (points Ob).Nonempty) (hs₁ : ContinuousOn s₁ (points Ob))
    (hs₂ : ContinuousOn s₂ (points Ob))
    (hd : InnerProductSpace.HarmonicOnNhd (fun z => s₁ z - s₂ z) (points O))
    (hloc : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points O ∧
      ∀ t ∈ Ioo (x - r) (x + r), Tendsto (fun z => s₁ z - s₂ z) (𝓝[H] (t : ℂ)) (𝓝 0))
    {R : Set ℂ} (hR : ∀ z ∈ closure R, z ∈ (hWin : Set ℂ) → z ∈ points Ob) :
    ∀ B, MeasurableSet[nearFld R] B → gffLaw hWin s₂ B = 0 → gffLaw hWin s₁ B = 0 := by
  have hOb : Ob ≤ hWin := fun z hz => hOH (hObO hz)
  exact null_near_of_ac_restrict hOb hR
    (equivalent_restrict_of_shift hs₁l hs₂l hOH hObO hObc hclO hne hs₁ hs₂ hd hloc).1

end RefNear

end IGBlueprint.Lib.N27_1
