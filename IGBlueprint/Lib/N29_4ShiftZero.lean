import IGBlueprint.Lib.N29_4ShiftFixed
import IGBlueprint.Lib.N29_4OrdinaryDriverAdapted

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito

/-- Both allowed-shift alternatives give ordinary dense formulas, with
the same capacity-continuous driver and zero integer at positive cuts. -/
theorem ordinary_dense_read {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (hF : F.IsRightContinuous)
    {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid) (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) (b : ℝ)
    {h : Ω → HField} {M : ChordMeans Ω} (hm : IsMeanProcess P F X h M) (hc : GreenBrackets P F X M)
    {S : Ω → Set ℝ≥0} {W : Ω → ℝ≥0 → ℝ} {n : Ω → ℝ≥0 → ℤ} {p : ℝ}
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧
      ∀ t ∈ S x, (X x).formula q w b t (W x t) (n x t*p) (M x t))
    (hp : AllowedShifts P F X w S W n p) :
    ∃ V : Ω → ℝ≥0 → ℝ, (∀ᵐ x ∂P, (X x).capContinuous (V x) ∧ EqOn (V x) (W x) (S x)) ∧
      ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧
        ∀ t ∈ S x, (X x).formula q w b t (W x t) 0 (M x t) ∧ (0 < (X x).cap t → n x t = 0) := by
  rcases hp with ⟨rfl,hn⟩ | ⟨hp0,hsmall,hK⟩
  · have hs' : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧ ∀ t ∈ S x, (X x).formula q w b t (W x t) 0 (M x t) := by
      filter_upwards [hs] with x hx
      simpa using hx
    obtain ⟨V,hV⟩ := ae_ordinary_capacity_driver hX hA hq hw b hc hs'
    exact ⟨V,hV,by filter_upwards [hs',hn] with x hx hn; exact ⟨hx.1,hx.2.1,fun t ht => ⟨hx.2.2 t ht,fun _ => hn t ht⟩⟩⟩
  · obtain ⟨V,e,he,hV,hKr,hS⟩ := shifted_initial_read hF hX hA hq hw b hm hc hs (.inr ⟨hp0,hsmall,hK⟩) hp0
    have hVa : ∀ t, ∃ v : Ω → ℝ, Measurable[F t] v ∧ (fun x => V x t) =ᵐ[P] v := by
      intro t
      by_cases ht : 0 < t
      · exact rightEnd_driver_measurable_version hX hA (hV.mono fun _ hx => hx.1) hKr ht
      · have ht' : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
        subst t
        refine ⟨fun _ => 0,measurable_const,?_⟩
        filter_upwards [hX,hV,hs] with x hx hv hsx
        have hb := (hsx.2.2 0 hsx.2.1).1
        rw [hv.2 hsx.2.1]
        have he0 (s : Side) : (X x).edge s 0 = 0 := ((n29_3 (X x) hx).2.2.2.2.2.1 s).1
        exact le_antisymm (by simpa [he0] using hb.2) (by simpa [he0] using hb.1)
    have hnull (k : ℤ) (hk : k ≠ 0) : P {x | e x = (k:ℝ)*p} = 0 := by
      by_contra hprob
      let D := {x | e x = (k:ℝ)*p}
      have hD : MeasurableSet[F 0] D := by
        letI : MeasurableSpace Ω := F 0
        exact measurableSet_eq_fun he measurable_const
      let Q := (P D)⁻¹ • P.restrict D
      letI : IsProbabilityMeasure Q := ⟨by
        simp only [Q,Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
        exact ENNReal.inv_mul_cancel hprob (measure_ne_top P D)⟩
      have hX' : ∀ᵐ x ∂Q, (X x).valid := Measure.ae_smul_measure (ae_restrict_of_ae hX) _
      have hS' : ∀ᵐ x ∂Q, Dense (S x) ∧ (X x).capContinuous (V x) ∧
          ∀ t ∈ S x, (X x).formula q w b t (V x t) ((k:ℝ)*p) (M x t) := by
        filter_upwards [Measure.ae_smul_measure (ae_restrict_of_ae hV) ((P D)⁻¹),
          Measure.ae_smul_measure (ae_restrict_of_ae hS) ((P D)⁻¹),
          Measure.ae_smul_measure (ae_restrict_mem (F.le 0 D hD)) ((P D)⁻¹)] with x hv hsx hd
        exact ⟨hsx.1,hv.1,fun t ht => by rw [←show e x = (k:ℝ)*p from hd]; exact (hsx.2 t ht).1⟩
      have hVa' : ∀ t, ∃ v : Ω → ℝ, Measurable[usualAugmentation F Q t] v ∧ (fun x => V x t) =ᵐ[Q] v := by
        intro t
        obtain ⟨v,hvm,hve⟩ := hVa t
        exact ⟨v,hvm.mono (le_usualAugmentation F Q t) le_rfl,Measure.ae_smul_measure (ae_restrict_of_ae hve) _⟩
      exact fixed_shift_impossible hX' hA hq hw b (greenBrackets_initial_cond hc hD hprob) hp0 hsmall hk hS' hVa'
    have havoid : ∀ᵐ x ∂P, ∀ k : ℤ, k ≠ 0 → e x ≠ (k:ℝ)*p := ae_all_iff.2 fun k => by
      by_cases hk : k = 0
      · simp [hk]
      · have hne : ∀ᵐ x ∂P, e x ≠ (k:ℝ)*p := ae_iff.2 (by simpa only [not_not] using hnull k hk)
        exact hne.mono fun _ hx _ => hx
    refine ⟨V,hV,?_⟩
    filter_upwards [hX,hs,hV,hS,havoid] with x hx hsx hv hSx ha
    have hzero (t : ℝ≥0) (ht : t ∈ S x) (hc' : 0 < (X x).cap t) : n x t = 0 := by
      by_contra hn
      exact ha (n x t) hn ((hSx.2 t ht).2 hc').symm
    obtain ⟨t,ht,htS⟩ := hSx.1.inter_open_nonempty (Ioi (0:ℝ≥0)) isOpen_Ioi nonempty_Ioi
    have he0 : e x = 0 := by
      rw [←(hSx.2 t htS).2 (cap_pos_of_time_pos hx ht),hzero t htS (cap_pos_of_time_pos hx ht)]
      simp
    exact ⟨hsx.1,hsx.2.1,fun t ht => ⟨by rw [←hv.2 ht,←he0]; exact (hSx.2 t ht).1,hzero t ht⟩⟩

end IGBlueprint.Lib.N29_4
