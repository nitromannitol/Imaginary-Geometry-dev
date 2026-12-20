import IGBlueprint.Lib.N29_4MeanVersion
import IGBlueprint.Lib.N29_4ShiftZero

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

theorem n29_4_assembly {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (hF : F.IsRightContinuous)
    (X : Ω → HalfPath) (hX : ∀ᵐ x ∂P, (X x).valid)
    (hA : ∀ t, Measurable[F t] fun x => (X x).η t)
    (q : ℝ) (hq : 0 < q) (hq' : q ≠ 4) (w : Word) (hw : w.legal)
    (d : Steps) (hd : d.valid) (b : ℝ) (hb : ∀ᶠ r in atTop, d.value r = b)
    (h : Ω → HField) (hh : GFF P h d.mean)
    (M : ChordMeans Ω) (hm : IsMeanProcess P F X h M)
    (S : Ω → Set ℝ≥0) (W : Ω → ℝ≥0 → ℝ) (n : Ω → ℝ≥0 → ℤ) (p : ℝ)
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧
      ∀ t ∈ S x, (X x).formula q w b t (W x t) (n x t * p) (M x t))
    (hp : AllowedShifts P F X w S W n p)
    (hc : GreenBrackets P F X M ∨
      (p = 0 ∧ ExteriorCovariance P F X h M ∧
        ∀ᵐ x ∂P, Function.Injective (X x).η ∧ (X x).driven (W x) ∧ S x = univ)) :
    ∃ Y : Ω → Stage, HasLawOn P Y (stageLaw q w) ∧
      ∃ N : ChordMeans Ω, IsMeanProcess P F X h N ∧
        ∀ᵐ x ∂P, (X x).collapse (Y x) ∧
          (∀ t ∈ S x, W x t = (Y x).W ((X x).cap t) ∧
            (0 < (X x).cap t → n x t = 0)) ∧
          ∀ t, (X x).formula q w b t ((Y x).W ((X x).cap t)) 0 (N x t) := by
  letI : IsProbabilityMeasure P := hh.1
  rcases hc with hc | ⟨rfl,hc,hpath⟩
  · obtain ⟨V,hV,hS⟩ := ordinary_dense_read hF hX hA hq hw b hm hc hs hp
    have hS' : ∀ᵐ x ∂P, Dense (S x) ∧ 0 ∈ S x ∧ ∀ t ∈ S x, (X x).formula q w b t (W x t) 0 (M x t) := hS.mono fun x hx => ⟨hx.1,hx.2.1,fun t ht => (hx.2.2 t ht).1⟩
    have hVc : ∀ᵐ x ∂P, Continuous (V x) ∧ EqOn (V x) (W x) (S x) := (hX.and hV).mono fun x hx => ⟨capContinuous_continuous hx.1 hx.2.1,hx.2.2⟩
    have hVa := ordinary_driver_adapted_version hX hA hq hw b hc hS' hVc
    have hG : ∀ᵐ x ∂P, Dense (S x) ∧ Continuous (V x) ∧ |(0:ℝ)| ≤ 0 ∧
        ∀ t ∈ S x, (X x).formula q w b t (V x t) 0 (M x t) := by
      filter_upwards [hS',hVc] with x hx hv
      exact ⟨hx.1,hv.1,by simp,fun t ht => by rw [hv.2 ht]; exact hx.2.2 t ht⟩
    have hd' := green_driven hX hA hq hw b hc (e := fun _ => 0) (le_refl (0:ℝ)) hG hVa (hV.mono fun _ hx => hx.1)
    have hD : ∀ᵐ x ∂P, (X x).driven (V x) ∧ ∀ t, V x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t) := by
      filter_upwards [hX,hd',hG] with x hx hd hg
      exact ⟨hd,continuous_driver_between_edges hx hg.1 hg.2.1 (fun t ht => (hg.2.2.2 t ht).1)⟩
    obtain ⟨Y,hY,hYc⟩ := ordinary_stage hX hA hq hw b hD hVa
      (fun R hR T => green_stopped_first_moment hX hA hw b hc (e := fun _ => 0) (le_refl (0:ℝ)) hG hR T)
    let N : ChordMeans Ω := fun x t φ => ∫ z, (X x).forceMean q w b t ((Y x).W ((X x).cap t)) 0 z * φ z
    have hN := green_mean_version hX hw b hm hc (hG.mono fun _ hx => ⟨hx.1,hx.2.2.2⟩) hd' hYc
    refine ⟨Y,hY,N,hN,?_⟩
    filter_upwards [hYc,hD,hS,hV] with x hy hd hsx hv
    refine ⟨hy.1,fun t ht => ⟨?_,(hsx.2.2 t ht).2⟩,fun t => ⟨?_,fun φ _ => rfl⟩⟩
    · exact (hv.2 ht).symm.trans (congrFun hy.2 t)
    · rw [←show V x t = (Y x).W ((X x).cap t) from congrFun hy.2 t]
      exact hd.2 t
  · have hf : ∀ᵐ x ∂P, ∀ t, (X x).formula q w b t (W x t) 0 (M x t) := by
      filter_upwards [hs,hpath] with x hx hp
      intro t
      simpa using hx.2.2 t (by rw [hp.2.2]; exact mem_univ _)
    have hzero : ∀ᵐ x ∂P, ∀ t ∈ S x, n x t = 0 := by
      rcases hp with ⟨_,hn⟩ | ⟨hp,_⟩
      · exact hn
      · exact False.elim (lt_irrefl _ hp)
    have hcap := hpath.mono fun _ hx => hx.2.1.2.1
    have hD : ∀ᵐ x ∂P, (X x).driven (W x) ∧ ∀ t, W x t ∈ Icc ((X x).edge .left t) ((X x).edge .right t) := (hpath.and hf).mono fun x hx => ⟨hx.1.2.1,fun t => (hx.2 t).1⟩
    obtain ⟨Y,hY,hYc⟩ := ordinary_stage hX hA hq hw b hD
      (exterior_driver_adapted_version hX hA hq hw b hh hm hc hcap hf)
      (fun R hR T => exterior_stopped_first_moment hX hA hw b hh hm hc hcap hf hR T)
    refine ⟨Y,hY,M,hm,?_⟩
    filter_upwards [hYc,hf,hzero] with x hy hf hn
    exact ⟨hy.1,fun t ht => ⟨congrFun hy.2 t,fun _ => hn t ht⟩,
      fun t => by rw [←show W x t = (Y x).W ((X x).cap t) from congrFun hy.2 t]; exact hf t⟩

end IGBlueprint.Lib.N29_4
