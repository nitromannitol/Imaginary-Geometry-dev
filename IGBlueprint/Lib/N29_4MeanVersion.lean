import IGBlueprint.Lib.N29_4SurvivingMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- A continuous ordinary dense formula gives the conditional-mean
version on every independently fixed surviving test. -/
theorem green_mean_version {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → HalfPath} (hX : ∀ᵐ x ∂P, (X x).valid)
    {q : ℝ} {w : Word} (hw : w.legal) (b : ℝ)
    {h : Ω → HField} {M : ChordMeans Ω} (hm : IsMeanProcess P F X h M) (hc : GreenBrackets P F X M)
    {S : Ω → Set ℝ≥0} {V : Ω → ℝ≥0 → ℝ}
    (hs : ∀ᵐ x ∂P, Dense (S x) ∧ ∀ t ∈ S x, (X x).formula q w b t (V x t) 0 (M x t))
    (hd : ∀ᵐ x ∂P, (X x).driven (V x))
    {Y : Ω → Stage} (hY : ∀ᵐ x ∂P, (X x).collapse (Y x) ∧ V x = (Y x).W ∘ (X x).cap) :
    IsMeanProcess P F X h (fun x t φ => ∫ z, (X x).forceMean q w b t ((Y x).W ((X x).cap t)) 0 z * φ z) := by
  intro t φ
  filter_upwards [hX,hs,hd,hY,hm t φ,(hc.1 φ).1] with x hx hsx hdx hy hm' hmc hφ
  obtain ⟨T,htT,hT⟩ := compact_survives_later hx φ.hasCompactSupport hφ
  have hsurj : Function.Surjective (X x).cap := fun u => by
    obtain ⟨T,hT⟩ := eventually_atTop.1 (hy.1.2.1.eventually_ge_atTop u)
    obtain ⟨t,_,ht⟩ := cap_range_Icc hx (hT T le_rfl)
    exact ⟨t,ht⟩
  obtain ⟨C,hCc,hCe⟩ := hdx.2.1
  obtain ⟨D,hDe,hDK⟩ := hdx.2.2
  have hCD : C = D := by
    funext u
    obtain ⟨v,rfl⟩ := hsurj u
    exact (congrFun hCe v).symm.trans (congrFun hDe v)
  have hCY : C = (Y x).W := by
    funext u
    obtain ⟨v,rfl⟩ := hsurj u
    exact (congrFun hCe v).symm.trans (congrFun hy.2 v)
  have hCc' : Continuous C := continuousOn_univ.1 (by simpa [hsurj.range_eq] using hCc)
  have hC0 : C 0 = 0 := by
    have he := congrFun hCe 0
    rw [Function.comp_apply,(n29_3 (X x) hx).2.1,hdx.1] at he
    exact he.symm
  have hCl := (surviving_test_continuous hx hCc' hC0 (by rw [hCD]; exact hDK) q hw b T φ hT).mono Iio_subset_Iic_self
  have hl := (survives_iff_lifetime hx φ φ T).1 ⟨hT,hT⟩
  have hmc' : ContinuousOn (fun u => M x u φ) (Iio T) :=
    hmc.mono fun u hu => (WithTop.coe_le_coe.2 (show u ≤ T from hu.le)).trans_lt hl
  have he : EqOn (fun u => M x u φ) (fun u => ∫ z, (X x).forceMean q w b u (C ((X x).cap u)) 0 z*φ z) (Iio T ∩ S x) := by
    intro u hu
    change M x u φ = ∫ z, (X x).forceMean q w b u (C ((X x).cap u)) 0 z*φ z
    rw [←show V x u = C ((X x).cap u) from congrFun hCe u]
    exact (hsx.2 u hu.2).2 φ (hT.trans (exterior_antitone hx hu.1.le))
  have hEq := dense_eq_on_open isOpen_Iio hsx.1 hmc' hCl he htT
  rw [hCY] at hEq
  exact hEq.symm.trans (hm' hφ)

end IGBlueprint.Lib.N29_4
