import IGBlueprint.Lib.N6_4IntChart
import IGBlueprint.Lib.N14_2Alive
import InteractingSLE.Spec.Supplement.BW1InEndDetBase

/-! Node 6.4, interior tips. A live positive anchor for two-chart data.
Before its lifetime a stage swallows a positive real point only by visiting
the real line beyond it. Hence if the real set of a matched chart contains
the positive ray, the first trace up to its stop lies in the chart domain and
the chart carries it onto the second trace up to its stop, every large
positive point is live for the first trace and has a live image for the
second: the real visits of the second trace are images of real visits of the
bounded first trace, and the chart is increasing on its real set. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE
open QuantumZipper (IsForwardSol fwdHull)

/-- **Swallowing needs a visit.** Before its lifetime a stage swallows a
positive real point only by visiting the real line at or beyond it. -/
theorem int_visit_of_not_alive {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {x : ℝ} (hx : 0 < x)
    (hna : ¬ ∃ u, IsForwardSol a.toDrive.realDriver (x : ℂ) t u) :
    ∃ s ≤ t, ∃ r : ℝ, x ≤ r ∧ a.η s = r := by
  obtain ⟨r₀,V,γ,hr,hV,hV0,hγ,hVE,hγE⟩ := N4_6Zip.exists_global_prefix hg hW h0 ht
  let U : ℝ → ℝ := fun s => V (s.toNNReal : ℝ)
  have hUc : Continuous U := hV.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)
  have hUV (s : ℝ) (hs : 0 ≤ s) : U s = V s := by
    change V (s.toNNReal : ℝ) = V s
    rw [Real.coe_toNNReal _ hs]
  have hLT : IsLoewnerTrace U γ := by
    refine ⟨hγ.1,hγ.2.1,fun s hs => ?_⟩
    rw [YuanCorollary13.fwdHull_eq_of_eqOn_Icc hUc hV hs fun r hr => hUV r hr.1]
    exact hγ.2.2 s hs
  have hUnn (y : ℝ) : U (y.toNNReal : ℝ) = U y := by
    change V ((y.toNNReal : ℝ).toNNReal : ℝ) = V (y.toNNReal : ℝ)
    rw [Real.toNNReal_coe]
  have hgen := InteractingSLE.Theorem14.BW1In.isGeneratingTrace_of_isLoewnerTrace hUnn hLT
  have hwc : Continuous (fun s : ℝ≥0 => U s) := hUc.comp NNReal.continuous_coe
  have hw0 : (fun s : ℝ≥0 => U s) 0 = 0 := by
    change U ((0 : ℝ≥0) : ℝ) = 0
    rw [NNReal.coe_zero,hUV 0 le_rfl,hV0]
  have hEq : EqOn (fun s : ℝ => (fun s : ℝ≥0 => U s) s.toNNReal) a.toDrive.realDriver
      (Icc 0 (t : ℝ)) := by
    intro s hs
    change U ((s.toNNReal : ℝ)) = a.toDrive.realDriver s
    rw [hUnn,hUV s hs.1]
    exact hVE ⟨hs.1,hs.2.trans hr.le⟩
  have hsw : ZhanGT4.IsSwallowedBy (fun s : ℝ => (fun s : ℝ≥0 => U s) s.toNNReal) x t := by
    rintro ⟨u,hu⟩
    exact hna ⟨u,(InteractingSLE.Ito.isForwardSol_iff_of_eqOn hEq u).1 hu⟩
  obtain ⟨s,hs,r,hxr,he⟩ := CfNoReturn.exists_visit_of_isSwallowedBy hgen hwc hw0 hx hsw
  have hγs : γ s = a.η s := by
    rw [hγE ⟨s.coe_nonneg,(NNReal.coe_le_coe.2 hs).trans hr.le⟩]
    simp only [Real.toNNReal_coe]
  exact ⟨s,hs,r,hxr,by rw [← hγs]; exact he⟩

/-- **A live anchor for two stages.** -/
theorem exists_int_anchor {v w : Word} (M : MatchChart v w) (hI : Ioi 0 ⊆ M.I) {a b : Stage}
    (hga : a.generated) (hWa : Continuous a.W) (ha0 : a.W 0 = 0)
    (hgb : b.generated) (hWb : Continuous b.W) (hb0 : b.W 0 = 0)
    {t q : ℝ≥0} (htL : (t : ℝ≥0∞) < a.life) (hqL : (q : ℝ≥0∞) < b.life)
    (hsub : ∀ u ≤ t, a.η u ∈ points M.W ∪ Complex.ofReal '' M.I)
    (heq : M.f '' (a.η '' Iic t) = b.η '' Iic q) :
    ∃ y : ℝ, 0 < y ∧ Ioc 0 y ⊆ M.I ∧ (∃ u, IsForwardSol a.toDrive.realDriver (y : ℂ) t u) ∧
      ∃ u, IsForwardSol b.toDrive.realDriver (M.f y) q u := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ≥0) t) (N2_5.continuous_eta_of_generated hga).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl,bot_le⟩)
  have hy₀p : 0 < B + 1 := by linarith
  have hyp : 0 < B + 2 := by linarith
  have hy₀I : B + 1 ∈ M.I := hI hy₀p
  have hyI : B + 2 ∈ M.I := hI hyp
  have hlt2 : (M.f ((B + 1 : ℝ) : ℂ)).re < (M.f ((B + 2 : ℝ) : ℂ)).re :=
    M.mono hy₀I hyI (by linarith)
  refine ⟨B + 2,hyp,fun z hz => hI hz.1,?_,?_⟩
  · by_contra hna
    obtain ⟨s,hs,r,hxr,he⟩ := int_visit_of_not_alive hga hWa ha0 htL hyp hna
    have h1 := hB s ⟨bot_le,hs⟩
    rw [he,Complex.norm_real,Real.norm_eq_abs] at h1
    linarith [le_abs_self r]
  · have hreal : M.f ((B + 2 : ℝ) : ℂ) = (((M.f ((B + 2 : ℝ) : ℂ)).re : ℝ) : ℂ) :=
      Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; exact M.real _ hyI)
    have hpos : 0 < (M.f ((B + 2 : ℝ) : ℂ)).re := by
      have h := M.side (B + 2) hyI Side.right (show 0 < Side.sign Side.right * (B + 2) by
        simp only [Side.sign,one_mul]; exact hyp)
      have h' : 0 < Side.sign Side.right * (M.f ((B + 2 : ℝ) : ℂ)).re := h
      simpa only [Side.sign,one_mul] using h'
    rw [hreal]
    by_contra hna
    obtain ⟨s,hs,r,hxr,he⟩ := int_visit_of_not_alive hgb hWb hb0 hqL hpos hna
    have hz' : (r : ℂ) ∈ M.f '' (a.η '' Iic t) := by rw [heq]; exact ⟨s,hs,he⟩
    obtain ⟨_,⟨u',hu',rfl⟩,he'⟩ := hz'
    rcases hsub u' hu' with hW | ⟨h,hhI,hh⟩
    · have him : (0 : ℝ) < (M.f (a.η u')).im := M.maps hW
      rw [he',Complex.ofReal_im] at him
      exact lt_irrefl 0 him
    · rw [← hh] at he'
      have hhB : h < B + 1 := by
        have h1 := hB u' ⟨bot_le,hu'⟩
        rw [← hh,Complex.norm_real,Real.norm_eq_abs] at h1
        linarith [le_abs_self h]
      have hlt : (M.f h).re < (M.f ((B + 1 : ℝ) : ℂ)).re := M.mono hhI hy₀I hhB
      rw [he',Complex.ofReal_re] at hlt
      linarith

end IGBlueprint.Lib.N6_4
