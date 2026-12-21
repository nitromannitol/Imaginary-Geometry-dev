import IGBlueprint.Lib.N21_3ActualCenterCross
import IGBlueprint.Lib.N21_3CenterCrossRate
import IGBlueprint.Lib.N21_3LiftBrownian

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N2_2Ito InteractingSLE

theorem center_density_martingale {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {T : ℝ≥0} {S : Set (PlanePair p)} (hS : MeasurableSet[recFilt J p.ρ 0] S)
    (hSa : ∀ x ∈ S,x.1.admissible)
    {Y L C : ℝ → PlanePair p → ℝ} (hYm : ∀ u,Measurable (Y u)) (hLm : ∀ u,Measurable (L u))
    (hCm : ∀ u,0  ≤  u → u ≤ (T:ℝ) → Measurable[recFilt J p.ρ u] (C u))
    {b ψ : LQGMetric.TestOn puncPlane}
    (hCe : ∀ u,0 ≤ u → u ≤ (T:ℝ) → C u=ᵐ[J] fun x=>planeCross x.1 u b ψ)
    {K : ℝ} (hK : 0 ≤ K) (hC0 : ∀ x ∈ S,|planeCross x.1 0 b ψ| ≤ K)
    {trg : ℝ → ℝ} (htrg : ∀ x,|trg x| ≤ 1) (htrgc : Continuous trg) {c : ℝ}
    (hRate : ∀ x ∈ S,∀ u ∈ Icc 0 (T:ℝ),planeCross x.1 0 b ψ-planeCross x.1 u b ψ=
      ∫ v in (0:ℝ)..u,centerCrossDens trg c x.1 v)
    (hCross : Martingale (fun (t : ℝ≥0) x=>S.indicator (Y (min (t:ℝ) T)) x*(L (min (t:ℝ) T) x-L 0 x)+
      S.indicator (C (min (t:ℝ) T)) x) (recFiltNN J p.ρ) J) :
    ∃ N : Set (PlanePair p),MeasurableSet N ∧ J N=0 ∧
      Martingale (fun (t : ℝ≥0) x=>(S\N).indicator (Y (min (t:ℝ) T)) x*(S\N).indicator
        (fun y=>L (min (t:ℝ) T) y-L 0 y) x-
        ∫ u in (0:ℝ)..t,(S\N).indicator (fun y=>(Icc 0 (T:ℝ)).indicator (centerCrossDens trg c y.1) u) x)
        (recFiltNN J p.ρ) J := by
  letI := hJ.1
  let F := recFiltNN J p.ρ
  let α (u : ℝ) (x : PlanePair p) := (Icc 0 (T:ℝ)).indicator (centerCrossDens trg c x.1) u
  let V (u : ℝ) (x : PlanePair p) := planeCross x.1 u b ψ
  let W (t : ℝ≥0) := C (min (t:ℝ) T)
  have hWe (t : ℝ≥0) : W t=ᵐ[J] V (min (t:ℝ) T) := hCe _ (le_min t.2 T.2) (min_le_right _ _)
  have hW : StronglyAdapted F W := fun t=>((hCm _ (le_min t.2 T.2) (min_le_right _ _)).mono ((recFilt J p.ρ).mono (min_le_left _ _)) le_rfl).stronglyMeasurable
  have hC0e := hCe 0 le_rfl T.2
  have hGood : ∀ᵐ x∂J,C 0 x=V 0 x ∧ ∀ q : ℚ,W (q:ℝ).toNNReal x=V (min ((((q:ℝ).toNNReal:ℝ≥0):ℝ)) T) x := by
    filter_upwards [hC0e,ae_all_iff.2 (fun q : ℚ=>hWe (q:ℝ).toNNReal)] with x hx hw
    exact ⟨hx,hw⟩
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hGood)
  have hN' (x : PlanePair p) (hx : x∉N) : C 0 x=V 0 x ∧ ∀ q : ℚ,W (q:ℝ).toNNReal x=V (min ((((q:ℝ).toNNReal:ℝ≥0):ℝ)) T) x := by
    by_contra hnot
    exact hx (hN hnot)
  have hcut (x : PlanePair p) (hx : x ∈ S\N) :=
    cut_facts (T:=(T:ℝ)) (D:=Real.exp (T:ℝ)*|c|) (by positivity)
      (continuousOn_centerCrossDens htrgc c (hSa x hx.1) T.2)
      (fun u hu=>centerCrossDens_abs htrg c x.1 hu.2)
  have hV (x : PlanePair p) (hx : x ∈ S\N) (s : ℝ) (hs : 0 ≤ s) :
      (∫ u in (0:ℝ)..s,α u x)=V 0 x-V (min s T) x := by
    have h := integral_indicator_Icc T.2 hs (hcut x hx).2.2
    change (∫ u in (0:ℝ)..s, (Icc 0 (T:ℝ)).indicator (centerCrossDens trg c x.1) u)=_ at h
    exact h.trans (hRate x hx.1 _ ⟨le_min hs T.2,min_le_right _ _⟩).symm
  have hM : Martingale (fun (t : ℝ≥0)=>S.indicator (fun x=>Y (min (t:ℝ) T) x*(L (min (t:ℝ) T) x-L 0 x)+W t x)) F J := by
    convert hCross using 1
    funext t x
    by_cases hx:x ∈ S <;> simp [hx,W]
  have hg := (hCm 0 le_rfl T.2).stronglyMeasurable
  have hgb : ∀ᵐ x∂J,x ∈ S → |C 0 x| ≤ K := hC0e.mono fun x hx hxS=>by rw [hx];exact hC0 x hxS
  refine ⟨N,hNm,hN0,?_⟩
  exact (bracket_mart_of (𝓕:=F) (fun t f hf hfa=>stronglyMeasurable_recFiltNN t hf hfa)
    hK hS hNm hN0 hYm (fun u=>(hLm u).sub (hLm 0))
    (fun x hx=>(hcut x hx).2.2) hV hg hC0e (fun x hx=>(hN' x hx.2).1)
    hgb hW hWe (fun x hx=>(hN' x hx.2).2) hM).1

end IGBlueprint.Lib.N21_3
