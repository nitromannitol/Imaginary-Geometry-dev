import IGBlueprint.Lib.SemimartComp
import IGBlueprint.Lib.SemimartLoc

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Classical
namespace IGBlueprint.Lib.N21_3
open Semimart

theorem brGen_congr_local {ι : Type} [Fintype ι] [DecidableEq ι]
    {F G U V : (ι → ℝ) → ℝ} {x : ι → ℝ} (hF : F=ᶠ[𝓝 x] G) (hU : U=ᶠ[𝓝 x] V)
    (a : ι → ι → ℝ) : brGen F U x a=brGen G V x a := by
  unfold brGen D1
  rw [hF.fderiv_eq,hU.fderiv_eq]

/-- Smooth images of a globally bounded Itô process with densities
vanishing after a fixed horizon. The cutoff is exact on the reached set. -/
theorem ItoData_comp_smooth_bdd {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : ℝ≥0 → Ω → ι → ℝ} {M : ι → ℝ≥0 → Ω → ℝ} {b : ι → ℝ → Ω → ℝ}
    {a : ι → ι → ℝ → Ω → ℝ} {K : ℝ} (h : ItoData P F X M b a K) {T : ℝ≥0}
    (hbT : ∀ i u x,(T:ℝ)<u→b i u x=0) (haT : ∀ i j u x,(T:ℝ)<u→a i j u x=0)
    (hpsd : ∀ u x (v : ι → ℝ),0≤∑ i,∑ j,a i j u x*(v i*v j))
    {R : ℝ} (hR : 0≤R) (hX : ∀ t x,‖X t x‖≤R)
    {f : κ → (ι → ℝ) → ℝ} (hf : ∀ i,ContDiff ℝ 3 (f i)) :
    ∃ K',ItoData P F (fun t x i=>f i (X t x)) (fun i=>itoProc (f i) X b a)
      (fun i u x=>itoGen (f i) (X u.toNNReal x) (fun j=>b j u x) (fun j l=>a j l u x))
      (fun i j u x=>brGen (f i) (f j) (X u.toNNReal x) (fun k l=>a k l u x)) K' := by
  choose g hg hgc hge using (fun i=>ItoData.exists_cutoff (hf i) hR)
  choose C hC h0 h1 h2 hL using (fun i=>exists_bounds_of_hasCompactSupport (hg i) (hgc i))
  let D := ∑ i,C i
  have hD : 0≤D := Finset.sum_nonneg (fun i _=>hC i)
  have hCD (i : κ) : C i≤D := Finset.single_le_sum (f:=C) (fun i _=>hC i) (Finset.mem_univ i)
  obtain ⟨K',hh⟩ := h.comp hbT haT hpsd hg hD (fun i x=>(h0 i x).trans (hCD i))
    (fun i x=>(h1 i x).trans (hCD i)) (fun i x=>(h2 i x).trans (hCD i))
    (fun i x y=>(hL i x y).trans (mul_le_mul_of_nonneg_right (hCD i) (norm_nonneg _)))
  have he (i : κ) (t : ℝ≥0) (x : Ω) := hge i (X t x) (hX t x)
  have he0 : (fun t x i=>g i (X t x))=(fun t x i=>f i (X t x)) := by
    funext t x i
    exact (he i t x).eq_of_nhds
  have he1 : (fun i u x=>itoGen (g i) (X u.toNNReal x) (fun j=>b j u x) (fun j l=>a j l u x))=
      (fun i u x=>itoGen (f i) (X u.toNNReal x) (fun j=>b j u x) (fun j l=>a j l u x)) := by
    funext i u x
    exact ItoData.itoGen_congr (he i u.toNNReal x) _ _
  have he2 : (fun i j u x=>brGen (g i) (g j) (X u.toNNReal x) (fun k l=>a k l u x))=
      (fun i j u x=>brGen (f i) (f j) (X u.toNNReal x) (fun k l=>a k l u x)) := by
    funext i j u x
    exact brGen_congr_local (he i u.toNNReal x) (he j u.toNNReal x) _
  have heM : (fun i=>itoProc (g i) X b a)=(fun i=>itoProc (f i) X b a) := by
    funext i t x
    unfold itoProc genInt
    rw [(he i t x).eq_of_nhds]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    exact congrFun (congrFun (congrFun he1 i) u) x
  rw [he0,he1,he2,heM] at hh
  exact ⟨K',hh⟩

end IGBlueprint.Lib.N21_3
