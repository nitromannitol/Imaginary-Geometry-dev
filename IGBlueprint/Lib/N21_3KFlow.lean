import IGBlueprint.Lib.N21_3KPath
import IGBlueprint.Lib.N21_3ItoFVAppend
import IGBlueprint.Lib.SemimartExit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex ProbabilityTheory
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib Semimart

def kVel (e : PlaneRay) (u : ℝ) : ℂ := 2*(Real.exp u:ℂ)*cis (e.U u)

theorem continuous_kVel {e : PlaneRay} (he : e.admissible) : Continuous (kVel e) := by
  have hU : Continuous e.U := continuous_iff_continuousAt.2 fun u=>
    ((he.2 (u+1)).1.2.1).continuousAt (Iic_mem_nhds (by linarith))
  unfold kVel cis
  fun_prop

theorem norm_kVel (e : PlaneRay) (u : ℝ) : ‖kVel e u‖=2*Real.exp u := by
  simp [kVel,norm_mul,Lib.norm_cis,Complex.norm_real,abs_of_nonneg (Real.exp_pos u).le]

/-- An adapted stopped chart coefficient is finite variation with the
actual Loewner density in either real coordinate. -/
theorem k_coordinate_stopped {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {S : Set (PlanePair p)} (hS : MeasurableSet[recFilt J p.ρ 0] S)
    (hSa : ∀ x∈S,x.1.admissible) (hKm : ∀ u,0≤u→Measurable[recFilt J p.ρ u] (S.indicator (fun x=>kCoef x.1 u)))
    (T : ℝ≥0) {τ : PlanePair p → ℝ≥0} (hτ : IsStoppingTime (recFiltNN J p.ρ) (fun x=>(τ x:WithTop ℝ≥0)))
    (hτT : ∀ x,τ x≤T) (ℓ : ℂ →L[ℝ] ℝ) :
    let g := S.indicator (fun x : PlanePair p=>ℓ (kCoef x.1 0))
    let d (u : ℝ) (x : PlanePair p) := trunc (τ x) (fun v=>S.indicator (fun y : PlanePair p=>(Icc 0 (T:ℝ)).indicator (fun w=>ℓ (kVel y.1 w)) v) x) u
    (StronglyMeasurable[recFilt J p.ρ 0] g) ∧ (∀ x,Measurable fun u=>d u x) ∧
    (∀ u x,|d u x|≤‖ℓ‖*(2*Real.exp T)) ∧
    (∀ (t : ℝ≥0) x,g x+∫ u in (0:ℝ)..t,d u x=S.indicator (fun y=>ℓ (kCoef y.1 (min t (τ x):ℝ≥0))) x) ∧
    ∀ t,StronglyMeasurable[recFiltNN J p.ρ t] (fun x=>g x+∫ u in (0:ℝ)..t,d u x) := by
  intro g d
  haveI := hJ.1
  let D := ‖ℓ‖*(2*Real.exp (T:ℝ))
  have hD : 0≤D := by unfold D; positivity
  let V (t : ℝ≥0) := S.indicator (fun x : PlanePair p=>ℓ (kCoef x.1 (min (t:ℝ) T)))
  have hVm (t : ℝ≥0) : StronglyMeasurable[recFiltNN J p.ρ t] (V t) := by
    have hh := (ℓ.continuous.measurable.comp (hKm (min (t:ℝ) T) (le_min t.2 T.2))).mono ((recFilt J p.ρ).mono (min_le_left _ _)) le_rfl
    change StronglyMeasurable[recFilt J p.ρ (t:ℝ)] (V t)
    have he : V t = ℓ ∘ S.indicator (fun x=>kCoef x.1 (min (t:ℝ) T)) := by
      funext x
      by_cases hx:x∈S <;> simp [V,hx]
    rw [he]
    exact hh.stronglyMeasurable
  have hVc (x : PlanePair p) : Continuous fun t=>V t x := by
    by_cases hx:x∈S
    · have hh : Continuous fun t : ℝ≥0=>ℓ (kCoef x.1 (min (t:ℝ) T)) :=
        ℓ.continuous.comp ((continuous_kCoef_of_admissible (hSa x hx)).comp (NNReal.continuous_coe.min continuous_const))
      simpa [V,hx] using hh
    · simpa [V,hx] using (continuous_const : Continuous fun _ : ℝ≥0=>(0:ℝ))
  let α (u : ℝ) := S.indicator (fun y : PlanePair p=>(Icc 0 (T:ℝ)).indicator (fun w=>ℓ (kVel y.1 w)) u)
  have hα (x : PlanePair p) : Measurable (fun u=>α u x) ∧ ∀ u,|α u x|≤D := by
    by_cases hx:x∈S
    · have hcut := cut_facts (f:=fun w=>ℓ (kVel x.1 w)) (T:=(T:ℝ)) hD (ℓ.continuous.comp (continuous_kVel (hSa x hx))).continuousOn (fun u hu=>by
        rw [← Real.norm_eq_abs]
        exact (ℓ.le_opNorm _).trans (by rw [norm_kVel];unfold D;gcongr;exact hu.2))
      exact ⟨by simpa [α,hx] using hcut.1,fun u=>by simpa [α,hx] using hcut.2.1 u⟩
    · exact ⟨by simpa [α,hx] using (measurable_const : Measurable fun _ : ℝ=>(0:ℝ)),fun u=>by simp [α,hx,hD]⟩
  have he (t : ℝ≥0) (x : PlanePair p) : g x+∫ u in (0:ℝ)..t,d u x=V (min t (τ x)) x := by
    change g x+∫ u in (0:ℝ)..t,trunc (τ x) (fun w=>α w x) u = _
    rw [integral_trunc (τ x) (hα x).1 hD (hα x).2 t]
    have hmin : (min t (τ x):ℝ≥0)≤T := (min_le_right _ _).trans (hτT x)
    by_cases hx:x∈S
    · simp only [g,V,α,indicator_of_mem hx,NNReal.coe_min,min_eq_left (NNReal.coe_le_coe.2 hmin)]
      let z : ℝ := min (t:ℝ) (τ x:ℝ)
      have hz : 0≤z := le_min t.2 (τ x).2
      have hzT : z≤(T:ℝ) := (min_le_right _ _).trans (NNReal.coe_le_coe.2 (hτT x))
      have hI := integral_indicator_Icc (f:=fun w=>ℓ (kVel x.1 w)) (T:=(T:ℝ)) (t:=z) T.2 hz
        (fun a b=>intervalIntegrable_of_bdd (by simpa [α,hx] using (hα x).1) (fun u=>by simpa [α,hx] using (hα x).2 u) a b)
      rw [min_eq_left hzT] at hI
      change ℓ (kCoef x.1 0)+(∫ u in (0:ℝ)..z,(Icc 0 (T:ℝ)).indicator (fun w=>ℓ (kVel x.1 w)) u)=ℓ (kCoef x.1 (min z (T:ℝ)))
      rw [hI,min_eq_left hzT]
      have hc := (continuous_kVel (hSa x hx)).intervalIntegrable (μ:=volume) 0 z
      have hk := kCoef_sub_eq_integral ((hSa x hx).2 (T:ℝ)).1 (s:=0) (t:=z) hz hzT
      change kCoef x.1 z=kCoef x.1 0+∫ u in (0:ℝ)..z,kVel x.1 u at hk
      rw [hk,map_add,← ℓ.intervalIntegral_comp_comm hc]
    · simp [g,V,α,hx]
  refine ⟨?_,fun x=>measurable_trunc (τ x) (hα x).1,fun u x=>abs_trunc_le (τ x) hD (hα x).2 u,?_,?_⟩
  · have hh := hVm 0
    change StronglyMeasurable[recFilt J p.ρ ((0:ℝ≥0):ℝ)] (V 0) at hh
    rw [NNReal.coe_zero] at hh
    simpa [g,V] using hh
  · intro t x
    rw [he]
    have hm : min (min (t:ℝ) (τ x:ℝ)) (T:ℝ)=min (t:ℝ) (τ x:ℝ) := min_eq_left ((min_le_right _ _).trans (NNReal.coe_le_coe.2 (hτT x)))
    simp only [V,NNReal.coe_min,hm]
  · intro t
    have he' : (fun x=>g x+∫ u in (0:ℝ)..t,d u x)=(fun x=>V (min t (τ x)) x) := funext (he t)
    rw [he']
    exact stronglyAdapted_stop hVm hVc hτ t

end IGBlueprint.Lib.N21_3
