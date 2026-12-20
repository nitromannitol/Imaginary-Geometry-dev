import IGBlueprint.Lib.N21_3KPath
import IGBlueprint.Lib.N21_3CoherentContinuity
import IGBlueprint.Lib.N21_3Alg

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

def actualFirst (p : Seed) (e : PlaneRay) (u : ℝ) : ℂ :=
  2*(Real.exp u:ℂ)*((cc p:ℂ)*cis (e.U u)+(uu p:ℂ)*cis (e.V u))+((p.A:ℂ)+I*p.b)*kCoef e u

theorem actualFirst_eq {p : Seed} {e : PlaneRay} (he : e.admissible) (u : ℝ) :
    actualFirst p e u = I*(deriv (firstH e p u) 0*deriv (cInv e u) 0) := by
  exact (first_eq (reciprocalDisk_inv he u) p).symm

theorem continuous_actualFirst {p : Seed} {e : PlaneRay} (he : e.admissible) : Continuous (actualFirst p e) := by
  have hU : Continuous e.U := continuous_iff_continuousAt.2 fun u=>
    ((he.2 (u+1)).1.2.1).continuousAt (Iic_mem_nhds (by linarith))
  have hV : Continuous e.V := hU.add (continuous_X_of_admissible he)
  have hk := continuous_kCoef_of_admissible he
  unfold actualFirst cis
  fun_prop

theorem modeRe_actualFirst {p : Seed} {x : PlanePair p} (he : x.1.admissible) (a : ℂ → ℝ) (u : ℝ) :
    modeRe p a u x = (actualFirst p x.1 u).im / 2 * ∫ z,a z*‖z‖^2 := by
  rw [actualFirst_eq he u,modeRe]
  simp [Complex.mul_im]

theorem modeIm_actualFirst {p : Seed} {x : PlanePair p} (he : x.1.admissible) (a : ℂ → ℝ) (u : ℝ) :
    modeIm p a u x = (actualFirst p x.1 u).re / 2 * ∫ z,a z*‖z‖^2 := by
  rw [actualFirst_eq he u,modeIm]
  simp [Complex.mul_re,neg_div]
  ring

/-- All-time agreement of the original marked first modes with their
continuous versions, using deterministic coherence of the actual separator. -/
theorem ae_modes_all_times {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J)
    {T : ℝ≥0} {a : ℂ → ℝ} {Y : Fin 2 → ℝ → PlanePair p → ℝ}
    (hYc : ∀ i x,Continuous fun u=>Y i u x)
    (hYeR : ∀ u,0≤u→u≤(T:ℝ)→Y 0 u=ᵐ[J] modeRe p a u)
    (hYeI : ∀ u,0≤u→u≤(T:ℝ)→Y 1 u=ᵐ[J] modeIm p a u) :
    ∀ᵐ x∂J,∀ u∈Icc 0 (T:ℝ),Y 0 u x=modeRe p a u x ∧ Y 1 u x=modeIm p a u x := by
  let v (u : ℝ) := max 0 (min u T)
  have hv (u : ℝ) : v u ∈ Icc 0 (T:ℝ) := ⟨le_max_left _ _,max_le T.2 (min_le_right _ _)⟩
  have hvc : Continuous v := continuous_const.max (continuous_id.min continuous_const)
  have hr := ae_all_iff.2 (fun q : ℚ=>hYeR (v q) (hv q).1 (hv q).2)
  have hi := ae_all_iff.2 (fun q : ℚ=>hYeI (v q) (hv q).1 (hv q).2)
  filter_upwards [hJ.2.2.1,hr,hi] with x he hr hi
  intro u hu
  have hc := continuous_actualFirst (p:=p) he
  have hR : Continuous (fun u=>modeRe p a u x) := by
    simp_rw [modeRe_actualFirst he]
    exact ((continuous_im.comp hc).div_const _).mul_const _
  have hI : Continuous (fun u=>modeIm p a u x) := by
    simp_rw [modeIm_actualFirst he]
    exact ((continuous_re.comp hc).div_const _).mul_const _
  obtain ⟨q,_,_,hq⟩ := Real.exists_seq_rat_strictMono_tendsto u
  have hvu : v u=u := by simp [v,min_eq_left hu.2,max_eq_right hu.1]
  have hq' : Tendsto (fun n=>v (q n)) atTop (𝓝 u) := by
    have hh := hvc.continuousAt.tendsto.comp hq
    rw [hvu] at hh
    exact hh
  constructor
  · exact tendsto_nhds_unique (((hYc 0 x).continuousAt.tendsto.comp hq').congr (fun n=>hr (q n))) (hR.continuousAt.tendsto.comp hq')
  · exact tendsto_nhds_unique (((hYc 1 x).continuousAt.tendsto.comp hq').congr (fun n=>hi (q n))) (hI.continuousAt.tendsto.comp hq')

end IGBlueprint.Lib.N21_3
