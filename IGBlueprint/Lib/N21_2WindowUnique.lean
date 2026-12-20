import IGBlueprint.Lib.N21_2Unique
import IGBlueprint.Lib.N21_2AnchorRestrict

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint LQGMetric

variable {W : Window}

abbrev ZeroTest (W : Window) := {ψ : Test W // mass ψ=0}

theorem mass_eq_window (ψ : Test W) : mass ψ=regular W (fun _=>1) ψ := by
  rw [N25_2.regular_apply (locallyIntegrableOn_const (1:ℝ)),integral_const_mul,one_mul]
  rfl

def zeroPartWindow (φ : Test W) (hφ : mass φ=1) (ψ : Test W) : ZeroTest W :=
  ⟨ψ-mass ψ • φ,by
    rw [mass_eq_window,map_sub,map_smul,smul_eq_mul,← mass_eq_window,← mass_eq_window,hφ,mul_one,sub_self]⟩

theorem pair_decomp_window (φ : Test W) (hφ : mass φ=1) (g : Fld W) (ψ : Test W) :
    g ψ=g (zeroPartWindow φ hφ ψ).1+mass ψ*g φ := by
  show g ψ=g (ψ-mass ψ • φ)+_
  rw [map_sub,map_smul,smul_eq_mul]
  ring

def coordsWindow (r : ℝ) (φ : Test W) (g : Fld W) : (ZeroTest W→ℝ)×AddCircle r :=
  (fun ψ=>g ψ.1,((g φ:ℝ):AddCircle r))

theorem measurable_coordsWindow (r : ℝ) (φ : Test W) : Measurable (coordsWindow r φ) :=
  (measurable_pi_iff.2 fun ψ : ZeroTest W=>measurable_distOn_apply ψ.1).prodMk
    (AddCircle.measurable_mk'.comp (measurable_distOn_apply φ))

theorem anchorLift_mem {r : ℝ} (hr : 0<r) {φ : Test W} (hφ : mass φ=1) (x : ModField W r) :
    anchorLift hr hφ x φ∈Ico 0 r := by
  obtain ⟨g,rfl⟩ := Quot.exists_rep x
  exact anchorField_mem hr hφ g

theorem anchorLift_measurable_coords {r : ℝ} (hr : 0<r) {φ : Test W} (hφ : mass φ=1) :
    Measurable[MeasurableSpace.comap (fun x : ModField W r=>coordsWindow r φ (anchorLift hr hφ x)) inferInstance]
      (anchorLift hr hφ) := by
  haveI : Fact (0<r) := ⟨hr⟩
  refine (@measurable_distOn_iff W _ (MeasurableSpace.comap (fun x : ModField W r=>coordsWindow r φ (anchorLift hr hφ x)) inferInstance) _).2 fun ψ=>?_
  let F : (ZeroTest W→ℝ)×AddCircle r→ℝ :=
    fun p=>p.1 (zeroPartWindow φ hφ ψ)+mass ψ*lift r p.2
  have hF : Measurable F :=
    ((measurable_pi_apply _).comp measurable_fst).add (measurable_const.mul ((measurable_lift r).comp measurable_snd))
  have e : (fun x : ModField W r=>anchorLift hr hφ x ψ)=F ∘ fun x : ModField W r=>coordsWindow r φ (anchorLift hr hφ x) := by
    funext x
    simp only [Function.comp_apply,F,coordsWindow,lift_coe r (anchorLift_mem hr hφ x)]
    exact pair_decomp_window φ hφ (anchorLift hr hφ x) ψ
  rw [e]
  exact hF.comp (comap_measurable _)

def chiTestWindow (r : ℝ) (φ : Test W) (J : Finset (ZeroTest W)) (u : J→ℝ) (n : ℤ) : Test W :=
  (∑ j,u j • (j : ZeroTest W).1)+(2*π*n/r) • φ

theorem resonant_chiTestWindow {r : ℝ} (hr : 0<r) {φ : Test W} (hφ : mass φ=1)
    (J : Finset (ZeroTest W)) (u : J→ℝ) (n : ℤ) : resonant r (chiTestWindow r φ J u n) := by
  refine ⟨n,?_⟩
  have hm : mass (chiTestWindow r φ J u n)=2*π*n/r := by
    rw [mass_eq_window,chiTestWindow,map_add,map_sum,map_smul]
    simp only [map_smul,smul_eq_mul]
    have h0 : ∀ j : J,regular W (fun _=>1) (j : ZeroTest W).1=0 := by
      intro j
      rw [← mass_eq_window]
      exact (j : ZeroTest W).2
    simp only [h0,mul_zero,Finset.sum_const_zero,zero_add]
    rw [← mass_eq_window,hφ,mul_one]
  rw [hm]
  field_simp

theorem chiFun_coordsWindow {r : ℝ} (hr : 0<r) (φ : Test W)
    (J : Finset (ZeroTest W)) (u : J→ℝ) (n : ℤ) (g : Fld W) :
    chiFun u n (proj J (coordsWindow r φ g))=cis (g (chiTestWindow r φ J u n)) := by
  simp only [chiFun,proj,coordsWindow,fourier_coe_apply,chiTestWindow,map_add,map_sum,map_smul,smul_eq_mul]
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  field_simp

/-- The resonant characters determine the probability law on the
one-period quotient of any nonempty window admitting a unit-mass test. -/
theorem modField_unique_of_characters {r : ℝ} (hr : 0<r) {φ : Test W} (hφ : mass φ=1)
    {ν₁ ν₂ : Measure (ModField W r)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h : ∀ ψ : Test W,resonant r ψ → (∫ x,x.character ψ∂ν₁)=∫ x,x.character ψ∂ν₂) :
    ν₁=ν₂ := by
  haveI : Fact (0<r) := ⟨hr⟩
  let A := anchorLift hr hφ
  let c := fun x : ModField W r=>coordsWindow r φ (A x)
  have hc : Measurable c := (measurable_coordsWindow r φ).comp (measurable_anchorLift hr hφ)
  have hcoords : ν₁.map c=ν₂.map c := by
    refine ext_of_restrict fun J=>?_
    apply ext_of_chi
    intro u n
    have key (ν : Measure (ModField W r)) :
        ∫ p,chiFun u n p ∂(ν.map c).map (proj J)=∫ x,x.character (chiTestWindow r φ J u n)∂ν := by
      rw [Measure.map_map (measurable_proj J) hc,integral_map ((measurable_proj J).comp hc).aemeasurable (continuous_chiFun u n).aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun x=>?_ )
      change chiFun u n (proj J (coordsWindow r φ (A x)))=_
      rw [chiFun_coordsWindow hr,← character_reduce_window hr hφ (resonant_chiTestWindow hr hφ J u n),reduce_anchorLift hr hφ]
    rw [key ν₁,key ν₂,h _ (resonant_chiTestWindow hr hφ J u n)]
  have hA : ν₁.map A=ν₂.map A := by
    ext S hS
    rw [Measure.map_apply (measurable_anchorLift hr hφ) hS,Measure.map_apply (measurable_anchorLift hr hφ) hS]
    obtain ⟨T,hT,hTS⟩ := anchorLift_measurable_coords hr hφ hS
    rw [← hTS,← Measure.map_apply hc hT,← Measure.map_apply hc hT,hcoords]
  have hred : Measurable (reduceField (U:=W) r) := fun _ hs=>hs
  replace hA := congrArg (fun ν=>ν.map (reduceField r)) hA
  rw [Measure.map_map hred (measurable_anchorLift hr hφ),Measure.map_map hred (measurable_anchorLift hr hφ)] at hA
  have he : reduceField r ∘ A=id := funext (reduce_anchorLift hr hφ)
  rwa [he,Measure.map_id,Measure.map_id] at hA

end IGBlueprint.Lib.N21_2
