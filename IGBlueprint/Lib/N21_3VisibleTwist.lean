import IGBlueprint.Lib.N21_3ProtectedReads

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2

theorem visible_twisted_mean {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (t : ℝ) (f g : PlaneTest) (hf : mass f=0) (hg : resonant p.r g)
    {z : CenterRec→ℂ} {c : CenterRec→ℝ} (hzm : Measurable z) (hcm : Measurable c)
    (hz : (fun x=>z (VisibleRecord p t x))=ᵐ[J] J[fun x=>x.2.character g|recFilt J p.ρ t])
    (hc : ∀ᵐ x∂J,c (VisibleRecord p t x)=greenCov (x.1.outside t) f g) :
    J[fun x=>x.2.character g*(I*(x.2.rep f:ℂ))|readSigma J (VisibleRecord p t)]=ᵐ[J]
      fun x=>z (VisibleRecord p t x)*(I*(J[fun y=>y.2.rep f|readSigma J (VisibleRecord p t)] x:ℂ)-
        (c (VisibleRecord p t x):ℂ)) := by
  haveI := hJ.1
  let X (x : PlanePair p) := x.2.rep f
  let Y (x : PlanePair p) := x.2.character g*(I*(X x:ℂ))
  let Z := z ∘ VisibleRecord p t
  let C (x : PlanePair p) := Z x*(c (VisibleRecord p t x):ℂ)
  have hX := integrable_tested_field_zeroMass hp hJ f hf
  have hχm : Measurable (fun x : PlanePair p=>x.2.character g) :=
    (measurable_character (seed_r_pos hp) hg).comp measurable_snd
  have hχb (x : PlanePair p) : ‖x.2.character g‖ ≤ 1 := by unfold ModField.character;rw [IGBlueprint.Lib.norm_cis]
  have hY : Integrable Y J := ((Complex.ofRealCLM.integrable_comp hX).const_mul I).bdd_mul
    hχm.aestronglyMeasurable (ae_of_all _ hχb)
  have hZm : StronglyMeasurable[(readSigma J (VisibleRecord p t))] Z :=
    (measurable_readSigma J hzm (hzm.comp (measurable_visibleRecord p t)) (fun _=>rfl)).stronglyMeasurable
  have hCm : StronglyMeasurable[(readSigma J (VisibleRecord p t))] C :=
    hZm.mul ((Complex.measurable_ofReal.comp
      (measurable_readSigma J hcm (hcm.comp (measurable_visibleRecord p t)) (fun _=>rfl))).stronglyMeasurable)
  have hZb : ∀ᵐ x∂J,‖Z x‖ ≤ 1 := by
    have hχi := Integrable.of_bound (μ:=J) hχm.aestronglyMeasurable 1 (ae_of_all _ hχb)
    have hN := norm_condExp_le (m:=(recFilt J p.ρ t)) (μ:=J) (fun x : PlanePair p=>x.2.character g)
    have hle := condExp_mono (m:=(recFilt J p.ρ t)) hχi.norm (integrable_const (1:ℝ)) (ae_of_all _ hχb)
    filter_upwards [hz,hN,hle] with x hx hy hw
    change ‖Z x‖≤1
    rw [show Z x=J[fun x=>x.2.character g|(recFilt J p.ρ t)] x from hx]
    exact hy.trans (hw.trans_eq (by rw [condExp_const ((recFilt J p.ρ).le t)]))
  obtain ⟨M,hM,hχ⟩ := exists_charMart J hJ
  have htw := plane_twisted_mean hp hJ t (hM t).2 f g hf hg
  have hm := plane_test_mean hp hJ t (hM t).2 f hf
  have htw' : J[Y|(recFilt J p.ρ t)]=ᵐ[J] fun x=>Z x*(I*(J[X|(recFilt J p.ρ t)] x:ℂ))-C x := by
    filter_upwards [htw,hm,hz,hc,(hχ g hg).2 t] with x hx hy hZx hcx hχx
    change _=z (VisibleRecord p t x)*(I*(J[X|(recFilt J p.ρ t)] x:ℂ))-z (VisibleRecord p t x)*(c (VisibleRecord p t x):ℂ)
    rw [show z (VisibleRecord p t x)=_ from hZx,hχx,show J[X|(recFilt J p.ρ t)] x=M t x f from hy,hcx,hx]
    ring
  have hP := condExp_project_twist (visibleRecord_filtration_le p J t) ((recFilt J p.ρ).le t)
    hX hY hZm hCm hZb htw'
  filter_upwards [hP] with x hx
  change _=Z x*(I*(J[X|(readSigma J (VisibleRecord p t))] x:ℂ)-(c (VisibleRecord p t x):ℂ))
  rw [hx]
  dsimp [C]
  ring

end IGBlueprint.Lib.N21_3
