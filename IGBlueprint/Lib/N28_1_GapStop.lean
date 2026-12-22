import IGBlueprint.Lib.N28_1GapVisit
import IGBlueprint.Lib.N28_1StopKnown

/-! The first subsequent antipodal hit is a finite record stop. The
random initial cut is clipped at the observing horizon, and the hit
is detected by a countable compact interval test. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N28_1GapStop

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N20_0
open IGBlueprint.Lib.N28_1StopKnown

theorem measurable_stopped_gap {P : Measure PlaneRay} (hP : ∀ᵐ a∂P,a∈planeCont)
    (t : ℝ) {s : PlaneRay→ℝ} (hs : Measurable[readSigma P (fun a=>a.past t)] s) :
    Measurable[readSigma P (fun a=>a.past t)]
      (fun a=>if a∈planeCont then a.X (min (s a) t) else 0) := by
  let G := readSigma P (fun a : PlaneRay=>a.past t)
  let X (a : PlaneRay) (u : ℝ) := if a∈planeCont then a.X (min u t) else 0
  have hc (a : PlaneRay) : Continuous (X a) := by
    by_cases ha : a∈planeCont
    · simpa [X,ha,Function.comp_def] using ha.2.comp (continuous_id.min continuous_const)
    · simp [X,ha,continuous_const]
  have hm (u : ℝ) : Measurable[G] (fun a=>X a u) := by
    have hX : Measurable[G] (fun a : PlaneRay=>a.X (min u t)) := by
      refine @N21_3.measurable_readSigma PlaneRay (ℝ → ℂ × ℝ × ℂ) ℝ PlaneRay.instMeasurableSpace inferInstance inferInstance P (fun a=>a.past t) (fun r=>(r (min u t)).2.1)
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply _)))
        _ ((measurable_pi_apply _).comp measurable_planeX) fun a=>?_
      simp [PlaneRay.past,min_assoc]
    have hset : MeasurableSet[G] planeCont := @N21_3.measurableSet_readSigma_of_ae PlaneRay (ℝ → ℂ × ℝ × ℂ) PlaneRay.instMeasurableSpace inferInstance P (fun a=>a.past t) planeCont measurableSet_planeCont hP
    letI : MeasurableSpace PlaneRay := G
    exact Measurable.ite hset hX measurable_const
  have hj : @Measurable (ℝ×PlaneRay) ℝ (MeasurableSpace.prod inferInstance G) _
      (Function.uncurry fun u a=>X a u) := by
    letI := G
    exact measurable_uncurry_of_continuous_of_measurable hc hm
  exact hj.comp (hs.prodMk measurable_id)

theorem exists_pi_stop {p : Seed} (hp : p.good) {τ : PlaneRay→ℝ}
    (hτ : RecordStop p.rayLaw PlaneRay.past τ) :
    ∃ σ : PlaneRay→ℝ,RecordStop p.rayLaw PlaneRay.past σ ∧
      ∀ᵐ a∂p.rayLaw,τ a≤σ a ∧ a.X (σ a)=Real.pi ∧
        ∀ u∈Ico (τ a) (σ a),a.X u≠Real.pi := by
  let P := p.rayLaw
  have hPL := rayLaw_planeLaw p hp
  have hP : ∀ᵐ a∂P,a∈planeCont := by
    filter_upwards [hPL.2.1] with a ha
    exact ⟨⟨continuous_of_generated ha.1,N24_5.continuous_η_of_generated ha.1⟩,ha.2.1⟩
  let τm := hτ.1.mk τ
  have hτm : Measurable τm := hτ.1.measurable_mk
  let f (a : PlaneRay) (u : ℝ≥0) := (planeContinuous a).X (τm a+u)-Real.pi
  have hfc (a : PlaneRay) : Continuous (f a) :=
    ((planeContinuous_cont a).2.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
  have hfm (u : ℝ≥0) : Measurable (fun a=>f a u) :=
    ((measurable_planeEval measurable_planeContinuous planeContinuous_cont (hτm.add_const (u:ℝ))).2.1).sub_const _
  let σ (a : PlaneRay) := τm a+(N20_2.firstZero (f a):ℝ)
  have hσm : Measurable σ := hτm.add (NNReal.continuous_coe.measurable.comp (N20_2.measurable_firstZero hfc hfm))
  have hπ := N28_1GapVisit.ae_plane_visits_pi hp hτ
  have hspec : ∀ᵐ a∂P,τ a≤σ a ∧ a.X (σ a)=Real.pi ∧
      ∀ u∈Ico (τ a) (σ a),a.X u≠Real.pi := by
    filter_upwards [hP,hτ.1.ae_eq_mk,hπ] with a ha hτa ⟨t,ht,hte⟩
    have hτe : τm a=τ a := hτa.symm
    have hex : ∃ u,f a u=0 := by
      refine ⟨(t-τ a).toNNReal,?_⟩
      simp only [f,planeContinuous,if_pos ha,hτe,Real.coe_toNNReal _ (sub_nonneg.2 ht)]
      rw [show τ a+(t-τ a)=t by ring,hte,sub_self]
    have hz := N20_2.firstZero_mem (hfc a) hex
    have hle : τ a≤σ a := by
      dsimp [σ]
      rw [hτe]
      exact le_add_of_nonneg_right (N20_2.firstZero (f a)).coe_nonneg
    have hEq : a.X (σ a)=Real.pi := by
      simpa only [f,σ,planeContinuous,if_pos ha,sub_eq_zero] using hz
    refine ⟨hle,hEq,fun u hu hbad=>?_⟩
    let v : ℝ≥0 := (u-τ a).toNNReal
    have hv : (v:ℝ)=u-τ a := Real.coe_toNNReal _ (sub_nonneg.2 hu.1)
    have hlt : v<N20_2.firstZero (f a) := by
      rw [← NNReal.coe_lt_coe,hv]
      have hu' := hu.2
      dsimp [σ] at hu'
      rw [hτe] at hu'
      linarith
    apply N20_2.ne_zero_of_lt_firstZero hlt
    simp only [f,planeContinuous,if_pos ha,hτe,hv]
    rw [show τ a+(u-τ a)=u by ring,hbad,sub_self]
  refine ⟨σ,⟨hσm.aemeasurable,?_⟩,hspec⟩
  intro t
  let G := readSigma P (fun a : PlaneRay=>a.past t)
  let l (a : PlaneRay) := min (τm a) t
  have hl : Measurable[G] l := measurable_clipped_stop hτ t
  let g (a : PlaneRay) (v : ℝ≥0) :=
    (if a∈planeCont then a.X (min (l a+(t-l a)*min (v:ℝ) 1) t) else 0)-Real.pi
  have hgc (a : PlaneRay) : Continuous (g a) := by
    by_cases ha : a∈planeCont
    · simp only [g,if_pos ha]
      exact (ha.2.comp ((continuous_const.add
        (continuous_const.mul (NNReal.continuous_coe.min continuous_const))).min continuous_const)).sub continuous_const
    · simp [g,ha,continuous_const]
  have hgm (v : ℝ≥0) : Measurable[G] (fun a=>g a v) :=
    (measurable_stopped_gap hP t (hl.add ((measurable_const.sub hl).mul_const (min (v:ℝ) 1)))).sub_const _
  have hB : MeasurableSet[G] {a | ∃ v≤(1:ℝ≥0),g a v=0} :=
    @N20_2.measurableSet_exists_zero_le PlaneRay G g hgc hgm 1
  obtain ⟨A,hAm,hAe⟩ := hτ.2 t
  obtain ⟨B,hBm,hBe⟩ := @N21_3.known_of_readSigma PlaneRay (ℝ → ℂ × ℝ × ℂ) PlaneRay.instMeasurableSpace inferInstance P (fun a=>a.past t) _ hB
  refine @N21_3.known_congr PlaneRay (observed (fun a : PlaneRay=>a.past t)) PlaneRay.instMeasurableSpace P _ _ ⟨A∩B,hAm.inter hBm,(hAe.and hBe).mono fun a ha=>and_congr ha.1 ha.2⟩ ?_
  filter_upwards [hP,hτ.1.ae_eq_mk,hspec] with a ha hτa hs
  change σ a≤t ↔ τ a≤t ∧ ∃ v≤(1:ℝ≥0),g a v=0
  have hτe : τm a=τ a := hτa.symm
  have hgEq (ht : τ a≤t) (v : ℝ≥0) (hv : v≤1) :
      g a v=a.X (τ a+(t-τ a)*v)-Real.pi := by
    have hv' : (v:ℝ)≤1 := by exact_mod_cast hv
    have hx : τ a+(t-τ a)*(v:ℝ)≤t := by
      nlinarith [mul_le_mul_of_nonneg_left hv' (sub_nonneg.2 ht)]
    simp [g,ha,l,hτe,min_eq_left ht,min_eq_left hv',min_eq_left hx]
  constructor
  · intro hst
    have ht := hs.1.trans hst
    refine ⟨ht,?_⟩
    by_cases he : τ a=t
    · have hσ : σ a=t := le_antisymm hst (he ▸ hs.1)
      refine ⟨0,zero_le,?_⟩
      rw [hgEq ht 0 (zero_le)]
      simp [he,←hσ,hs.2.1]
    · have ht' : τ a<t := lt_of_le_of_ne ht he
      let v : ℝ≥0 := ((σ a-τ a)/(t-τ a)).toNNReal
      have hv : (v:ℝ)=(σ a-τ a)/(t-τ a) :=
        Real.coe_toNNReal _ (div_nonneg (sub_nonneg.2 hs.1) (sub_nonneg.2 ht))
      have hv1 : v≤1 := by
        rw [← NNReal.coe_le_coe,hv,NNReal.coe_one,div_le_one (sub_pos.2 ht')]
        linarith
      refine ⟨v,hv1,?_⟩
      rw [hgEq ht v hv1,hv]
      have htime : τ a+(t-τ a)*((σ a-τ a)/(t-τ a))=σ a := by
        field_simp [sub_ne_zero.2 ht'.ne']; ring
      rw [htime,hs.2.1,sub_self]
  · rintro ⟨ht,v,hv,hg⟩
    rw [hgEq ht v hv,sub_eq_zero] at hg
    let u := τ a+(t-τ a)*(v:ℝ)
    have hu1 : τ a≤u := by dsimp [u]; nlinarith [mul_nonneg (sub_nonneg.2 ht) v.coe_nonneg]
    have hu2 : u≤t := by dsimp [u]; nlinarith [mul_le_mul_of_nonneg_left (show (v:ℝ)≤1 by exact_mod_cast hv) (sub_nonneg.2 ht)]
    by_contra hbad
    exact hs.2.2 u ⟨hu1,hu2.trans_lt (lt_of_not_ge hbad)⟩ hg

end IGBlueprint.Lib.N28_1GapStop

#print axioms IGBlueprint.Lib.N28_1GapStop.measurable_stopped_gap
#print axioms IGBlueprint.Lib.N28_1GapStop.exists_pi_stop
