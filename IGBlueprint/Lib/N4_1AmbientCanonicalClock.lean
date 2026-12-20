import IGBlueprint.Lib.N4_1CanonicalImageSampling
import IGBlueprint.Lib.N4_1AmbientClockJoint

/-! The actual canonical image clock supplies the finite forward and
inverse sampling clocks used by the mixed stochastic integral. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.ZhanGT4 InteractingSLE.Ito.GenCont
variable {Ω : Type} {mΩ : MeasurableSpace Ω} {F : Filtration ℝ≥0 mΩ}
    {σ : Ω → ℝ≥0} {D I : ℝ≥0 → Ω → ℝ}

set_option maxHeartbeats 500000 in
theorem ambient_canonical_clock_data
    (hσ : IsStoppingTime F (fun ω => (σ ω:WithTop ℝ≥0)))
    (hD : StoppedScalarRead F σ D) (hI : StoppedScalarRead F σ I)
    (hIe : ∀ ω t, t≤σ ω → I t ω=∫ u in (0:ℝ)..t,D u.toNNReal ω^2)
    {c K : ℝ} (hc : 0<c) (hc1 : c≤1) (hK : 0≤K)
    (hs : ∀ ω t, t≤σ ω → c≤D t ω^2 ∧ D t ω^2≤K)
    (hτ : ∀ u, IsStoppingTime F (invClock (extendedRecordClock I σ) u))
    (hm : ∀ u v, u≤v → ∀ ω, invClock (extendedRecordClock I σ) u ω ≤ invClock (extendedRecordClock I σ) v ω)
    {T U : ℝ≥0} (hT : ∀ ω, σ ω≤T) (hU : ∀ ω, I (σ ω) ω≤U) :
    let J := extendedRecordClock I σ
    let s := fun t ω => (J ω t).toNNReal
    let aS := invClockT J
    let η := fun ω => (I (σ ω) ω).toNNReal
    ∃ (hS : ∀ u, IsStoppingTime F (fun ω => (aS u ω:WithTop ℝ≥0))) (hSm : ∀ ω, Monotone (aS · ω)),
      (∀ ω, StrictMono (s · ω)) ∧ (∀ ω, Continuous (s · ω)) ∧ (∀ ω, Continuous (aS · ω)) ∧
      (∀ u ω, s (aS u ω) ω=u) ∧ (∀ t ω, aS (s t ω) ω=t) ∧ (∀ ω, s 0 ω=0) ∧
      (∀ ω t, t≤σ ω → (s t ω:ℝ)=I t ω) ∧ (∀ t, Measurable[F t] (s t)) ∧
      (∀ u ω, aS u ω≤T+u) ∧ (∀ ω, T≤aS (U+T) ω) ∧
      samplingFiltration hS hSm=Zhan.Retarget.timeChangeFilt F hτ hm ∧
      IsStoppingTime (samplingFiltration hS hSm) (fun ω => (η ω:WithTop ℝ≥0)) ∧
      (∀ ω, (η ω:ℝ)=I (σ ω) ω) ∧ (∀ ω u, I (aS u ω) ω=min (u:ℝ) (η ω:ℝ)) := by
  intro J s aS η
  have hcJ (ω : Ω) : Continuous (J ω) :=
    (hI.continuous ω).add (NNReal.continuous_coe.sub (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  have hJ0 (ω : Ω) : J ω 0=0 := by simp [J,extendedRecordClock,hIe ω 0 bot_le]
  have hspeed (ω : Ω) := live_clock_speeds (hD.continuous ω) (hIe ω) (hs ω)
  have hb := stopped_clock_bounds hc hc1 hK (fun t ω => (hI.frozen t ω).symm)
    (fun ω p q hpq hq => (hspeed ω p q hpq hq).1) (fun ω p q hpq hq => (hspeed ω p q hpq hq).2)
  have hmJ (ω : Ω) : StrictMono (J ω) := by
    intro u v huv
    exact sub_pos.mp ((mul_pos hc (sub_pos.2 (NNReal.coe_lt_coe.2 huv))).trans_le (hb u v huv.le ω).2)
  have hlb (ω : Ω) (t : ℝ≥0) : c*(t:ℝ)≤J ω t := by
    have he := (hb 0 t bot_le ω).2
    change c*((t:ℝ)-↑(0:ℝ≥0))≤J ω t-J ω 0 at he
    simpa only [hJ0,NNReal.coe_zero,sub_zero] using he
  have hInv (ω : Ω) (u : ℝ≥0) := invClock_eq_coe hcJ hJ0 hc hlb u ω
  have hJs (ω : Ω) : J ω (σ ω)=I (σ ω) ω := by simp [J,extendedRecordClock]
  have hIs (ω : Ω) : 0≤I (σ ω) ω := (mul_nonneg hc.le (σ ω).coe_nonneg).trans ((hlb ω (σ ω)).trans_eq (hJs ω))
  have hcoe (u : ℝ≥0) : (fun ω => (aS u ω:WithTop ℝ≥0))=invClock J u := funext fun ω => (hInv ω u).1.symm
  have hS (u : ℝ≥0) : IsStoppingTime F (fun ω => (aS u ω:WithTop ℝ≥0)) := by rw [hcoe u]; exact hτ u
  have hSm (ω : Ω) : Monotone (aS · ω) := fun u v huv => by
    have h := hm u v huv ω
    rw [←congrFun (hcoe u) ω,←congrFun (hcoe v) ω,WithTop.coe_le_coe] at h
    exact h
  have hsc (t : ℝ≥0) (ω : Ω) : (s t ω:ℝ)=J ω t := Real.coe_toNNReal _ ((mul_nonneg hc.le t.coe_nonneg).trans (hlb ω t))
  have hsm (ω : Ω) : StrictMono (s · ω) := by intro t u htu; apply NNReal.coe_lt_coe.1; rw [hsc,hsc]; exact hmJ ω htu
  have hinv (u : ℝ≥0) (ω : Ω) : s (aS u ω) ω=u := by apply NNReal.eq; rw [hsc]; exact (hInv ω u).2.1
  have hηc (ω : Ω) : (η ω:ℝ)=I (σ ω) ω := Real.coe_toNNReal _ (hIs ω)
  refine ⟨hS,hSm,hsm,fun ω => continuous_real_toNNReal.comp (hcJ ω),continuous_invClockT hcJ hmJ hJ0 hc hlb,
    hinv,fun t ω => (hsm ω).injective (hinv (s t ω) ω),?_,?_,?_,?_,?_,?_,?_,hηc,?_⟩
  · intro ω; apply NNReal.eq; rw [hsc,hJ0,NNReal.coe_zero]
  · intro ω t ht; rw [hsc]; simp [J,extendedRecordClock,min_eq_left ht]
  · intro t
    have hstop := (isStoppingTime_const F t).min hσ
    have hcut : Measurable[F t] fun ω => ((min t (σ ω):ℝ≥0):ℝ) := by
      have h := hstop.measurable_of_le (i:=t) (fun ω => min_le_left _ _)
      have hh := NNReal.continuous_coe.measurable.comp h.untopA
      convert hh using 1
      funext ω
      change ((min t (σ ω):ℝ≥0):ℝ)=((min (t:WithTop ℝ≥0) (σ ω:WithTop ℝ≥0)).untopA:ℝ)
      rw [←WithTop.coe_min]
      rfl
    exact continuous_real_toNNReal.measurable.comp ((hI.adapted t).measurable.add (measurable_const.sub hcut))
  · intro u ω
    apply (hsm ω).le_iff_le.1
    rw [hinv]
    apply NNReal.coe_le_coe.1
    rw [hsc]
    simp only [J,extendedRecordClock,min_eq_right ((hT ω).trans le_self_add),hI.frozen (T+u) ω,NNReal.coe_add]
    linarith [hIs ω,show (σ ω:ℝ)≤T from hT ω]
  · intro ω
    apply (hsm ω).le_iff_le.1
    rw [hinv]
    apply NNReal.coe_le_coe.1
    rw [hsc]
    simp only [J,extendedRecordClock,min_eq_right (hT ω),hI.frozen T ω,NNReal.coe_add]
    linarith [hU ω,(σ ω).coe_nonneg]
  · apply Filtration.ext
    funext u
    change (hS u).measurableSpace=(hτ u).measurableSpace
    exact le_antisymm ((hS u).measurableSpace_mono (hτ u) (fun ω => le_of_eq (congrFun (hcoe u) ω)))
      ((hτ u).measurableSpace_mono (hS u) (fun ω => ge_of_eq (congrFun (hcoe u) ω)))
  · intro u
    change MeasurableSet[(hS u).measurableSpace] _
    have he : (hS u).measurableSpace=(hτ u).measurableSpace := le_antisymm
      ((hS u).measurableSpace_mono (hτ u) (fun ω => le_of_eq (congrFun (hcoe u) ω)))
      ((hτ u).measurableSpace_mono (hS u) (fun ω => ge_of_eq (congrFun (hcoe u) ω)))
    rw [he]
    exact (canonical_image_sampling hσ hD.continuous hI hIe hc hc1 hK hs hτ hm).1 u
  · intro ω u
    rw [hηc]
    exact (canonical_image_sampling hσ hD.continuous hI hIe hc hc1 hK hs hτ hm).2.2.1 ω u

end IGBlueprint.Lib.N4_1
