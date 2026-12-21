import InteractingSLE.Frozen.Spec.IsGeneratingTrace
import InteractingSLE.Foundations.Loewner.HullFilling
import Mathlib.Topology.Order.IntermediateValue
import IGBlueprint.Lib.N4_1Cut
import QuantumZipper.Proofs.Thm14.FromThm13

/-! The full directed image trace is obtained by the same strictly
increasing capacity change as the image hulls. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

variable {T S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}

def clockInverse (s : ℝ≥0 → ℝ≥0) (T : ℝ≥0) : ℝ≥0 → ℝ≥0 := Function.invFunOn s (Icc (0:ℝ≥0) T)

theorem clock_bij (hs : ContinuousOn s (Icc (0:ℝ≥0) T)) (hm : StrictMonoOn s (Icc (0:ℝ≥0) T))
    (h0 : s 0=0) (hT : s T=S) : BijOn s (Icc (0:ℝ≥0) T) (Icc (0:ℝ≥0) S) := by
  have him : s '' Icc (0:ℝ≥0) T = Icc (s 0) (s T) := hs.image_Icc_of_monotoneOn bot_le hm.monotoneOn
  rw [h0,hT] at him
  exact him ▸ hm.injOn.bijOn_image

theorem clockInverse_cont (hs : ContinuousOn s (Icc (0:ℝ≥0) T)) (hm : StrictMonoOn s (Icc (0:ℝ≥0) T))
    (h0 : s 0=0) (hT : s T=S) : ContinuousOn (clockInverse s T) (Icc (0:ℝ≥0) S) := by
  have hc : ContinuousOn (clockInverse s T) (s '' Icc (0:ℝ≥0) T) := by
    refine continuousOn_iff_isClosed.2 fun U hU => ⟨s '' (Icc (0:ℝ≥0) T ∩ U),
      ((isCompact_Icc.inter_right hU).image_of_continuousOn (hs.mono inter_subset_left)).isClosed,?_⟩
    ext y
    simp only [mem_inter_iff,mem_preimage]
    constructor
    · rintro ⟨hyU,x,hx,rfl⟩
      have e : clockInverse s T (s x)=x := hm.injOn.leftInvOn_invFunOn hx
      rw [e] at hyU
      exact ⟨⟨x,⟨hx,hyU⟩,rfl⟩,x,hx,rfl⟩
    · rintro ⟨⟨x,⟨hx,hxU⟩,rfl⟩,-⟩
      exact ⟨by rw [show clockInverse s T (s x)=x from hm.injOn.leftInvOn_invFunOn hx]; exact hxU,x,hx,rfl⟩
  rwa [(clock_bij hs hm h0 hT).image_eq] at hc

theorem clockInverse_mem (hs : ContinuousOn s (Icc (0:ℝ≥0) T)) (hm : StrictMonoOn s (Icc (0:ℝ≥0) T))
    (h0 : s 0=0) (hT : s T=S) {u : ℝ≥0} (hu : u≤S) :
    clockInverse s T u∈Icc (0:ℝ≥0) T ∧ s (clockInverse s T u)=u := by
  obtain ⟨t,ht,rfl⟩ := (clock_bij hs hm h0 hT).surjOn ⟨bot_le,hu⟩
  rw [show clockInverse s T (s t)=t from hm.injOn.leftInvOn_invFunOn ht]
  exact ⟨ht,rfl⟩

theorem clockInverse_image (hs : ContinuousOn s (Icc (0:ℝ≥0) T)) (hm : StrictMonoOn s (Icc (0:ℝ≥0) T))
    (h0 : s 0=0) (hT : s T=S) {u : ℝ≥0} (hu : u≤S) :
    clockInverse s T '' Icc (0:ℝ≥0) u = Icc 0 (clockInverse s T u) := by
  have hu' := clockInverse_mem hs hm h0 hT hu
  ext t
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hv' := clockInverse_mem hs hm h0 hT (hv.2.trans hu)
    refine ⟨bot_le,?_⟩
    apply (hm.le_iff_le hv'.1 hu'.1).1
    rw [hv'.2,hu'.2]
    exact hv.2
  · intro ht
    have htT : t∈Icc (0:ℝ≥0) T := ⟨bot_le,ht.2.trans hu'.1.2⟩
    refine ⟨s t,⟨bot_le,?_⟩,hm.injOn.leftInvOn_invFunOn htT⟩
    rw [← hu'.2]
    exact hm.monotoneOn htT hu'.1 ht.2

theorem mapped_generating_trace {w W : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} {g : ℂ → ℂ}
    (hη : IsGeneratingTrace w T η) (hg : ContinuousOn g (η '' Icc (0:ℝ≥0) T)) (hseed : g (η 0)=0)
    (hs : ContinuousOn s (Icc (0:ℝ≥0) T)) (hm : StrictMonoOn s (Icc (0:ℝ≥0) T)) (h0 : s 0=0) (hT : s T=S)
    (hfill : ∀ t : ℝ≥0, t<T → fwdHull (fun r : ℝ => W r.toNNReal) (s t)=fillH (g '' (η '' Icc 0 t))) :
    IsGeneratingTrace W S (g ∘ η ∘ clockInverse s T) := by
  let r := clockInverse s T
  have hc : ContinuousOn η (Icc (0:ℝ≥0) T) := hη.2.1.mono fun t ht => ENNReal.coe_le_coe.2 ht.2
  have hr : MapsTo r (Icc (0:ℝ≥0) S) (Icc (0:ℝ≥0) T) := fun u hu => (clockInverse_mem hs hm h0 hT hu.2).1
  have hrc := clockInverse_cont hs hm h0 hT
  have hr0 : r 0=0 := by
    calc
      r 0 = r (s 0) := congrArg r h0.symm
      _ = 0 := hm.injOn.leftInvOn_invFunOn (show (0:ℝ≥0) ∈ Icc (0:ℝ≥0) T from ⟨bot_le,bot_le⟩)
  refine ⟨by simp only [Function.comp_apply,hr0,r]; exact hseed,?_,?_⟩
  · have h : {u : ℝ≥0 | (u : ℝ≥0∞)≤S} = Icc (0:ℝ≥0) S := by ext u; simp
    rw [h]
    exact hg.comp (hc.comp hrc hr) (fun u hu => ⟨r u,hr hu,rfl⟩)
  · intro u hu
    have hu' : u<S := ENNReal.coe_lt_coe.1 hu
    have hr' := clockInverse_mem hs hm h0 hT hu'.le
    have hrt : r u<T := (hm.lt_iff_lt hr'.1 ⟨bot_le,le_rfl⟩).1 (by rw [hr'.2,hT]; exact hu')
    have he : (g ∘ η ∘ r) '' Icc (0:ℝ≥0) u = g '' (η '' Icc 0 (r u)) := by
      rw [← clockInverse_image hs hm h0 hT hu'.le,image_image,image_image]
      rfl
    change IsFilling (fwdHull (fun x : ℝ => W x.toNNReal) u) ((g ∘ η ∘ r) '' Icc (0:ℝ≥0) u)
    have hf := hfill (r u) hrt
    have hru : s (r u) = u := hr'.2
    rw [hru] at hf
    rw [he,hf]
    exact isFilling_fillH ((isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc_right hrt.le))).image_of_continuousOn
      (hg.mono (image_mono (Icc_subset_Icc_right hrt.le))))

end IGBlueprint.Lib.N4_1

/-! A continuous strictly increasing real capacity clock and its
actual filled-prefix identities give a finite frozen generated stage. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper IGBlueprint
namespace IGBlueprint.Lib.N4_1

theorem stage_of_real_clock {T : ℝ≥0} (hT : 0<T) {ζ : ℝ → ℂ}
    (hζc : ContinuousOn ζ (Icc 0 (T:ℝ))) (hζ0 : ζ 0=0)
    (hζH : MapsTo ζ (Icc 0 (T:ℝ)) Hbar)
    {W s : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0=0)
    (hs0 : s 0=0) (hsm : StrictMonoOn s (Icc 0 (T:ℝ)))
    (hsc : ContinuousOn s (Icc 0 (T:ℝ)))
    (hfill : ∀ t∈Icc 0 (T:ℝ), fwdHull W (s t)=fillH (ζ '' Icc 0 t)) :
    ∃ a : Stage, a.generated ∧ Continuous a.W ∧ a.W 0=0 ∧
      0<a.life ∧ a.life=(s T).toNNReal ∧
      (∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) ∧
      (∀ t∈Icc (0:ℝ≥0) T, a.η (s t).toNNReal=ζ t) ∧
      (∀ u≤a.life.toNNReal, a.W u=W u) := by
  let S := (s T).toNNReal
  let κ := fun t : ℝ≥0 => (s t).toNNReal
  have hnn (t : ℝ≥0) (ht : t∈Icc (0:ℝ≥0) T) : 0 ≤ s t := by
    rw [← hs0]
    exact hsm.monotoneOn ⟨le_rfl,T.coe_nonneg⟩ ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩ t.coe_nonneg
  have hS : 0<S := Real.toNNReal_pos.2 (by
    rw [←hs0]
    exact hsm ⟨le_rfl,T.coe_nonneg⟩ ⟨T.coe_nonneg,le_rfl⟩ (NNReal.coe_pos.2 hT))
  have hκc : ContinuousOn κ (Icc (0:ℝ≥0) T) := continuous_real_toNNReal.comp_continuousOn
    (hsc.comp NNReal.continuous_coe.continuousOn fun t ht => ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩)
  have hκm : StrictMonoOn κ (Icc (0:ℝ≥0) T) := by
    intro u hu v hv huv
    rw [←NNReal.coe_lt_coe,show (κ u:ℝ)=s u from Real.coe_toNNReal _ (hnn u hu),
      show (κ v:ℝ)=s v from Real.coe_toNNReal _ (hnn v hv)]
    exact hsm ⟨u.coe_nonneg,NNReal.coe_le_coe.2 hu.2⟩ ⟨v.coe_nonneg,NNReal.coe_le_coe.2 hv.2⟩
      (NNReal.coe_lt_coe.2 huv)
  have hκ0 : κ 0=0 := by simp [κ,hs0]
  have hκT : κ T=S := rfl
  let r := clockInverse κ T
  have hrc := clockInverse_cont hκc hκm hκ0 hκT
  have hr : MapsTo r (Icc (0:ℝ≥0) S) (Icc (0:ℝ≥0) T) := fun u hu =>
    (clockInverse_mem hκc hκm hκ0 hκT hu.2).1
  have hcl : MapsTo (fun u : ℝ≥0 => min u S) univ (Icc (0:ℝ≥0) S) :=
    fun _ _ => ⟨bot_le,min_le_right _ _⟩
  let η := fun u : ℝ≥0 => ζ (r (min u S))
  let V := fun u : ℝ≥0 => W ((min u S : ℝ≥0):ℝ)
  have hηc : Continuous η := by
    apply continuousOn_univ.1
    exact hζc.comp (NNReal.continuous_coe.continuousOn.comp
      (hrc.comp (continuous_id.min continuous_const).continuousOn hcl) (hr.comp hcl))
      (fun u hu => ⟨(r (min u S)).coe_nonneg,NNReal.coe_le_coe.2 (hr (hcl hu)).2⟩)
  have hVc : Continuous V := hW.comp (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
  have hr0 : r 0=0 := (congrArg r hκ0).symm.trans
    (hκm.injOn.leftInvOn_invFunOn (show (0:ℝ≥0)∈Icc (0:ℝ≥0) T from ⟨bot_le,bot_le⟩))
  have hη0 : η 0=0 := by simpa [η,hr0] using hζ0
  have hηH (u : ℝ≥0) : η u∈Hbar :=
    hζH ⟨(r (min u S)).coe_nonneg,NNReal.coe_le_coe.2 (hr (hcl (mem_univ u))).2⟩
  have hηeq (t : ℝ≥0) (ht : t∈Icc (0:ℝ≥0) T) : η (κ t)=ζ t := by
    have hle : κ t≤S := (clock_bij hκc hκm hκ0 hκT).mapsTo ht |>.2
    change ζ (r (min (κ t) S))=ζ t
    rw [min_eq_left hle,show r (κ t)=t from hκm.injOn.leftInvOn_invFunOn ht]
  have hVhull {u : ℝ≥0} (hu : u≤S) :
      fwdHull (fun t : ℝ => V t.toNNReal) u=fillH (η '' Icc (0:ℝ≥0) u) := by
    have hru := clockInverse_mem hκc hκm hκ0 hκT hu
    have hWu : fwdHull (fun t : ℝ => V t.toNNReal) u=fwdHull W u := by
      apply QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn (hVc.comp continuous_real_toNNReal) hW u.coe_nonneg
      intro t ht
      have htS : t.toNNReal≤S := (Real.toNNReal_le_iff_le_coe.2 ht.2).trans hu
      change W ((min t.toNNReal S : ℝ≥0):ℝ)=W t
      rw [min_eq_left htS,Real.coe_toNNReal _ ht.1]
    have hI : η '' Icc (0:ℝ≥0) u=ζ '' Icc 0 (r u:ℝ) := by
      ext z
      constructor
      · rintro ⟨v,hv,rfl⟩
        have hv' := clockInverse_mem hκc hκm hκ0 hκT (hv.2.trans hu)
        have hvr : r v≤r u := (hκm.le_iff_le hv'.1 hru.1).1 (by rw [hv'.2,hru.2]; exact hv.2)
        exact ⟨(r v:ℝ),⟨(r v).coe_nonneg,NNReal.coe_le_coe.2 hvr⟩,by simp [η,min_eq_left (hv.2.trans hu)]⟩
      · rintro ⟨v,hv,rfl⟩
        let t := v.toNNReal
        have ht : t∈Icc (0:ℝ≥0) T := ⟨bot_le,(Real.toNNReal_le_iff_le_coe.2 hv.2).trans hru.1.2⟩
        have htr : t≤r u := Real.toNNReal_le_iff_le_coe.2 hv.2
        have htu : κ t≤u := by rw [← hru.2]; exact hκm.monotoneOn ht hru.1 htr
        exact ⟨κ t,⟨bot_le,htu⟩,by rw [hηeq t ht,Real.coe_toNNReal _ hv.1]⟩
    rw [hWu,hI]
    have hh := hfill (r u) ⟨(r u).coe_nonneg,NNReal.coe_le_coe.2 hru.1.2⟩
    have he : s (r u)=u := by
      rw [← Real.coe_toNNReal _ (hnn _ hru.1)]
      exact congrArg (fun x : ℝ≥0 => (x:ℝ)) hru.2
    rwa [he] at hh
  let a : Stage := ⟨⟨V,fun _ _ _ => 0,(S:ℝ≥0∞)⟩,η⟩
  have ha : a.generated := by
    refine ⟨⟨hη0,hηc.continuousOn,?_⟩,fun t _ => hηH t,?_,fun h => (ENNReal.coe_ne_top h).elim⟩
    · intro u hu
      have hu' := (ENNReal.coe_lt_coe.1 hu).le
      change IsFilling (fwdHull (fun t : ℝ => V t.toNNReal) u) (η '' Icc (0:ℝ≥0) u)
      rw [hVhull hu']
      exact isFilling_fillH (isCompact_Icc.image_of_continuousOn hηc.continuousOn)
    · intro u hu
      have hu' : S≤u := ENNReal.coe_le_coe.1 hu
      change η u=η (S:ℝ≥0∞).toNNReal
      simp [η,min_eq_right hu']
  refine ⟨a,ha,hVc,by simp [a,V,hW0],ENNReal.coe_pos.2 hS,rfl,?_,hηeq,?_⟩
  · intro u hu
    have hu' : S≤u := ENNReal.coe_le_coe.1 hu
    change V u=V (S:ℝ≥0∞).toNNReal
    change W ((min u S : ℝ≥0):ℝ)=W ((min S S : ℝ≥0):ℝ)
    rw [min_eq_right hu',min_self]
  · intro u hu
    change V u=W u
    have hu' : u≤S := hu
    change W ((min u S : ℝ≥0):ℝ)=W u
    rw [min_eq_left hu']

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.stage_of_real_clock
