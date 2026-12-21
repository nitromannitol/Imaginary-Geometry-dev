import InteractingSLE.Frozen.Spec.IsGeneratingTrace
import InteractingSLE.Foundations.Loewner.HullFilling
import Mathlib.Topology.Order.IntermediateValue

/-! The full directed image trace is obtained by the same strictly
increasing capacity change as the image hulls. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

variable {T S : ℝ≥0} {s : ℝ≥0 → ℝ≥0}

def clockInverse (s : ℝ≥0 → ℝ≥0) (T : ℝ≥0) : ℝ≥0 → ℝ≥0 := Function.invFunOn s (Icc 0 T)

theorem clock_bij (hs : ContinuousOn s (Icc 0 T)) (hm : StrictMonoOn s (Icc 0 T))
    (h0 : s 0=0) (hT : s T=S) : BijOn s (Icc 0 T) (Icc 0 S) := by
  have him : s '' Icc (0:ℝ≥0) T = Icc (s 0) (s T) := hs.image_Icc_of_monotoneOn bot_le hm.monotoneOn
  rw [h0,hT] at him
  exact him ▸ hm.injOn.bijOn_image

theorem clockInverse_cont (hs : ContinuousOn s (Icc 0 T)) (hm : StrictMonoOn s (Icc 0 T))
    (h0 : s 0=0) (hT : s T=S) : ContinuousOn (clockInverse s T) (Icc 0 S) := by
  have hc : ContinuousOn (clockInverse s T) (s '' Icc 0 T) := by
    refine continuousOn_iff_isClosed.2 fun U hU => ⟨s '' (Icc 0 T ∩ U),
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

theorem clockInverse_mem (hs : ContinuousOn s (Icc 0 T)) (hm : StrictMonoOn s (Icc 0 T))
    (h0 : s 0=0) (hT : s T=S) {u : ℝ≥0} (hu : u≤S) :
    clockInverse s T u∈Icc 0 T ∧ s (clockInverse s T u)=u := by
  obtain ⟨t,ht,rfl⟩ := (clock_bij hs hm h0 hT).surjOn ⟨bot_le,hu⟩
  rw [show clockInverse s T (s t)=t from hm.injOn.leftInvOn_invFunOn ht]
  exact ⟨ht,rfl⟩

theorem clockInverse_image (hs : ContinuousOn s (Icc 0 T)) (hm : StrictMonoOn s (Icc 0 T))
    (h0 : s 0=0) (hT : s T=S) {u : ℝ≥0} (hu : u≤S) :
    clockInverse s T '' Icc 0 u = Icc 0 (clockInverse s T u) := by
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
    have htT : t∈Icc 0 T := ⟨bot_le,ht.2.trans hu'.1.2⟩
    refine ⟨s t,⟨bot_le,?_⟩,hm.injOn.leftInvOn_invFunOn htT⟩
    rw [← hu'.2]
    exact hm.monotoneOn htT hu'.1 ht.2

theorem mapped_generating_trace {w W : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ} {g : ℂ → ℂ}
    (hη : IsGeneratingTrace w T η) (hg : ContinuousOn g (η '' Icc 0 T)) (hseed : g (η 0)=0)
    (hs : ContinuousOn s (Icc 0 T)) (hm : StrictMonoOn s (Icc 0 T)) (h0 : s 0=0) (hT : s T=S)
    (hfill : ∀ t : ℝ≥0, t<T → fwdHull (fun r : ℝ => W r.toNNReal) (s t)=fillH (g '' (η '' Icc 0 t))) :
    IsGeneratingTrace W S (g ∘ η ∘ clockInverse s T) := by
  let r := clockInverse s T
  have hc : ContinuousOn η (Icc 0 T) := hη.2.1.mono fun t ht => ENNReal.coe_le_coe.2 ht.2
  have hr : MapsTo r (Icc 0 S) (Icc 0 T) := fun u hu => (clockInverse_mem hs hm h0 hT hu.2).1
  have hrc := clockInverse_cont hs hm h0 hT
  have hr0 : r 0=0 := by
    calc
      r 0 = r (s 0) := congrArg r h0.symm
      _ = 0 := hm.injOn.leftInvOn_invFunOn (show (0:ℝ≥0) ∈ Icc 0 T from ⟨bot_le,bot_le⟩)
  refine ⟨by simp only [Function.comp_apply,hr0,r]; exact hseed,?_,?_⟩
  · have h : {u : ℝ≥0 | (u : ℝ≥0∞)≤S} = Icc 0 S := by ext u; simp
    rw [h]
    exact hg.comp (hc.comp hrc hr) (fun u hu => ⟨r u,hr hu,rfl⟩)
  · intro u hu
    have hu' : u<S := ENNReal.coe_lt_coe.1 hu
    have hr' := clockInverse_mem hs hm h0 hT hu'.le
    have hrt : r u<T := (hm.lt_iff_lt hr'.1 ⟨bot_le,le_rfl⟩).1 (by rw [hr'.2,hT]; exact hu')
    have he : (g ∘ η ∘ r) '' Icc 0 u = g '' (η '' Icc 0 (r u)) := by
      rw [← clockInverse_image hs hm h0 hT hu'.le,image_image,image_image]
      rfl
    change IsFilling (fwdHull (fun x : ℝ => W x.toNNReal) u) ((g ∘ η ∘ r) '' Icc 0 u)
    have hf := hfill (r u) hrt
    have hru : s (r u) = u := hr'.2
    rw [hru] at hf
    rw [he,hf]
    exact isFilling_fillH ((isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Icc_right hrt.le))).image_of_continuousOn
      (hg.mono (image_mono (Icc_subset_Icc_right hrt.le))))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.mapped_generating_trace
