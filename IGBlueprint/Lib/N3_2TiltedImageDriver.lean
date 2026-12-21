import IGBlueprint.Lib.N3_2ActualColumnIto
import IGBlueprint.Lib.N3_2ActualImageField
import InteractingSLE.Spec.ZhanGT4.DualSeedFin3Ito

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE InteractingSLE.ZhanGT4 InteractingSLE.Girsanov

/-- Girsanov changes the finite variation offset while retaining the
literal stopped physical driver's complete real time extension. On
positive restart intervals its derivative gains precisely the actual
continuous drift correction. -/
theorem tilted_driver_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} {B θ : ℝ≥0→Ω→ℝ} {C k : ℝ} (hk : 0<k)
    (hθ : IsStronglyProgressive 𝓕 θ) (hb : ∀ t ω,|θ t ω|≤C)
    {W : Ω→ℝ→ℝ} {S : Ω→ℝ≥0}
    (hW : ∀ ω t,W ω t.toNNReal=W ω t)
    {β q : Ω→ℝ→ℝ}
    (hD : ∀ ω t,t∈Ioc (0:ℝ) (S ω)→
      HasDerivWithinAt (fun s=>W ω s-Real.sqrt k*B s.toNNReal ω)
        (β ω t) (Ioc 0 (S ω)) t)
    (hqc : ∀ ω,ContinuousOn (q ω) (Ioc 0 (S ω)))
    (hθq : ∀ ω t,t∈Ioc (0:ℝ) (S ω)→θ t.toNNReal ω= -q ω t/Real.sqrt k) :
    let B' := girsanovProcess B θ
    let D' := fun t ω=>W ω t-Real.sqrt k*B' t ω
    (∀ ω,driftDriver (Real.sqrt k) B' D' ω=W ω) ∧
      (∀ ω t,t∈Ioc (0:ℝ) (S ω)→
        HasDerivWithinAt (fun s=>D' s.toNNReal ω) (β ω t+q ω t) (Ioc 0 (S ω)) t) := by
  intro B' D'
  refine ⟨fun ω=>?_,fun ω t ht=>?_⟩
  · funext t
    unfold driftDriver
    dsimp [D']
    rw [hW]
    ring
  · have hc : ContinuousOn (fun s : ℝ=>θ s.toNNReal ω) (Ioc 0 (S ω)) :=
      ((hqc ω).neg.div_const (Real.sqrt k)).congr (fun s hs=>hθq ω s hs)
    haveI : Fact (t∈Icc (0:ℝ) (S ω)) := ⟨Ioc_subset_Icc_self ht⟩
    have he : Ioi (0:ℝ)∩Icc 0 (S ω)=Ioc 0 (S ω) := by ext u; simp; constructor <;> aesop
    have hn := nhdsWithin_inter_of_mem
      (nhdsWithin_le_nhds (Ioi_mem_nhds ht.1) : Ioi (0:ℝ)∈𝓝[Icc 0 (S ω)] t)
    rw [he] at hn
    have hct := hc t ht
    change Tendsto (fun s : ℝ=>θ s.toNNReal ω) (𝓝[Ioc 0 (S ω)] t) (𝓝 (θ t.toNNReal ω)) at hct
    have hm := hc.stronglyMeasurableAtFilter_nhdsWithin (μ:=volume) measurableSet_Ioc t
    rw [hn] at hct hm
    have hI := (intervalIntegral.integral_hasDerivWithinAt_right (s:=Icc 0 (S ω))
      (intervalIntegrable_time hθ hb ω 0 t) hm hct).mono Ioc_subset_Icc_self
    have h' := (hD ω t ht).sub (hI.const_mul (Real.sqrt k))
    rw [hθq ω t ht] at h'
    refine (h'.congr_deriv (by field_simp [Real.sqrt_ne_zero'.2 hk];ring)).congr (fun s hs=>?_) ?_
    · dsimp [D',B',girsanovProcess,drift]
      rw [hW,Real.coe_toNNReal _ hs.1.le]
      ring
    · dsimp [D',B',girsanovProcess,drift]
      rw [hW,Real.coe_toNNReal _ ht.1.le]
      ring

/-- The native unrestricted-generator Itô field follows from the
local analytic map boxes, with the same positive restart drift and
uniform radius used for the original density. -/
theorem actual_image_drift_field_of_boxes {Ω : Type*} {B D : ℝ≥0→Ω→ℝ} {ω : Ω}
    {σ ρ K : ℝ} {ε S : ℝ≥0} (hεS : ε≤S) (hK : 0≤K)
    {b : ℝ→ℝ} {F Fx Fxx Fxxx Ft : ℝ→ℝ→ℝ}
    (hD : ∀ t∈Icc (ε:ℝ) S,HasDerivWithinAt (fun s : ℝ=>D s.toNNReal ω)
      (b t) (Icc (ε:ℝ) S) t)
    (hbc : ContinuousOn b (Icc (ε:ℝ) S))
    (hbb : ∀ t∈Icc (ε:ℝ) S,|b t|≤K)
    (hbox : ∀ t∈Icc (ε:ℝ) S,∃ c d : ℝ,Icc c d∈𝓝[Icc (ε:ℝ) S] t ∧
      t∈Icc c d ∧ IsLogField F Fx Fxx Fxxx Ft c d (driftDriver σ B D ω t) ρ K) :
    IsSeedDriftField σ (3*ρ/4) K (atPath B ω) (atPath D ω)
      (fun _=>b) ε (fun _=>S) (fun _=>F) (fun _=>Fx) (fun _=>Fxx)
      (fun _=>Fxxx) (fun _=>Ft) := by
  have hf := tube_of_isLogField (R₀:=3*ρ) le_rfl hbox
  have htube (u : Unit) :
      driftTube σ (atPath B ω) (atPath D ω) ε S (4*(3*ρ/4)) u=
      {p : ℝ×ℝ|p.1∈Icc (ε:ℝ) S ∧ |p.2-driftDriver σ B D ω p.1|<3*ρ} := by
    rw [show 4*(3*ρ/4)=3*ρ by ring]; rfl
  refine ⟨fun _=>hεS,hK,fun _=>hD,fun _=>hbc,fun _=>hbb,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u p hp; rw [htube] at hp; exact (hf.1 p hp).1
  · intro u p hp; rw [htube] at hp; exact (hf.1 p hp).2.1
  · intro u p hp; rw [htube] at hp; exact (hf.1 p hp).2.2.1
  · intro u p hp; rw [htube] at hp; exact (hf.1 p hp).2.2.2.1
  · intro u; rw [htube]; exact hf.2.1
  · intro u; rw [htube]; exact hf.2.2.1
  · intro u; rw [htube]; exact hf.2.2.2.1
  · intro u; rw [htube]; exact hf.2.2.2.2
  · intro u p hp; rw [htube] at hp; exact (hf.1 p hp).2.2.2.2

end IGBlueprint.Lib.N3_2
