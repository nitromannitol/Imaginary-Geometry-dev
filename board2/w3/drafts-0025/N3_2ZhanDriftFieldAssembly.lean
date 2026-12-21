import IGBlueprint.Lib.N3_2ZhanGeneratorIdentify
import InteractingSLE.Spec.ZhanGT4.DualSeedFieldTube
import InteractingSLE.Spec.ZhanGT4.DualSeedPathOn

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N3_2
open InteractingSLE.ZhanGT4

/-- Glue the actual protected spatial boxes along one path. The
generator identity is the explicit density calculation at the driver;
the stopped-field adaptation is then supplied by the native
event-localization theorem. -/
theorem actual_drift_path_of_boxes {Ω : Type} {B D : ℝ≥0→Ω→ℝ} {ω : Ω}
    {σ ρ K : ℝ} {ε S : ℝ≥0} (hεS : ε≤S) (hK : 0≤K)
    {b : ℝ→ℝ} {L Lx Lxx Lxxx Lt : ℝ→ℝ→ℝ}
    (hD : ∀ t∈Icc (ε:ℝ) S,HasDerivWithinAt (fun s : ℝ=>D s.toNNReal ω)
      (b t) (Icc (ε:ℝ) S) t)
    (hbc : ContinuousOn b (Icc (ε:ℝ) S))
    (hbb : ∀ t∈Icc (ε:ℝ) S,|b t|≤K)
    (hbox : ∀ t∈Icc (ε:ℝ) S,∃ c d : ℝ,Icc c d∈𝓝[Icc (ε:ℝ) S] t ∧
      t∈Icc c d ∧ IsLogField L Lx Lxx Lxxx Lt c d (driftDriver σ B D ω t) ρ K)
    (hgen : ∀ t∈Icc (ε:ℝ) S,Lt t (driftDriver σ B D ω t)+
      b t*Lx t (driftDriver σ B D ω t)+σ^2/2*
        (Lxx t (driftDriver σ B D ω t)+(Lx t (driftDriver σ B D ω t))^2)=0) :
    IsDriftLogField unitFilt σ (3*ρ/4) K (atPath B ω) (atPath D ω)
      (fun _=>b) ε (fun _=>S) (fun _=>L) (fun _=>Lx) (fun _=>Lxx)
      (fun _=>Lxxx) (fun _=>Lt) := by
  have hfacts := tube_of_isLogField (R₀:=3*ρ) le_rfl hbox
  have htube (u : Unit) :
      driftTube σ (atPath B ω) (atPath D ω) ε S (4*(3*ρ/4)) u=
      {p : ℝ×ℝ|p.1∈Icc (ε:ℝ) S ∧ |p.2-driftDriver σ B D ω p.1|<3*ρ} := by
    rw [show 4*(3*ρ/4)=3*ρ by ring]
    rfl
  refine ⟨fun _=>hεS,hK,fun _=>hD,fun _=>hbc,fun _=>hbb,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro u p hp
    rw [htube] at hp
    exact (hfacts.1 p hp).1
  · intro u p hp
    rw [htube] at hp
    exact (hfacts.1 p hp).2.1
  · intro u p hp
    rw [htube] at hp
    exact (hfacts.1 p hp).2.2.1
  · intro u p hp
    rw [htube] at hp
    exact (hfacts.1 p hp).2.2.2.1
  · intro u;rw [htube];exact hfacts.2.1
  · intro u;rw [htube];exact hfacts.2.2.1
  · intro u;rw [htube];exact hfacts.2.2.2.1
  · intro u;rw [htube];exact hfacts.2.2.2.2
  · intro u p hp
    rw [htube] at hp
    exact (hfacts.1 p hp).2.2.2.2
  · intro u t ht
    exact hgen t ht
  · intro r hr
    have he : ({u : Unit|r≤S}.indicator fun u=>L r (driftDriver σ (atPath B ω) (atPath D ω) u r))=
        fun _ : Unit=>({u : Unit|r≤S}.indicator fun u=>L r
          (driftDriver σ (atPath B ω) (atPath D ω) u r)) () := by funext u;cases u;rfl
    rw [he];exact measurable_const
  · intro r hr
    have he : ({u : Unit|r≤S}.indicator fun u=>Lx r (driftDriver σ (atPath B ω) (atPath D ω) u r))=
        fun _ : Unit=>({u : Unit|r≤S}.indicator fun u=>Lx r
          (driftDriver σ (atPath B ω) (atPath D ω) u r)) () := by funext u;cases u;rfl
    rw [he];exact measurable_const
  · intro r hr
    have he : ({u : Unit|r≤S}.indicator fun u=>Lxx r (driftDriver σ (atPath B ω) (atPath D ω) u r))=
        fun _ : Unit=>({u : Unit|r≤S}.indicator fun u=>Lxx r
          (driftDriver σ (atPath B ω) (atPath D ω) u r)) () := by funext u;cases u;rfl
    rw [he];exact measurable_const

end IGBlueprint.Lib.N3_2
