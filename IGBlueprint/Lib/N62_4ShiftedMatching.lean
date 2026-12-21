import IGBlueprint.Lib.N62_4CapacityMatch

set_option autoImplicit false
noncomputable section
open Set
open scoped NNReal
namespace IGBlueprint.Lib.N62_4

/-- Restrict and translate a matched finite capacity interval to the
two actual positive landing origins. -/
theorem shifted_capacity_matching {P Q : ℝ≥0} {φ : ℝ≥0→ℝ≥0}
    (hm : StrictMonoOn φ (Icc 0 P)) (hMap : MapsTo φ (Icc 0 P) (Icc 0 Q))
    (hSurj : SurjOn φ (Icc 0 P) (Icc 0 Q)) (hEnd : φ P=Q)
    {t : ℝ≥0} (ht : t≤P) :
    let u := φ t
    let ψ := fun v : ℝ≥0=>φ (t+v)-u
    MapsTo ψ (Icc 0 (P-t)) (Icc 0 (Q-u)) ∧
      SurjOn ψ (Icc 0 (P-t)) (Icc 0 (Q-u)) ∧ ψ 0=0 ∧
      (∀ v∈Ioc 0 (P-t),0<ψ v) ∧
      ∀ v∈Icc 0 (P-t),u+ψ v=φ (t+v) := by
  let u := φ t
  let ψ := fun v : ℝ≥0=>φ (t+v)-u
  have htI : t∈Icc 0 P := ⟨by positivity,ht⟩
  have hu : u≤Q := (hMap htI).2
  have hTv (v : ℝ≥0) (hv : v∈Icc 0 (P-t)) : t+v∈Icc 0 P := by
    exact ⟨by positivity,by rw [add_comm]; exact (le_tsub_iff_right ht).mp hv.2⟩
  have hle (v : ℝ≥0) (hv : v∈Icc 0 (P-t)) : u≤φ (t+v) :=
    hm.monotoneOn htI (hTv v hv) (le_add_of_nonneg_right hv.1)
  have hback (v : ℝ≥0) (hv : v∈Icc 0 (P-t)) : u+ψ v=φ (t+v) := by
    dsimp [ψ]
    exact add_tsub_cancel_of_le (hle v hv)
  refine ⟨?_,?_,by simp [ψ,u],?_,hback⟩
  · intro v hv
    refine ⟨by positivity,?_⟩
    exact tsub_le_tsub_right (hMap (hTv v hv)).2 _
  · intro v hv
    have hvQ : u+v∈Icc 0 Q := ⟨by positivity,by rw [add_comm]; exact (le_tsub_iff_right hu).mp hv.2⟩
    obtain ⟨z,hz,hze⟩ := hSurj hvQ
    have htz : t≤z := by
      by_contra! hn
      have hh := hm hz htI hn
      rw [hze] at hh
      exact (not_lt_of_ge (le_add_of_nonneg_right hv.1)) hh
    refine ⟨z-t,⟨by positivity,tsub_le_tsub_right hz.2 _⟩,?_⟩
    dsimp [ψ]
    rw [add_tsub_cancel_of_le htz,hze,add_comm,add_tsub_cancel_right]
  · intro v hv
    apply tsub_pos_of_lt
    exact hm htI (hTv v ⟨hv.1.le,hv.2⟩) (lt_add_of_pos_right _ hv.1)

end IGBlueprint.Lib.N62_4
