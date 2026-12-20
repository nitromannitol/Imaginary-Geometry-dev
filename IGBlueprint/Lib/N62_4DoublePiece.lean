import InteractingSLE.Foundations.Complex.Kernel
import InteractingSLE.Foundations.Loewner.YuanTrace

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (H Hbar)

/-- Doubling a full compact upper-half-plane piece that meets the real
axis gives a full connected compact set in the plane. -/
theorem double_piece {K : Set ℂ} (hk : IsCompact K) (hc : IsPreconnected K)
    (hu : K⊆Hbar) (h0 : 0∈K) (hfull : IsPreconnected (H\K)) :
    IsCompact (K ∪ conj '' K) ∧ IsPreconnected (K ∪ conj '' K) ∧
      IsPreconnected (K ∪ conj '' K)ᶜ ∧ MapsTo conj (K ∪ conj '' K) (K ∪ conj '' K) := by
  let D := K ∪ conj '' K
  have h0' : (0:ℂ)∈conj '' K := ⟨0,h0,map_zero _⟩
  have hd : IsCompact D := hk.union (hk.image continuous_conj)
  have hdc : IsPreconnected D := hc.union 0 h0 h0' (hc.image _ continuous_conj.continuousOn)
  have hsym : MapsTo conj D D := by
    intro z hz
    rcases hz with hz|⟨w,hw,rfl⟩
    · exact Or.inr ⟨z,hz,rfl⟩
    · exact Or.inl (by simpa using hw)
  let A := Hbar\K
  have hAc : IsPreconnected A := by
    refine hfull.subset_closure (fun z hz=>⟨(show 0<z.im from hz.1).le,hz.2⟩) ?_
    intro z hz
    have hzcl : z∈closure H := by rw [InteractingSLE.closure_H]; exact hz.1
    rw [_root_.mem_closure_iff] at hzcl ⊢
    intro U hU hzU
    obtain ⟨y,hy,hyH⟩ := hzcl (U∩Kᶜ) (hU.inter hk.isClosed.isOpen_compl) ⟨hzU,hz.2⟩
    exact ⟨y,hy.1,⟨hyH,hy.2⟩⟩
  have hAbar : IsPreconnected (conj '' A) := hAc.image _ continuous_conj.continuousOn
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_closedBall (0:ℂ)).mp hk.isBounded
  let p : ℂ := ((|r|+1:ℝ):ℂ)
  have hpn : p∉K := by
    intro hp
    have h := mem_closedBall_zero_iff.mp (hr hp)
    have hp' : ‖p‖=|r|+1 := by rw [show p=(((|r|+1:ℝ):ℂ)) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [hp'] at h
    linarith [le_abs_self r]
  have hpA : p∈A := ⟨by simp [p,QuantumZipper.Hbar],hpn⟩
  have hpB : p∈conj '' A := ⟨p,hpA,by simp [p]⟩
  have hAcB : IsPreconnected (A ∪ conj '' A) := hAc.union p hpA hpB hAbar
  have hEq : A ∪ conj '' A=Dᶜ := by
    ext z
    constructor
    · intro hz hzD
      rcases hz with hz|⟨w,hw,rfl⟩
      · rcases hzD with h|⟨w,hw,he⟩
        · exact hz.2 h
        · have hz0 : z.im=0 := by
            have h1 : 0≤z.im := hz.1
            have h2 : 0≤w.im := hu hw
            rw [←he,conj_im] at h1
            rw [←he,conj_im]
            linarith
          have hwz : w=z := by
            rw [←he]
            have he' : w.im=0 := by rwa [←he,conj_im,neg_eq_zero] at hz0
            exact (conj_eq_iff_im.mpr he').symm
          exact hz.2 (hwz ▸ hw)
      · have h : w∈D := by simpa using hsym hzD
        rcases h with h|⟨v,hv,he⟩
        · exact hw.2 h
        · have hw0 : w.im=0 := by
            have h1 : 0≤w.im := hw.1
            have h2 : 0≤v.im := hu hv
            rw [←he,conj_im] at h1
            rw [←he,conj_im]
            linarith
          have hvw : v=w := by
            rw [←he]
            have he' : v.im=0 := by rwa [←he,conj_im,neg_eq_zero] at hw0
            exact (conj_eq_iff_im.mpr he').symm
          exact hw.2 (hvw ▸ hv)
    · intro hz
      by_cases h : 0≤z.im
      · exact Or.inl ⟨h,fun hzK=>hz (Or.inl hzK)⟩
      · have hcz : conj z∈A := ⟨by simp [QuantumZipper.Hbar]; linarith,fun hh=>hz (Or.inr ⟨conj z,hh,conj_conj z⟩)⟩
        exact Or.inr ⟨conj z,hcz,conj_conj z⟩
  exact ⟨hd,hdc,hEq ▸ hAcB,hsym⟩

end IGBlueprint.Lib.N62_4
