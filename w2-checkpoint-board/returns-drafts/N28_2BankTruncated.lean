import IGBlueprint.Lib.N28_2BankShorten

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Local continuation persists after passing to any two positive
canonical prefixes, even if the contact times accumulate. -/
theorem agreesPast_prefix {C : Cap} {A B : BankView} {v w : ℝ} {s r : Side}
    (hA : A.good C v s) (hB : B.good C w r) {c d : Curve}
    (hc : c.Simple) (hd : d.Simple) {τ σ : ℝ}
    (hτ : τ∈Ioc (0:ℝ) 1) (hσ : σ∈Ioc (0:ℝ) 1)
    (hfull : BankView.agreesPast C A B c d) :
    BankView.agreesPast C A B (c.part 0 τ) (d.part 0 σ) := by
  intro x hx u t i j hC hD hmatch
  obtain ⟨hC',hCeq⟩ := bank_clear_prefix_up hτ hC
  obtain ⟨hD',hDeq⟩ := bank_clear_prefix_up hσ hD
  obtain ⟨b,e,htb,hb,hje,he,hci,hdi,hm,_⟩ :=
    hfull x hx (τ*u) (τ*t) (σ*i) (σ*j) hC' hD' (hCeq.symm.trans (hmatch.trans hDeq))
  obtain ⟨T,Q,hT,_,hTτ,hQ,_,hQσ,hTi,hQi,hM,hN⟩ :=
    shorten_bank_match hA hB hc hd
      (mul_nonneg hτ.1.le (hC.1.trans hC.2.1.le)) htb hb
      (mul_nonneg hσ.1.le (hD.1.trans hD.2.1.le)) hje he
      (by simpa using mul_lt_mul_of_pos_left hC.2.2.1 hτ.1)
      (by simpa using mul_lt_mul_of_pos_left hD.2.2.1 hσ.1) hci hdi hm
  let m := T/τ
  let n := Q/σ
  have htm : t<m := (lt_div_iff₀ hτ.1).2 (by simpa [mul_comm] using hT)
  have hjn : j<n := (lt_div_iff₀ hσ.1).2 (by simpa [mul_comm] using hQ)
  have hm1 : m≤1 := (div_le_one hτ.1).2 hTτ.le
  have hn1 : n≤1 := (div_le_one hσ.1).2 hQσ.le
  have ht0 : 0≤t := hC.1.trans hC.2.1.le
  have hj0 : 0≤j := hD.1.trans hD.2.1.le
  have hTm : τ*m=T := by dsimp [m]; field_simp [hτ.1.ne']
  have hQn : σ*n=Q := by dsimp [n]; field_simp [hσ.1.ne']
  have hτI : τ∈unitInterval := ⟨hτ.1.le,hτ.2⟩
  have hσI : σ∈unitInterval := ⟨hσ.1.le,hσ.2⟩
  have hscaleC : A.piece C (c.part 0 τ) t m=A.piece C c (τ*t) T := by
    unfold BankView.piece
    rw [part_of_prefix_scale c hτI ⟨ht0,hC.2.2.1.le⟩ ⟨ht0.trans htm.le,hm1⟩ htm.le,hTm]
  have hscaleD : B.piece C (d.part 0 σ) j n=B.piece C d (σ*j) Q := by
    unfold BankView.piece
    rw [part_of_prefix_scale d hσI ⟨hj0,hD.2.2.1.le⟩ ⟨hj0.trans hjn.le,hn1⟩ hjn.le,hQn]
  refine ⟨m,n,htm,hm1,hjn,hn1,?_,?_,hscaleC.trans (hM.trans hscaleD.symm),hscaleC.symm ▸ hN⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [N1_1.part_run c hτI ⟨ht0.trans hz.1,hz.2.trans hm1⟩]
    apply hTi
    refine ⟨τ*z,⟨mul_le_mul_of_nonneg_left hz.1 hτ.1.le,?_⟩,rfl⟩
    rw [←hTm]
    exact mul_le_mul_of_nonneg_left hz.2 hτ.1.le
  · rintro _ ⟨z,hz,rfl⟩
    rw [N1_1.part_run d hσI ⟨hj0.trans hz.1,hz.2.trans hn1⟩]
    apply hQi
    refine ⟨σ*z,⟨mul_le_mul_of_nonneg_left hz.1 hσ.1.le,?_⟩,rfl⟩
    rw [←hQn]
    exact mul_le_mul_of_nonneg_left hz.2 hσ.1.le

end IGBlueprint.Lib.N28_2
