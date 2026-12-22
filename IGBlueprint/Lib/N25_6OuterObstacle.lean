import IGBlueprint.Lib.N25_6ReceiverSlitCollar

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Bornology
namespace IGBlueprint.Lib.N25_6

/-- The closed exterior of the reciprocal unit disk is connected,
closed and unbounded. -/
theorem unit_outer_obstacle :
    IsConnected (ball (0:ℂ) 1)ᶜ∧¬ IsBounded (ball (0:ℂ) 1)ᶜ := by
  have hconn' : IsConnected (sphere (0:ℂ) 1×ˢ Ici (1:ℝ)) :=
    (isConnected_sphere (by rw [Complex.rank_real_complex];norm_num) 0 zero_le_one).prod isConnected_Ici
  have hm := hconn'.image (fun p : ℂ×ℝ=>p.2 • p.1)
    (continuous_snd.smul continuous_fst).continuousOn
  have he : (ball (0:ℂ) 1)ᶜ=(fun p:ℂ×ℝ=>p.2 • p.1) '' (sphere (0:ℂ) 1×ˢ Ici (1:ℝ)) := by
    ext z
    simp only [mem_compl_iff,mem_ball_zero_iff,not_lt,mem_image,mem_prod,mem_Ici,Prod.exists]
    constructor
    · intro hz
      have hpos : 0<‖z‖:=zero_lt_one.trans_le hz
      refine ⟨‖z‖⁻¹ • z,‖z‖,⟨?_,hz⟩,?_⟩
      · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
            inv_mul_cancel₀ hpos.ne']
      · rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]
    · rintro ⟨w,t,⟨hw,ht⟩,rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      rwa [norm_smul,hw,mul_one,Real.norm_of_nonneg (zero_le_one.trans ht)]
  refine ⟨he.symm ▸ hm,?_⟩
  intro h
  obtain ⟨R,hR⟩:=h.subset_ball (0:ℂ)
  let z : ℂ:=((|R|+1:ℝ):ℂ)
  have hzn : ‖z‖=|R|+1 := by
      change ‖((|R|+1:ℝ):ℂ)‖=|R|+1
      rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hz : z∈(ball (0:ℂ) 1)ᶜ := by
    rw [mem_compl_iff,mem_ball_zero_iff,hzn,not_lt];linarith [abs_nonneg R]
  have hh:=mem_ball_zero_iff.1 (hR hz)
  rw [hzn] at hh
  linarith [le_abs_self R]

end IGBlueprint.Lib.N25_6
