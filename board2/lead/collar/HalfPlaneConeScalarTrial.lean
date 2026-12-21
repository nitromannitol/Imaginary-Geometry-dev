import IGBlueprint.Lib.N21_3Meas
import IGBlueprint.Lib.N21_1
import IGBlueprint.Lib.N35_2Legal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex IGBlueprint
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N72_10
open N21_1

theorem chi_dual_eq_neg {K : ℝ} (hK : 0<K) : chi (dual K)= -chi K := by
  have hs : 0<Real.sqrt K := Real.sqrt_pos.2 hK
  have hsd : Real.sqrt (dual K)=4/Real.sqrt K := by
    unfold dual
    rw [Real.sqrt_div (by norm_num : (0:ℝ)≤16)]
    norm_num
  change 2/Real.sqrt (dual K)-Real.sqrt (dual K)/2= -(2/Real.sqrt K-Real.sqrt K/2)
  rw [hsd]
  field_simp
  ring

theorem half_plane_cone_weight {K α : ℝ} (hK : 0<K) :
    (period (dual K)-2*π*α)/lam K-2=K-6-2*π*α/lam K := by
  have h := chi_dual_eq_neg hK
  have hs : 0<Real.sqrt K := Real.sqrt_pos.2 hK
  unfold period
  rw [h]
  change (2*π*(-(2/Real.sqrt K-Real.sqrt K/2))-2*π*α)/(π/Real.sqrt K)-2 =
    K-6-2*π*α/(π/Real.sqrt K)
  field_simp [hs.ne',Real.pi_ne_zero]
  nlinarith [Real.sq_sqrt hK.le]

theorem one_word_pi_legal {c : ℝ} (hc : -2<c) : (CircleWord.one 0 π c).legal := by
  have hgap (i : (CircleWord.one 0 π c).Idx) : (CircleWord.one 0 π c).gap i=π := by
    have hi : i=⟨0,by simp [CircleWord.one]⟩ := Fin.eq_zero i
    rw [hi]
    change π+2*π*(0:ℤ)-0=π
    simp
  have hρ (i : (CircleWord.one 0 π c).Idx) : (CircleWord.one 0 π c).ρ i=c := by
    have hi : i=⟨0,by simp [CircleWord.one]⟩ := Fin.eq_zero i
    rw [hi]
    rfl
  refine ⟨⟨fun i j _ =>by rw [hgap,hgap],fun i=>by rw [hgap]; exact ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩⟩,?_⟩
  intro x hx
  simp_rw [hgap,hρ]
  change -2<(∑ i : Fin 1, if π≤x then c else 0) ∧ -2<(∑ i : Fin 1, if x≤π then c else 0)
  simp only [Fin.sum_univ_one]
  constructor <;> split <;> linarith

theorem half_plane_cone_bank {K c β x : ℝ} (hK : 0<K) (hx : x∈Ioo 0 π) :
    -((CircleWord.one 0 π c).harmonic K (3*period (dual K)/4+c*lam K/2) (cis x)+
      insertion ((CircleWord.one 0 π c).strength K) (-β) (cis x))=
      -lam K-3*period (dual K)/4+chi (dual K)*x := by
  have hs : 0<Real.sqrt K := Real.sqrt_pos.2 hK
  have hcut : (1-cis x).arg=x/2-π/2 := arg_one_sub_cis ⟨hx.1,by linarith [hx.2,Real.pi_pos]⟩
  have hcut' : (1-cis x*cis (-π)).arg=x/2 := by
    rw [←cis_add]
    have h := A_eq_of (θ:=x+-π) (k:=(-1:ℤ)) (by constructor <;> norm_num <;> linarith [hx.1,hx.2,Real.pi_pos])
    unfold A at h
    rw [h]
    norm_num
    ring
  have harg : (cis x).arg=x := N21_3.arg_cis_of_mem ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩
  have hn : ‖cis x‖=1 := IGBlueprint.Lib.norm_cis x
  have hχ := chi_dual_eq_neg hK
  have hw : (CircleWord.one 0 π c).w=0 := rfl
  have hρ (i : (CircleWord.one 0 π c).Idx) : (CircleWord.one 0 π c).ρ i=c := by
    have hi : i=⟨0,by simp [CircleWord.one]⟩ := Fin.eq_zero i
    rw [hi]
    rfl
  have hv (i : (CircleWord.one 0 π c).Idx) : (CircleWord.one 0 π c).v i=π := by
    have hi : i=⟨0,by simp [CircleWord.one]⟩ := Fin.eq_zero i
    rw [hi]
    rfl
  unfold CircleWord.harmonic CircleWord.strength CircleWord.total insertion
  simp_rw [hw,hρ,hv]
  change -(3*period (dual K)/4+c*(π/Real.sqrt K)/2-
    (0+(∑ i : Fin 1,c*π)/2)/Real.sqrt K-2/Real.sqrt K*(1-cis x*cis (-0)).arg-
    (∑ i : Fin 1,c/Real.sqrt K*(1-cis x*cis (-π)).arg)+
    ((chi K+(2+(∑ i : Fin 1,c))/(2*Real.sqrt K))*(cis x).arg+(-β)*Real.log ‖cis x‖))=
      -(π/Real.sqrt K)-3*period (dual K)/4+chi (dual K)*x
  have hzero : cis 0=1 := by simp [cis]
  simp only [Fin.sum_univ_one,neg_zero,hzero,mul_one,hcut,hcut',harg,hn,Real.log_one,mul_zero,add_zero]
  rw [hχ]
  field_simp [hs.ne']
  ring

end IGBlueprint.Lib.N72_10
#print axioms IGBlueprint.Lib.N72_10.half_plane_cone_bank
#print axioms IGBlueprint.Lib.N72_10.half_plane_cone_weight
#print axioms IGBlueprint.Lib.N72_10.one_word_pi_legal
