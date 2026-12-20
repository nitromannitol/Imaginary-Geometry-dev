import IGBlueprint.Lib.N28_3MobiusBank
import IGBlueprint.RealReadings

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open QuantumZipper.CA
namespace IGBlueprint.Lib.N59_2

/-- A real Möbius transition has a sufficiently small real collar in
which its source and target bank signs agree literally. -/
theorem mobius_collar_shrink {a b c d x y ε : ℝ} (hdet : 0<a*d-b*c)
    (hε : 0<ε) (hy : c*y+d≠0)
    (hxy : (a*y+b)/(c*y+d)=x) :
    ∃ δ>0, MapsTo (realMobius a b c d) (ball (y:ℂ) δ∩H) (ball (x:ℂ) ε∩H) ∧
      ∀ s : Side,∀ r : ℝ,s.sign*(r-y)∈Ioo 0 δ →
        c*r+d≠0 ∧ s.sign*((a*r+b)/(c*r+d)-x)∈Ioo 0 ε ∧
          0<(c*r+d)/(c*y+d) := by
  have hyC : (c:ℂ)*y+d≠0 := by exact_mod_cast hy
  have hd : ContinuousAt (realMobius a b c d) (y:ℂ) :=
    (N28_3.hasDerivAt_realMobius (a:=a) (b:=b) hyC).continuousAt
  have hGy : realMobius a b c d (y:ℂ)=(x:ℂ) := by
    unfold realMobius
    exact_mod_cast hxy
  have hball : ∀ᶠ z in 𝓝 (y:ℂ),realMobius a b c d z∈ball (x:ℂ) ε := by
    exact hd.eventually_mem (by rw [hGy]; exact ball_mem_nhds _ hε)
  have hc : ContinuousAt (fun r : ℝ => (c*r+d)/(c*y+d)) y := by fun_prop
  have hratio : ∀ᶠ r in 𝓝 y,0<(c*r+d)/(c*y+d) := hc.eventually_mem
    (show Ioi (0:ℝ)∈𝓝 ((c*y+d)/(c*y+d)) by rw [div_self hy]; exact Ioi_mem_nhds zero_lt_one)
  obtain ⟨δ₁,hδ₁,hδ₁B⟩ := Metric.mem_nhds_iff.1 hball
  obtain ⟨δ₂,hδ₂,hδ₂B⟩ := Metric.mem_nhds_iff.1 hratio
  let δ := min δ₁ δ₂
  have hδ : 0<δ := lt_min hδ₁ hδ₂
  refine ⟨δ,hδ,fun z hz => ⟨hδ₁B (ball_subset_ball (min_le_left _ _) hz.1),realMobius_mem_H hdet hz.2⟩,?_⟩
  intro s r hr
  have hrabs : |r-y|<δ := by
    cases s <;> simp [Side.sign,abs_of_neg,abs_of_nonneg] at hr ⊢
    all_goals rw [abs_lt] <;> constructor <;> linarith [hr.1,hr.2]
  have hrB : (r:ℂ)∈ball (y:ℂ) δ₁ := by
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact hrabs.trans_le (min_le_left _ _)
  have hrB' : r∈ball y δ₂ := by
    rw [mem_ball,Real.dist_eq]
    exact hrabs.trans_le (min_le_right _ _)
  have hrat : 0<(c*r+d)/(c*y+d) := hδ₂B hrB'
  have hnr : c*r+d≠0 := fun h => by rw [h,zero_div] at hrat; exact (lt_irrefl _ hrat)
  have hden : 0<(c*r+d)*(c*y+d) := by
    have he := mul_pos hrat (sq_pos_of_ne_zero hy)
    have hEq : (c*r+d)/(c*y+d)*(c*y+d)^2=(c*r+d)*(c*y+d) := by
      field_simp [hy]
    rwa [hEq] at he
  have hdiff : (a*r+b)/(c*r+d)-x=(a*d-b*c)*(r-y)/((c*r+d)*(c*y+d)) := by
    rw [←hxy]
    have hnr' : r*c+d≠0 := by simpa only [mul_comm] using hnr
    have hy' : y*c+d≠0 := by simpa only [mul_comm] using hy
    field_simp [hnr,hy,hnr',hy'] <;> ring
  have hpos : 0<s.sign*((a*r+b)/(c*r+d)-x) := by
    rw [hdiff,←mul_div_assoc,←mul_assoc,mul_comm s.sign (a*d-b*c),mul_assoc]
    exact div_pos (mul_pos hdet hr.1) hden
  have hGr : realMobius a b c d (r:ℂ)∈ball (x:ℂ) ε := hδ₁B hrB
  have hR : realMobius a b c d (r:ℂ)=(((a*r+b)/(c*r+d):ℝ):ℂ) := by
    unfold realMobius
    push_cast
    rfl
  rw [hR,mem_ball,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hGr
  have hsg : s.sign*((a*r+b)/(c*r+d)-x)≤|((a*r+b)/(c*r+d)-x)| := by
    cases s
    · change -(1:ℝ)*((a*r+b)/(c*r+d)-x)≤|((a*r+b)/(c*r+d)-x)|
      rw [neg_one_mul]
      exact neg_le_abs _
    · change (1:ℝ)*((a*r+b)/(c*r+d)-x)≤|((a*r+b)/(c*r+d)-x)|
      rw [one_mul]
      exact le_abs_self _
  exact ⟨hnr,⟨hpos,hsg.trans_lt hGr⟩,hrat⟩

end IGBlueprint.Lib.N59_2
