import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.N62_4LastReal

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4

/-- Choose a genuine landing shortly before the last positive real
contact, so the old retained part and its whole forward bank span
are inside one small physical ball in the exterior comparison domain. -/
theorem exists_near_landing_ball {a : Stage} {w : Word}
    (ha : a.generated) (haW : Continuous a.W) (ha0 : a.W 0=0)
    (haTop : a.life=⊤) (haS : N2_8.SimpleStage a)
    {x q : ℝ≥0} (hx0 : 0<x) (hxq : x≤q) (hReal : (a.η x).im=0)
    (hAfter : ∀ v∈Ioc x q,(a.η v).im≠0)
    {s : Side} {v : ℝ} {O B : Set ℂ} (hB : IsOpen B) (hBx : a.η x∈B) (hBO : B⊆O)
    (hBank : ∀ y : ℝ,(y:ℂ)∈B → y∈s.ray ∧ y∉w.marks ∧ w.cum s |y|=v) :
    ∃ t∈Ioc 0 x,∃ d R : ℝ,0<d ∧ 0<R ∧ a.landingEnd w s v t ∧
      (∀ u∈Icc t x,‖a.η u-a.η x‖≤R) ∧
      (∀ u∈Ioc t q,(a.η u).im=0 →
        (a.η u).re∈s.ray ∧ s.sign*((a.η u).re-(a.η t).re)≤d) ∧
      (∀ u∈Icc 0 d,‖(((a.η t).re+s.sign*u:ℝ):ℂ)-a.η x‖≤R) ∧
      (∀ u∈Ioc 0 d,(a.η t).re+s.sign*u∈s.ray ∧ (a.η t).re+s.sign*u∉w.marks) ∧
      closedBall (a.η x) R⊆O := by
  obtain ⟨ρ,hρ,hρB⟩ := Metric.isOpen_iff.mp hB (a.η x) hBx
  let R := ρ/2
  let d := R/2
  have hR : 0<R := by positivity
  have hd : 0<d := by positivity
  have hRB : closedBall (a.η x) R⊆B :=
    (closedBall_subset_ball (show R<ρ by dsimp [R]; linarith)).trans hρB
  have hc := N2_5.continuous_eta_of_generated ha
  obtain ⟨ε,hε,hεA⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=x)) (R/4) (by positivity)
  let z : ℝ≥0 := x-min (ε/2).toNNReal (x/2)
  have hmin : 0 < min (ε/2).toNNReal (x/2) := lt_min (Real.toNNReal_pos.mpr (by positivity))
    (by positivity)
  have hminx : min (ε/2).toNNReal (x/2)<x := (min_le_right _ _).trans_lt (by simpa using (half_lt_self hx0))
  have hzx : z<x := tsub_lt_self hx0 hmin
  have hnear (τ : ℝ≥0) (hτ : τ∈Icc z x) : ‖a.η τ-a.η x‖ < R/4 := by
    rw [←dist_eq_norm]
    apply hεA
    rw [NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hτ.2))]
    have hzco : (z:ℝ)=(x:ℝ)-(min (ε/2).toNNReal (x/2):ℝ≥0) := by
      dsimp [z]
      rw [NNReal.coe_sub hminx.le]
    have hδ : (min (ε/2).toNNReal (x/2):ℝ≥0)≤(ε/2).toNNReal := min_le_left _ _
    have hδ' : ((min (ε/2).toNNReal (x/2):ℝ≥0):ℝ)≤ε/2 := by
      exact (NNReal.coe_le_coe.mpr hδ).trans_eq (Real.coe_toNNReal _ (by positivity))
    have hτ' : (z:ℝ)≤τ := by exact_mod_cast hτ.1
    linarith
  have hbank (τ : ℝ≥0) (hτ : τ∈Ioc z x) (he : (a.η τ).im=0) :
      (a.η τ).re∈s.ray ∧ (a.η τ).re∉w.marks ∧ w.cum s |(a.η τ).re|=v := by
    have hr : a.η τ=((a.η τ).re:ℂ) := Complex.ext rfl (by simp [he])
    apply hBank
    rw [←hr]
    apply hRB
    rw [mem_closedBall,dist_eq_norm]
    have h := hnear τ ⟨hτ.1.le,hτ.2⟩
    linarith
  obtain ⟨t,ht,hland⟩ := N4_6LandingDensity.exists_landingEnd_after ha haW ha0 haS hzx
    (by rw [haTop]; exact ENNReal.coe_lt_top) hReal hbank
  have htReal := hland.2.1.1
  refine ⟨t,⟨zero_le.trans_lt ht.1,ht.2⟩,d,R,hd,hR,hland,?_,?_,?_,?_,hRB.trans hBO⟩
  · intro u hu
    exact ((hnear u ⟨ht.1.le.trans hu.1,hu.2⟩).trans (by linarith)).le
  · intro u hu hreal
    have hux : u≤x := by
      by_contra! h
      exact hAfter u ⟨h,hu.2⟩ hreal
    have h := hbank u ⟨ht.1.trans hu.1,hux⟩ hreal
    have h₁ := hnear u ⟨ht.1.le.trans hu.1.le,hux⟩
    have h₂ := hnear t ⟨ht.1.le,ht.2⟩
    have hre₁ := Complex.abs_re_le_norm (a.η u-a.η x)
    have hre₂ := Complex.abs_re_le_norm (a.η t-a.η x)
    rw [sub_re] at hre₁ hre₂
    refine ⟨h.1,?_⟩
    cases s <;> simp [Side.sign,d] <;>
      linarith [(abs_le.mp hre₁).1,(abs_le.mp hre₁).2,(abs_le.mp hre₂).1,(abs_le.mp hre₂).2]
  · intro u hu
    have ht' : a.η t=((a.η t).re:ℂ) := Complex.ext rfl (by simp [htReal])
    have he : ((((a.η t).re+s.sign*u:ℝ):ℂ)-a.η x)=
        (a.η t-a.η x)+(s.sign*u:ℝ) := by
      rw [Complex.ofReal_add,←ht']
      ring
    rw [he]
    have h := norm_add_le (a.η t-a.η x) ((s.sign*u:ℝ):ℂ)
    have hnorm : ‖((s.sign*u:ℝ):ℂ)‖=u := by
      rw [norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hu.1]
      cases s <;> norm_num [Side.sign]
    rw [hnorm] at h
    have hud : u≤R/2 := hu.2
    linarith [hnear t ⟨ht.1.le,ht.2⟩,hud]
  · intro u hu
    have ht' : a.η t=((a.η t).re:ℂ) := Complex.ext rfl (by simp [htReal])
    have he : ((((a.η t).re+s.sign*u:ℝ):ℂ)-a.η x)=
        (a.η t-a.η x)+(s.sign*u:ℝ) := by rw [Complex.ofReal_add,←ht']; ring
    have hnorm : ‖((s.sign*u:ℝ):ℂ)‖=u := by
      rw [norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg hu.1.le]
      cases s <;> norm_num [Side.sign]
    have hh := norm_add_le (a.η t-a.η x) ((s.sign*u:ℝ):ℂ)
    rw [hnorm] at hh
    have hIn : (((a.η t).re+s.sign*u:ℝ):ℂ)∈closedBall (a.η x) R := by
      rw [mem_closedBall,dist_eq_norm,he]
      have hud : u≤R/2 := hu.2
      linarith [hnear t ⟨ht.1.le,ht.2⟩,hud]
    exact ⟨(hBank _ (hRB hIn)).1,(hBank _ (hRB hIn)).2.1⟩

end IGBlueprint.Lib.N62_4
