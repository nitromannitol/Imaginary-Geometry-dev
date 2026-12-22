import IGBlueprint.Lib.N28_1FinOrder
import IGBlueprint.Lib.N28_1FinArc

/-! The retained interval of a simple radial strand started with the force
at the driver. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin

variable {W X : Angle}

theorem image_real_param (f : ℝ≥0 → ℂ) (d : ℝ≥0) :
    (fun t : ℝ => f t.toNNReal) '' Icc 0 d = f '' Icc 0 d := by
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨t.toNNReal,⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩,rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨t,⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩,by simp only [Real.toNNReal_coe]⟩

theorem injOn_real_param {f : ℝ≥0 → ℂ} {d : ℝ≥0} (h : InjOn f (Icc 0 d)) :
    InjOn (fun t : ℝ => f t.toNNReal) (Icc 0 d) := by
  intro s hs t ht he
  have h1 := h ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 hs.2⟩ ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩ he
  exact (Real.toNNReal_eq_toNNReal_iff hs.1 ht.1).1 h1

theorem tip_eq_cis (hA : AllGen W) {v : ℝ≥0} (hv : radialTip W v ∈ circle) :
    radialTip W v = cis (W 0+backGap W v 0) := by
  rw [←radialCoverTip_exp hA.cont (hA.gen0 v),coverTip_eq_backGap hA hv,cis_eq_exp,mul_comm]

/-- A free arc of the circle, seen from a simple radial strand all of whose
contacts are lifted into one closed arc. -/
theorem radial_free_arc (hA : AllGen W) {d : ℝ≥0} (hd : 0 < d) (hi : InjOn (radialTip W) (Icc 0 d)) {α β : ℝ}
    (hαβ : α ≤ β) (hcon : ∀ t ≤ d, radialTip W t ∈ circle → ∃ θ ∈ Icc α β, radialCoverTip W t = (θ : ℂ)) {θ₀ : ℝ}
    (hθ : θ₀ ∈ Ioo β (α+2*π)) : cis θ₀ ∈ closure (radialDomain W d) := by
  have h := free_arc_mem_closure (γ := fun t : ℝ => radialTip W t.toNNReal)
    (l := fun t : ℝ => Complex.I*radialCoverTip W t.toNNReal) (d := d) (NNReal.coe_pos.2 hd)
    (hA.tip0.comp continuous_real_toNNReal).continuousOn (injOn_real_param hi)
    (continuous_const.mul ((continuous_coverTip hA).comp continuous_real_toNNReal)).continuousOn
    (fun t _ => radialCoverTip_exp hA.cont (hA.gen0 _)) (fun t _ => N23_1Fin.tip_mem_closure hA.cont (hA.gen0 _)) hαβ
    (fun t ht hc => by
      obtain ⟨θ,h1,h2⟩ := hcon t.toNNReal (Real.toNNReal_le_iff_le_coe.2 ht.2) hc
      exact ⟨θ,h1,by rw [h2,mul_comm]⟩) hθ
  rw [image_real_param] at h
  rwa [(hA.gen0 d).2.2.2.2.2]

/-- **The retained interval**, from the one-sided order of the contacts. -/
theorem retained_of_side (hA : AllGen W) {d : ℝ≥0} (hd : 0 < d) (hi : InjOn (radialTip W) (Icc 0 d)) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hside : ∀ u ∈ Ioc 0 d, radialTip W u ∈ circle → σ*backGap W u 0 ∈ Ioo 0 (2*π))
    (hord : ∀ u ∈ Ioc 0 d, ∀ v ∈ Ioc 0 d, u < v → radialTip W u ∈ circle → radialTip W v ∈ circle →
      σ*backGap W u 0 < σ*backGap W v 0) :
    ∃ ε ∈ Ioo (0 : ℝ) (2*π),
      (∀ x ∈ Ioo 0 ε, cis (W 0-σ*x) ∈ closure (radialDomain W d) ∧ cis (W 0-σ*x) ∉ radialTip W '' Icc 0 d) ∧
      ∃ x : ℝ≥0 → ℝ, StrictMonoOn x {u ∈ Ioc 0 d | radialTip W u ∈ circle} ∧
        ∀ u ∈ {u ∈ Ioc 0 d | radialTip W u ∈ circle}, x u ∈ Ioo 0 (2*π-ε) ∧ radialTip W u = cis (W 0+σ*x u) := by
  have hpi := Real.pi_pos
  have hσ2 : σ*σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have h00 : radialCoverTip W 0 = (W 0 : ℂ) := radialCoverTip_zero hA.cont (hA.gen0 0)
  have ht0 : radialTip W 0 = cis (W 0) := by
    rw [←radialCoverTip_exp hA.cont (hA.gen0 0),h00,cis_eq_exp,mul_comm]
  let C : Set ℝ≥0 := Icc 0 d ∩ radialTip W ⁻¹' circle
  let y : ℝ≥0 → ℝ := fun u => σ*((radialCoverTip W u).re-W 0)
  have hyc : Continuous y := continuous_const.mul ((Complex.continuous_re.comp (continuous_coverTip hA)).sub continuous_const)
  have hCc : IsCompact C := isCompact_Icc.inter_right (isClosed_sphere.preimage hA.tip0)
  have h0C : (0 : ℝ≥0) ∈ C := ⟨⟨le_rfl,bot_le⟩,by rw [mem_preimage,ht0]; exact cis_mem_circle _⟩
  have hy (u : ℝ≥0) (hu : radialTip W u ∈ circle) : y u = σ*backGap W u 0 := by
    simp only [y,coverTip_eq_backGap hA hu,Complex.ofReal_re]
    ring
  have hy0 : y 0 = 0 := by simp only [y,h00,Complex.ofReal_re,sub_self,mul_zero]
  have hyr : ∀ u ∈ C, y u ∈ Ico 0 (2*π) := by
    intro u hu
    rcases eq_or_ne u 0 with h | h
    · rw [h,hy0]; exact ⟨le_rfl,by positivity⟩
    · rw [hy u hu.2]
      exact Ioo_subset_Ico_self (hside u ⟨pos_iff_ne_zero.2 h,hu.1.2⟩ hu.2)
  obtain ⟨m,hm,hmax⟩ := hCc.exists_isMaxOn ⟨0,h0C⟩ hyc.continuousOn
  have hmr := hyr m hm
  let ε := (2*π-y m)/2
  have hε0 : 0 < ε := half_pos (by linarith [hmr.2])
  have hε2 : ε < 2*π := by simp only [ε]; linarith [hmr.1]
  have hεm : y m < 2*π-ε := by simp only [ε]; linarith [hmr.2]
  have hcov (u : ℝ≥0) (hu : u ∈ C) : radialCoverTip W u = ((W 0+σ*y u : ℝ) : ℂ) := by
    rw [coverTip_eq_backGap hA hu.2,hy u hu.2,←mul_assoc,hσ2,one_mul]
  have htip (u : ℝ≥0) (hu : u ∈ C) : radialTip W u = cis (W 0+σ*y u) := by
    rw [tip_eq_cis hA hu.2,hy u hu.2,←mul_assoc,hσ2,one_mul]
  refine ⟨ε,⟨hε0,hε2⟩,fun x hx => ⟨?_,?_⟩,fun u => σ*backGap W u 0,?_,?_⟩
  · rcases hσ with h | h
    · have h1 := radial_free_arc hA hd hi (α := W 0) (β := W 0+y m) (θ₀ := W 0-x+2*π) (by linarith [hmr.1])
        (fun t ht hc => ⟨W 0+σ*y t,by
          have h2 := hyr t ⟨⟨bot_le,ht⟩,hc⟩
          have h3 : y t ≤ y m := hmax (show t ∈ C from ⟨⟨bot_le,ht⟩,hc⟩)
          rw [h,one_mul]
          constructor <;> linarith [h2.1],hcov t ⟨⟨bot_le,ht⟩,hc⟩⟩)
        ⟨by linarith [hx.2],by linarith [hx.1]⟩
      have h2 : cis (W 0-x+2*π) = cis (W 0-σ*x) := by
        rw [h,one_mul,cis_eq_exp,cis_eq_exp]
        push_cast
        rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
      rwa [h2] at h1
    · have h1 := radial_free_arc hA hd hi (α := W 0-y m) (β := W 0) (θ₀ := W 0+x) (by linarith [hmr.1])
        (fun t ht hc => ⟨W 0+σ*y t,by
          have h2 := hyr t ⟨⟨bot_le,ht⟩,hc⟩
          have h3 : y t ≤ y m := hmax (show t ∈ C from ⟨⟨bot_le,ht⟩,hc⟩)
          rw [h]
          constructor <;> linarith [h2.1],hcov t ⟨⟨bot_le,ht⟩,hc⟩⟩)
        ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have h2 : W 0+x = W 0-σ*x := by rw [h]; ring
      rwa [h2] at h1
  · rintro ⟨u,hu,he⟩
    have huC : u ∈ C := ⟨hu,by rw [mem_preimage,he]; exact cis_mem_circle _⟩
    rw [htip u huC] at he
    have h2 := hyr u huC
    have h3 : y u ≤ y m := hmax huC
    rcases hσ with h | h
    · rw [h,one_mul,one_mul] at he
      have h4 := cis_injOn (α := W 0-x) (β := W 0+y u) (by linarith [hx.2]) ⟨by linarith [hx.1,h2.1],le_rfl⟩
        ⟨le_rfl,by linarith [hx.1,h2.1]⟩ he
      linarith [hx.1,h2.1]
    · rw [h] at he
      have h4 := cis_injOn (α := W 0-y u) (β := W 0+x) (by linarith [hx.2]) ⟨by linarith,by linarith [hx.1,h2.1]⟩
        ⟨by linarith [hx.1,h2.1],by linarith⟩ he
      linarith [hx.1,h2.1]
  · intro u hu v hv huv
    exact hord u hu.1 v hv.1 huv hu.2 hv.2
  · intro u hu
    have huC : u ∈ C := ⟨⟨bot_le,hu.1.2⟩,hu.2⟩
    have h3 : y u ≤ y m := hmax huC
    refine ⟨⟨(hside u hu.1 hu.2).1,?_⟩,?_⟩
    · rw [hy u hu.2] at h3
      linarith
    · have h4 := htip u huC
      rwa [hy u hu.2] at h4

/-- The two starting cases. -/
theorem radial_retained (hA : AllGen W) (hF : ForceEq W X) (hS : SideRule W X) {d : ℝ≥0} (hd : 0 < d)
    (hi : InjOn (radialTip W) (Icc 0 d)) {σ : ℝ} (hσ : σ = 1 ∧ X 0 = 0 ∨ σ = -1 ∧ X 0 = 2*π) :
    ∃ ε ∈ Ioo (0 : ℝ) (2*π),
      (∀ x ∈ Ioo 0 ε, cis (W 0-σ*x) ∈ closure (radialDomain W d) ∧ cis (W 0-σ*x) ∉ radialTip W '' Icc 0 d) ∧
      ∃ x : ℝ≥0 → ℝ, StrictMonoOn x {u ∈ Ioc 0 d | radialTip W u ∈ circle} ∧
        ∀ u ∈ {u ∈ Ioc 0 d | radialTip W u ∈ circle}, x u ∈ Ioo 0 (2*π-ε) ∧ radialTip W u = cis (W 0+σ*x u) := by
  have hne {u v : ℝ≥0} (huv : u < v) (hv : v ≤ d) : radialTip W u ≠ radialTip W v := fun h =>
    huv.ne (hi ⟨bot_le,huv.le.trans hv⟩ ⟨bot_le,hv⟩ h)
  have hI {u v : ℝ≥0} (huv : u < v) : (u : ℝ) ∈ Ico (0 : ℝ) v := ⟨u.coe_nonneg,NNReal.coe_lt_coe.2 huv⟩
  rcases hσ with ⟨h,h0⟩ | ⟨h,h0⟩
  · apply retained_of_side hA hd hi (Or.inl h)
    · intro u hu hc
      rw [h,one_mul]
      exact backGap_right hA hF hS h0 hu.1 hc (fun w hw => hne hw hu.2) 0 ⟨le_rfl,NNReal.coe_pos.2 hu.1⟩
    · intro u hu v hv huv hcu hcv
      rw [h,one_mul,one_mul]
      exact (contact_order hA huv hcu hcv (hne huv hv.2)).1
        (backGap_right hA hF hS h0 hv.1 hcv (fun w hw => hne hw hv.2) u (hI huv)).1
  · apply retained_of_side hA hd hi (Or.inr h)
    · intro u hu hc
      rw [h]
      have h1 := backGap_left hA hF hS h0 hu.1 hc (fun w hw => hne hw hu.2) 0 ⟨le_rfl,NNReal.coe_pos.2 hu.1⟩
      constructor <;> linarith [h1.1,h1.2]
    · intro u hu v hv huv hcu hcv
      rw [h]
      have h1 := (contact_order hA huv hcu hcv (hne huv hv.2)).2
        (backGap_left hA hF hS h0 hv.1 hcv (fun w hw => hne hw hv.2) u (hI huv)).2
      linarith

end IGBlueprint.Lib.N28_1Fin
