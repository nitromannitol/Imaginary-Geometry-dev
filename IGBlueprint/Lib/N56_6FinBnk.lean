import IGBlueprint.Lib.N56_6FinCut
import IGBlueprint.Lib.N56_4FinCht
import IGBlueprint.Lib.N56_3Fin
import IGBlueprint.Lib.N54_2FinOne

/-!
# Node 56.6: the bank chart at a cut, and the dimension in it

`crt_bank`: the chart at an access is a bank chart (as `Crt.bank` of 56.4; here the disk map has a pole at the origin). `ray_cl`: 56.3 for the line of
the ray and its translates, on both sides.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N56_4Fin
open IGBlueprint.Lib.N54_2Fin (exists_frame frame_pair ray_of_ae order_step std_plaw deck_two)
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_1 (upSet downSet logLine_pos)

variable {u z : ℂ} {S : Set ℂ} {P U : Region} {F : ℂ ≃ₜ ℂ} {ε δ : ℝ} {f : SphereMap} {g : ℝ → ℂ}

/-- **The chart of the bank.** The disk map has a pole at the origin, which is not in the range of the exponential. -/
theorem crt_bank (C : Crt f u z (range g) S F ε δ) (B : Nbh u (range g) S P F ε) (hf : Extended f disc U)
    (hd : DifferentiableOn ℂ (fun ζ => value (f (pt ζ))) (D \ {0})) {θ : ℝ} (hθ : cis θ = z) :
    ∃ I : Set ℝ, IsOpen I ∧ θ ∈ I ∧ (∀ x ∈ I, cis x ∈ circle ∩ ball z δ) ∧ ∀ I' ⊆ I, Ch g S I' fun w => lgm u (f (pt (An w))) := by
  have hcir : ∀ x : ℝ, cis x ∈ circle := fun x => mem_sphere_zero_iff_norm.2 (norm_cis x)
  have h1 : ∀ᶠ w in 𝓝 (θ:ℂ), An w ∈ ball z δ :=
    an_cont.continuousAt.eventually_mem (by rw [an_real, hθ]; exact ball_mem_nhds _ C.pos)
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hsub : ∀ x ∈ Ioo (θ - η) (θ + η), (x:ℂ) ∈ ball (θ:ℂ) η := fun x hx => by
    rw [mem_ball, Complex.dist_of_im_eq (by simp), Real.dist_eq, abs_lt]; constructor <;> simp <;> linarith [hx.1, hx.2]
  refine ⟨Ioo (θ - η) (θ + η), isOpen_Ioo, ⟨by linarith, by linarith⟩, fun x hx => ⟨hcir x, by rw [← an_real]; exact h2 (hsub x hx)⟩, ?_⟩
  intro I' hI' x hx
  obtain ⟨δ₁, h3, h4⟩ := Metric.isOpen_iff.1 (isOpen_ball (x := (θ:ℂ)) (ε := η)) x (hsub x (hI' hx))
  set δ₂ := min δ₁ (1/2) with hδ₂
  have h5 : 0 < δ₂ := lt_min h3 (by norm_num)
  have hb : ∀ w ∈ ball (x:ℂ) δ₂, An w ∈ ball z δ := fun w hw => h2 (h4 (ball_subset_ball (min_le_left _ _) hw))
  have hm : ∀ w ∈ ball (x:ℂ) δ₂ ∩ closure H, An w ∈ closure D ∩ ball z δ := fun w hw => ⟨an_cl (closure_H.1 hw.2), hb w hw.1⟩
  have hmD : ∀ w ∈ ball (x:ℂ) δ₂ ∩ H, An w ∈ D ∩ ball z δ := fun w hw => ⟨an_D.2 hw.2, hb w hw.1⟩
  have hreal : ∀ w ∈ ball (x:ℂ) δ₂ ∩ closure H, w ∉ H → An w ∈ circle ∩ ball z δ := fun w hw hn => by
    have h6 : w.im = 0 := le_antisymm (not_lt.1 hn) (closure_H.1 hw.2)
    exact ⟨mem_sphere_zero_iff_norm.2 (by rw [an_norm, h6]; simp), hb w hw.1⟩
  have hdis : ∀ v, v ∈ S → v ∉ range g := fun v h h' => by
    have h6 : 0 < (F v).im := (B.side v).1 h
    rw [(B.real v).1 h'] at h6; exact lt_irrefl _ h6
  have hfv : ∀ {v w : ℂ}, v ∈ ball (x:ℂ) δ₂ ∩ closure H → w ∈ ball (x:ℂ) δ₂ ∩ closure H → lgm u (f (pt (An v))) = lgm u (f (pt (An w))) →
      f (pt (An v)) = f (pt (An w)) := fun {v w} hv hw h => by
    rw [(C.val _ (hm v hv)).1, (C.val _ (hm w hw)).1, h]
  have hdist : ∀ {v w : ℂ}, v ∈ ball (x:ℂ) δ₂ → w ∈ ball (x:ℂ) δ₂ → dist v w < 1 := fun {v w} hv hw => by
    have h6 := dist_triangle_right v w (x:ℂ)
    have h7 : δ₂ ≤ 1/2 := min_le_right _ _
    rw [mem_ball] at hv hw; linarith
  refine ⟨δ₂, h5, ?_, C.cont.comp an_cont.continuousOn hm, fun v hv w hw h => ?_, fun y hy => ?_, ?_, ?_⟩
  · intro w hw
    have h6 := hmD w hw
    have h7 := C.val _ (hm w ⟨hw.1, subset_closure hw.2⟩)
    have h8 : DifferentiableAt ℂ (fun w => value (f (pt (An w)))) w :=
      DifferentiableAt.comp (g := fun ζ => value (f (pt ζ))) w (hd.differentiableAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨h6.1, Complex.exp_ne_zero _⟩)) an_diff.differentiableAt
    refine (DifferentiableAt.const_add _ ((h8.mul_const _).clog ?_)).differentiableWithinAt
    rw [h7.1]
    have h9 := (B.near _ h7.2).1
    set v := lgm u (f (pt (An w)))
    show Complex.exp v * Complex.exp (-u) ∈ Complex.slitPlane
    rw [← Complex.exp_add, ← sub_eq_add_neg]
    have h10 : |(v - u).im| < 1 := (Complex.abs_im_le_norm _).trans_lt (by rw [← dist_eq_norm]; exact h9)
    rw [abs_lt] at h10
    have hπ := Real.pi_gt_three
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, Complex.exp_ne_zero _⟩
    rw [Complex.arg_exp, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩]
    linarith
  · have h6 := hfv hv hw h
    by_cases h7 : v ∈ H <;> by_cases h8 : w ∈ H
    · exact an_inj (OnePoint.coe_injective (hf.1.2.2.1.injOn ⟨_, (hmD v ⟨hv.1, h7⟩).1, rfl⟩ ⟨_, (hmD w ⟨hw.1, h8⟩).1, rfl⟩ h6)) (hdist hv.1 hw.1)
    · exact absurd (C.out _ (hreal w hw h8)) (hdis _ ((show lgm u (f (pt (An v))) = lgm u (f (pt (An w))) from h) ▸ C.inn _ (hmD v ⟨hv.1, h7⟩)))
    · exact absurd (C.out _ (hreal v hv h7)) (hdis _ ((show lgm u (f (pt (An v))) = lgm u (f (pt (An w))) from h).symm ▸ C.inn _ (hmD w ⟨hw.1, h8⟩)))
    · exact an_inj (C.uniq _ (hreal w hw h8) _ (hreal v hv h7).1 h6 (C.acl _ (hreal v hv h7))) (hdist hv.1 hw.1)
  · have h6 : (y:ℂ) ∈ ball (x:ℂ) δ₂ := by
      rw [mem_ball, Complex.dist_of_im_eq (by simp), Real.dist_eq, abs_lt]; constructor <;> simp <;> linarith [hy.1, hy.2]
    exact C.out _ (hreal y ⟨h6, closure_H.2 (by simp)⟩ fun h => lt_irrefl _ (show (0:ℝ) < 0 from by simpa using (show 0 < (y:ℂ).im from h)))
  · rintro _ ⟨w, hw, rfl⟩; exact C.inn _ (hmD w hw)
  · obtain ⟨η₁, h6, h7⟩ := an_back x h5
    obtain ⟨ε', h8, h9⟩ := C.cov (cis x) ⟨hcir x, by rw [← an_real]; exact hb x (mem_ball_self h5)⟩ η₁ h6
    refine ⟨ε', h8, fun v hv => ?_⟩
    beta_reduce at hv
    rw [an_real] at hv
    obtain ⟨ζ, hζ, e⟩ := h9 hv
    obtain ⟨w, hw, rfl⟩ := h7 ζ hζ
    exact ⟨w, hw, e⟩

theorem inv_diff {e : PlaneRay} (hg : e.generated) (s : ℝ) : DifferentiableOn ℂ (fun ζ => value (e.inv s (pt ζ))) (D \ {0}) := by
  have hf := N29_7Fin.ext_inv hg s
  intro z hz
  refine (hf.1.2.2.2.2 z (mem_image_of_mem pt hz.1) fun h => hz.2 ?_).differentiableWithinAt
  exact OnePoint.coe_injective (hf.1.2.2.1.injOn ⟨z, hz.1, rfl⟩ ⟨0, mem_ball_self one_pos, rfl⟩ (h.trans (N29_7Fin.gen_disk hg s).2.1.symm))

/-- **The dimension of the contacts in the bank charts**, for the ray and its translates. -/
theorem ray_cl {p : Seed} (hp : p.good) (hk : p.q < 4) : ∀ᵐ e ∂p.rayLaw, ∀ j : ℕ, 1 ≤ j → j * p.r < 2 * lp p.q →
    Cl (oneSidedDimension p.q (j * p.r)) e.tipLog (upSet e.tipLog) (deck j ∘ e.tipLog) ∧
    Cl (oneSidedDimension p.q (j * p.r)) e.tipLog (downSet e.tipLog) (deck (-j) ∘ e.tipLog) := by
  have hr := r_pos hp
  obtain ⟨Φ, S, F⟩ := exists_frame hp hk
  have hg := frame_pair hp F 0 0
  obtain ⟨e, J, T⟩ := N29_8Fin.exists_smp hp hk hg
  refine ray_of_ae std_plaw T 0 ?_
  filter_upwards [N56_3Fin.n56_3 p (plaw p) ![0, 0] id (fun h => ![S 0 h, S 0 h]) hp hk hg, T.nice, T.seq] with x b1 b5 b6 j hj hjr
  have s0 : S 0 x = ((e x 0).addIndex (J x 0)).sequence := b6 0
  have hjp : 0 < (j:ℝ) * p.r := mul_pos (by exact_mod_cast hj) hr
  have q : ∀ i : ℤ, (sheets p 0 (S 0 x) (i - J x 0)).pos = deck i ∘ (e x 0).tipLog := fun i => by
    rw [s0, show sheets p 0 _ _ = Passage.logLine ⊤ _ p 0 _ from rfl, logLine_pos (b5 0).2.log.toTipProps (J x 0) _ ⊤ rfl p 0]
    congr 2; ring
  have q0 : (sheets p 0 (S 0 x) (0 - J x 0)).pos = (e x 0).tipLog := by rw [q]; exact funext fun t => deck_z _
  have ho : ∀ i : ℤ, (sheets p 0 (S 0 x) (i - J x 0)).offset = -((i - J x 0 : ℤ) : ℝ) * p.r := fun i => by
    show -0 * p.σ - ((i - J x 0 : ℤ) : ℝ) * p.r = _; ring
  have key : ∀ i : ℤ, |(i:ℝ)| = j → ∀ I : Set ℝ, IsOpen I → ∀ φ, (sheets p 0 (S 0 x) (0 - J x 0)).bankChart (sheets p 0 (S 0 x) (i - J x 0)) I φ →
      dimH {y ∈ I | φ y ∈ range (deck i ∘ (e x 0).tipLog)} ≤ ENNReal.ofReal (oneSidedDimension p.q (j * p.r)) ∧
        ({y ∈ I | φ y ∈ range (deck i ∘ (e x 0).tipLog)}.Nonempty →
          dimH {y ∈ I | φ y ∈ range (deck i ∘ (e x 0).tipLog)} = ENNReal.ofReal (oneSidedDimension p.q (j * p.r))) := fun i hi I hI φ hφ => by
    have hD : |(sheets p 0 (S 0 x) (0 - J x 0)).offset - (sheets p 0 (S 0 x) (i - J x 0)).offset| = j * p.r := by
      rw [ho, ho, ← hi, ← abs_of_pos hr, ← abs_mul, abs_of_pos hr]; congr 1; push_cast; ring
    have h1 := (b1 (0 - J x 0) (i - J x 0)).1
    unfold Passage.chartLaw at h1
    have h2 := h1 (by
      show |(sheets p 0 (S 0 x) (0 - J x 0)).offset - (sheets p 0 (S 0 x) (i - J x 0)).offset| ∈ _
      rw [hD]; exact ⟨hjp, hjr⟩) I univ hI isOpen_univ φ hφ
    have e1 : ∀ y : ℝ, φ y ∈ (sheets p 0 (S 0 x) (i - J x 0)).pos '' univ ↔ φ y ∈ range (deck i ∘ (e x 0).tipLog) := fun y => by
      rw [image_univ, q]
    have h2 : dimH {y ∈ I | φ y ∈ (sheets p 0 (S 0 x) (i - J x 0)).pos '' univ} ≤ ENNReal.ofReal (oneSidedDimension p.q
          |(sheets p 0 (S 0 x) (0 - J x 0)).offset - (sheets p 0 (S 0 x) (i - J x 0)).offset|) ∧
        ({y ∈ I | φ y ∈ (sheets p 0 (S 0 x) (i - J x 0)).pos '' univ}.Nonempty →
          dimH {y ∈ I | φ y ∈ (sheets p 0 (S 0 x) (i - J x 0)).pos '' univ} = ENNReal.ofReal (oneSidedDimension p.q
          |(sheets p 0 (S 0 x) (0 - J x 0)).offset - (sheets p 0 (S 0 x) (i - J x 0)).offset|)) := h2
    simpa only [e1, hD] using h2
  constructor
  · refine fun I hI φ hφ => key j (by simp) I hI φ ?_
    have hlt : (sheets p 0 (S 0 x) (j - J x 0)).offset < (sheets p 0 (S 0 x) (0 - J x 0)).offset := by
      rw [ho, ho]; push_cast; linarith
    unfold Passage.bankChart
    rw [ite_eq_left hlt]
    unfold Passage.above
    rw [q0]; exact hφ
  · refine fun I hI φ hφ => key (-j) (by simp) I hI φ ?_
    have hlt : ¬ (sheets p 0 (S 0 x) (-j - J x 0)).offset < (sheets p 0 (S 0 x) (0 - J x 0)).offset := by
      rw [ho, ho]; push_cast; linarith
    unfold Passage.bankChart
    rw [ite_eq_right hlt]
    unfold Passage.below
    rw [q0]; exact hφ

end IGBlueprint.Lib.N56_6Fin
