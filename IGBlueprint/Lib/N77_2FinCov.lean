import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N74_1Circle
import Mathlib.Analysis.Complex.BranchLogRoot

/-! The lifted strand of a ray with a simple logarithm is simple. The
exterior chart is lifted to the upper half-plane, where a closed path has a
closed logarithm. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin

/-- What is needed of a ray here: it avoids zero and its logarithm is simple. -/
structure Rep (e : PlaneRay) : Prop where
  gen : e.generated
  ne : ∀ t, e.η t ≠ 0
  lift : ∃ l : ℝ → ℂ, Continuous l ∧ Function.Injective l ∧ ∀ t, Complex.exp (l t) = e.η t

variable {e : PlaneRay}

/-- The exterior chart read on the upper half-plane. -/
def cov (e : PlaneRay) (s : ℝ) (z : ℂ) : ℂ := value (e.inv s (pt (Complex.exp (Complex.I*z))))

theorem inv_ne_pole (hg : e.generated) (s : ℝ) {w : ℂ} (hw : w ∈ closure D) (h0 : w ≠ 0) : e.inv s (pt w) ≠ pole := by
  have hf := (N24_5Ray.atTip_of_generated hg s).1
  have hp : pole ∈ e.domain s := mem_connectedComponentIn (fun ⟨z,_,hz⟩ => OnePoint.coe_ne_infty z hz)
  intro he
  rcases closure_D_cases hw with h | h
  · exact h0 (OnePoint.coe_injective (hf.1.1.2.2.1.injOn (mem_image_of_mem pt h)
      (mem_image_of_mem pt (by simp [D])) (he.trans hf.2.1.symm)))
  · have h1 := ArcNonconstancy.mapsTo_frontier hf.1 (mem_image_of_mem pt h)
    rw [he,frontier,hf.1.1.2.1.1.interior_eq] at h1
    exact h1.2 hp

theorem exp_mem_closure {z : ℂ} (hz : 0 ≤ z.im) : Complex.exp (Complex.I*z) ∈ closure D := by
  rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff,Complex.norm_exp]
  simpa using hz

theorem cov_cont (hg : e.generated) (s : ℝ) : ContinuousOn (cov e s) {z | 0 ≤ z.im} := by
  have hf := (N24_5Ray.atTip_of_generated hg s).1.1
  intro z hz
  have h1 : ContinuousWithinAt (fun z => e.inv s (pt (Complex.exp (Complex.I*z)))) {z | 0 ≤ z.im} z := by
    refine (hf.2 _ ?_).comp (OnePoint.continuous_coe.comp (by fun_prop)).continuousWithinAt fun w hw => ?_
    · exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_,exp_mem_closure hz,rfl⟩
    · exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_,exp_mem_closure hw,rfl⟩
  have h2 := N74_1Full.continuousAt_value' (value (e.inv s (pt (Complex.exp (Complex.I*z)))))
  rw [N74_1Full.pt_value (inv_ne_pole hg s (exp_mem_closure hz) (Complex.exp_ne_zero _))] at h2
  exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z => e.inv s (pt (Complex.exp (Complex.I*z)))) h2 h1

theorem cov_ne (hg : e.generated) (s : ℝ) {z : ℂ} (hz : 0 < z.im) : cov e s z ≠ 0 := by
  intro h0
  have hf := (N24_5Ray.atTip_of_generated hg s).1.1
  have h1 := hf.1.2.2.1.mapsTo (mem_image_of_mem pt (exp_mem_D_iff.2 hz))
  rw [←N74_1Full.pt_value (inv_ne_pole hg s (exp_mem_closure hz.le) (Complex.exp_ne_zero _))] at h1
  change pt (cov e s z) ∈ _ at h1
  rw [h0] at h1
  exact N24_5Ray.pt_zero_notMem_unboundedComp (N24_5Ray.zero_mem_trace e s) h1

theorem cov_tip (hg : e.generated) (s : ℝ) (t : ℝ≥0) : cov e s (radialCoverTip (e.inward s).W t) = e.η (s+t) := by
  have h := (step_at hg s t).2.1
  change e.inv s (pt (radialTip (e.inward s).W t)) = _ at h
  unfold cov
  rw [radialCoverTip_exp (inward_allGen hg s).cont ((inward_allGen hg s).gen0 t),h]
  rfl

theorem exists_cov_log (hg : e.generated) (s : ℝ) :
    ∃ Λ : ℂ → ℂ, ContinuousOn Λ {z | 0 < z.im} ∧ ∀ z : ℂ, 0 < z.im → Complex.exp (Λ z) = cov e s z := by
  have hc : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_im_gt 0
  have := hc.contractibleSpace ⟨Complex.I,by simp⟩
  obtain ⟨Λ,h1,h2⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := {z : ℂ | 0 < z.im}) (g := cov e s)
    (show SimplyConnectedSpace _ from inferInstance)
    (isOpen_lt continuous_const Complex.continuous_im) ((cov_cont hg s).mono fun z (hz : 0 < z.im) => hz.le)
    (by rintro ⟨z,hz,h0⟩; exact cov_ne hg s hz h0)
  exact ⟨Λ,h1,fun z hz => h2 hz⟩

/-- In the closed upper half-plane, a closed path is mapped by a nonvanishing
function with a logarithm inside to a path with a closed logarithm. -/
theorem closed_log {g Λ : ℂ → ℂ} (hg : ContinuousOn g {z | 0 ≤ z.im}) (hΛ : ContinuousOn Λ {z | 0 < z.im})
    (hΛe : ∀ z : ℂ, 0 < z.im → Complex.exp (Λ z) = g z) {L l : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hLc : Continuous L) (hl : Continuous l) (hLi : ∀ x, 0 ≤ (L x).im)
    (hle : ∀ x ∈ Icc a b, Complex.exp (l x) = g (L x)) (hLab : L a = L b) : l a = l b := by
  have hne (x : ℝ) (hx : x ∈ Icc a b) : g (L x) ≠ 0 := by rw [←hle x hx]; exact Complex.exp_ne_zero _
  have him (x ε : ℝ) : (L x+ε*Complex.I).im = (L x).im+ε := by simp
  have hQ : ContinuousOn (fun p : ℝ × ℝ => g (L p.1+p.2*Complex.I)/g (L p.1)) (Icc a b ×ˢ Icc 0 1) := by
    refine ContinuousOn.div ?_ ?_ fun p hp => hne _ hp.1
    · refine hg.comp (f := fun p : ℝ × ℝ => L p.1+p.2*Complex.I) (by fun_prop) fun p hp => ?_
      change 0 ≤ (L p.1+p.2*Complex.I).im
      rw [him]; linarith [hLi p.1,hp.2.1]
    · exact hg.comp (f := fun p : ℝ × ℝ => L p.1) (by fun_prop) fun p _ => hLi p.1
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hQ) 1 one_pos
  obtain ⟨ε,hε0,hε1,hεδ⟩ : ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ε < δ :=
    ⟨min (δ/2) 1,by positivity,min_le_right _ _,(min_le_left _ _).trans_lt (by linarith)⟩
  have hR (x : ℝ) (hx : x ∈ Icc a b) : ‖g (L x+ε*Complex.I)/g (L x)-1‖ < 1 := by
    have := hu (x,ε) ⟨hx,hε0.le,hε1⟩ (x,0) ⟨hx,le_rfl,zero_le_one⟩ (by
      rw [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_pos hε0,max_eq_right hε0.le]; exact hεδ)
    simpa [dist_eq_norm,div_self (hne x hx)] using this
  have hRs (x : ℝ) (hx : x ∈ Icc a b) : g (L x+ε*Complex.I)/g (L x) ∈ Complex.slitPlane := by
    have := Complex.mem_slitPlane_of_norm_lt_one (hR x hx)
    simpa using this
  have hRc : ContinuousOn (fun x : ℝ => g (L x+ε*Complex.I)/g (L x)) (Icc a b) :=
    hQ.comp (f := fun x : ℝ => (x,ε)) (by fun_prop) fun x hx => ⟨hx,hε0.le,hε1⟩
  have hpos (x : ℝ) : 0 < (L x+ε*Complex.I).im := by rw [him]; linarith [hLi x]
  have hΛc : ContinuousOn (fun x : ℝ => Λ (L x+ε*Complex.I)) (Icc a b) :=
    hΛ.comp (f := fun x : ℝ => L x+ε*Complex.I) (by fun_prop) fun x _ => hpos x
  have hcon := const_of_exp_eq_one (h := fun x => Λ (L x+ε*Complex.I)-l x-Complex.log (g (L x+ε*Complex.I)/g (L x))) hab
    ((hΛc.sub hl.continuousOn).sub (hRc.clog hRs)) fun x hx => by
      have h1 := Complex.slitPlane_ne_zero (hRs x hx)
      have h2 : g (L x+ε*Complex.I) ≠ 0 := fun h => h1 (by rw [h,zero_div])
      rw [Complex.exp_sub,Complex.exp_sub,hΛe _ (hpos x),hle x hx,Complex.exp_log h1]
      exact div_self h1
  simp only [hLab] at hcon
  linear_combination -hcon

/-- **The lifted reciprocal strand is simple.** -/
theorem coverTip_injective (h : Rep e) (s : ℝ) : Function.Injective (radialCoverTip (e.inward s).W) := by
  obtain ⟨l,hl,hli,hle⟩ := h.lift
  obtain ⟨Λ,hΛ,hΛe⟩ := exists_cov_log h.gen s
  have hA := inward_allGen h.gen s
  have key (a b : ℝ≥0) (hab : a ≤ b) (hL : radialCoverTip (e.inward s).W a = radialCoverTip (e.inward s).W b) : a = b := by
    have h2 := closed_log (cov_cont h.gen s) hΛ hΛe (L := fun x => radialCoverTip (e.inward s).W x.toNNReal)
      (l := fun x => l (s+x)) (NNReal.coe_le_coe.2 hab) ((continuous_coverTip hA).comp continuous_real_toNNReal)
      (by fun_prop) (fun x => radialCoverTip_im_nonneg hA.cont (hA.gen0 _))
      (fun x hx => by
        have := cov_tip h.gen s x.toNNReal
        rw [Real.coe_toNNReal _ (a.coe_nonneg.trans hx.1)] at this
        rw [this,hle]) (by simpa using hL)
    have h3 := hli h2
    exact NNReal.coe_injective (by linarith)
  intro a b hab
  rcases le_total a b with h1 | h1
  · exact key a b h1 hab
  · exact (key b a h1 hab.symm).symm

end IGBlueprint.Lib.N77_2Fin
