import IGBlueprint.Lib.N27_1_ChooseFace
import IGBlueprint.Lib.N27_1_NormPairs

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open TipCut
open N22_1 InteractingSLE.GFF
open RefLaw RefScale RefSucc
open InteractingSLE.Chart (pullField)
open N25_2

namespace IGBlueprint.Lib.N27_1.Q025
namespace Items

variable {U : Window} {b : PlaneRay} {T s d q : ℝ} {ψ : ℂ → ℂ}

/-- A function which is the limit of its interior values is continuous up to the boundary. -/
private theorem continuousOn_of_boundary_limits {A B : Set ℂ} {F : ℂ → ℂ} (hB : B ⊆ closure A)
    (hF : ∀ w ∈ B, Tendsto F (𝓝[A] w) (𝓝 (F w))) : ContinuousOn F B := by
  have h1 : ContinuousOn (extendFrom A F) B :=
    continuousOn_extendFrom hB fun x hx => ⟨F x, hF x hx⟩
  exact h1.congr fun x hx => (extendFrom_eq (hB hx) (hF x hx)).symm

/-- An exterior logarithm is continuous on the closed right half-plane, away from the zeros. -/
private theorem continuousOn_logExterior (hl : LogExterior b q ψ) :
    ContinuousOn ψ {w : ℂ | 0 ≤ w.re ∧ (w.re = 0 → diskLogPt b q w ≠ 0)} := by
  obtain ⟨hd, -, -, -, hbd, -⟩ := hl
  have hopen : IsOpen rightHP := isOpen_lt continuous_const Complex.continuous_re
  refine continuousOn_of_boundary_limits (A := rightHP) ?_ ?_
  · intro w hw
    have h1 : closure rightHP = {w : ℂ | 0 ≤ w.re} := Complex.closure_setOf_lt_re 0
    rw [h1]; exact hw.1
  · intro w hw
    rcases eq_or_lt_of_le hw.1 with h0 | h0
    · exact (hbd w (hw.2 h0.symm) h0.symm).1.tendsto.mono_left
        (nhdsWithin_mono w (subset_insert _ _))
    · exact ((hd.differentiableAt (hopen.mem_nhds h0)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds

/-- A continuous logarithm of one on a preconnected set is constant. -/
private theorem eq_of_exp_one {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {k : X → ℂ} (hk : ContinuousOn k S) (h : ∀ x ∈ S, Complex.exp (k x) = 1)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) : k x = k y := by
  have h1 : ∀ z ∈ S, (k z).re = 0 ∧ ∃ n : ℤ, (k z).im = n * (2*π) := by
    intro z hz
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h z hz)
    rw [hn]
    exact ⟨by simp, n, by simp⟩
  have h2 := const_of_turns hS (g := fun z => (k z).im)
    (Complex.continuous_im.comp_continuousOn hk) (fun z hz => (h1 z hz).2) hx hy
  exact Complex.ext ((h1 x hx).1.trans (h1 y hy).1.symm) h2

/-- IG 27.1 piece 7.17: a small face carrying the exterior logarithm. -/
theorem smallFace (h : ExitReg U b T) (hc : CleanSlit b T s d q)
    (hi : (oldLine b T).isolatedIn (Iic T) s)
    (hl : LogExterior b q ψ) (e : Side) :
    ∃ (c r : ℚ) (g : ℂ → ℂ) (p : ℝ → ℝ), SmallFace U b T s q e c r g p ψ := by
  obtain ⟨a, p, c, r, g, hfl, hIcc, hF, hsm⟩ := chooseFace h hc hi e
  obtain ⟨hpc, hpq, hpa, -, hord, hedge⟩ := id hfl
  obtain ⟨-, hsq, hqT, -⟩ := id hc
  have htip : ∀ t ≤ T, Complex.exp (b.tipLog t) = b.η t := h.2.2.2.2.2.1
  have haU : -b.U q ≠ a := by
    intro h0
    rw [← h0, hpq] at hpa
    exact absurd hpa (not_lt.2 hsq.le)
  have hsgn : e.sign = -1 ∨ e.sign = 1 := by cases e <;> simp [Side.sign]
  have hle : ∀ u ∈ uIcc (-b.U q) a, p u ≤ q := by
    intro u hu
    have h1 : 0 < e.sign * (a - -b.U q) :=
      (hord a right_mem_uIcc (-b.U q) left_mem_uIcc).1 (by rw [hpq]; exact hpa.trans hsq)
    rw [← hpq]
    refine not_lt.1 fun h2 => ?_
    have h3 := (hord (-b.U q) left_mem_uIcc u hu).1 h2
    rcases hsgn with hs | hs <;> rcases mem_uIcc.1 hu with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
      rw [hs] at h1 h3 <;> linarith
  have hlp : ContinuousOn (fun u => b.tipLog (p u)) (uIcc (-b.U q) a) :=
    h.2.2.2.1.comp hpc fun u hu => mem_Iic.2 ((hle u hu).trans hqT.le)
  have hexpp : ∀ u ∈ uIcc (-b.U q) a, Complex.exp (b.tipLog (p u)) = b.η (p u) :=
    fun u hu => htip _ ((hle u hu).trans hqT.le)
  have hf := (h.1.1.2.2.2 q hqT.le).2.1.1
  have hfc : ContinuousOn (b.inv q) (closure disc) := hf.1.2
  have hE : ∀ u : ℝ, pt (Complex.exp (Complex.I * u)) ∈ closure disc := by
    intro u
    have h1 : Complex.exp (Complex.I * u) ∈ closure D := by
      rw [show D = Metric.ball (0:ℂ) 1 from rfl, closure_ball (0:ℂ) one_ne_zero,
        mem_closedBall_zero_iff, Complex.norm_exp]
      simp
    exact image_closure_subset_closure_image (show Continuous pt from OnePoint.continuous_coe)
      (mem_image_of_mem pt h1)
  have hbdry : EqOn (fun u : ℝ => b.inv q (pt (Complex.exp (Complex.I * u))))
      (fun u => pt (b.η (p u))) (uIcc (-b.U q) a) := by
    have h1 : EqOn (fun u : ℝ => b.inv q (pt (Complex.exp (Complex.I * u))))
        (fun u => pt (b.η (p u))) (uIcc (-b.U q) a \ {-b.U q}) := by
      intro u hu
      have h2 := (hedge u hu.1 hu.2).2
      show b.inv q (pt (Complex.exp (Complex.I * u))) = pt (b.η (p u))
      rw [mul_comm]; exact h2
    refine h1.of_subset_closure ?_ ?_ diff_subset ?_
    · exact hfc.comp (((show Continuous pt from OnePoint.continuous_coe).comp
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).continuousOn) fun u _ => hE u
    · exact (show Continuous pt from OnePoint.continuous_coe).comp_continuousOn
        ((Complex.continuous_exp.comp_continuousOn hlp).congr fun u hu => (hexpp u hu).symm)
    · have hmin : min (-b.U q) a ≠ max (-b.U q) a := (min_lt_max.2 haU).ne
      have h3 : Ioo (min (-b.U q) a) (max (-b.U q) a) ⊆ uIcc (-b.U q) a \ {-b.U q} := by
        intro u hu
        refine ⟨Ioo_subset_Icc_self hu, fun h0 => ?_⟩
        rw [mem_singleton_iff] at h0
        rw [h0] at hu
        rcases le_total (-b.U q) a with h4 | h4
        · rw [min_eq_left h4] at hu; exact lt_irrefl _ hu.1
        · rw [max_eq_left h4] at hu; exact lt_irrefl _ hu.2
      calc uIcc (-b.U q) a = closure (Ioo (min (-b.U q) a) (max (-b.U q) a)) :=
            (closure_Ioo hmin).symm
        _ ⊆ _ := closure_mono h3
  have hpt : ∀ u ∈ uIcc (-b.U q) a,
      diskLogPt b q (-Complex.I * ((u + b.U q : ℝ) : ℂ)) = b.η (p u) := by
    intro u hu
    have h1 : -(b.U q : ℂ) * Complex.I - -Complex.I * ((u + b.U q : ℝ) : ℂ) = Complex.I * u := by
      push_cast; ring
    have h2 : b.inv q (pt (Complex.exp (Complex.I * u))) = pt (b.η (p u)) := hbdry hu
    unfold diskLogPt
    rw [h1]
    show value (b.inv q (pt (Complex.exp (Complex.I * u)))) = _
    rw [h2]
    rfl
  have hcont := continuousOn_logExterior hl
  have hwre : ∀ u : ℝ, (-Complex.I * (u : ℂ)).re = 0 := fun u => by simp
  have hmemB : ∀ u ∈ uIcc (-b.U q) a, (-Complex.I * ((u + b.U q : ℝ) : ℂ)) ∈
      {w : ℂ | 0 ≤ w.re ∧ (w.re = 0 → diskLogPt b q w ≠ 0)} := by
    intro u hu
    refine ⟨(hwre _).ge, fun _ => ?_⟩
    rw [hpt u hu, ← hexpp u hu]
    exact Complex.exp_ne_zero _
  have hψb : ∀ u ∈ uIcc (-b.U q) a,
      ψ (-Complex.I * ((u + b.U q : ℝ) : ℂ)) = b.tipLog (p u) := by
    have hkc : ContinuousOn
        (fun u : ℝ => ψ (-Complex.I * ((u + b.U q : ℝ) : ℂ)) - b.tipLog (p u))
        (uIcc (-b.U q) a) :=
      (hcont.comp (Continuous.continuousOn (by fun_prop)) hmemB).sub hlp
    have hke : ∀ u ∈ uIcc (-b.U q) a,
        Complex.exp (ψ (-Complex.I * ((u + b.U q : ℝ) : ℂ)) - b.tipLog (p u)) = 1 := by
      intro u hu
      have h1 := (hl.2.2.2.2.1 _ ((hmemB u hu).2 (hwre _)) (hwre _)).2
      rw [Complex.exp_sub, h1, hpt u hu, hexpp u hu, div_self]
      rw [← hexpp u hu]; exact Complex.exp_ne_zero _
    have hk0 : ψ (-Complex.I * ((-b.U q + b.U q : ℝ) : ℂ)) - b.tipLog (p (-b.U q)) = 0 := by
      have h1 : -Complex.I * ((-b.U q + b.U q : ℝ) : ℂ) = 0 := by simp
      rw [h1, hl.2.2.2.2.2, hpq, sub_self]
    intro u hu
    have h1 := eq_of_exp_one isPreconnected_uIcc hkc hke hu left_mem_uIcc
    exact sub_eq_zero.1 (h1.trans hk0)
  have hcl : closure (halfDisk r) ⊆ {v : ℂ | 0 ≤ v.im ∧ ‖v‖ ≤ r} := by
    refine closure_minimal ?_ ?_
    · rintro v ⟨hv1, hv2⟩
      exact ⟨le_of_lt hv1, (mem_ball_zero_iff.1 hv2).le⟩
    · exact (isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le continuous_norm continuous_const)
  have hJ : ∀ x : ℝ, |x| ≤ r → (c:ℝ)+x ∈ uIcc (-b.U q) a := by
    intro x hx
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    exact Ioo_subset_Icc_self (hIcc ⟨by linarith, by linarith⟩)
  have hre : ∀ z, (faceW b q c z).re = z.im := by
    intro z; simp [faceW]
  have hface : ∀ x : ℝ, faceW b q c (x:ℂ) = -Complex.I * (((c:ℝ) + x + b.U q : ℝ) : ℂ) := by
    intro x; unfold faceW; push_cast; ring
  have hmaps : MapsTo (faceW b q c) (closure (halfDisk r))
      {w : ℂ | 0 ≤ w.re ∧ (w.re = 0 → diskLogPt b q w ≠ 0)} := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hcl hz
    refine ⟨by rw [hre]; exact hz1, fun h0 => ?_⟩
    rw [hre] at h0
    have h1 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
    have h2 : |z.re| ≤ r := (Complex.abs_re_le_norm z).trans hz2
    rw [h1, hface]
    exact (hmemB _ (hJ _ h2)).2 (hwre _)
  have hFc : ContinuousOn (ψ ∘ faceW b q c) (closure (halfDisk r)) :=
    hcont.comp (Continuous.continuousOn (by unfold faceW; fun_prop)) hmaps
  obtain ⟨-, -, hsh, hgc, -, -, -, hsmem, -, -, hgx, -⟩ := id hF
  have hexpg : ∀ z ∈ closure (halfDisk r), Complex.exp (ψ (faceW b q c z)) = g z := by
    have h1 : EqOn (Complex.exp ∘ (ψ ∘ faceW b q c)) g (halfDisk r) := by
      intro z hz
      have h2 : faceW b q c z ∈ rightHP := by
        show 0 < (faceW b q c z).re
        rw [hre]; exact hz.1
      have h3 : diskLogPt b q (faceW b q c z) = shore b q c z := by
        have h4 : -(b.U q : ℂ) * Complex.I - faceW b q c z = Complex.I * ((c:ℂ) + z) := by
          unfold faceW; ring
        rw [shore, if_pos (show z ∈ IGBlueprint.H from hz.1)]
        unfold diskLogPt
        rw [h4]
      show Complex.exp (ψ (faceW b q c z)) = g z
      rw [(hl.2.2.2.1 _ h2).1, h3, hsh hz]
    exact h1.of_subset_closure (Complex.continuous_exp.comp_continuousOn hFc) hgc
      subset_closure subset_rfl
  have hηs : b.η s ≠ 0 := by
    rw [← htip s (hsq.le.trans hqT.le)]; exact Complex.exp_ne_zero _
  have hrat : ∀ z ∈ closure (halfDisk r), g z / b.η s ∈ Complex.slitPlane := by
    intro z hz
    refine Or.inl ?_
    have h1 := (Complex.abs_re_le_norm (g z / b.η s - 1)).trans_lt (hsm z hz).2
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h1
    linarith [h1.1]
  have hkc : ContinuousOn
      (fun z => ψ (faceW b q c z) - Complex.log (g z / b.η s) - b.tipLog s)
      (closure (halfDisk r)) :=
    (hFc.sub ((hgc.div_const _).clog hrat)).sub continuousOn_const
  have hke : ∀ z ∈ closure (halfDisk r),
      Complex.exp (ψ (faceW b q c z) - Complex.log (g z / b.η s) - b.tipLog s) = 1 := by
    intro z hz
    have h1 := (hsm z hz).1
    rw [Complex.exp_sub, Complex.exp_sub, hexpg z hz,
      Complex.exp_log (div_ne_zero h1 hηs), htip s (hsq.le.trans hqT.le)]
    field_simp
  obtain ⟨x₀, hx₀, hx₀s⟩ := hsmem
  replace hx₀s : p ((c:ℝ) + x₀) = s := hx₀s
  have hx₀c : (x₀:ℂ) ∈ closure (halfDisk r) := by
    have h1 : (x₀:ℂ) ∈ Metric.ball (0:ℂ) r ∩ closure {z : ℂ | 0 < z.im} := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real]; exact abs_lt.2 hx₀
      · rw [Complex.closure_setOf_lt_im]; simp
    have h2 := Metric.isOpen_ball.inter_closure h1
    rw [inter_comm] at h2
    exact h2
  have hk0 : ψ (faceW b q c x₀) - Complex.log (g x₀ / b.η s) - b.tipLog s = 0 := by
    have h1 : ψ (faceW b q c x₀) = b.tipLog s := by
      rw [hface, hψb _ (hJ _ (abs_lt.2 hx₀).le), hx₀s]
    have h2 : g x₀ = b.η s := by
      have h3 : g x₀ = b.η (p ((c:ℝ) + x₀)) := (hgx x₀ hx₀).1
      rw [h3, hx₀s]
    rw [h1, h2, div_self hηs, Complex.log_one, sub_zero, sub_self]
  have hpre : IsPreconnected (closure (halfDisk r)) :=
    (((convex_halfSpace_im_gt 0).inter (convex_ball (0:ℂ) r)).closure).isPreconnected
  have him : ∀ z ∈ closure (halfDisk r),
      |(ψ (faceW b q c z)).im - (b.tipLog s).im| < π/3 := by
    intro z hz
    have h1 := (eq_of_exp_one hpre hkc hke hz hx₀c).trans hk0
    have h2 : ψ (faceW b q c z) = Complex.log (g z / b.η s) + b.tipLog s := by
      rw [sub_sub, sub_eq_zero] at h1; exact h1
    rw [h2, Complex.add_im, add_sub_cancel_right]
    have h3 := (hsm z hz).2
    have h4 := Complex.norm_log_one_add_half_le_self (z := g z / b.η s - 1)
      (h3.le.trans (by norm_num))
    rw [add_sub_cancel] at h4
    refine lt_of_le_of_lt ((Complex.abs_im_le_norm _).trans h4) ?_
    have := Real.pi_gt_three
    linarith
  refine ⟨c, r, g, fun x => p (c+x), hF, hFc, fun z hz => ⟨hexpg z hz, him z hz⟩, fun x hx => ?_⟩
  rw [hface]
  exact hψb _ (hJ x (abs_lt.2 hx).le)

end Items
end IGBlueprint.Lib.N27_1.Q025
