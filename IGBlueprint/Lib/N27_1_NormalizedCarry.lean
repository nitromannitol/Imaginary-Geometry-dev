import IGBlueprint.Lib.N27_1_NormPairs
import IGBlueprint.Lib.N27_1_ExteriorCarry
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 IGBlueprint.Lib.N25_6
open IGBlueprint.Lib.N21_3
namespace Items

variable {U : Window} {b : PlaneRay} {T q : ℝ}

open N4_2

/-- The behaviour of the exterior logarithm far out along a horizontal line. -/
theorem exteriorLog_far {ψ : ℂ → ℂ} (h : ExitReg U b T) (hq : q ≤ T)
    (hl : LogExterior b q ψ) {u : ℂ} (hu : u.re = 0) :
    Tendsto (fun r : ℝ => alpha b q (u + r)) atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ => deriv ψ (u + r)) atTop (𝓝 1) ∧
    Tendsto (fun r : ℝ => (ψ (u + r)).re) atTop atTop := by
  have hgeo := h.1.1
  have hf : reciprocalDisk (b.trace q) q (b.inv q) := (hgeo.2.2.2 q hq).2.1.1
  obtain ⟨-, -, hform, hin, -, -⟩ := hl
  have hK0 : (0:ℂ) ∈ b.trace q := mem_insert _ _
  set ζ : ℝ → ℂ := fun r => Complex.exp (-(b.U q : ℂ)*I-(u+(r:ℂ))) with hζ
  have hζn : ∀ r, ‖ζ r‖ = Real.exp (-r) := fun r => by simp [hζ, Complex.norm_exp, hu]
  have hζt : Tendsto ζ atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.congr fun r => (hζn r).symm
  have hRd := differentiableOn_recipChart hf hK0
  have hRi := injOn_recipChart hf hK0
  have h0D : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have hP : ∀ᶠ r : ℝ in atTop, ζ r ∈ (puncDisc : Set ℂ) := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    refine ⟨?_, fun h0 => Complex.exp_ne_zero _ h0⟩
    rw [mem_ball_zero_iff, hζn, Real.exp_lt_one_iff, neg_lt_zero]
    exact hr
  have hRt : Tendsto (fun r => recipChart (b.inv q) (ζ r)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc := (hRd.differentiableAt (isOpen_ball.mem_nhds h0D)).continuousAt
      have := hc.tendsto.comp hζt
      rwa [recipChart_zero hf] at this
    · filter_upwards [hP] with r hr h0
      have h1 : recipChart (b.inv q) (ζ r) = recipChart (b.inv q) 0 := by
        rw [recipChart_zero hf]
        exact h0
      exact Complex.exp_ne_zero _ (hRi hr.1 h0D h1)
  have hzc : Tendsto (fun r : ℝ => diskLogPt b q (u + r)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]
    have h1 := Filter.tendsto_inv₀_nhdsNE_zero.comp hRt
    refine h1.congr' ?_
    filter_upwards [hP] with r hr
    simp only [Function.comp_apply]
    rw [recipChart_eq hf hr, inv_inv]
    rfl
  have hQs : DifferentiableOn ℂ (qLog b q) (b.exterior q) ∧
      Tendsto (qLog b q) (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ b.exterior q, Complex.exp (qLog b q z) = z * b.jCoord q z / Real.exp q :=
    extLog_Q_spec hf
  have hLs : DifferentiableOn ℂ (lLog b q) (b.exterior q) ∧
      Tendsto (lLog b q) (cocompact ℂ) (𝓝 0) ∧
      ∀ z ∈ b.exterior q,
        Complex.exp (lLog b q z) = -z ^ 2 * deriv (b.jCoord q) z / Real.exp q :=
    extLog_L_spec hf
  have hqlim : Tendsto (fun r : ℝ => qLog b q (diskLogPt b q (u + r))) atTop (𝓝 0) :=
    hQs.2.1.comp hzc
  have hllim : Tendsto (fun r : ℝ => lLog b q (diskLogPt b q (u + r))) atTop (𝓝 0) :=
    hLs.2.1.comp hzc
  have hdlim : Tendsto (fun r : ℝ => qLog b q (diskLogPt b q (u + r)) -
      lLog b q (diskLogPt b q (u + r))) atTop (𝓝 0) := by simpa using hqlim.sub hllim
  have hrp : ∀ r : ℝ, 0 < r → u + (r:ℂ) ∈ rightHP := fun r hr => by
    show (0:ℝ) < (u + (r:ℂ)).re
    rw [add_re, hu, ofReal_re, zero_add]
    exact hr
  refine ⟨?_, ?_, ?_⟩
  · have := (Complex.continuous_im.tendsto 0).comp hdlim
    simpa [alpha, Function.comp_def] using this
  · have h1 := (Complex.continuous_exp.tendsto 0).comp hdlim
    rw [Complex.exp_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact ((hin _ (hrp r hr)).2.2).symm
  · have h1 := (Complex.continuous_re.tendsto 0).comp hqlim
    have h2 : ∀ᶠ r : ℝ in atTop, (q - 1) + r ≤ (ψ (u + r)).re := by
      filter_upwards [eventually_gt_atTop 0, h1.eventually (lt_mem_nhds
        (by norm_num : (-1:ℝ) < (0:ℂ).re))] with r hr h3
      rw [hform _ (hrp r hr)]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, hu, zero_add]
      simp only [Function.comp_apply] at h3
      linarith
    exact tendsto_atTop_mono' _ h2 (tendsto_atTop_add_const_left _ _ tendsto_id)

/-- IG 27.1 piece 7.15: the normalised carry from a boundary point of the exterior. -/
theorem normalizedCarry {ψ : ℂ → ℂ} {A : ℂ × ℂ → ℝ} {u : ℂ} {t : ℝ}
    (h : ExitReg U b T) (hq : q ≤ T) (hl : LogExterior b q ψ)
    (ha : NormPairs ψ (alpha b q) A) (hu : u.re = 0) (ht : t ≤ q)
    (huv : ψ u = b.tipLog t) (hn : diskLogPt b q u ≠ 0) (he : EdgeLift ψ A u)
    {w : ℂ} (hw : w ∈ rightHP) {a : ℝ → ℝ}
    (hca : ContinuousOn a (Iic t))
    (hra : ∀ v ≤ t, ArgOf (a v) (ψ w - b.tipLog v))
    (hna : ∀ᶠ v in atBot, a v = (ψ w - b.tipLog v).arg) :
    a t = (w-u).arg + A (u,w) := by
  obtain ⟨hfα, hfd, hfre⟩ := exteriorLog_far h hq hl hu
  obtain ⟨hd, hinj, -, hin, hbd, -⟩ := hl
  obtain ⟨hAc, hAa, hAd⟩ := ha
  have hopen : IsOpen rightHP := isOpen_lt continuous_const Complex.continuous_re
  have htc : ContinuousOn b.tipLog (Iic T) := h.2.2.2.1
  have hexpt : ∀ c ≤ T, Complex.exp (b.tipLog c) = b.η c := h.2.2.2.2.2.1
  have hlo : Tendsto (Complex.re ∘ b.tipLog) atBot atBot := h.2.2.2.2.2.2.1
  have htT : t ≤ T := ht.trans hq
  set χ : ℂ → ℂ := fun x => ψ (u + x) with hχ
  have hmap : ∀ x : ℂ, 0 < x.re → u + x ∈ rightHP := by
    intro x hx
    show 0 < (u + x).re
    rw [add_re, hu, zero_add]
    exact hx
  have hχ0 : χ 0 = b.tipLog t := by
    rw [hχ]
    simp only [add_zero]
    exact huv
  have hχd : ∀ x : ℂ, 0 < x.re → DifferentiableAt ℂ χ x := by
    intro x hx
    exact ((hd _ (hmap x hx)).differentiableAt (hopen.mem_nhds (hmap x hx))).comp x
      (differentiableAt_id.const_add u)
  have hχder : ∀ x : ℂ, deriv χ x = deriv ψ (u + x) := fun x => deriv_comp_const_add _ _ _
  have hc : ContinuousOn χ (insert (0:ℂ) {w : ℂ | 0 < w.re}) := by
    rintro x (rfl | hx)
    · have h1 : ContinuousWithinAt ψ (insert u rightHP) u := (hbd u hn hu).1
      have h2 : MapsTo (fun x => u + x) (insert (0:ℂ) {w : ℂ | 0 < w.re}) (insert u rightHP) := by
        rintro y (rfl | hy)
        · exact Or.inl (add_zero u)
        · exact Or.inr (hmap y hy)
      have h3 : ContinuousWithinAt ψ (insert u rightHP) (u + 0) := by rwa [add_zero]
      exact h3.comp (continuous_const.add continuous_id).continuousWithinAt h2
    · exact (hχd x hx).continuousAt.continuousWithinAt
  have havoid : ∀ c ≤ t, ∀ x : ℂ, 0 < x.re → χ x ≠ b.tipLog c := by
    intro c hct x hx heq
    have h1 := congrArg Complex.exp heq
    rw [hχ] at h1
    simp only at h1
    rw [(hin _ (hmap x hx)).1, hexpt c (hct.trans htT)] at h1
    have h2 : pt (diskLogPt b q (u + x)) ∈ unboundedComp (b.trace q) := (hin _ (hmap x hx)).2.1
    rw [h1] at h2
    have hηt : b.η c ∈ b.trace q := mem_insert_of_mem _ ⟨c, hct.trans ht, rfl⟩
    exact unboundedComp_subset _ h2 ⟨_, hηt, rfl⟩
  have hi : InjOn χ (insert (0:ℂ) {w : ℂ | 0 < w.re}) := by
    have h0 : (0:ℂ) ∉ {w : ℂ | 0 < w.re} := by simp
    refine (injOn_insert h0).2 ⟨?_, ?_⟩
    · intro x hx y hy hxy
      exact add_left_cancel (hinj (hmap x hx) (hmap y hy) hxy)
    · rintro ⟨x, hx, hxx⟩
      exact havoid t le_rfl x hx (hxx.trans hχ0)
  have hdc : DifferentiableOn ℂ χ {w : ℂ | 0 < w.re} := fun x hx =>
    (hχd x hx).differentiableWithinAt
  have hd0 : ∀ x : ℂ, 0 < x.re → deriv χ x ≠ 0 := by
    intro x hx
    rw [hχder, (hin _ (hmap x hx)).2.2]
    exact Complex.exp_ne_zero _
  have hInf : Tendsto (fun r : ℝ => (χ r).re) atTop atTop := hfre
  have hder : Tendsto (fun r : ℝ => deriv χ r) atTop (𝓝 1) :=
    hfd.congr fun r => (hχder r).symm
  have hdpos : ∀ᶠ r : ℝ in atTop, 0 < (deriv χ r).re := by
    have h1 := (Complex.continuous_re.tendsto 1).comp hder
    exact h1.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < (1:ℂ).re))
  have hreD : ∀ r : ℝ, 0 < r → HasDerivAt (fun r : ℝ => (χ r).re) (deriv χ r).re r := by
    intro r hr
    exact (hχd _ (by simpa using hr)).hasDerivAt.real_of_complex
  have hm : ∃ a : ℝ, 0 < a ∧ StrictMonoOn (fun r : ℝ => (χ r).re) (Ici a) := by
    obtain ⟨a, haa⟩ := eventually_atTop.1 hdpos
    refine ⟨max a 1, lt_max_of_lt_right one_pos, ?_⟩
    have h1 : ∀ r ∈ Ici (max a 1), 0 < r := fun r hr =>
      lt_of_lt_of_le one_pos ((le_max_right _ _).trans hr)
    refine strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun r hr => (hreD r (h1 r hr)).continuousAt.continuousWithinAt) fun r hr => ?_
    have hr' : r ∈ Ici (max a 1) := interior_subset hr
    rw [(hreD r (h1 r hr')).deriv]
    exact haa r ((le_max_left _ _).trans hr')
  have htp : ContinuousOn b.tipLog (Iic t) := htc.mono (Iic_subset_Iic.2 htT)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ c ≤ t, (b.tipLog c).re ≤ M := by
    obtain ⟨c0, hc0⟩ := eventually_atBot.1 (hlo.eventually (eventually_le_atBot 0))
    have h1 : ContinuousOn (fun c => (b.tipLog c).re) (Icc (min c0 t) t) :=
      Complex.continuous_re.comp_continuousOn (htp.mono Icc_subset_Iic_self)
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn h1).bddAbove
    refine ⟨max M 0, fun c hct => ?_⟩
    rcases le_or_gt c (min c0 t) with h2 | h2
    · exact (hc0 c (h2.trans (min_le_left _ _))).trans (le_max_right _ _)
    · exact (hM ⟨c, ⟨h2.le, hct⟩, rfl⟩).trans (le_max_left _ _)
  obtain ⟨R0, hR0⟩ := eventually_atTop.1
    ((hfα.abs).eventually (gt_mem_nhds (by simpa using Real.pi_pos : |(0:ℝ)| < π)))
  have hcR : ContinuousOn (fun r : ℝ => (χ r).re) (Icc 0 (max R0 0)) := by
    refine Complex.continuous_re.comp_continuousOn
      (hc.comp Complex.continuous_ofReal.continuousOn fun r hr => ?_)
    rcases hr.1.lt_or_eq with h1 | h1
    · exact mem_insert_of_mem _ (by simpa using h1)
    · rw [← h1]
      exact mem_insert _ _
  obtain ⟨M', hM'⟩ := (isCompact_Icc.image_of_continuousOn hcR).bddAbove
  obtain ⟨R, hR, hMR, hpos⟩ := ExteriorFar hc hInf hdpos hm (max M M')
  have hRR0 : R0 < R := by
    by_contra hle
    rw [not_lt] at hle
    have h1 := hM' ⟨R, ⟨hR.le, hle.trans (le_max_left _ _)⟩, rfl⟩
    exact absurd h1 (not_le.2 ((le_max_right _ _).trans_lt hMR))
  obtain ⟨A', hA', hA0R, hARR⟩ := ExteriorPairs hc hdc hi hd0 hR hpos
  have hfar : ∀ c ≤ t, (b.tipLog c).re < (χ R).re := fun c hct =>
    (hM c hct).trans_lt ((le_max_left _ _).trans_lt hMR)
  have hw' : 0 < (w - u).re := by
    rw [sub_re, hu, sub_zero]
    exact hw
  have hwu : u + (w - u) = w := by ring
  have hχw : χ (w - u) = ψ w := by
    rw [hχ]
    simp only [hwu]
  have hcarry : a t = (w-u).arg + A' (0, w - u) := by
    refine ExteriorCarry htp hlo hc havoid hχ0 hR hfar hA' hA0R hw' hca ?_ ?_
    · intro c hct
      rw [hχw]
      exact hra c hct
    · rw [hχw]
      exact hna
  have hdd : ∀ z x : ℂ, dd χ z x = dd ψ (u + z) (u + x) := by
    intro z x
    unfold dd
    by_cases hzx : z = x
    · rw [if_pos hzx, if_pos (by rw [hzx]), hχder]
    · rw [if_neg hzx, if_neg (fun hh => hzx (add_left_cancel hh)), add_sub_add_left_eq_sub]
  set P : Set (ℂ × ℂ) := rightHP ×ˢ rightHP with hPdef
  have hPpre : IsPreconnected P :=
    ((convex_halfSpace_re_gt 0).prod (convex_halfSpace_re_gt 0)).isPreconnected
  have hsub : rightHP ⊆ insert (0:ℂ) {w : ℂ | 0 < w.re} := fun x hx => mem_insert_of_mem _ hx
  set g : ℂ × ℂ → ℝ := fun p => A' p - A (u + p.1, u + p.2) with hg
  have hgc : ContinuousOn g P := by
    refine (hA'.1.mono (prod_mono hsub (Subset.refl _))).sub ?_
    exact hAc.comp (by fun_prop) fun p hp => ⟨hmap _ hp.1, hmap _ hp.2⟩
  have hgn : ∀ p ∈ P, ∃ n : ℤ, g p = n * (2*π) := by
    intro p hp
    have h1 : ArgOf (A' p) (dd ψ (u + p.1) (u + p.2)) := by
      rw [← hdd]
      exact hA'.2 p.1 (hsub hp.1) p.2 hp.2
    have h2 : ArgOf (A (u + p.1, u + p.2)) (dd ψ (u + p.1) (u + p.2)) :=
      hAa _ (hmap _ hp.1) _ (hmap _ hp.2)
    have hn0 : (‖dd ψ (u + p.1) (u + p.2)‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.2 h1.1
    have h3 : cis (A' p) = cis (A (u + p.1, u + p.2)) :=
      mul_left_cancel₀ hn0 (h1.2.symm.trans h2.2)
    have h4 : Complex.exp (((g p : ℝ) : ℂ) * I) = 1 := by
      rw [hg]
      simp only
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      show cis (A' p) / cis (A (u + p.1, u + p.2)) = 1
      rw [h3, div_self (show cis (A (u + p.1, u + p.2)) ≠ 0 from Complex.exp_ne_zero _)]
    obtain ⟨n, hn'⟩ := Complex.exp_eq_one_iff.1 h4
    refine ⟨n, ?_⟩
    have h5 := congrArg Complex.im hn'
    simpa using h5
  have hRm : (R:ℂ) ∈ rightHP := by
    show (0:ℝ) < (R:ℂ).re
    simpa using hR
  have hgR : g ((R:ℂ), (R:ℂ)) = 0 := by
    have h1 : ArgOf (alpha b q (u + R)) (deriv ψ (u + R)) := by
      refine ⟨by rw [← hχder]; exact hd0 R (by simpa using hR), ?_⟩
      rw [(hin _ (hmap _ hRm)).2.2, Complex.norm_exp]
      show _ = (Real.exp _ : ℂ) * Complex.exp ((alpha b q (u + R) : ℂ) * I)
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      exact (Complex.re_add_im _).symm
    have h2 : |alpha b q (u + R)| < π := hR0 R hRR0.le
    have h3 : (deriv ψ (u + R)).arg = alpha b q (u + R) := by
      conv_lhs => rw [h1.2]
      rw [show cis (alpha b q (u + R)) =
        Complex.cos (alpha b q (u + R)) + Complex.sin (alpha b q (u + R)) * I from
        Complex.exp_mul_I _]
      exact Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 h1.1)
        ⟨(abs_lt.1 h2).1, (abs_lt.1 h2).2.le⟩
    rw [hg]
    simp only
    rw [hARR, hχder, h3, hAd _ (hmap _ hRm), sub_self]
  have heq : ∀ p ∈ P, A' p = A (u + p.1, u + p.2) := by
    intro p hp
    have h1 : g p = g ((R:ℂ), (R:ℂ)) := const_of_turns hPpre hgc hgn hp ⟨hRm, hRm⟩
    rw [hgR] at h1
    exact sub_eq_zero.1 h1
  have hA'u : A' (0, w - u) = A (u, w) := by
    have hwm : w - u ∈ rightHP := hw'
    have hnb : (𝓝[rightHP] (0:ℂ)).NeBot := by
      apply mem_closure_iff_nhdsWithin_neBot.1
      rw [show rightHP = {z : ℂ | 0 < z.re} from rfl, Complex.closure_setOf_lt_re]
      show (0:ℝ) ≤ (0:ℂ).re
      simp
    have h1 : Tendsto (fun z => A' (z, w - u)) (𝓝[rightHP] 0) (𝓝 (A' (0, w - u))) := by
      have h2 : Tendsto (fun z : ℂ => (z, w - u)) (𝓝[rightHP] 0)
          (𝓝[insert (0:ℂ) {w : ℂ | 0 < w.re} ×ˢ {w : ℂ | 0 < w.re}] (0, w - u)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact (continuous_id.prodMk continuous_const).continuousWithinAt
        · filter_upwards [self_mem_nhdsWithin] with z hz
          exact ⟨hsub hz, hwm⟩
      exact (hA'.1 (0, w - u) ⟨mem_insert _ _, hwm⟩).tendsto.comp h2
    have h3 : Tendsto (fun z => A (z, w)) (𝓝[rightHP] u) (𝓝 (A (u, w))) := he.2 w hw
    have h4 : Tendsto (fun z : ℂ => u + z) (𝓝[rightHP] 0) (𝓝[rightHP] u) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h5 : Tendsto (fun z : ℂ => u + z) (𝓝 0) (𝓝 (u + 0)) :=
          (continuous_const.add continuous_id).tendsto 0
        rw [add_zero] at h5
        exact h5.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact hmap z hz
    have h6 : Tendsto (fun z => A' (z, w - u)) (𝓝[rightHP] 0) (𝓝 (A (u, w))) := by
      refine (h3.comp h4).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h7 := heq (z, w - u) ⟨hz, hwm⟩
      simp only [hwu] at h7
      exact h7.symm
    exact tendsto_nhds_unique h1 h6
  rw [hcarry, hA'u]

end Items
end IGBlueprint.Lib.N27_1.Q025
