import IGBlueprint.Lib.N27_1_SlitFlanks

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

variable {U : Window} {b : PlaneRay} {T s d q : ℝ}

/-- 7.10: a rational half-disk chart around the face at time `s`. -/
theorem chooseFace (h : ExitReg U b T) (hc : CleanSlit b T s d q)
    (hi : (oldLine b T).isolatedIn (Iic T) s) (e : Side) :
    ∃ (a : ℝ) (p : ℝ → ℝ) (c r : ℚ) (g : ℂ → ℂ),
      Flank b q s d e a p ∧
      Icc ((c:ℝ)-r) (c+r) ⊆ Ioo (min (-b.U q) a) (max (-b.U q) a) ∧
      FaceData U b T s q e c r g (fun x => p (c+x)) ∧
      ∀ x ∈ closure (halfDisk r), g x ≠ 0 ∧
        ‖g x / b.η s - 1‖ < 1/4 := by
  obtain ⟨a, p, hfl⟩ := slitFlanks h hc e
  obtain ⟨hpc, hpq, hpa, hpd, hord, hedge⟩ := id hfl
  obtain ⟨hds, hsq, hqT, hinj, -, -, -, -, -⟩ := id hc
  have hsT : s ≤ T := (hsq.trans hqT).le
  have hval : ∀ z : ℂ, ContinuousAt value (pt z) := fun z =>
    OnePoint.continuousAt_coe.2 continuousAt_id
  -- the preimage of the time `s` on the flank
  have ha0 : ∃ a₀ ∈ uIcc (-b.U q) a, p a₀ = s := by
    have h1 := intermediate_value_uIcc hpc
    have h2 : s ∈ uIcc (p (-b.U q)) (p a) := by
      rw [hpq, uIcc_of_ge (hpa.trans hsq).le]
      exact ⟨hpa.le, hsq.le⟩
    exact h1 h2
  obtain ⟨a₀, ha₀J, ha₀s⟩ := ha0
  set lo := min (-b.U q) a with hlo
  set hi' := max (-b.U q) a with hhi
  have ha₀U : a₀ ≠ -b.U q := by
    intro he
    rw [he, hpq] at ha₀s
    exact hsq.ne' ha₀s
  have ha₀a : a₀ ≠ a := by
    intro he
    rw [he] at ha₀s
    exact hpa.ne ha₀s
  have ha₀I : a₀ ∈ Ioo lo hi' := by
    have h1 : a₀ ∈ Icc lo hi' := ha₀J
    refine ⟨lt_of_le_of_ne h1.1 ?_, lt_of_le_of_ne h1.2 ?_⟩
    · intro he
      rcases min_choice (-b.U q) a with hm | hm
      · exact ha₀U (he.symm.trans hm)
      · exact ha₀a (he.symm.trans hm)
    · intro he
      rcases max_choice (-b.U q) a with hm | hm
      · exact ha₀U (he.trans hm)
      · exact ha₀a (he.trans hm)
  -- the exterior map at time `q`
  have hrec : reciprocalDisk (b.trace q) q (b.inv q) := (h.1.1.2.2.2 q hqT.le).2.1.1
  have hfc : ContinuousOn (b.inv q) (closure disc) := hrec.1.2
  have hfb : BijOn (b.inv q) disc (unboundedComp (b.trace q)) := hrec.1.1.2.2.1
  have hf0 : b.inv q (pt 0) = pole := hrec.2.1
  set f := b.inv q with hf
  have hη0 : b.η s ≠ 0 := by
    rw [← h.2.2.2.2.2.1 s hsT]
    exact Complex.exp_ne_zero _
  have hηU : b.η s ∈ points U :=
    h.2.2.1 (mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 hsT)))
  -- isolation of `η s` from the later trace
  have hiso : ∃ ρ > 0, ∀ t ∈ Iic T, q ≤ t → ρ ≤ dist (b.η s) (b.η t) := by
    have hpos : ∀ t ≤ T, (oldLine b T).pos t = b.η t := by
      intro t ht
      show Complex.exp (b.tipLog t) + 0 = b.η t
      rw [add_zero, h.2.2.2.2.2.1 t ht]
    have h1 := hi.2.2 (Iio q) (Iio_mem_nhds hsq)
    rw [hpos s hsT, Metric.mem_closure_iff] at h1
    push Not at h1
    obtain ⟨ρ, hρ, h2⟩ := h1
    refine ⟨ρ, hρ, fun t ht hqt => ?_⟩
    have h3 := h2 ((oldLine b T).pos t) (mem_image_of_mem _ ⟨ht, not_lt.2 hqt⟩)
    rwa [hpos t ht] at h3
  obtain ⟨ρ, hρ, hfar⟩ := hiso
  -- continuity of the inverse map near the face
  set E : ℂ → Sph := fun u => pt (Complex.exp (Complex.I * u)) with hE
  have hEc : Continuous E :=
    OnePoint.continuous_coe.comp (Complex.continuous_exp.comp (continuous_const_mul _))
  have hEm : MapsTo E {u : ℂ | 0 ≤ u.im} (closure disc) := by
    intro u hu
    have h1 : Complex.exp (Complex.I * u) ∈ closure D := by
      rw [show D = Metric.ball (0:ℂ) 1 from rfl, closure_ball (0:ℂ) one_ne_zero,
        mem_closedBall_zero_iff, Complex.norm_exp]
      have h2 : (Complex.I * u).re = -u.im := by simp
      rw [h2]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 hu)
    exact image_closure_subset_closure_image (show Continuous pt from OnePoint.continuous_coe)
      (mem_image_of_mem pt h1)
  have hFc : ContinuousOn (f ∘ E) {u : ℂ | 0 ≤ u.im} := hfc.comp hEc.continuousOn hEm
  have hcis : ∀ x : ℝ, E (x:ℂ) = cpt x := by
    intro x
    simp only [hE]
    rw [mul_comm]
    rfl
  have hreal : ∀ x ∈ uIcc (-b.U q) a, x ≠ -b.U q → f (E (x:ℂ)) = pt (b.η (p x)) := by
    intro x hx hxU
    rw [hcis]
    exact (hedge x hx hxU).2
  have hG : ∃ δ > 0, ∀ u : ℂ, 0 ≤ u.im → dist u (a₀:ℂ) < δ →
      f (E u) ≠ pole ∧ value (f (E u)) ∈ points U ∧
        dist (value (f (E u))) (b.η s) < min ρ (‖b.η s‖/4) := by
    have h0 : (a₀:ℂ) ∈ {u : ℂ | 0 ≤ u.im} := by simp
    have hv : f (E (a₀:ℂ)) = pt (b.η s) := by
      rw [hreal a₀ ha₀J ha₀U, ha₀s]
    have hpo : pt (b.η s) ≠ pole := OnePoint.coe_ne_infty _
    have h1 : ContinuousWithinAt (f ∘ E) {u : ℂ | 0 ≤ u.im} (a₀:ℂ) := hFc _ h0
    have h2 : ContinuousWithinAt (value ∘ (f ∘ E)) {u : ℂ | 0 ≤ u.im} (a₀:ℂ) := by
      refine ContinuousAt.comp_continuousWithinAt ?_ h1
      show ContinuousAt value (f (E (a₀:ℂ)))
      rw [hv]
      exact hval _
    have h3 : (value ∘ (f ∘ E)) (a₀:ℂ) = b.η s := by
      show value (f (E (a₀:ℂ))) = b.η s
      rw [hv]; rfl
    have h4 : points U ∩ Metric.ball (b.η s) (min ρ (‖b.η s‖/4)) ∈ 𝓝 (b.η s) :=
      inter_mem (U.isOpen.mem_nhds hηU)
        (Metric.ball_mem_nhds _ (lt_min hρ (by positivity)))
    have h5 : ∀ᶠ u in 𝓝[{u : ℂ | 0 ≤ u.im}] (a₀:ℂ),
        f (E u) ≠ pole ∧
          value (f (E u)) ∈ points U ∩ Metric.ball (b.η s) (min ρ (‖b.η s‖/4)) := by
      refine Filter.Eventually.and ?_ ?_
      · have h6 : {w : Sph | w ≠ pole} ∈ 𝓝 (f (E (a₀:ℂ))) := by
          rw [hv]
          exact isOpen_compl_singleton.mem_nhds hpo
        exact h1 h6
      · rw [← h3] at h4
        have h7 := h2 h4
        rw [h3] at h7
        exact h7
    obtain ⟨δ, hδ, h8⟩ := Metric.mem_nhdsWithin_iff.1 h5
    refine ⟨δ, hδ, fun u hu hd => ?_⟩
    have h9 := h8 ⟨hd, hu⟩
    exact ⟨h9.1, h9.2.1, h9.2.2⟩
  obtain ⟨δ, hδ, hnear⟩ := hG
  -- rational centre and radius
  set δ' := min δ (min (min (a₀ - lo) (hi' - a₀)) 1) with hδ'
  have hδ'0 : 0 < δ' :=
    lt_min hδ (lt_min (lt_min (sub_pos.2 ha₀I.1) (sub_pos.2 ha₀I.2)) one_pos)
  have hδ'1 : δ' ≤ δ := min_le_left _ _
  have hδ'2 : δ' ≤ a₀ - lo :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ'3 : δ' ≤ hi' - a₀ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ'4 : δ' ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show a₀ - δ'/4 < a₀ + δ'/4 by linarith)
  have hcd : |(c:ℝ) - a₀| < δ'/4 := abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show |(c:ℝ) - a₀| < δ'/2 by linarith)
  have hr0R : (0:ℝ) < r := lt_of_le_of_lt (abs_nonneg _) hr1
  have hr0 : 0 < r := by exact_mod_cast hr0R
  have hr1R : (r:ℝ) < 1 := by linarith
  have hr1' : r < 1 := by exact_mod_cast hr1R
  -- the closed half-disk lies in the good region
  have hcl : closure (halfDisk r) ⊆ {v : ℂ | 0 ≤ v.im ∧ ‖v‖ ≤ r} := by
    refine closure_minimal ?_ ?_
    · rintro v ⟨hv1, hv2⟩
      exact ⟨le_of_lt hv1, (mem_ball_zero_iff.1 hv2).le⟩
    · exact (isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le continuous_norm continuous_const)
  have hgood : ∀ v ∈ closure (halfDisk r),
      0 ≤ ((c:ℂ)+v).im ∧ dist ((c:ℂ)+v) (a₀:ℂ) < δ := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := hcl hv
    refine ⟨by simpa using hv1, ?_⟩
    have h1 : (c:ℂ) + v - (a₀:ℂ) = (((c:ℝ) - a₀ : ℝ) : ℂ) + v := by
      push_cast; ring
    rw [dist_eq_norm, h1]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hIcc : Icc ((c:ℝ)-r) (c+r) ⊆ Ioo lo hi' := by
    intro y hy
    have h1 : |y - a₀| < δ' := by
      have h2 : |y - c| ≤ r := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h3 := abs_sub_le y (c:ℝ) a₀
      linarith
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    exact ⟨by linarith, by linarith⟩
  have hJ : ∀ x : ℝ, |x| ≤ r → (c:ℝ) + x ∈ uIcc (-b.U q) a ∧ (c:ℝ) + x ≠ -b.U q := by
    intro x hx
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    have h3 := hIcc (show (c:ℝ) + x ∈ Icc ((c:ℝ)-r) (c+r) from ⟨by linarith, by linarith⟩)
    refine ⟨Ioo_subset_Icc_self h3, fun he => ?_⟩
    rw [he] at h3
    exact absurd h3 (fun ⟨h4, h5⟩ => by
      rcases le_total (-b.U q) a with hle | hle
      · rw [hlo, min_eq_left hle] at h4; exact lt_irrefl _ h4
      · rw [hhi, max_eq_left hle] at h5; exact lt_irrefl _ h5)
  have hpr : ∀ x : ℝ, |x| ≤ r → d < p (c+x) ∧ p (c+x) < q := by
    intro x hx
    obtain ⟨h1, h2⟩ := hJ x hx
    have haJ : a ∈ uIcc (-b.U q) a := right_mem_uIcc
    have hUJ : -b.U q ∈ uIcc (-b.U q) a := left_mem_uIcc
    have h3 : 0 < e.sign * (a - (-b.U q)) := by
      refine (hord a haJ (-b.U q) hUJ).1 ?_
      rw [hpq]; exact hpa.trans hsq
    have he : e.sign = 1 ∨ e.sign = -1 := by
      cases e
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hbt : 0 ≤ e.sign * (a - ((c:ℝ)+x)) ∧ 0 ≤ e.sign * ((c:ℝ)+x - (-b.U q)) := by
      rcases mem_uIcc.1 h1 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rcases he with he | he <;>
        rw [he] at h3 ⊢ <;> constructor <;> linarith
    have h9 : 0 < e.sign * ((c:ℝ)+x - (-b.U q)) := by
      refine lt_of_le_of_ne hbt.2 (Ne.symm (mul_ne_zero ?_ (sub_ne_zero.2 h2)))
      rcases he with he | he <;> rw [he] <;> norm_num
    have h13 : p (c+x) < q := by
      have := (hord _ h1 (-b.U q) hUJ).2 h9
      rwa [hpq] at this
    refine ⟨hpd.trans_le (not_lt.1 fun h14 => ?_), h13⟩
    have h15 := (hord _ h1 a haJ).1 h14
    have h16 : e.sign * ((c:ℝ)+x - a) = -(e.sign * (a - ((c:ℝ)+x))) := by ring
    linarith [hbt.1]
  set g : ℂ → ℂ := fun v => value (f (E ((c:ℂ)+v))) with hg
  have hcx : ∀ x : ℝ, (c:ℂ) + (x:ℂ) = (((c:ℝ) + x : ℝ) : ℂ) := by
    intro x; push_cast; ring
  have hbase : ∀ x : ℝ, |x| ≤ r → f (E ((c:ℂ)+(x:ℂ))) = pt (b.η (p (c+x))) := by
    intro x hx
    rw [hcx]
    exact hreal _ (hJ x hx).1 (hJ x hx).2
  have hgbase : ∀ x : ℝ, |x| ≤ r → g x = b.η (p (c+x)) := by
    intro x hx
    simp only [hg]
    rw [hbase x hx]
    rfl
  have hne : ∀ v ∈ closure (halfDisk r), f (E ((c:ℂ)+v)) ≠ pole ∧ g v ∈ points U ∧
      dist (g v) (b.η s) < min ρ (‖b.η s‖/4) := by
    intro v hv
    exact hnear _ (hgood v hv).1 (hgood v hv).2
  have hpt : ∀ v ∈ closure (halfDisk r), f (E ((c:ℂ)+v)) = pt (g v) := by
    intro v hv
    have h1 := (hne v hv).1
    simp only [hg]
    cases h2 : f (E ((c:ℂ)+v)) with
    | none => exact absurd h2 h1
    | some z => rfl
  have hsplit : ∀ v ∈ closure (halfDisk r),
      (0 < v.im ∧ E ((c:ℂ)+v) ∈ disc) ∨ (v = (v.re:ℂ) ∧ |v.re| ≤ r) := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := hcl hv
    rcases hv1.lt_or_eq with h1 | h1
    · refine Or.inl ⟨h1, mem_image_of_mem pt ?_⟩
      rw [show D = Metric.ball (0:ℂ) 1 from rfl, mem_ball_zero_iff, Complex.norm_exp]
      have h2 : (Complex.I * ((c:ℂ)+v)).re = -v.im := by simp
      rw [h2]
      exact Real.exp_lt_one_iff.2 (neg_neg_of_pos h1)
    · refine Or.inr ⟨?_, (Complex.abs_re_le_norm v).trans hv2⟩
      exact Complex.ext (by simp) (by simp [← h1])
  have hout : ∀ v, E ((c:ℂ)+v) ∈ disc → f (E ((c:ℂ)+v)) ∉ pt '' b.trace q := by
    intro v hv
    exact connectedComponentIn_subset _ _ (hfb.mapsTo hv)
  have hin : ∀ x : ℝ, |x| ≤ r → b.η (p (c+x)) ∈ b.trace q := by
    intro x hx
    exact mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 (hpr x hx).2.le))
  have hinjg : InjOn g (closure (halfDisk r)) := by
    intro v hv w hw hvw
    have hF : f (E ((c:ℂ)+v)) = f (E ((c:ℂ)+w)) := by rw [hpt v hv, hpt w hw, hvw]
    rcases hsplit v hv with ⟨-, hvd⟩ | ⟨hvr, hvx⟩ <;> rcases hsplit w hw with ⟨-, hwd⟩ | ⟨hwr, hwx⟩
    · have h1 := hfb.injOn hvd hwd hF
      simp only [hE] at h1
      have h2 := OnePoint.coe_injective h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
      have h3 : v - w = (n:ℂ) * (2 * (π:ℂ)) := by
        refine mul_left_cancel₀ Complex.I_ne_zero ?_
        linear_combination hn
      have h4 : ‖v - w‖ < 2 := by
        refine lt_of_le_of_lt (norm_sub_le _ _) ?_
        linarith [(hcl hv).2, (hcl hw).2]
      have h5 : ‖v - w‖ = |(n:ℝ)| * (2 * π) := by
        rw [h3, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_two,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      have h6 : n = 0 := by
        by_contra h7
        have h8 : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs h7
        nlinarith [Real.pi_gt_three]
      rw [h6] at h3
      simpa [sub_eq_zero] using h3
    · exfalso
      refine hout v hvd ?_
      rw [hF, hwr, hbase _ hwx]
      exact mem_image_of_mem pt (hin _ hwx)
    · exfalso
      refine hout w hwd ?_
      rw [← hF, hvr, hbase _ hvx]
      exact mem_image_of_mem pt (hin _ hvx)
    · rw [hvr, hwr] at hvw
      rw [hgbase _ hvx, hgbase _ hwx] at hvw
      have h1 : p (c+v.re) = p (c+w.re) :=
        hinj ⟨(hpr _ hvx).1.le, (hpr _ hvx).2.le⟩ ⟨(hpr _ hwx).1.le, (hpr _ hwx).2.le⟩ hvw
      have he : e.sign ≠ 0 := by cases e <;> norm_num [Side.sign]
      have h2 : v.re = w.re := by
        by_contra h3
        have h4 : e.sign * ((c:ℝ)+v.re - (c+w.re)) ≠ 0 :=
          mul_ne_zero he (by simpa [sub_eq_zero] using h3)
        rcases h4.lt_or_gt with h5 | h5
        · have h6 := (hord _ (hJ _ hwx).1 _ (hJ _ hvx).1).2 (by linarith)
          exact h6.ne' h1
        · have h6 := (hord _ (hJ _ hvx).1 _ (hJ _ hwx).1).2 h5
          exact h6.ne h1
      rw [hvr, hwr, h2]
  have hgc : ContinuousOn g (closure (halfDisk r)) := by
    intro v hv
    have h1 : ContinuousWithinAt (fun v => f (E ((c:ℂ)+v))) (closure (halfDisk r)) v := by
      have h2 : ContinuousOn ((f ∘ E) ∘ fun v => (c:ℂ)+v) (closure (halfDisk r)) :=
        hFc.comp (continuous_const_add _).continuousOn (fun w hw => (hgood w hw).1)
      exact h2 v hv
    have h3 : ContinuousAt value (f (E ((c:ℂ)+v))) := by
      rw [hpt v hv]; exact hval _
    exact Filter.Tendsto.comp h3 h1
  refine ⟨a, p, c, r, g, hfl, hIcc, ⟨hr0, hr1', ?_, hgc, hinjg, fun v hv => (hne v hv).2.1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    have hvH : v ∈ IGBlueprint.H := hv.1
    simp only [hg, IGBlueprint.Lib.N27_1.Q025.shore, if_pos hvH]
    rfl
  · intro v hv
    have hvc := subset_closure hv
    refine ⟨(hne v hvc).2.1, ?_⟩
    have hvd : E ((c:ℂ)+v) ∈ disc := by
      rcases hsplit v hvc with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact h1
      · have h2 : (0:ℝ) < v.im := hv.1
        rw [h1] at h2
        simp at h2
    have h1 : g v ∉ b.trace q := by
      intro h2
      refine hout v hvd ?_
      rw [hpt v hvc]
      exact mem_image_of_mem pt h2
    intro h2
    rcases h2 with h2 | ⟨t, ht, h2⟩
    · exact h1 (Or.inl h2)
    · rcases le_or_gt q t with h3 | h3
      · have h4 := hfar t ht h3
        have h5 := (hne v hvc).2.2
        rw [← h2, dist_comm] at h5
        exact absurd (h5.trans_le (min_le_left _ _)) (not_lt.2 h4)
      · exact h1 (Or.inr ⟨t, mem_Iic.2 h3.le, h2⟩)
  · have h1 : |a₀ - (c:ℝ)| < r := by rwa [abs_sub_comm]
    refine ⟨a₀ - c, abs_lt.1 h1, ?_⟩
    show p ((c:ℝ) + (a₀ - c)) = s
    rw [add_sub_cancel]; exact ha₀s
  · intro x hx
    exact (hpr x (abs_lt.2 hx).le).2
  · exact hpc.comp (continuous_const_add _).continuousOn
      (fun x hx => (hJ x (abs_lt.2 hx).le).1)
  · intro x hx
    have hx' := (abs_lt.2 hx).le
    refine ⟨hgbase x hx', ?_⟩
    exact hedge _ (hJ x hx').1 (hJ x hx').2
  · intro x hx y hy
    have h1 := hord _ (hJ x (abs_lt.2 hx).le).1 _ (hJ y (abs_lt.2 hy).le).1
    rwa [add_sub_add_left_eq_sub] at h1
  · intro x hx
    have h1 := (hne x hx).2.2.trans_le (min_le_right _ _)
    have h2 : 0 < ‖b.η s‖ := norm_pos_iff.2 hη0
    rw [dist_eq_norm] at h1
    constructor
    · intro h3
      rw [h3, zero_sub, norm_neg] at h1
      linarith
    · rw [show g x / b.η s - 1 = (g x - b.η s) / b.η s by field_simp, norm_div,
        div_lt_iff₀ h2]
      linarith

end Items

end IGBlueprint.Lib.N27_1.Q025
