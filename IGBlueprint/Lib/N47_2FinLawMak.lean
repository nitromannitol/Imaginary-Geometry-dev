import IGBlueprint.Lib.N47_2FinLawUnq

/-!
# Node 47.2, step `LawStep`: the code of a cell

`Geom.meet`: if a walk meets the open half-plane, then a side of each cell has an arc in it. `exists_code`: **a chart of a cell with the
lift of its derivative which follows the walks, and a word for its sides, make a code.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Bornology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {p : Word × ℝ} {L R c₀ : Curve} {n : ℕ} {sp : SphereMap} {g : ℂ → ℂ} {a : ℂ → ℝ} {T : ℂ → ℂ → ℝ}

/-- **The points of a simple curve between two points of an arc lie on the arc.** -/
theorem between {c : Curve} (hc : c.Simple) {q : ℝ → Sph} {u v : ℝ} (huv : u ≤ v) (hq : ContinuousOn q (Icc u v))
    (hm : ∀ r ∈ Icc u v, q r ∈ c.trace) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (he : (c.run t = q u ∧ c.run t' = q v) ∨ (c.run t = q v ∧ c.run t' = q u)) (_ : t ≤ t') :
    ∀ r ∈ Icc t t', ∃ w ∈ Icc u v, c.run r = q w := by
  set ψ : ℝ → ℝ := fun t => c.firstTime {q t} with hψ
  have hmm : MapsTo ψ (Icc u v) unitInterval := fun t _ => N4_1.firstTime_mem c _
  have hr : ∀ t ∈ Icc u v, c.run (ψ t) = q t := fun t ht => N47_2Fin.first_run (hm t ht)
  have hl : Function.Injective c.rep := N7_1C.injective_rep hc
  have hcont : ContinuousOn ψ (Icc u v) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let F : Icc u v → unitInterval := fun t => ⟨ψ t, hmm t.2⟩
    have hF : Continuous F := by
      rw [(c.rep.continuous.isClosedEmbedding hl).isEmbedding.continuous_iff]
      refine (continuousOn_iff_continuous_domRestrict.1 hq).congr fun t => ?_
      show q t = c.rep (F t)
      rw [← N17_2Chart.run_coe]; exact (hr t t.2).symm
    exact continuous_subtype_val.comp hF
  have hu : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have hv : v ∈ Icc u v := ⟨huv, le_rfl⟩
  intro r hrt
  have key : r ∈ ψ '' Icc u v := by
    rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have a1 : ψ u = t := hc (hmm hu) ht ((hr u hu).trans e1.symm)
      have a2 : ψ v = t' := hc (hmm hv) ht' ((hr v hv).trans e2.symm)
      exact intermediate_value_Icc huv hcont (by rw [a1, a2]; exact hrt)
    · have a1 : ψ v = t := hc (hmm hv) ht ((hr v hv).trans e1.symm)
      have a2 : ψ u = t' := hc (hmm hu) ht' ((hr u hu).trans e2.symm)
      exact intermediate_value_Icc' huv hcont (by rw [a1, a2]; exact hrt)
  obtain ⟨w, hw, rfl⟩ := key
  exact ⟨w, hw, hr w hw⟩

/-- **A cell whose sides are on the line is the half-plane.** -/
theorem Geom.whole (h : Geom L R sp g) (h0 : ∀ x : ℝ, (g x).im = 0) : g '' H = H := by
  have hnh : ∀ x : ℝ, sp (realPt x) ∉ half := fun x => by
    rw [show sp (realPt x) = pt (g x) from h.val x (real_cl x)]
    rintro ⟨w, hw, e⟩
    have h1 : 0 < w.im := hw
    rw [OnePoint.coe_injective e, h0 x] at h1
    exact lt_irrefl _ h1
  have hpole : sp pole ∉ half := by
    have hmem : ∀ u, N14_1.rayFun .right u ∈ closure half := fun u => by
      unfold N14_1.rayFun
      split_ifs
      · exact N9_8.realPt_mem_closure_half _
      · exact N17_2Chart.pole_mem
    have hc : ContinuousOn (fun u => sp (N14_1.rayFun .right u)) (Icc 0 1) := h.cont.comp (N14_1.continuousOn_rayFun .right) fun u _ => hmem u
    have hq1 : N14_1.rayFun .right 1 = pole := by simp [N14_1.rayFun]
    have h1 := (hc 1 ⟨zero_le_one, le_rfl⟩).mono (show Ico (0 : ℝ) 1 ⊆ Icc 0 1 from Ico_subset_Icc_self)
    have h2 := h1.mem_closure_image (by rw [closure_Ico (by norm_num)]; exact ⟨zero_le_one, le_rfl⟩)
    have h3 : (fun u => sp (N14_1.rayFun .right u)) '' Ico 0 1 ⊆ halfᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      show sp (N14_1.rayFun .right u) ∉ half
      rw [N14_1.rayFun_lt _ hu.2]; exact hnh _
    have h4 := (N1_2.isRegion_half.1.isClosed_compl.closure_subset_iff.2 h3) h2
    simp only [hq1] at h4
    exact h4
  have hcl : IsClosed (sp '' closure half) := ((isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)).image_of_continuousOn h.cont).isClosed
  refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact h.up z hz) ?_
  refine convex_H.isPreconnected.subset_of_closure_inter_subset h.gopen ?_ ?_
  · have hI : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
    exact ⟨g Complex.I, h.up _ hI, mem_image_of_mem _ hI⟩
  · rintro z ⟨hz, hzH⟩
    have h1 : pt z ∈ closure (pt '' (g '' H)) := image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hz)
    rw [h.pt_image] at h1
    obtain ⟨q, hq, e⟩ := (hcl.closure_subset_iff.2 (image_mono subset_closure)) h1
    have hzh : pt z ∈ half := mem_image_of_mem _ hzH
    rcases half_cases hq with rfl | ⟨w, hw, rfl⟩
    · exact absurd (e ▸ hzh) hpole
    · rcases (cl_iff.1 hw).lt_or_eq with h2 | h2
      · exact ⟨w, h2, OnePoint.coe_injective ((h.val w hw).symm.trans e)⟩
      · have h3 : w = ((w.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h2])
        rw [h3] at e
        exact absurd (e ▸ hzh) (hnh _)

/-- **A side of a cell has an arc in the open half-plane.** -/
theorem Geom.meet (h : Geom L R sp g) (hf : frontierOrder L R c₀) (hI : Into L R) : ∃ s : Side, ∃ x ∈ s.ray, ∃ y ∈ s.ray, ∃ t t' : ℝ,
    0 ≤ t ∧ t < t' ∧ t' < 1 ∧ (s.select L R).run t = pt (g x) ∧ (s.select L R).run t' = pt (g y) ∧
      ∀ r ∈ Icc t t', (s.select L R).run r ∈ half := by
  have hgr : Continuous fun x : ℝ => g x := h.gcont.comp_continuous Complex.continuous_ofReal real_cl
  have h1 : ∃ x : ℝ, 0 < (g x).im := by
    by_contra hn
    push Not at hn
    have h2 := h.whole fun x => le_antisymm (hn x) (h.gim (real_cl x))
    rcases hI with ⟨r, hr, w, hw, e⟩ | ⟨r, hr, w, hw, e⟩
    · have : w ∈ g '' H := by rw [h2]; exact hw
      obtain ⟨z, hz, rfl⟩ := this
      exact (h.off z hz).1 (e ▸ ⟨r, Ioo_subset_Icc_self hr, rfl⟩)
    · have : w ∈ g '' H := by rw [h2]; exact hw
      obtain ⟨z, hz, rfl⟩ := this
      exact (h.off z hz).2 (e ▸ ⟨r, Ioo_subset_Icc_self hr, rfl⟩)
  have hop : IsOpen {x : ℝ | 0 < (g x).im} := isOpen_lt continuous_const (Complex.continuous_im.comp hgr)
  obtain ⟨x₁, hx₁⟩ := h1
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hop x₁ hx₁
  -- a point off the origin
  obtain ⟨x₀, hx₀, hne⟩ : ∃ x₀ : ℝ, 0 < (g x₀).im ∧ x₀ ≠ 0 := by
    by_cases h0 : x₁ = 0
    · exact ⟨x₁ + ε / 2, hb (by rw [mem_ball, Real.dist_eq]; rw [show x₁ + ε / 2 - x₁ = ε / 2 by ring, abs_of_pos (by linarith)]; linarith),
        by rw [h0]; linarith⟩
    · exact ⟨x₁, hx₁, h0⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hop x₀ hx₀
  obtain ⟨s, hs⟩ : ∃ s : Side, x₀ ∈ s.ray := by
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact ⟨.left, by show 0 < (-1 : ℝ) * x₀; linarith⟩
    · exact ⟨.right, by show 0 < (1 : ℝ) * x₀; linarith⟩
  have hsq : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
  have hs' : 0 < s.sign * x₀ := hs
  have hab : |s.sign| = 1 := by cases s <;> simp [Side.sign]
  set y := x₀ + s.sign * (δ / 2) with hy
  have hyb : ∀ w : ℝ, |w - x₀| ≤ δ / 2 → 0 < (g w).im := fun w hw => hb (by rw [mem_ball, Real.dist_eq]; linarith)
  have hyr : y ∈ s.ray := by
    show 0 < s.sign * y
    rw [hy, mul_add, ← mul_assoc, hsq]; linarith
  have hxy : |x₀| < |y| := by
    have e1 : ∀ w : ℝ, 0 < s.sign * w → |w| = s.sign * w := fun w hw => by
      rw [← abs_of_pos hw, abs_mul, hab, one_mul]
    rw [e1 _ hs', e1 _ hyr, hy, mul_add, ← mul_assoc, hsq]; linarith
  have hS : (s.select L R).Simple ∧ halfChord (s.select L R) := by cases s; exacts [⟨hf.1, hf.2.2.1⟩, ⟨hf.2.1, hf.2.2.2.1⟩]
  have ht := h.times hf.1 hf.2.1 s hs'.le (show 0 ≤ s.sign * y from le_of_lt hyr) hxy
  have r1 := N47_2Fin.first_run (h.mem_wall s hs'.le)
  have r2 := N47_2Fin.first_run (h.mem_wall s (show 0 ≤ s.sign * y from le_of_lt hyr))
  have m1 := N4_1.firstTime_mem (s.select L R) {pt (g x₀)}
  have m2 := N4_1.firstTime_mem (s.select L R) {pt (g y)}
  refine ⟨s, x₀, hs, y, hyr, _, _, m1.1, ht, m2.2.lt_of_ne fun e => ?_, r1, r2, fun r hr => ?_⟩
  · rw [e] at r2
    exact OnePoint.coe_ne_infty _ (r2.symm.trans hS.2.2.1)
  · have hcq : ∀ I : Set ℝ, ContinuousOn (fun x : ℝ => pt (g x)) I := fun I => (OnePoint.continuous_coe.comp hgr).continuousOn
    have hsub : ∀ w ∈ uIcc x₀ y, |w - x₀| ≤ δ / 2 := fun w hw => by
      have h3 : |w - x₀| ≤ |y - x₀| := abs_sub_left_of_mem_uIcc hw
      have h4 : |y - x₀| = δ / 2 := by rw [hy, add_sub_cancel_left, abs_mul, hab, one_mul, abs_of_pos (half_pos hδ)]
      rwa [h4] at h3
    have hwall : ∀ w ∈ uIcc x₀ y, pt (g w) ∈ (s.select L R).trace := fun w hw => by
      refine h.mem_wall s ?_
      rcases le_total x₀ y with h4 | h4
      · rw [uIcc_of_le h4] at hw
        cases s
        · have h5 : 0 < (-1 : ℝ) * y := hyr
          have h6 : 0 ≤ (-1 : ℝ) * w := by linarith [hw.2]
          exact h6
        · have h5 : 0 < (1 : ℝ) * x₀ := hs
          have h6 : 0 ≤ (1 : ℝ) * w := by linarith [hw.1]
          exact h6
      · rw [uIcc_of_ge h4] at hw
        cases s
        · have h5 : 0 < (-1 : ℝ) * x₀ := hs
          have h6 : 0 ≤ (-1 : ℝ) * w := by linarith [hw.2]
          exact h6
        · have h5 : 0 < (1 : ℝ) * y := hyr
          have h6 : 0 ≤ (1 : ℝ) * w := by linarith [hw.1]
          exact h6
    have hw : ∃ w ∈ uIcc x₀ y, (s.select L R).run r = pt (g w) := by
      rcases le_total x₀ y with h4 | h4
      · rw [uIcc_of_le h4] at hwall ⊢
        exact between hS.1 h4 (hcq _) hwall m1 m2 (Or.inl ⟨r1, r2⟩) ht.le r hr
      · rw [uIcc_of_ge h4] at hwall ⊢
        exact between hS.1 h4 (hcq _) hwall m1 m2 (Or.inr ⟨r1, r2⟩) ht.le r hr
    obtain ⟨w, hw, e⟩ := hw
    rw [e]
    exact mem_image_of_mem _ (hyb w (hsub w hw))

theorem Cod.sp_mk (c : Cod) {q : Sph} (hq : q ∈ closure half) : c.sp q = c.1.1 ⟨q, hq⟩ := by rw [Cod.sp, dite_eq_left hq]
theorem Cod.f_mk (c : Cod) {z : ℂ} (hz : z ∈ closure H) : c.f z = c.1.2 ⟨z, hz⟩ := by rw [Cod.f, dite_eq_left hz]

/-- **The code of a cell.** -/
theorem exists_code (hf : frontierOrder L R c₀) (hG : Geom L R sp g) (hT : Follows L R g a T) (ha : ContinuousOn a H) (hI : Into L R)
    (hn : planeList n ∈ g '' H) {v : Word} (hl : v.legal) (hfil : ∀ s r, 0 ≤ r → v.cum s r ≤ crit K)
    (hw : ∀ c : Cod, (∀ z ∈ closure H, c.f z = g z) → c.v = v → WordOK K (tipB K p) c) :
    ∃ i ≤ n, ∃ c, Rel K p L R i c ∧ planeList i ∈ g '' H ∧ (∀ z ∈ closure H, c.f z = g z) ∧ (∀ z ∈ H, c.ar z = a z) ∧ c.v = v ∧
      ∀ q ∈ closure half, c.sp q = sp q := by
  classical
  obtain ⟨s, x, hx, y, hy, t, t', h0, htt, ht1, e1, e2, hi⟩ := hG.meet hf hI
  have hS : (s.select L R).Simple ∧ halfChord (s.select L R) := by cases s; exacts [⟨hf.1, hf.2.2.1⟩, ⟨hf.2.1, hf.2.2.2.1⟩]
  obtain ⟨p1, p2, p3, p4⟩ := path01_of hS.1 hS.2
  set W := vl (s.select L R) with hW
  have ht' : t' ∈ Ico (0 : ℝ) 1 := ⟨h0.trans htt.le, ht1⟩
  have hmax : ∀ r ∈ Ico (0 : ℝ) 1, max r t' ∈ Ico (0 : ℝ) 1 ∧ t < max r t' := fun r hr =>
    ⟨⟨le_max_of_le_left hr.1, max_lt hr.2 ht1⟩, lt_max_of_lt_right htt⟩
  have hthc : ContinuousOn (fun r => br W t (W (max r t'))) (Ico 0 1) := fun r hr => by
    obtain ⟨m1, m2⟩ := hmax r hr
    have h1 := br_cont h0 (p1.seg (htt.trans ht1)) p1.zero (p1.up _ m1) (p1.ne m2 m1.2 h0)
    have h2 : ContinuousWithinAt (fun r => W (max r t')) (Ico 0 1) r :=
      ContinuousWithinAt.comp (f := fun r => max r t') (p1.cont _ m1) (continuous_id.max continuous_const).continuousWithinAt
        fun u hu => (hmax u hu).1
    exact ContinuousAt.comp_continuousWithinAt (f := fun r => W (max r t')) h1 h2
  let c₁ : C(Cp, Sph) := ⟨fun q => sp q.1, continuousOn_iff_continuous_domRestrict.1 hG.cont⟩
  let c₂ : C(Ch, ℂ) := ⟨fun q => g q.1, continuousOn_iff_continuous_domRestrict.1 hG.gcont⟩
  let c₃ : C(Dm, ℝ) := ⟨fun q => T q.1.1.1 q.1.2.1, hT.pair.1.comp_continuous (f := fun q : Dm => ((q.1.1.1, q.1.2.1) : ℂ × ℂ)) (by fun_prop)
    fun q => ⟨q.1.1.2, q.1.2.2, fun e => q.2 (Subtype.ext e)⟩⟩
  let c₄ : C(N29_8Plane.Hs, ℝ) := ⟨fun q => a q.1, continuousOn_iff_continuous_domRestrict.1 ha⟩
  let c₅ : C(Ic, ℝ) := ⟨fun r => br W t (W (max r.1 t')), continuousOn_iff_continuous_domRestrict.1 hthc⟩
  let c : Cod := ((c₁, c₂), (c₃, c₄), v, (c₅, (t, t', x, y)))
  have kf : ∀ z ∈ closure H, c.f z = g z := fun z hz => c.f_mk hz
  have ks : ∀ q ∈ closure half, c.sp q = sp q := fun q hq => c.sp_mk hq
  have kt : ∀ z ∈ closure H, ∀ w ∈ closure H, z ≠ w → c.tn z w = T z w := fun z hz w hw hzw => by
    rw [Cod.tn, dite_eq_left ⟨⟨hz, hw⟩, hzw⟩]; rfl
  have ka : ∀ z ∈ H, c.ar z = a z := fun z hz => N29_8Plane.ext0_eq _ hz
  have kh : ∀ r ∈ Ico (0 : ℝ) 1, c.th r = br W t (W (max r t')) := fun r hr => by
    rw [Cod.th, dite_eq_left hr]; rfl
  have hex : ∃ i, planeList i ∈ g '' H := ⟨n, hn⟩
  have hpoleC : pole ∈ closure half := N17_2Chart.pole_mem
  have h0C : pt 0 ∈ closure half := pt_cl (by simpa using real_cl 0)
  refine ⟨Nat.find hex, Nat.find_min' hex hn, c, ?_, Nat.find_spec hex, kf, ka, rfl, ks⟩
  refine ⟨hG.hol.congr fun z hz => kf z (subset_closure hz), fun z hz => ?_, fun q hq r hr e => ?_, fun z hz => ?_, fun z hz => ?_, ?_,
    fun i hi z hz e => ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun z hz w hw hzw => ?_, fun z hz => ?_, hl, hfil, hw c kf rfl, ?_⟩
  · rw [ks _ (pt_cl hz), kf z hz]; exact hG.val z hz
  · rw [ks q hq, ks r hr] at e; exact hG.inj hq hr e
  · rw [kf z (subset_closure hz)]; exact hG.up z hz
  · rw [kf z (subset_closure hz)]; exact hG.off z hz
  · obtain ⟨z, hz, e⟩ := Nat.find_spec hex
    exact ⟨z, hz, by rw [kf z (subset_closure hz)]; exact e⟩
  · rw [kf z (subset_closure hz)] at e
    exact Nat.find_min hex hi ⟨z, hz, e⟩
  · rw [kf _ (real_cl x)]; exact hG.rgt x hx
  · rw [kf _ (real_cl x)]; exact hG.lft x hx
  · rw [ks _ hpoleC]; exact hG.far
  · rw [ks _ hpoleC, ks _ h0C]; exact hG.ord
  · rw [kt z hz w hw hzw, kt w hw z hz hzw.symm, kf z hz, kf w hw]; exact hT.pair.2 z hz w hw hzw
  · rw [ka z hz]
    have h6 : Tendsto (fun m : ℕ => z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
      · have h7 : Tendsto (fun m : ℕ => ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h7.const_add z
      · intro e
        have h7 : ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) = 0 := by simpa using e
        have h9 : (1 / ((m : ℝ) + 1) : ℝ) = 0 := by exact_mod_cast h7
        have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        exact this.ne' h9
    refine ((hT.diag z hz).comp h6).congr fun m => ?_
    have h7 : z ≠ z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) := by
      intro e
      have h7 : ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) = 0 := by simpa using e.symm
      have h9 : (1 / ((m : ℝ) + 1) : ℝ) = 0 := by exact_mod_cast h7
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      exact this.ne' h9
    refine (kt z (subset_closure hz) _ (subset_closure ?_) h7).symm
    show 0 < (z + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz
  · have him : 0 < (W t).im := by
      obtain ⟨w, hw, e⟩ := hi t ⟨le_rfl, htt.le⟩
      show 0 < (value ((s.select L R).run t)).im
      rw [← e]; exact hw
    have hmx : ∀ r ∈ Ico t' 1, r ∈ Ico (0 : ℝ) 1 ∧ max r t' = r := fun r hr => ⟨⟨ht'.1.trans hr.1, hr.2⟩, max_eq_left hr.1⟩
    refine ⟨s, h0, htt, ht1, hx, hy, hi, ?_, ?_, fun r hr => ?_, fun ε hε => ?_, ?_⟩
    · rw [kf _ (real_cl _)]; exact e1
    · rw [kf _ (real_cl _)]; exact e2
    · obtain ⟨m1, m2⟩ := hmx r hr
      rw [kh r m1, m2]
      exact br_argOf h0 (p1.seg (htt.trans ht1)) (p1.ne (htt.trans_le hr.1) hr.2 h0)
    · filter_upwards [p3.eventually (br_far h0 (p1.seg (htt.trans ht1)) hε), Ico_mem_nhdsLT ht1] with r h1 hr
      obtain ⟨m1, m2⟩ := hmx r hr
      rw [kh r m1, m2]
      have h2 := ar0_mem (w := W r - W 0) (by rw [Complex.sub_im, p1.zero, sub_zero]; exact p1.up r m1)
      rw [abs_lt] at h1
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · show c.th t' = c.tn x y + s.select π 0
      rw [kh t' ht', max_self, kt _ (real_cl _) _ (real_cl _) ?_]
      · refine (hT.turn s x hx y hy t t' h0 htt ht1 ?_ him ?_).symm
        · show _ = value ((s.select L R).run t); rw [e1]; rfl
        · show _ = value ((s.select L R).run t'); rw [e2]; rfl
      · intro e
        have h3 : (s.select L R).run t = (s.select L R).run t' := by rw [e1, e2, e]
        exact htt.ne (hS.1 ⟨h0, (htt.trans ht1).le⟩ (Ico_subset_Icc_self ht') h3)

end IGBlueprint.Lib.N47_2FinLaw
