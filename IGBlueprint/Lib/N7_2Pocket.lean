import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N5_1Full
import IGBlueprint.Lib.N5_3ChartAt
import IGBlueprint.Lib.N6_4Marks
import IGBlueprint.Lib.N6_6
import IGBlueprint.Lib.N6_6Pocket
import IGBlueprint.Lib.N6_6Exchange
import IGBlueprint.Lib.StageLaw

/-!
# Node 7.2, Module 2: Middle-Curve Avoidance, Full-Ray Side Pockets, and `changeEnds` Invariance

Proves for any `ordinary k` and valid `p : Profile`:
1. `isProbabilityMeasure_reference`: `IsProbabilityMeasure (p.reference k)`.
2. `ae_isMiddle_reference`: `∀ᵐ c ∂p.reference k, p.isMiddle c`.
3. `full_ray_pocket`: on any simple half-chord missing `s.physicalRay`, the single pocket
   `q := incident c s.sign` has base `q.base = s.physicalRay`, with `q.realInv` strictly
   monotone on `s.ray` and positive derivative everywhere.
4. `sideD_pos_of_avoid`, `sideRatio_mem_Ioo_of_avoid`, `density_pos_of_isMiddle`,
   and `weighted_univ_pos`.
5. `sideD_changeEnds` and `sideRatio_changeEnds`: exact invariance of `sideD` and ordered
   `sideRatio` under `changeEnds` (`z ↦ -1/z`).
6. Exact linkage between `Profile.factor` / `Profile.density` / `sideTilt` and `shoreF`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_2Pocket

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_2Algebra

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-! ### 1. Probability measure & a.s. `p.isMiddle` for `p.reference k` -/

theorem isProbabilityMeasure_reference {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) :
    IsProbabilityMeasure (p.reference k) :=
  StageLaw.isProbabilityMeasure_chordal hk.1 (Profile.protectedWord_legal hp hk.1).1

/-- Any legal word whose cumulative on side `s` is `≥ avoid k` everywhere on `[0, ∞)` almost
surely avoids `s.physicalRay`. -/
theorem ae_avoid_ray_of_cum_ge_avoid {k : ℝ} {w : Word} {s : Side}
    (hk : ordinary k) (hw : w.legal) (hge : ∀ r : ℝ, 0 ≤ r → avoid k ≤ w.cum s r) :
    ∀ᵐ c ∂chordal k w, Disjoint c.trace s.physicalRay := by
  have hwr : w.ready := N5_2.ready_of_legal hw
  let S_pos : Finset ℝ := ((w.atSide s).map (fun m => |m.1|)).toFinset.filter (0 < ·)
  have hopen_avoid : ∀ a b : ℝ, 0 ≤ a → a < b → (∀ r ∈ Ioo a b, r ∉ S_pos) →
      ∀ᵐ c ∂chordal k w, Disjoint c.realTrace ((fun t => s.sign * t) '' Ioo a b) := by
    intro a b ha hab hdisj
    set J : Set ℝ := (fun t => s.sign * t) '' Ioo a b
    have hJo : IsOpen J := by
      cases s
      · have : J = Ioo (-b) (-a) := by
          ext x; simp only [J, Side.sign, neg_mul, one_mul, mem_image, mem_Ioo]
          exact ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨by linarith, by linarith⟩,
            fun hx => ⟨-x, ⟨by linarith, by linarith⟩, neg_neg x⟩⟩
        rw [this]; exact isOpen_Ioo
      · have : J = Ioo a b := by ext x; simp [J, Side.sign]
        rw [this]; exact isOpen_Ioo
    have hJc : IsConnected J :=
      (isConnected_Ioo hab).image _ (continuous_const.mul continuous_id).continuousOn
    have hJray : J ⊆ s.ray := by
      rintro _ ⟨t, ht, rfl⟩
      show 0 < s.sign * (s.sign * t)
      rw [← mul_assoc, Side.sign_sq, one_mul]
      linarith [ht.1, ha]
    let m := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith [hab], by dsimp [m]; linarith [hab]⟩
    have hconst : ∀ x ∈ J, w.cum s |x| = w.cum s m := by
      rintro _ ⟨t, ht, rfl⟩
      have htpos : 0 < t := lt_of_le_of_lt ha ht.1
      rw [abs_mul, Side.abs_sign, one_mul, abs_of_pos htpos]
      unfold Word.cum
      refine Finset.sum_congr rfl fun i _ => ?_
      set y := |((w.atSide s).get i).1|
      have hy_not : y ∉ Ioo a b := fun hyI => hdisj y hyI (by
        refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 ?_, lt_of_le_of_lt ha hyI.1⟩
        exact List.mem_map.2 ⟨(w.atSide s).get i, List.get_mem _ i, rfl⟩)
      have hiff : y ≤ t ↔ y ≤ m := by
        rcases le_or_gt y a with hya | hya
        · exact ⟨fun _ => hya.trans hm.1.le, fun _ => hya.trans ht.1.le⟩
        · have hyb : b ≤ y := by by_contra hlt; exact hy_not ⟨hya, not_le.1 hlt⟩
          exact ⟨fun h => absurd (h.trans_lt ht.2) (not_lt.2 hyb),
            fun h => absurd (h.trans_lt hm.2) (not_lt.2 hyb)⟩
      simp [hiff]
    exact N5_1Full.n5_1_full k w s J (w.cum s m) hk hwr ⟨hJo, hJc, hJray, hconst⟩
      (hge m (by linarith [hm.1]))
  have hrat : ∀ᵐ c ∂chordal k w, ∀ p : ℚ × ℚ,
      (0 : ℝ) ≤ p.1 → (p.1 : ℝ) < p.2 → (∀ r ∈ Ioo (p.1 : ℝ) p.2, r ∉ S_pos) →
      Disjoint c.realTrace ((fun t => s.sign * t) '' Ioo (p.1 : ℝ) p.2) := by
    rw [ae_all_iff]
    intro p
    by_cases hp : (0 : ℝ) ≤ p.1 ∧ (p.1 : ℝ) < p.2 ∧ ∀ r ∈ Ioo (p.1 : ℝ) p.2, r ∉ S_pos
    · exact (hopen_avoid p.1 p.2 hp.1 hp.2.1 hp.2.2).mono fun _ hc _ _ _ => hc
    · exact Eventually.of_forall fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hp
  filter_upwards [hrat, N6_4.ae_miss_marks hk hw] with c hrat hmarks
  rw [Set.disjoint_left]
  rintro _ htr ⟨x, hxray, rfl⟩
  have hxreal : x ∈ c.realTrace := htr
  have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hxray
  set r := |x|
  have hrpos : 0 < r := abs_pos.2 hx0
  have hxr : s.sign * r = x := by
    cases s
    · have hxn : x < 0 := by simpa [Side.ray, Side.sign] using hxray
      simp [Side.sign, r, abs_of_neg hxn]
    · have hxp : 0 < x := by simpa [Side.ray, Side.sign] using hxray
      simp [Side.sign, r, abs_of_pos hxp]
  by_cases hrS : r ∈ S_pos
  · have hmem : ∃ m ∈ w.atSide s, |m.1| = r := by
      have := (Finset.mem_filter.1 hrS).1
      rw [List.mem_toFinset, List.mem_map] at this
      exact this
    obtain ⟨m, hm, hmr⟩ := hmem
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
    have hmx : m.1 = x := by
      cases s
      · have hle : m.1 ≤ 0 := by
          have h := hw.1.2.1 i
          change (w.left.get i).1 ≤ 0 at h
          rwa [show w.left.get i = m from hi] at h
        have hxn : x < 0 := by simpa [Side.ray, Side.sign] using hxray
        rw [abs_of_nonpos hle] at hmr
        rw [show r = -x from abs_of_neg hxn] at hmr; linarith
      · have hge' : 0 ≤ m.1 := by
          have h := hw.1.2.2.2 i
          change 0 ≤ (w.right.get i).1 at h
          rwa [show w.right.get i = m from hi] at h
        have hxp : 0 < x := by simpa [Side.ray, Side.sign] using hxray
        rw [abs_of_nonneg hge'] at hmr
        rw [show r = x from abs_of_pos hxp] at hmr; linarith
    have hxmark : x ∈ w.marks := by
      rw [← hmx]
      cases s
      · exact Or.inr (Or.inl ⟨i, by simpa [Word.xL, Word.atSide, Side.select] using congrArg Prod.fst hi⟩)
      · exact Or.inr (Or.inr ⟨i, by simpa [Word.xR, Word.atSide, Side.select] using congrArg Prod.fst hi⟩)
    exact hmarks x hxmark hx0 hxreal
  · have hopen_compl : IsOpen (Ioi (0 : ℝ) \ (S_pos : Set ℝ)) :=
      isOpen_Ioi.sdiff S_pos.finite_toSet.isClosed
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen_compl r ⟨hrpos, hrS⟩
    obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show max 0 (r - ε) < r by
      simp [max_lt_iff, hrpos]; linarith)
    obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show r < r + ε by linarith)
    have hq1_0 : (0 : ℝ) ≤ q1 := (le_max_left _ _).trans hq1a.le
    have hsub : ∀ t ∈ Ioo (q1 : ℝ) q2, t ∉ S_pos := fun t ht => by
      have hdist : dist t r < ε := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (0 : ℝ) (r - ε), ht.1], by linarith [ht.2]⟩
      exact (hball hdist).2
    have hd := hrat (q1, q2) hq1_0 (hq1b.trans hq2a) hsub
    exact Set.disjoint_left.1 hd hxreal ⟨r, ⟨hq1b, hq2a⟩, hxr⟩

/-- Almost every curve of `p.reference k` satisfies `p.isMiddle`. -/
theorem ae_isMiddle_reference {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) :
    ∀ᵐ c ∂p.reference k, p.isMiddle c := by
  have hw := Profile.protectedWord_legal hp hk.1
  have hwr := Profile.protectedWord_ready hp hk.1
  have hgood := N4_5I.C3a k (p.protectedWord k) hk hwr hw
  have havoid : ∀ s : Side, p.required s →
      ∀ᵐ c ∂p.reference k, Disjoint c.trace s.physicalRay := fun s hs =>
    ae_avoid_ray_of_cum_ge_avoid hk hw fun r hr => by
      rw [IGBlueprint.Profile.protectedWord, Profile.wordFor_cum hp k abs s hr, if_pos hs]
      linarith [abs_nonneg ((p.wall s).val r)]
  have hL : ∀ᵐ c ∂p.reference k, p.required .left → Disjoint c.trace Side.left.physicalRay := by
    by_cases h : p.required .left
    · exact (havoid .left h).mono fun _ hc _ => hc
    · exact Eventually.of_forall fun _ hc => absurd hc h
  have hR : ∀ᵐ c ∂p.reference k, p.required .right → Disjoint c.trace Side.right.physicalRay := by
    by_cases h : p.required .right
    · exact (havoid .right h).mono fun _ hc _ => hc
    · exact Eventually.of_forall fun _ hc => absurd hc h
  filter_upwards [hgood, hL, hR] with c hg hLc hRc
  refine ⟨⟨hg.2.1, hg.2.2.1, hg.2.2.2.1⟩, hg.1, hg.2.2.1, fun s hs => ?_⟩
  cases s
  · exact hLc hs
  · exact hRc hs

/-! ### 2. Full-ray side pocket and single-chart representation of `sideD`, `sideRatio` -/

/-- On a simple half-chord `c` missing `s.physicalRay`, the single pocket `q := incident c s.sign`
satisfies `N9_8.ispec c s.sign q` and has `q.base = s.physicalRay` (full open ray!). -/
theorem full_ray_pocket {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) :
    let q := incident c s.sign
    N9_8.ispec c s.sign q ∧ q.side = s ∧ q.base = s.physicalRay := by
  intro q
  have hnt : ∀ x ∈ s.ray, realPt x ∉ c.trace := fun x hx hmem =>
    Set.disjoint_left.1 hdisj hmem ⟨x, hx, rfl⟩
  have hsign_ray : s.sign ∈ s.ray := by show 0 < s.sign * s.sign; rw [Side.sign_sq]; exact one_pos
  obtain ⟨q₀, hq₀⟩ := N6_6Pocket.exists_ispec hs hc.1 hc.2.1 hc.2.2 (hnt s.sign hsign_ray)
  have hq : N9_8.ispec c s.sign q := Classical.epsilon_spec ⟨q₀, hq₀⟩
  have hqside : q.side = s :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hq) (by rw [Side.sign_sq]; exact one_pos)
  -- Show `A := {x ∈ s.ray | realPt x ∈ q.base}` is clopen in connected `s.ray` and contains `s.sign`!
  set A : Set ℝ := {x ∈ s.ray | realPt x ∈ q.base}
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hray_open : IsOpen s.ray := by
      cases s
      · exact isOpen_lt continuous_const (continuous_const.mul continuous_id)
      · exact isOpen_lt continuous_const (continuous_const.mul continuous_id)
    filter_upwards [hray_open.mem_nhds hx.1, N6_6.base_nhds hq.1 hx.2] with y hy1 hy2
    exact ⟨hy1, hy2⟩
  have hAclosed_in : closure A ∩ s.ray ⊆ A := by
    rintro x ⟨hxcl, hxray⟩
    refine ⟨hxray, ?_⟩
    have hcl_dom : realPt x ∈ closure (onSphere q.dom) := by
      have h1 : realPt x ∈ closure (realPt '' A) :=
        image_closure_subset_closure_image N6_6.isEmbedding_realPt.continuous ⟨x, hxcl, rfl⟩
      have h2 : realPt '' A ⊆ closure (onSphere q.dom) := by
        rintro _ ⟨y, hyA, rfl⟩
        exact N6_6Region.base_closure hq.1 hyA.2
      exact (closure_minimal h2 isClosed_closure) h1
    obtain ⟨t, ht, hqt⟩ := N6_6Pocket.exists_base hq.1 (hnt x hxray) hcl_dom
    exact ⟨realPt t, ⟨t, ht, rfl⟩, hqt⟩
  have hray_conn : IsPreconnected s.ray := by
    cases s
    · have : Side.left.ray = Iio 0 := by ext x; simp [Side.ray, Side.sign]
      rw [this]; exact isPreconnected_Iio
    · have : Side.right.ray = Ioi 0 := by ext x; simp [Side.ray, Side.sign]
      rw [this]; exact isPreconnected_Ioi
  have hAsign : s.sign ∈ A := ⟨hsign_ray, hq.2.1⟩
  have hAeq : A = s.ray := by
    refine Subset.antisymm (fun _ hx => hx.1) fun x hx => ?_
    -- Split `s.ray` into open `A` and open `s.ray \ closure A`? Better: `IsPreconnected`!
    by_contra hxA
    have hBopen : IsOpen (s.ray \ closure A) := by
      have hray_open : IsOpen s.ray :=
        isOpen_lt continuous_const (continuous_const.mul continuous_id)
      exact hray_open.sdiff isClosed_closure
    have hcov : s.ray ⊆ A ∪ (s.ray \ closure A) := fun y hy => by
      by_cases hcl : y ∈ closure A
      · exact Or.inl (hAclosed_in ⟨hcl, hy⟩)
      · exact Or.inr ⟨hy, hcl⟩
    have hne1 : (s.ray ∩ A).Nonempty := ⟨s.sign, hsign_ray, hAsign⟩
    have hne2 : (s.ray ∩ (s.ray \ closure A)).Nonempty :=
      ⟨x, hx, hx, fun hcl => hxA (hAclosed_in ⟨hcl, hx⟩)⟩
    obtain ⟨y, _, hyA, -, hyNotCl⟩ := hray_conn A (s.ray \ closure A) hAopen hBopen hcov hne1 hne2
    exact hyNotCl (subset_closure hyA)
  have hbase : q.base = s.physicalRay := by
    refine Subset.antisymm (hqside ▸ hq.1.2.2.2.2.2.1) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hAeq ▸ hx).2
  exact ⟨hq, hqside, hbase⟩

/-- Along a full-ray side pocket `q := incident c s.sign`, for EVERY `x ∈ s.ray`,
`incident c x` has `realInv` equal to a positive scalar multiple of `q.realInv`! -/
theorem incident_realInv_scale {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) {x : ℝ} (hx : x ∈ s.ray) :
    let q := incident c s.sign
    let p := incident c x
    0 < s.sign * q.realInv x ∧
    (∀ y ∈ s.ray, p.realInv y = (s.sign * q.realInv x)⁻¹ * q.realInv y) := by
  intro q p
  obtain ⟨hq, hqside, hqbase⟩ := full_ray_pocket hs hc hdisj
  have hxb : realPt x ∈ q.base := hqbase ▸ ⟨x, hx, rfl⟩
  obtain ⟨_, ⟨t, ht, rfl⟩, hqt⟩ := hxb
  have htreal : q.realInv x = t := N6_6.realInv_of_chart hq.1 hqt
  have hst_pos : 0 < s.sign * q.realInv x := by rw [htreal, ← hqside]; exact ht
  set lam : ℝ := s.sign * q.realInv x
  obtain ⟨q', hq'⟩ := N6_6Pocket.ispec_of_chart hq.1 ht hqt
  have hp : N9_8.ispec c x p := Classical.epsilon_spec ⟨q', hq'⟩
  have hnt : ∀ w ∈ s.ray, realPt w ∉ c.trace := fun w hw hmem =>
    Set.disjoint_left.1 hdisj hmem ⟨w, hw, rfl⟩
  have hchart_eq : ∀ u ∈ s.ray, p.chart (realPt u) = q.chart (realPt (lam * u)) := by
    intro u hu
    have hdom_eq : p.dom = q.dom := by
      -- Since `x ∈ s.ray` and `s.sign ∈ s.ray`, the open segment between `x` and `s.sign` lies in `s.ray`
      -- and is disjoint from `c.trace`, so points in `H` close to the segment connect `p.dom` and `q.dom`!
      set a := min x s.sign
      set b := max x s.sign
      have hseg : Icc a b ⊆ s.ray := by
        intro w hw
        cases s
        · have hx' : x < 0 := by simpa [Side.ray, Side.sign] using hx
          show 0 < (-1) * w
          have hbm : b < 0 := max_lt hx' (by norm_num : (-1 : ℝ) < 0)
          linarith [hw.2]
        · have hx' : 0 < x := by simpa [Side.ray, Side.sign] using hx
          show 0 < 1 * w
          have ham : 0 < a := lt_min hx' one_pos
          linarith [hw.1]
      have hcomp_disj : Disjoint ((fun w : ℝ => (w : ℂ)) '' Icc a b) c.finiteTrace := by
        rw [Set.disjoint_left]
        rintro _ ⟨w, hw, rfl⟩ hmem
        exact hnt w (hseg hw) hmem
      have hKcomp : IsCompact ((fun w : ℝ => (w : ℂ)) '' Icc a b) :=
        isCompact_Icc.image Complex.continuous_ofReal
      have hcl_tr : IsClosed c.finiteTrace := (N9_8.isClosed_trace c).preimage OnePoint.continuous_coe
      -- Every `w ∈ [a, b]` has a ball disjoint from `c.finiteTrace`; by compactness there is a uniform `ε > 0`!
      obtain ⟨ε, hε, htube⟩ : ∃ ε : ℝ, 0 < ε ∧
          ∀ w ∈ Icc a b, Metric.ball (w : ℂ) ε ⊆ c.finiteTraceᶜ := by
        have hcov : ∀ w ∈ Icc a b, ∃ r > 0, Metric.ball (w : ℂ) (2 * r) ⊆ c.finiteTraceᶜ := fun w hw => by
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl_tr.isOpen_compl (w : ℂ)
            (fun hm => Set.disjoint_left.1 hcomp_disj (mem_image_of_mem _ hw) hm)
          exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀ r (two_ne_zero : (2 : ℝ) ≠ 0)] using hball⟩
        choose rf hrf hball using fun w : Icc a b => hcov w.1 w.2
        have hsub : (fun w : ℝ => (w : ℂ)) '' Icc a b ⊆ ⋃ w : Icc a b, Metric.ball (w.1 : ℂ) (rf w) := by
          rintro _ ⟨w, hw, rfl⟩; exact mem_iUnion.2 ⟨⟨w, hw⟩, Metric.mem_ball_self (hrf ⟨w, hw⟩)⟩
        obtain ⟨F, hFcov⟩ := hKcomp.elim_finite_subcover (fun w : Icc a b => Metric.ball (w.1 : ℂ) (rf w))
          (fun _ => Metric.isOpen_ball) hsub
        have hFne : F.Nonempty := by
          obtain ⟨w, hwF, _⟩ := mem_iUnion₂.1 (hFcov ⟨x, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩)
          exact ⟨w, hwF⟩
        set ε := F.inf' hFne rf
        have hε : 0 < ε := (Finset.lt_inf'_iff hFne).2 fun w _ => hrf w
        refine ⟨ε, hε, fun w hw z hz => ?_⟩
        obtain ⟨w₀, hw₀F, hw₀b⟩ := mem_iUnion₂.1 (hFcov ⟨w, hw, rfl⟩)
        have hεle : ε ≤ rf w₀ := Finset.inf'_le rf hw₀F
        have hdist : dist z (w₀.1 : ℂ) < 2 * rf w₀ :=
          (dist_triangle z (w : ℂ) (w₀.1 : ℂ)).trans_lt (by linarith [Metric.mem_ball.1 hz, Metric.mem_ball.1 hw₀b])
        exact hball w₀ hdist
      -- Convex open tube `T := {z ∈ H | z.re ∈ Ioo (a - ε/2) (b + ε/2) ∧ z.im < ε/2}` is inside `H \ c.finiteTrace`!
      set T : Set ℂ := {z : ℂ | 0 < z.im ∧ z.im < ε / 2 ∧ a - ε / 2 < z.re ∧ z.re < b + ε / 2}
      have hTconv : Convex ℝ T := by
        have h1 : Convex ℝ {z : ℂ | 0 < z.im} := convex_halfSpace_im_gt 0
        have h2 : Convex ℝ {z : ℂ | z.im < ε / 2} := convex_halfSpace_im_lt (ε / 2)
        have h3 : Convex ℝ {z : ℂ | a - ε / 2 < z.re} := convex_halfSpace_re_gt (a - ε / 2)
        have h4 : Convex ℝ {z : ℂ | z.re < b + ε / 2} := convex_halfSpace_re_lt (b + ε / 2)
        have heq : T = {z | 0 < z.im} ∩ ({z | z.im < ε / 2} ∩ ({z | a - ε / 2 < z.re} ∩ {z | z.re < b + ε / 2})) := by
          ext z; simp [T, and_assoc]
        rw [heq]; exact h1.inter (h2.inter (h3.inter h4))
      have hTA : T ⊆ IGBlueprint.H \ c.finiteTrace := fun z hz => by
        refine ⟨hz.1, ?_⟩
        set w := max a (min b z.re)
        have hwI : w ∈ Icc a b := ⟨le_max_left _ _, max_le (min_le_max) (min_le_left _ _)⟩
        have hre : |z.re - w| < ε / 2 := by
          rw [abs_lt]; simp only [w]
          rcases le_total z.re a with hza | hza
          · have hmin : min b z.re = z.re := min_eq_right (hza.trans min_le_max)
            rw [hmin, max_eq_left hza]; exact ⟨by linarith [hz.2.2.1], by linarith⟩
          · rcases le_total z.re b with hzb | hzb
            · rw [min_eq_right hzb, max_eq_right hza]; exact ⟨by linarith, by linarith⟩
            · rw [min_eq_left hzb, max_eq_right min_le_max]; exact ⟨by linarith, by linarith [hz.2.2.2]⟩
        have hdist : dist z (w : ℂ) < ε := by
          rw [Complex.dist_eq]
          calc ‖z - (w : ℂ)‖ ≤ |(z - (w : ℂ)).re| + |(z - (w : ℂ)).im| := Complex.norm_le_abs_re_add_abs_im _
            _ = |z.re - w| + |z.im| := by simp
            _ < ε / 2 + ε / 2 := by rw [abs_of_pos hz.1]; linarith [hz.2.1]
            _ = ε := by ring
        exact htube w hwI hdist
      obtain ⟨z₁, hz₁dom, hz₁b⟩ := N6_6.exists_dom_near hp (half_pos hε)
      obtain ⟨z₂, hz₂dom, hz₂b⟩ := N6_6.exists_dom_near hq (half_pos hε)
      have hz₁T : z₁ ∈ T := by
        have h1 := (N9_8.dom_subset hp.1 hz₁dom).1
        have hd := Metric.mem_ball.1 hz₁b
        rw [Complex.dist_eq] at hd
        have hre := (Complex.abs_re_le_norm (z₁ - (x : ℂ))).trans_lt hd
        have him := (Complex.abs_im_le_norm (z₁ - (x : ℂ))).trans_lt hd
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hre him
        rw [abs_of_pos h1] at him
        have hre' := abs_lt.1 hre
        exact ⟨h1, him, by linarith [min_le_left x s.sign], by linarith [le_max_left x s.sign]⟩
      have hz₂T : z₂ ∈ T := by
        have h1 := (N9_8.dom_subset hq.1 hz₂dom).1
        have hd := Metric.mem_ball.1 hz₂b
        rw [Complex.dist_eq] at hd
        have hre := (Complex.abs_re_le_norm (z₂ - (s.sign : ℂ))).trans_lt hd
        have him := (Complex.abs_im_le_norm (z₂ - (s.sign : ℂ))).trans_lt hd
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hre him
        rw [abs_of_pos h1] at him
        have hre' := abs_lt.1 hre
        exact ⟨h1, him, by linarith [min_le_right x s.sign], by linarith [le_max_right x s.sign]⟩
      obtain ⟨w₁, -, hw₁⟩ := hp.1.2.2.2.1
      obtain ⟨w₂, -, hw₂⟩ := hq.1.2.2.2.1
      have hsub := hTconv.isPreconnected.subset_connectedComponentIn hz₁T hTA
      have hcc : connectedComponentIn (IGBlueprint.H \ c.finiteTrace) z₂ =
          connectedComponentIn (IGBlueprint.H \ c.finiteTrace) z₁ :=
        (connectedComponentIn_eq (hsub hz₂T)).symm
      apply TopologicalSpace.Opens.ext
      show points p.dom = points q.dom
      have h1 : points p.dom = connectedComponentIn (IGBlueprint.H \ c.finiteTrace) z₁ := by
        rw [hw₁] at hz₁dom ⊢; exact connectedComponentIn_eq hz₁dom
      have h2 : points q.dom = connectedComponentIn (IGBlueprint.H \ c.finiteTrace) z₂ := by
        rw [hw₂] at hz₂dom ⊢; exact connectedComponentIn_eq hz₂dom
      rw [h1, h2, hcc]
    have hpside : p.side = s := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) hx
    have hpc := hp.1.2.2.2.2.1
    have hqc := hq.1.2.2.2.2.1
    rw [← hdom_eq] at hqc
    have hq'c := N15_6P.stripChart_cut hqc hst_pos
    have heqOn : EqOn p.chart (N15_6P.cut q.chart lam) (closure half) := by
      refine N6_6.eqOn_of_signs (σ := s.sign) (T := c.trace) (Side.sign_sq s)
        hpc.1.1 hq'c.1.1 hq'c.2
        (fun w hw => by obtain ⟨z, -, rfl⟩ := hw; exact OnePoint.coe_ne_infty z)
        ?_ ?_ ?_ ?_ ?_ ?_
      · intro r hr h
        exact Set.disjoint_left.1 hp.1.2.2.2.2.2.2.1 ⟨realPt r, hpside ▸ N9_8.mem_physicalRay.2 hr, rfl⟩ h
      · intro r hr
        have hm : realPt r ∈ p.side.opp.physicalRay :=
          hpside ▸ N9_8.mem_physicalRay.2 (by rw [Side.opp_sign]; linarith)
        have : p.chart (realPt r) ∈ bank p.chart p.side.opp := ⟨_, hm, rfl⟩
        rw [hp.1.2.2.2.2.2.2.2.1] at this
        exact N9_8.openTrace_part_subset c _ _ this
      · intro r hr h
        have hmem : N15_6P.cut q.chart lam (realPt r) ∈ q.base := by
          dsimp only [Pocket.base, bank]; rw [← N15_6P.image_cut hst_pos]
          exact ⟨realPt r, hqside ▸ N9_8.mem_physicalRay.2 hr, rfl⟩
        exact Set.disjoint_left.1 hq.1.2.2.2.2.2.2.1 hmem h
      · intro r hr
        have hmem : N15_6P.cut q.chart lam (realPt r) ∈ bank q.chart q.side.opp := by
          dsimp only [bank]; rw [← N15_6P.image_cut hst_pos]
          exact ⟨realPt r, hqside ▸ N9_8.mem_physicalRay.2 (by rw [Side.opp_sign]; linarith), rfl⟩
        rw [hq.1.2.2.2.2.2.2.2.1] at hmem
        exact N9_8.openTrace_part_subset c _ _ hmem
      · rw [hq'c.1.2.1]; exact N9_8.run_mem_trace c _
      · rw [← hpside, hp.2.2.1, hpside, N15_6P.cut_eq (N9_8.realPt_mem_closure_half _),
          N61_1.dilation_realPt, show lam * s.sign = t by
            simp only [lam, htreal]; rw [mul_comm, ← mul_assoc, Side.sign_sq, one_mul]]
        exact hqt.symm
    have h1 := heqOn (N9_8.realPt_mem_closure_half u)
    rw [h1, N15_6P.cut_eq (N9_8.realPt_mem_closure_half u), N61_1.dilation_realPt]
  refine ⟨hst_pos, fun y hy => ?_⟩
  have hyb : realPt y ∈ q.base := hqbase ▸ ⟨y, hy, rfl⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hqu⟩ := hyb
  have hqinv : q.realInv y = u := N6_6.realInv_of_chart hq.1 hqu
  have hu' : lam⁻¹ * u ∈ s.ray := by
    show 0 < s.sign * (lam⁻¹ * u)
    rw [mul_left_comm]
    exact mul_pos (inv_pos.2 hst_pos) (hqside ▸ hu)
  have hpu : p.chart (realPt (lam⁻¹ * u)) = realPt y := by
    rw [hchart_eq (lam⁻¹ * u) hu', mul_inv_cancel_left₀ hst_pos.ne', hqu]
  rw [hqinv, N6_6.realInv_of_chart hp.1 hpu]

/-- Reading `sideD c x` off the single full-ray pocket `q := incident c s.sign`. -/
theorem sideD_eq_single {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) {x : ℝ} (hx : x ∈ s.ray) :
    let q := incident c s.sign
    sideD c x = |x * deriv q.realInv x / q.realInv x| := by
  intro q
  obtain ⟨hpos, hscale⟩ := incident_realInv_scale hs hc hdisj hx
  set lam := s.sign * q.realInv x
  have hray_open : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hev : (incident c x).realInv =ᶠ[𝓝 x] fun y => lam⁻¹ * q.realInv y := by
    filter_upwards [hray_open.mem_nhds hx] with y hy
    exact hscale y hy
  have hderiv : deriv (incident c x).realInv x = lam⁻¹ * deriv q.realInv x := by
    rw [hev.deriv_eq, deriv_const_mul_field]
  have hval : (incident c x).realInv x = lam⁻¹ * q.realInv x := hscale x hx
  dsimp only [sideD]
  rw [hderiv, hval]
  congr 1
  field_simp [hpos.ne']

/-- Reading `sideRatio c x y` off the single full-ray pocket `q := incident c s.sign`. -/
theorem sideRatio_eq_single {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) :
    let q := incident c s.sign
    sideRatio c x y = |q.realInv x / q.realInv y| := by
  intro q
  obtain ⟨hpos, hscale⟩ := incident_realInv_scale hs hc hdisj hy
  set lam := s.sign * q.realInv y
  dsimp only [sideRatio]
  rw [hscale x hx, hscale y hy, mul_div_mul_left _ _ (inv_ne_zero hpos.ne')]

/-- Along a full-ray side pocket `q := incident c s.sign`, `t ↦ s.sign * q.realInv (s.sign * t)`
is strictly increasing and positive on `(0, ∞)` with positive derivative everywhere! -/
theorem full_ray_realInv_props {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) :
    let q := incident c s.sign
    let H : ℝ → ℝ := fun t => s.sign * q.realInv (s.sign * t)
    (∀ t > 0, 0 < H t) ∧ StrictMonoOn H (Ioi 0) ∧
    (∀ t > 0, ∃ d > 0, HasDerivAt q.realInv d (s.sign * t)) := by
  intro q H
  obtain ⟨hq, hqside, hqbase⟩ := full_ray_pocket hs hc hdisj
  have hray : ∀ t : ℝ, 0 < t → s.sign * t ∈ s.ray := fun t ht => by
    show 0 < s.sign * (s.sign * t); rw [← mul_assoc, Side.sign_sq, one_mul]; exact ht
  have hHpos : ∀ t > 0, 0 < H t := fun t ht => by
    have hxb : realPt (s.sign * t) ∈ q.base := hqbase ▸ ⟨s.sign * t, hray t ht, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hqu⟩ := hxb
    have hu' : u ∈ s.ray := hqside ▸ hu
    show 0 < s.sign * q.realInv (s.sign * t)
    rw [N6_6.realInv_of_chart hq.1 hqu]
    exact hu'
  have hderiv : ∀ t > 0, ∃ d > 0, HasDerivAt q.realInv d (s.sign * t) := fun t ht => by
    have hxb : realPt (s.sign * t) ∈ q.base := hqbase ▸ ⟨s.sign * t, hray t ht, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hqu⟩ := hxb
    obtain ⟨d, hd, -, hi⟩ := N6_6.realDerivatives hq.1 hu hqu
    exact ⟨d⁻¹, inv_pos.2 hd, hi⟩
  have hHderiv : ∀ t ∈ Ioi (0 : ℝ), ∃ d > 0, HasDerivAt H d t := fun t ht => by
    obtain ⟨d, hd, hqd⟩ := hderiv t ht
    have h1 : HasDerivAt (fun r : ℝ => s.sign * r) s.sign t := by
      simpa using (hasDerivAt_id t).const_mul s.sign
    have h2 : HasDerivAt (fun r : ℝ => q.realInv (s.sign * r)) (d * s.sign) t :=
      hqd.comp t h1
    have h3 : HasDerivAt H (s.sign * (d * s.sign)) t := h2.const_mul s.sign
    have h3' : s.sign * (d * s.sign) = d := by
      rw [mul_comm d s.sign, ← mul_assoc, Side.sign_sq, one_mul]
    rw [h3'] at h3
    exact ⟨d, hd, h3⟩
  have hmono : StrictMonoOn H (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun t ht => let ⟨_, _, hd⟩ := hHderiv t ht; hd.continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ioi] at ht
        obtain ⟨d, hd, hHd⟩ := hHderiv t ht
        rwa [hHd.deriv])
  exact ⟨hHpos, hmono, hderiv⟩

theorem sideD_pos_of_avoid {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) {x : ℝ} (hx : x ∈ s.ray) :
    0 < sideD c x := by
  rw [sideD_eq_single hs hc hdisj hx]
  obtain ⟨hHpos, -, hderiv⟩ := full_ray_realInv_props hs hc hdisj
  have htpos : 0 < s.sign * x := hx
  have hxt : s.sign * (s.sign * x) = x := by rw [← mul_assoc, Side.sign_sq, one_mul]
  obtain ⟨d, hd, hqd⟩ := hderiv (s.sign * x) htpos
  rw [hxt] at hqd
  have hx0 : x ≠ 0 := by rintro rfl; simp at htpos
  have hq0 : (incident c s.sign).realInv x ≠ 0 := by
    have h := hHpos (s.sign * x) htpos
    dsimp only at h
    rw [hxt] at h
    intro h0; rw [h0, mul_zero] at h; exact lt_irrefl 0 h
  rw [hqd.deriv, abs_pos]
  exact div_ne_zero (mul_ne_zero hx0 hd.ne') hq0

theorem sideRatio_mem_Ioo_of_avoid {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray)
    (hxy : |x| < |y|) :
    0 < sideRatio c x y ∧ sideRatio c x y < 1 := by
  rw [sideRatio_eq_single hs hc hdisj hx hy]
  obtain ⟨hHpos, hHmono, -⟩ := full_ray_realInv_props hs hc hdisj
  have htx : 0 < s.sign * x := hx
  have hty : 0 < s.sign * y := hy
  have habsx : |x| = s.sign * x := by
    rw [← abs_of_pos htx, abs_mul, Side.abs_sign, one_mul]
  have habsy : |y| = s.sign * y := by
    rw [← abs_of_pos hty, abs_mul, Side.abs_sign, one_mul]
  have hxt : s.sign * (s.sign * x) = x := by rw [← mul_assoc, Side.sign_sq, one_mul]
  have hyt : s.sign * (s.sign * y) = y := by rw [← mul_assoc, Side.sign_sq, one_mul]
  set Hx := s.sign * (incident c s.sign).realInv x
  set Hy := s.sign * (incident c s.sign).realInv y
  have hHx : 0 < Hx := by simpa only [Hx, hxt] using hHpos (s.sign * x) htx
  have hHy : 0 < Hy := by simpa only [Hy, hyt] using hHpos (s.sign * y) hty
  have hlt : Hx < Hy := by
    have := hHmono htx hty (by linarith)
    simpa only [Hx, Hy, hxt, hyt] using this
  have hrat : |(incident c s.sign).realInv x / (incident c s.sign).realInv y| = Hx / Hy := by
    have heq : Hx / Hy = (incident c s.sign).realInv x / (incident c s.sign).realInv y := by
      simp only [Hx, Hy]; rw [mul_div_mul_left _ _ (N6_6Pocket.sign_ne_zero s)]
    rw [← heq, abs_of_pos (div_pos hHx hHy)]
  rw [hrat]
  exact ⟨div_pos hHx hHy, (div_lt_one hHy).2 hlt⟩

theorem factor_pos_of_isMiddle {k : ℝ} {p : Profile} (hp : p.valid) {c : Curve}
    (hc : p.isMiddle c) (s : Side) : 0 < p.factor k s c := by
  unfold Profile.factor
  split_ifs with hs
  · have hdisj := hc.2.2.2 s hs
    have hray : ∀ i : (p.wall s).Idx, s.sign * (p.wall s).pos i ∈ s.ray := fun i => by
      show 0 < s.sign * (s.sign * (p.wall s).pos i)
      rw [← mul_assoc, Side.sign_sq, one_mul]; exact (hp.1 s).2 i
    refine mul_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
        (sideD_pos_of_avoid hc.2.1 hc.1 hdisj (hray i)) _)
      (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_)
    split_ifs with hij
    · have habs : |s.sign * (p.wall s).pos i| < |s.sign * (p.wall s).pos j| := by
        rw [abs_mul, abs_mul, Side.abs_sign, one_mul, one_mul,
          abs_of_pos ((hp.1 s).2 i), abs_of_pos ((hp.1 s).2 j)]
        exact (hp.1 s).1 hij
      have hsr := sideRatio_mem_Ioo_of_avoid hc.2.1 hc.1 hdisj (hray i) (hray j) habs
      exact Real.rpow_pos_of_pos (by linarith [hsr.2]) _
    · exact one_pos
  · exact one_pos

theorem density_pos_of_isMiddle {k : ℝ} {p : Profile} (hp : p.valid) {c : Curve}
    (hc : p.isMiddle c) : 0 < p.density k c :=
  mul_pos (factor_pos_of_isMiddle hp hc .left) (factor_pos_of_isMiddle hp hc .right)

theorem ae_isMiddle_and_density_pos {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) :
    ∀ᵐ c ∂p.reference k, p.isMiddle c ∧ 0 < p.density k c :=
  (ae_isMiddle_reference hk hp).mono fun _ hc => ⟨hc, density_pos_of_isMiddle hp hc⟩

/-- Measurable real-axis evaluation of `wallChartAt s x c` at `u : ℝ`. -/
def atRealMeas (s : Side) (x u : ℝ) (c : Curve) : ℝ :=
  (value (N5_3.wallChartAt s x c (N3_2.wallPt u))).re

theorem measurable_atRealMeas (s : Side) (x u : ℝ) : Measurable (atRealMeas s x u) := by
  have hm1 : Measurable fun c : Curve => N5_3.wallChartAt s x c (N3_2.wallPt u) :=
    (ContinuousMap.measurable_eval (N3_2.wallPt u)).comp (N5_3.measurable_wallChartAt s x)
  have hval : Measurable (fun z : Sph => (value z).re) := by
    have hcont : ContinuousOn (fun z : Sph => (value z).re) ({pole}ᶜ) :=
      Complex.continuous_re.comp_continuousOn (fun z hz => (N4_5.continuousAt_value hz).continuousWithinAt)
    have hopen : IsOpen ({pole}ᶜ : Set Sph) := isClosed_singleton.isOpen_compl
    have heq : (fun z : Sph => (value z).re) = fun z => if z ∈ ({pole}ᶜ : Set Sph) then (value z).re else 0 := by
      funext z; by_cases h : z = pole
      · simp [h, value, pole]
      · simp [Set.mem_compl_iff, Set.mem_singleton_iff, h]
    rw [heq]
    refine measurable_of_isOpen fun t ht => ?_
    have hpre : (fun z : Sph => if z ∈ ({pole}ᶜ : Set Sph) then (value z).re else 0) ⁻¹' t =
        (({pole}ᶜ : Set Sph) ∩ (fun z : Sph => (value z).re) ⁻¹' t) ∪
          (if (0 : ℝ) ∈ t then {pole} else ∅) := by
      ext z; by_cases hz : z = pole <;> by_cases h0 : (0 : ℝ) ∈ t <;> simp [hz, h0]
    rw [hpre]
    refine (hcont.isOpen_inter_preimage hopen ht).measurableSet.union ?_
    split_ifs
    · exact measurableSet_singleton pole
    · exact MeasurableSet.empty
  exact hval.comp hm1

theorem atRealMeas_eq_atReal {c : Curve} {s : Side} {x u : ℝ} {p : Pocket}
    (hx : x ∈ s.ray) (hp : N9_8.ispec c x p) :
    atRealMeas s x u c = p.atReal u := by
  unfold atRealMeas Pocket.atReal
  have h := N5_3.wallChartAt_spec hx hp (N3_2.wallPt u).2
  rw [N3_2.fill_at _ (N3_2.wallPt u).2] at h
  rw [h]; rfl

/-- Measurable surrogate for `sideD c x` via difference quotients of `atRealMeas`. -/
def sideDMeas (s : Side) (x : ℝ) (c : Curve) : ℝ :=
  |x / limUnder atTop (fun n : ℕ => ((n : ℝ) + 1) * (atRealMeas s x (s.sign + ((n : ℝ) + 1)⁻¹) c - x))|

theorem measurable_sideDMeas (s : Side) (x : ℝ) : Measurable (sideDMeas s x) := by
  unfold sideDMeas
  have hlim : Measurable fun c : Curve =>
      limUnder atTop (fun n : ℕ => ((n : ℝ) + 1) * (atRealMeas s x (s.sign + ((n : ℝ) + 1)⁻¹) c - x)) :=
    (StronglyMeasurable.limUnder (E := ℝ) fun n =>
      (measurable_const.mul ((measurable_atRealMeas s x _).sub measurable_const)).stronglyMeasurable).measurable
  exact (measurable_const.div hlim).abs

theorem sideDMeas_eq {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) {x : ℝ} (hx : x ∈ s.ray) :
    sideDMeas s x c = sideD c x := by
  have hnt : realPt x ∉ c.trace := fun hmem => Set.disjoint_left.1 hdisj hmem ⟨x, hx, rfl⟩
  obtain ⟨p₀, hp₀⟩ := N6_6Pocket.exists_ispec hs hc.1 hc.2.1 hc.2.2 hnt
  have hp : N9_8.ispec c x (incident c x) := Classical.epsilon_spec ⟨p₀, hp₀⟩
  set p := incident c x
  have hpside : p.side = s := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) hx
  have hsign_ray : s.sign ∈ p.side.ray := by
    rw [hpside]; show 0 < s.sign * s.sign; rw [Side.sign_sq]; exact one_pos
  have hpchart : p.chart (realPt s.sign) = realPt x := by rw [← hpside]; exact hp.2.2.1
  obtain ⟨d, hdpos, hda, hdi⟩ := N6_6.realDerivatives hp.1 hsign_ray hpchart
  have hpa : p.atReal s.sign = x := by unfold Pocket.atReal; rw [hpchart]; rfl
  have hslope : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p.atReal (s.sign + ((n : ℝ) + 1)⁻¹) - x))
      atTop (𝓝 d) := by
    have h1 := hasDerivAt_iff_tendsto_slope.1 hda
    have hseq : Tendsto (fun n : ℕ => s.sign + ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] s.sign) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n => by simp [ne_of_gt (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)])
      simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine (h1.comp hseq).congr fun n => ?_
    have hne : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left, hpa, div_eq_mul_inv, inv_inv,
      mul_comm]
  have hlim_eq : limUnder atTop (fun n : ℕ => ((n : ℝ) + 1) *
      (atRealMeas s x (s.sign + ((n : ℝ) + 1)⁻¹) c - x)) = d := by
    have hcongr : (fun n : ℕ => ((n : ℝ) + 1) * (atRealMeas s x (s.sign + ((n : ℝ) + 1)⁻¹) c - x)) =
        fun n : ℕ => ((n : ℝ) + 1) * (p.atReal (s.sign + ((n : ℝ) + 1)⁻¹) - x) :=
      funext fun n => by rw [atRealMeas_eq_atReal hx hp]
    rw [hcongr]
    exact hslope.limUnder_eq
  dsimp only [sideDMeas, sideD]
  rw [hlim_eq]
  change |x / d| = |x * deriv p.realInv x / p.realInv x|
  rw [hdi.deriv, N6_6.realInv_at hp, hpside]
  rw [div_eq_mul_inv, abs_div, Side.abs_sign, div_one, abs_mul]

/-- Measurable surrogate for `sideRatio c x y` via countable rational supremum over `atRealMeas`. -/
def sideRatioMeas (s : Side) (x y : ℝ) (c : Curve) : ℝ :=
  (⨆ q : ℚ, if 0 < (q : ℝ) ∧ s.sign * atRealMeas s y (s.sign * (q : ℝ)) c ≤ s.sign * x
    then ENNReal.ofReal (q : ℝ) else 0).toReal

theorem measurable_sideRatioMeas (s : Side) (x y : ℝ) : Measurable (sideRatioMeas s x y) := by
  unfold sideRatioMeas
  refine ENNReal.measurable_toReal.comp (Measurable.iSup fun q => ?_)
  have hcond : MeasurableSet {c : Curve | 0 < (q : ℝ) ∧ s.sign * atRealMeas s y (s.sign * (q : ℝ)) c ≤ s.sign * x} :=
    (MeasurableSet.const (0 < (q : ℝ))).inter
      (measurableSet_le (measurable_const.mul (measurable_atRealMeas s y _)) measurable_const)
  exact Measurable.ite hcond measurable_const measurable_const

theorem sideRatioMeas_eq {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) :
    sideRatioMeas s x y c = sideRatio c x y := by
  have hnt : realPt y ∉ c.trace := fun hmem => Set.disjoint_left.1 hdisj hmem ⟨y, hy, rfl⟩
  obtain ⟨p₀, hp₀⟩ := N6_6Pocket.exists_ispec hs hc.1 hc.2.1 hc.2.2 hnt
  have hp : N9_8.ispec c y (incident c y) := Classical.epsilon_spec ⟨p₀, hp₀⟩
  set p := incident c y
  have hpside : p.side = s := N6_6.side_eq_of_sign (N6_6.ispec_sign hp) hy
  obtain ⟨hscale_pos, hscale⟩ := incident_realInv_scale hs hc hdisj hy
  obtain ⟨hHpos, hHmono, -⟩ := full_ray_realInv_props hs hc hdisj
  have hpx_pos : 0 < s.sign * p.realInv x := by
    rw [hscale x hx]
    have htx : 0 < s.sign * x := hx
    have hxt : s.sign * (s.sign * x) = x := by rw [← mul_assoc, Side.sign_sq, one_mul]
    have h1 := hHpos (s.sign * x) htx
    dsimp only at h1
    rw [hxt] at h1
    rw [mul_left_comm]
    exact mul_pos (inv_pos.2 hscale_pos) h1
  set r₀ : ℝ := s.sign * p.realInv x
  have hiff : ∀ t : ℝ, 0 < t → (s.sign * p.atReal (s.sign * t) ≤ s.sign * x ↔ t ≤ r₀) := by
    intro t ht
    have ht_ray : s.sign * t ∈ s.ray := by
      show 0 < s.sign * (s.sign * t); rw [← mul_assoc, Side.sign_sq, one_mul]; exact ht
    have ht_pray : s.sign * t ∈ p.side.ray := hpside.symm ▸ ht_ray
    have hpb : p.chart (realPt (s.sign * t)) ∈ p.base :=
      ⟨realPt (s.sign * t), ⟨s.sign * t, ht_pray, rfl⟩, rfl⟩
    obtain ⟨z, hzray, hzchart⟩ := hp.1.2.2.2.2.2.1 hpb |> fun hm => by
      rw [hpside] at hm; exact hm
    have hat : p.atReal (s.sign * t) = z := by
      unfold Pocket.atReal; rw [← hzchart]; rfl
    have hpinv : p.realInv z = s.sign * t := N6_6.realInv_of_chart hp.1 hzchart.symm
    have hz_pos : 0 < s.sign * z := hzray
    have hzt : s.sign * (s.sign * z) = z := by rw [← mul_assoc, Side.sign_sq, one_mul]
    have hxt : s.sign * (s.sign * x) = x := by rw [← mul_assoc, Side.sign_sq, one_mul]
    have hmono_p : ∀ a b : ℝ, 0 < a → 0 < b →
        (a ≤ b ↔ s.sign * p.realInv (s.sign * a) ≤ s.sign * p.realInv (s.sign * b)) := by
      intro a b ha hb
      have har : s.sign * a ∈ s.ray := by show 0 < s.sign * (s.sign * a); rw [← mul_assoc, Side.sign_sq, one_mul]; exact ha
      have hbr : s.sign * b ∈ s.ray := by show 0 < s.sign * (s.sign * b); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hb
      rw [hscale _ har, hscale _ hbr, mul_left_comm s.sign, mul_left_comm s.sign,
        mul_le_mul_iff_right₀ (inv_pos.2 hscale_pos)]
      exact (hHmono.le_iff_le ha hb).symm
    rw [hat, hmono_p (s.sign * z) (s.sign * x) hz_pos hx, hzt, hxt, hpinv,
      ← mul_assoc, Side.sign_sq, one_mul]
  have hsup_le : (⨆ q : ℚ, if 0 < (q : ℝ) ∧ s.sign * atRealMeas s y (s.sign * (q : ℝ)) c ≤ s.sign * x
      then ENNReal.ofReal (q : ℝ) else 0) ≤ ENNReal.ofReal r₀ := by
    refine iSup_le fun q => ?_
    split_ifs with hq
    · rw [atRealMeas_eq_atReal hy hp] at hq
      exact ENNReal.ofReal_le_ofReal ((hiff (q : ℝ) hq.1).1 hq.2)
    · exact bot_le
  have hsup_fin : (⨆ q : ℚ, if 0 < (q : ℝ) ∧ s.sign * atRealMeas s y (s.sign * (q : ℝ)) c ≤ s.sign * x
      then ENNReal.ofReal (q : ℝ) else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup_le
  have hsup : (⨆ q : ℚ, if 0 < (q : ℝ) ∧ s.sign * atRealMeas s y (s.sign * (q : ℝ)) c ≤ s.sign * x
      then ENNReal.ofReal (q : ℝ) else 0) = ENNReal.ofReal r₀ := by
    refine le_antisymm hsup_le ?_
    rw [ENNReal.ofReal_le_iff_le_toReal hsup_fin]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (r₀ - ε) < r₀ by
      simp [max_lt_iff, hpx_pos]; linarith)
    have hqpos : 0 < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1
    have hqle : (q : ℝ) ≤ r₀ := hq2.le
    have hcond : 0 < (q : ℝ) ∧ s.sign * atRealMeas s y (s.sign * (q : ℝ)) c ≤ s.sign * x := by
      rw [atRealMeas_eq_atReal hy hp]
      exact ⟨hqpos, (hiff (q : ℝ) hqpos).2 hqle⟩
    have hle_sup : ENNReal.ofReal (q : ℝ) ≤
        ⨆ q' : ℚ, if 0 < (q' : ℝ) ∧ s.sign * atRealMeas s y (s.sign * (q' : ℝ)) c ≤ s.sign * x
          then ENNReal.ofReal (q' : ℝ) else 0 :=
      le_iSup_of_le q (by simp [hcond])
    have hqR : (q : ℝ) ≤ (⨆ q' : ℚ, if 0 < (q' : ℝ) ∧ s.sign * atRealMeas s y (s.sign * (q' : ℝ)) c ≤ s.sign * x
          then ENNReal.ofReal (q' : ℝ) else 0).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hsup_fin).1 hle_sup
    linarith [le_max_right (0 : ℝ) (r₀ - ε)]
  dsimp only [sideRatioMeas, sideRatio]
  rw [hsup, ENNReal.toReal_ofReal hpx_pos.le]
  change r₀ = |p.realInv x / p.realInv y|
  rw [N6_6.realInv_at hp, hpside, abs_div, Side.abs_sign, div_one, show r₀ = |p.realInv x| by
    rw [← abs_of_pos hpx_pos, abs_mul, Side.abs_sign, one_mul]]

/-- Measurable surrogate for `p.factor k s` and `p.density k`. -/
def factorMeas (p : Profile) (k : ℝ) (s : Side) (c : Curve) : ℝ :=
  let u := p.wall s
  let x := fun i => s.sign * u.pos i
  if p.required s then
    (∏ i, sideDMeas s (x i) c ^ (hExponent k (u.diff i) - hExponent k (u.protectedDiff i))) *
    ∏ i, ∏ j, if i < j then
      (1 - sideRatioMeas s (x i) (x j) c) ^
        ((u.diff i * u.diff j - u.protectedDiff i * u.protectedDiff j) / (2 * k))
      else 1
  else 1

def densityMeas (p : Profile) (k : ℝ) (c : Curve) : ℝ :=
  factorMeas p k .left c * factorMeas p k .right c

theorem measurable_factorMeas (p : Profile) (k : ℝ) (s : Side) :
    Measurable (factorMeas p k s) := by
  unfold factorMeas
  split_ifs with hs
  · refine (Finset.measurable_prod (Finset.univ : Finset (p.wall s).Idx) fun i _ =>
      (measurable_sideDMeas s _).pow_const _).mul
      (Finset.measurable_prod (Finset.univ : Finset (p.wall s).Idx) fun i _ =>
        Finset.measurable_prod (Finset.univ : Finset (p.wall s).Idx) fun j _ => ?_)
    split_ifs
    · exact (measurable_const.sub (measurable_sideRatioMeas s _ _)).pow_const _
    · exact measurable_const
  · exact measurable_const

theorem measurable_densityMeas (p : Profile) (k : ℝ) : Measurable (densityMeas p k) :=
  (measurable_factorMeas p k .left).mul (measurable_factorMeas p k .right)

theorem densityMeas_eq_of_isMiddle {k : ℝ} {p : Profile} (hp : p.valid) {c : Curve}
    (hc : p.isMiddle c) : densityMeas p k c = p.density k c := by
  have hfac : ∀ s : Side, factorMeas p k s c = p.factor k s c := fun s => by
    dsimp only [factorMeas, Profile.factor]
    split_ifs with hs
    · have hdisj := hc.2.2.2 s hs
      have hray : ∀ i : (p.wall s).Idx, s.sign * (p.wall s).pos i ∈ s.ray := fun i => by
        show 0 < s.sign * (s.sign * (p.wall s).pos i)
        rw [← mul_assoc, Side.sign_sq, one_mul]; exact (hp.1 s).2 i
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [sideDMeas_eq hc.2.1 hc.1 hdisj (hray i)]
      · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        split_ifs
        · rw [sideRatioMeas_eq hc.2.1 hc.1 hdisj (hray i) (hray j)]
        · rfl
    · rfl
  unfold densityMeas Profile.density
  rw [hfac .left, hfac .right]

theorem aemeasurable_density {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) :
    AEMeasurable (p.density k) (p.reference k) :=
  (measurable_densityMeas p k).aemeasurable.congr
    ((ae_isMiddle_reference hk hp).mono fun _ hc => densityMeas_eq_of_isMiddle hp hc)

theorem weighted_univ_pos {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) :
    0 < p.weighted k univ := by
  haveI : IsProbabilityMeasure (p.reference k) := isProbabilityMeasure_reference hk hp
  unfold Profile.weighted weight
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  by_contra h0
  have hzero : ∫⁻ c, ENNReal.ofReal (p.density k c) ∂p.reference k = 0 :=
    le_antisymm (not_lt.1 h0) bot_le
  have hae0 : (fun c => ENNReal.ofReal (p.density k c)) =ᵐ[p.reference k] 0 :=
    (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_density hk hp))).1 hzero
  have hfalse : ∀ᵐ c ∂p.reference k, False := by
    filter_upwards [ae_isMiddle_and_density_pos hk hp, hae0] with c ⟨_, hpos⟩ h0c
    have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal (p.density k c) := ENNReal.ofReal_pos.2 hpos
    rw [h0c] at h1; exact lt_irrefl 0 h1
  have hempty : p.reference k univ = 0 := by
    rw [← compl_empty]; exact ae_iff.1 hfalse
  simp at hempty

/-! ### 3. Exact `changeEnds` invariance of `sideD` and `sideRatio` -/

/-- Exact chart conjugation under `changeEnds`: for a simple half-chord `c` missing `s.physicalRay`,
the full-ray pocket `q' := incident (changeEnds c) s.opp.sign` has chart
`exchange ∘ (incident c s.sign).chart ∘ exchange` on `closure half`! -/
theorem full_ray_pocket_changeEnds {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) :
    let q := incident c s.sign
    let q' := incident (changeEnds c) s.opp.sign
    N9_8.ispec (changeEnds c) s.opp.sign q' ∧
    EqOn q'.chart (exchange ∘ q.chart ∘ exchange) (closure half) ∧
    (∀ y ∈ s.opp.ray, q'.realInv y = -(q.realInv (-y⁻¹))⁻¹) := by
  intro q q'
  obtain ⟨hq, hqside, hqbase⟩ := full_ray_pocket hs hc hdisj
  have hs' : (changeEnds c).Simple := N6_6Pocket.simple_changeEnds hs
  have hc' : halfChord (changeEnds c) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [N17_2Ends.start_changeEnds, hc.2.1]; exact N6_3.exchange_pole
    · rw [N17_2Ends.finish_changeEnds, hc.1]; exact N6_3.exchange_zero
    · rw [N6_6Pocket.trace_changeEnds]
      rintro _ ⟨z, hz, rfl⟩
      have hcl := hc.2.2 hz
      have hmap : MapsTo exchange half half := N17_2Raw.mapsTo_exchange_half
      exact hmap.closure N17_2Rev.continuous_exchange hcl
  have hdisj' : Disjoint (changeEnds c).trace s.opp.physicalRay := by
    rw [N6_6Pocket.trace_changeEnds, Set.disjoint_left]
    rintro _ ⟨z, hz, hzeq⟩ ⟨y, hy, hyEq⟩
    have hy0 : y ≠ 0 := by rintro rfl; simp [Side.ray] at hy
    have hzpt : z = realPt (-y⁻¹) := by
      have h1 := congrArg exchange (hzeq.trans hyEq.symm)
      rw [N3_2.exchange_exchange] at h1
      rw [h1]; unfold realPt
      rw [N6_3.exchange_pt (by exact_mod_cast hy0)]
      push_cast; rfl
    have hyinv : -y⁻¹ ∈ s.ray := by
      show 0 < s.sign * (-y⁻¹)
      have hy' : 0 < s.opp.sign * y := hy
      rw [Side.opp_sign] at hy'
      have h1 : 0 < (-s.sign * y)⁻¹ := inv_pos.2 (by linarith)
      have h2 : (-s.sign * y)⁻¹ = s.sign * (-y⁻¹) := by
        cases s <;> simp [Side.sign] <;> field_simp [hy0]
      linarith
    exact Set.disjoint_left.1 hdisj (hzpt ▸ hz) ⟨-y⁻¹, hyinv, rfl⟩
  obtain ⟨hq', hq'side, hq'base⟩ := full_ray_pocket hs' hc' hdisj'
  -- Show `exchange '' onSphere q.dom = onSphere q'.dom` via `N6_6Exchange.flip_dom`!
  have hex_sign : exchange (realPt s.sign) = realPt s.opp.sign := by
    unfold realPt
    rw [N6_3.exchange_pt (by exact_mod_cast N6_6Pocket.sign_ne_zero s)]
    cases s <;> simp [Side.sign, Side.opp]
  have hdom_flip : exchange '' onSphere q.dom = onSphere q'.dom :=
    N6_6Exchange.flip_dom hq hq' hex_sign
  -- Show `f := exchange ∘ q.chart ∘ exchange` satisfies the hypotheses of `N6_6.eqOn_of_signs` on `q'.dom`!
  let f : Sph → Sph := exchange ∘ q.chart ∘ exchange
  have hf_map : MapsTo f half (onSphere q'.dom) := fun z hz => by
    rw [← hdom_flip]
    exact ⟨q.chart (exchange z), by rw [← N9_8.image_half hq.1]; exact ⟨exchange z, N17_2Raw.mapsTo_exchange_half hz, rfl⟩, rfl⟩
  have hf_cont : ContinuousOn f (closure half) := by
    have hmap : MapsTo exchange (closure half) (closure half) :=
      N17_2Raw.mapsTo_exchange_half.closure N17_2Rev.continuous_exchange
    exact N17_2Rev.continuous_exchange.continuousOn.comp
      (hq.1.2.2.2.2.1.1.1.2.comp N17_2Rev.continuous_exchange.continuousOn hmap)
      (fun _ _ => mem_univ _)
  have hf_holo : ∀ z : ℂ, pt z ∈ half → f (pt z) ≠ pole →
      DifferentiableAt ℂ (localCoord f) z := by
    intro z hz hne
    have hz0 : z ≠ 0 := by
      have him := N17_2Chart.mem_half.1 hz
      rintro rfl; simp at him
    have hez : exchange (pt z) = pt (-z⁻¹) := N6_3.exchange_pt hz0
    have hez_half : pt (-z⁻¹) ∈ half := hez ▸ N17_2Raw.mapsTo_exchange_half hz
    have hqz_dom : q.chart (pt (-z⁻¹)) ∈ onSphere q.dom := by
      rw [← N9_8.image_half hq.1]; exact ⟨pt (-z⁻¹), hez_half, rfl⟩
    obtain ⟨w, hwdom, hqw⟩ := hqz_dom
    have hwH : 0 < w.im := (N9_8.dom_subset hq.1 hwdom).1
    have hw0 : w ≠ 0 := by rintro rfl; simp at hwH
    have hq_diff : DifferentiableAt ℂ (localCoord q.chart) (-z⁻¹) :=
      hq.1.2.2.2.2.1.1.1.1.2.2.2.2 (-z⁻¹) hez_half (by rw [← hqw]; exact OnePoint.coe_ne_infty w)
    have hinv1 : DifferentiableAt ℂ (fun u : ℂ => -u⁻¹) z := (differentiableAt_inv hz0).neg
    have hinv2 : DifferentiableAt ℂ (fun u : ℂ => -u⁻¹) w := (differentiableAt_inv hw0).neg
    have hcomp : DifferentiableAt ℂ (fun u : ℂ => -(localCoord q.chart (-u⁻¹))⁻¹) z := by
      have hval : localCoord q.chart (-z⁻¹) = w := by show value (q.chart (pt (-z⁻¹))) = w; rw [← hqw]; rfl
      have h2 : DifferentiableAt ℂ (fun u : ℂ => -u⁻¹) ((localCoord q.chart) (-z⁻¹)) := hval ▸ hinv2
      have h1 : DifferentiableAt ℂ ((localCoord q.chart) ∘ fun u : ℂ => -u⁻¹) z :=
        DifferentiableAt.comp z hq_diff hinv1
      exact DifferentiableAt.comp (g := fun u : ℂ => -u⁻¹) z h2 h1
    refine hcomp.congr_of_eventuallyEq ?_
    have hopenH : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hopenH.mem_nhds (N17_2Chart.mem_half.1 hz)] with u hu
    have hu0 : u ≠ 0 := by rintro rfl; simp [QuantumZipper.H] at hu
    have heu : exchange (pt u) = pt (-u⁻¹) := N6_3.exchange_pt hu0
    have hqu_dom : q.chart (pt (-u⁻¹)) ∈ onSphere q.dom := by
      rw [← N9_8.image_half hq.1]
      exact ⟨pt (-u⁻¹), heu ▸ N17_2Raw.mapsTo_exchange_half (N17_2Chart.mem_half.2 hu), rfl⟩
    obtain ⟨wu, hwudom, hqwu⟩ := hqu_dom
    have hwu0 : wu ≠ 0 := by
      have him := (N9_8.dom_subset hq.1 hwudom).1
      intro h0; rw [h0] at him; exact lt_irrefl (0 : ℝ) him
    show value (exchange (q.chart (exchange (pt u)))) = -(value (q.chart (pt (-u⁻¹))))⁻¹
    rw [heu, ← hqwu, N6_3.exchange_pt hwu0]
    rfl
  have hf_bij : BijOn f half (onSphere q'.dom) := by
    have h1 : BijOn exchange half half :=
      ⟨N17_2Raw.mapsTo_exchange_half, N7_1C.exchange_injective.injOn,
        fun z hz => ⟨exchange z, N17_2Raw.mapsTo_exchange_half hz, N3_2.exchange_exchange z⟩⟩
    have h2 : BijOn q.chart half (onSphere q.dom) := hq.1.2.2.2.2.1.1.1.1.2.2.1
    have h3 : BijOn exchange (onSphere q.dom) (onSphere q'.dom) :=
      ⟨fun z hz => hdom_flip ▸ mem_image_of_mem _ hz, N7_1C.exchange_injective.injOn,
        fun z hz => by rw [← hdom_flip] at hz; exact hz⟩
    exact h3.comp (h2.comp h1)
  have hf_ext : Extended f half (onSphere q'.dom) :=
    ⟨⟨hq.1.2.2.2.2.1.1.1.1.1, N6_6Region.dom_region hq'.1, hf_bij, hf_cont.mono subset_closure, hf_holo⟩, hf_cont⟩
  have hchart_eq : EqOn q'.chart f (closure half) := by
    refine N6_6.eqOn_of_signs (σ := s.opp.sign) (T := (changeEnds c).trace) (Side.sign_sq s.opp)
      hq'.1.2.2.2.2.1.1.1 hf_ext
      (fun u hu v hv he => by
        apply N7_1C.exchange_injective
        exact hq.1.2.2.2.2.1.2 (N17_2Raw.mapsTo_exchange_half.closure N17_2Rev.continuous_exchange hu)
          (N17_2Raw.mapsTo_exchange_half.closure N17_2Rev.continuous_exchange hv)
          (N7_1C.exchange_injective he))
      (fun u hu => by obtain ⟨z, -, rfl⟩ := hu; exact OnePoint.coe_ne_infty z)
      ?_ ?_ ?_ ?_ ?_ ?_
    · intro r hr h
      have hrm : realPt r ∈ q'.side.physicalRay := hq'side.symm ▸ N9_8.mem_physicalRay.2 hr
      exact Set.disjoint_left.1 hq'.1.2.2.2.2.2.2.1 ⟨realPt r, hrm, rfl⟩ h
    · intro r hr
      have hm : realPt r ∈ q'.side.opp.physicalRay :=
        hq'side.symm ▸ N9_8.mem_physicalRay.2 (by rw [Side.opp_sign]; linarith)
      have : q'.chart (realPt r) ∈ bank q'.chart q'.side.opp := ⟨_, hm, rfl⟩
      rw [hq'.1.2.2.2.2.2.2.2.1] at this
      exact N9_8.openTrace_part_subset (changeEnds c) _ _ this
    · intro r hr h
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr
      have hinv : -r⁻¹ ∈ s.ray := by
        show 0 < s.sign * (-r⁻¹)
        rw [Side.opp_sign] at hr
        have h1 : 0 < (-s.sign * r)⁻¹ := inv_pos.2 (by linarith)
        have h2 : (-s.sign * r)⁻¹ = s.sign * (-r⁻¹) := by
          cases s <;> simp [Side.sign] <;> field_simp [hr0]
        linarith
      have hex : exchange (realPt r) = realPt (-r⁻¹) := by
        unfold realPt; rw [N6_3.exchange_pt (by exact_mod_cast hr0)]; push_cast; rfl
      have hqmem : q.chart (realPt (-r⁻¹)) ∈ q.base :=
        ⟨realPt (-r⁻¹), hqside.symm ▸ ⟨-r⁻¹, hinv, rfl⟩, rfl⟩
      rw [N6_6Pocket.trace_changeEnds] at h
      obtain ⟨z, hz, hzeq⟩ := h
      have hz' : z = q.chart (realPt (-r⁻¹)) := by
        have h1 := congrArg exchange hzeq
        change exchange (exchange z) = exchange (exchange (q.chart (exchange (realPt r)))) at h1
        rw [N3_2.exchange_exchange, N3_2.exchange_exchange, hex] at h1
        exact h1
      exact Set.disjoint_left.1 hq.1.2.2.2.2.2.2.1 hqmem (hz' ▸ hz)
    · intro r hr
      have hr0 : r ≠ 0 := by rintro rfl; simp at hr
      have hinv : -r⁻¹ ∈ s.opp.ray := by
        show 0 < s.opp.sign * (-r⁻¹)
        have h1 : 0 < (s.opp.sign * (-r))⁻¹ := inv_pos.2 (by linarith)
        have h2 : (s.opp.sign * (-r))⁻¹ = s.opp.sign * (-r⁻¹) := by
          cases s <;> simp [Side.opp, Side.sign] <;> field_simp [hr0]
        linarith
      have hex : exchange (realPt r) = realPt (-r⁻¹) := by
        unfold realPt; rw [N6_3.exchange_pt (by exact_mod_cast hr0)]; push_cast; rfl
      have hbank : q.chart (realPt (-r⁻¹)) ∈ (q.arc c).openTrace := by
        rw [← hq.1.2.2.2.2.2.2.2.1]
        exact ⟨realPt (-r⁻¹), hqside.symm ▸ ⟨-r⁻¹, hinv, rfl⟩, rfl⟩
      rw [N6_6Pocket.trace_changeEnds]
      exact ⟨q.chart (realPt (-r⁻¹)), N9_8.openTrace_part_subset c _ _ hbank, by simp [f, hex]⟩
    · have hf0 : f (pt 0) = exchange (q.chart pole) := by simp [f, N6_3.exchange_zero]
      rw [hf0, hq.1.2.2.2.2.1.1.2.2, N6_6Pocket.trace_changeEnds]
      exact ⟨c.run q.last, N9_8.run_mem_trace c _, rfl⟩
    · have hq's : q'.chart (realPt s.opp.sign) = realPt s.opp.sign := by
        have := hq'.2.2.1; rwa [hq'side] at this
      have hqs : q.chart (realPt s.sign) = realPt s.sign := by
        have := hq.2.2.1; rwa [hqside] at this
      have hex' : exchange (realPt s.opp.sign) = realPt s.sign := by
        rw [← hex_sign, N3_2.exchange_exchange]
      rw [hq's]
      show realPt s.opp.sign = exchange (q.chart (exchange (realPt s.opp.sign)))
      rw [hex', hqs, hex_sign]
  refine ⟨hq', hchart_eq, fun y hy => ?_⟩
  have hy0 : y ≠ 0 := by rintro rfl; simp [Side.ray] at hy
  have hxray : -y⁻¹ ∈ s.ray := by
    show 0 < s.sign * (-y⁻¹)
    have hy' : 0 < s.opp.sign * y := hy
    rw [Side.opp_sign] at hy'
    have h1 : 0 < (-s.sign * y)⁻¹ := inv_pos.2 (by linarith)
    have h2 : (-s.sign * y)⁻¹ = s.sign * (-y⁻¹) := by
      cases s <;> simp [Side.sign] <;> field_simp [hy0]
    linarith
  have hxbase : realPt (-y⁻¹) ∈ q.base := hqbase.symm ▸ ⟨-y⁻¹, hxray, rfl⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hqu⟩ := hxbase
  have hu0 : u ≠ 0 := by rintro rfl; simp [Side.ray] at hu
  have hqinv : q.realInv (-y⁻¹) = u := N6_6.realInv_of_chart hq.1 hqu
  have hexu : exchange (realPt (-u⁻¹)) = realPt u := by
    unfold realPt; rw [N6_3.exchange_pt (by exact_mod_cast (neg_ne_zero.2 (inv_ne_zero hu0)))]
    push_cast; simp [inv_neg, inv_inv]
  have hexy : exchange (realPt (-y⁻¹)) = realPt y := by
    unfold realPt; rw [N6_3.exchange_pt (by exact_mod_cast (neg_ne_zero.2 (inv_ne_zero hy0)))]
    push_cast; simp [inv_neg, inv_inv]
  have hq'u : q'.chart (realPt (-u⁻¹)) = realPt y := by
    rw [hchart_eq (N9_8.realPt_mem_closure_half _)]
    simp only [f, Function.comp_apply, hexu, hqu, hexy]
  rw [hqinv, N6_6.realInv_of_chart hq'.1 hq'u]

/-- **Exact invariance of `sideD` under `changeEnds`:** `sideD (changeEnds c) (-x⁻¹) = sideD c x`. -/
theorem sideD_changeEnds {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) {x : ℝ} (hx : x ∈ s.ray) :
    sideD (changeEnds c) (-x⁻¹) = sideD c x := by
  have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hx
  have hyray : -x⁻¹ ∈ s.opp.ray := by
    show 0 < s.opp.sign * (-x⁻¹)
    rw [Side.opp_sign]
    have h1 : 0 < (s.sign * x)⁻¹ := inv_pos.2 hx
    have h2 : (s.sign * x)⁻¹ = (-s.sign) * (-x⁻¹) := by
      cases s <;> simp [Side.sign] <;> field_simp [hx0]
    linarith
  have hs' : (changeEnds c).Simple := N6_6Pocket.simple_changeEnds hs
  have hc' : halfChord (changeEnds c) := by
    refine ⟨by rw [N17_2Ends.start_changeEnds, hc.2.1]; exact N6_3.exchange_pole,
      by rw [N17_2Ends.finish_changeEnds, hc.1]; exact N6_3.exchange_zero, ?_⟩
    rw [N6_6Pocket.trace_changeEnds]
    rintro _ ⟨z, hz, rfl⟩
    exact (N17_2Raw.mapsTo_exchange_half.closure N17_2Rev.continuous_exchange) (hc.2.2 hz)
  have hdisj' : Disjoint (changeEnds c).trace s.opp.physicalRay := by
    rw [N6_6Pocket.trace_changeEnds, Set.disjoint_left]
    rintro _ ⟨z, hz, hzeq⟩ ⟨y, hy, hyEq⟩
    have hy0 : y ≠ 0 := by rintro rfl; simp [Side.ray] at hy
    have hzpt : z = realPt (-y⁻¹) := by
      have h1 := congrArg exchange (hzeq.trans hyEq.symm)
      rw [N3_2.exchange_exchange] at h1
      rw [h1]; unfold realPt; rw [N6_3.exchange_pt (by exact_mod_cast hy0)]; push_cast; rfl
    have hinv : -y⁻¹ ∈ s.ray := by
      show 0 < s.sign * (-y⁻¹)
      have hy' : 0 < s.opp.sign * y := hy
      rw [Side.opp_sign] at hy'
      have h1 : 0 < (-s.sign * y)⁻¹ := inv_pos.2 (by linarith)
      have h2 : (-s.sign * y)⁻¹ = s.sign * (-y⁻¹) := by
        cases s <;> simp [Side.sign] <;> field_simp [hy0]
      linarith
    exact Set.disjoint_left.1 hdisj (hzpt ▸ hz) ⟨-y⁻¹, hinv, rfl⟩
  rw [sideD_eq_single hs hc hdisj hx, sideD_eq_single hs' hc' hdisj' hyray]
  obtain ⟨-, -, hreal⟩ := full_ray_pocket_changeEnds hs hc hdisj
  obtain ⟨hHpos, -, hderiv⟩ := full_ray_realInv_props hs hc hdisj
  set q := incident c s.sign
  set q' := incident (changeEnds c) s.opp.sign
  have htx : 0 < s.sign * x := hx
  have hxt : s.sign * (s.sign * x) = x := by rw [← mul_assoc, Side.sign_sq, one_mul]
  obtain ⟨d, hd, hqd⟩ := hderiv (s.sign * x) htx
  rw [hxt] at hqd
  have hqx0 : q.realInv x ≠ 0 := by
    have h := hHpos (s.sign * x) htx; dsimp only at h; rw [hxt] at h
    intro h0; rw [h0, mul_zero] at h; exact lt_irrefl 0 h
  set y := -x⁻¹
  have hy0 : y ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx0)
  have hyinv : -y⁻¹ = x := by simp [y]
  have hray'_open : IsOpen s.opp.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)
  have hev : q'.realInv =ᶠ[𝓝 y] fun w => -(q.realInv (-w⁻¹))⁻¹ := by
    filter_upwards [hray'_open.mem_nhds hyray] with w hw
    exact hreal w hw
  have h1 : HasDerivAt (fun w : ℝ => -w⁻¹) (y ^ 2)⁻¹ y := by
    have h : HasDerivAt (fun w : ℝ => -w⁻¹) (-(-(y ^ 2)⁻¹)) y := (hasDerivAt_inv hy0).neg
    rwa [neg_neg] at h
  have h2 : HasDerivAt (fun w : ℝ => q.realInv (-w⁻¹)) (d * (y ^ 2)⁻¹) y := by
    rw [← hyinv] at hqd; exact hqd.comp y h1
  have h3 : HasDerivAt (fun w : ℝ => -(q.realInv (-w⁻¹))⁻¹)
      (((q.realInv x) ^ 2)⁻¹ * (d * (y ^ 2)⁻¹)) y := by
    have hinv_q : HasDerivAt (fun t : ℝ => -t⁻¹) (-(-(q.realInv (-y⁻¹) ^ 2)⁻¹)) (q.realInv (-y⁻¹)) :=
      (hasDerivAt_inv (by rwa [hyinv] : q.realInv (-y⁻¹) ≠ 0)).neg
    have hcomp := hinv_q.comp y h2
    rw [hyinv, neg_neg] at hcomp
    exact hcomp
  have hq'd : deriv q'.realInv y = (q.realInv x ^ 2)⁻¹ * (d * (y ^ 2)⁻¹) := by
    rw [hev.deriv_eq]; exact h3.deriv
  have hq'v : q'.realInv y = -(q.realInv x)⁻¹ := by rw [hreal y hyray, hyinv]
  rw [hq'd, hq'v, hqd.deriv]
  have hval : y * ((q.realInv x ^ 2)⁻¹ * (d * (y ^ 2)⁻¹)) / -(q.realInv x)⁻¹ =
      x * d / q.realInv x := by
    have hyx : y⁻¹ = -x := by simp [y]
    have hy_eq : y = -x⁻¹ := rfl
    rw [hy_eq]
    field_simp [hx0, hqx0]
  rw [hval]

/-- **Exact invariance of ordered `sideRatio` under `changeEnds`:**
`sideRatio (changeEnds c) (-y⁻¹) (-x⁻¹) = sideRatio c x y`. -/
theorem sideRatio_changeEnds {c : Curve} {s : Side} (hs : c.Simple) (hc : halfChord c)
    (hdisj : Disjoint c.trace s.physicalRay) {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) :
    sideRatio (changeEnds c) (-y⁻¹) (-x⁻¹) = sideRatio c x y := by
  have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hx
  have hy0 : y ≠ 0 := by rintro rfl; simp [Side.ray] at hy
  have hray_inv : ∀ z ∈ s.ray, -z⁻¹ ∈ s.opp.ray := fun z hz => by
    have hz0 : z ≠ 0 := by rintro rfl; simp [Side.ray] at hz
    show 0 < s.opp.sign * (-z⁻¹)
    rw [Side.opp_sign]
    have h1 : 0 < (s.sign * z)⁻¹ := inv_pos.2 hz
    have h2 : (s.sign * z)⁻¹ = (-s.sign) * (-z⁻¹) := by
      cases s <;> simp [Side.sign] <;> field_simp [hz0]
    linarith
  have hs' : (changeEnds c).Simple := N6_6Pocket.simple_changeEnds hs
  have hc' : halfChord (changeEnds c) := by
    refine ⟨by rw [N17_2Ends.start_changeEnds, hc.2.1]; exact N6_3.exchange_pole,
      by rw [N17_2Ends.finish_changeEnds, hc.1]; exact N6_3.exchange_zero, ?_⟩
    rw [N6_6Pocket.trace_changeEnds]
    rintro _ ⟨z, hz, rfl⟩
    exact (N17_2Raw.mapsTo_exchange_half.closure N17_2Rev.continuous_exchange) (hc.2.2 hz)
  have hdisj' : Disjoint (changeEnds c).trace s.opp.physicalRay := by
    rw [N6_6Pocket.trace_changeEnds, Set.disjoint_left]
    rintro _ ⟨z, hz, hzeq⟩ ⟨w, hw, hwEq⟩
    have hw0 : w ≠ 0 := by rintro rfl; simp [Side.ray] at hw
    have hzpt : z = realPt (-w⁻¹) := by
      have h1 := congrArg exchange (hzeq.trans hwEq.symm)
      rw [N3_2.exchange_exchange] at h1
      rw [h1]; unfold realPt; rw [N6_3.exchange_pt (by exact_mod_cast hw0)]; push_cast; rfl
    have hinv : -w⁻¹ ∈ s.ray := by
      show 0 < s.sign * (-w⁻¹)
      have hw' : 0 < s.opp.sign * w := hw
      rw [Side.opp_sign] at hw'
      have h1 : 0 < (-s.sign * w)⁻¹ := inv_pos.2 (by linarith)
      have h2 : (-s.sign * w)⁻¹ = s.sign * (-w⁻¹) := by
        cases s <;> simp [Side.sign] <;> field_simp [hw0]
      linarith
    exact Set.disjoint_left.1 hdisj (hzpt ▸ hz) ⟨-w⁻¹, hinv, rfl⟩
  rw [sideRatio_eq_single hs hc hdisj hx hy,
    sideRatio_eq_single hs' hc' hdisj' (hray_inv y hy) (hray_inv x hx)]
  obtain ⟨-, -, hreal⟩ := full_ray_pocket_changeEnds hs hc hdisj
  rw [hreal (-y⁻¹) (hray_inv y hy), hreal (-x⁻¹) (hray_inv x hx)]
  simp only [inv_neg, neg_neg, inv_inv, neg_div_neg_eq, inv_div_inv]

theorem exchange_mem_closure_half {z : Sph} (hz : z ∈ closure half) :
    exchange z ∈ closure half := by
  have h1 : exchange '' half = half := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩; exact N17_2Raw.mapsTo_exchange_half hu
    · intro hw; exact ⟨exchange w, N17_2Raw.mapsTo_exchange_half hw, N3_2.exchange_exchange w⟩
  have h2 : exchange z ∈ exchange '' closure half := ⟨z, hz, rfl⟩
  rw [← N6_6Exchange.flip_closure, h1] at h2
  exact h2

theorem exchange_physicalRay_eq_opp (s : Side) :
    exchange '' s.physicalRay = s.opp.physicalRay := by
  ext w
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp [Side.ray] at hx
    refine ⟨-x⁻¹, ?_, ?_⟩
    · show 0 < s.opp.sign * (-x⁻¹)
      have hx' : 0 < s.sign * x := hx
      rw [Side.opp_sign]
      have h1 : 0 < (s.sign * x)⁻¹ := inv_pos.2 hx'
      have h2 : (-s.sign) * (-x⁻¹) = (s.sign * x)⁻¹ := by
        cases s <;> simp [Side.sign] <;> field_simp [hx0]
      linarith
    · unfold realPt; rw [N6_3.exchange_pt (by exact_mod_cast hx0)]; push_cast; rfl
  · rintro ⟨y, hy, rfl⟩
    have hy0 : y ≠ 0 := by rintro rfl; simp [Side.ray] at hy
    refine ⟨realPt (-y⁻¹), ⟨-y⁻¹, ?_, rfl⟩, ?_⟩
    · show 0 < s.sign * (-y⁻¹)
      have hy' : 0 < s.opp.sign * y := hy
      rw [Side.opp_sign] at hy'
      have h1 : 0 < (-s.sign * y)⁻¹ := inv_pos.2 hy'
      have h2 : s.sign * (-y⁻¹) = (-s.sign * y)⁻¹ := by
        cases s <;> simp [Side.sign] <;> field_simp [hy0]
      linarith
    · unfold realPt; rw [N6_3.exchange_pt (by exact_mod_cast (neg_ne_zero.2 (inv_ne_zero hy0)))]; push_cast; simp

/-! ### 4. Unified `wallWord`, `profileF`, and `profileFMeas` linkage -/

/-- Word built from wall data `u : Side → Wall` on required sides of `p` and `[(0, p.r)]` otherwise. -/
def wallWord (p : Profile) (u : Side → Wall) : Word :=
  ⟨if p.required .left then (u .left).marks .left else [(0, p.r)],
   if p.required .right then (u .right).marks .right else [(0, p.r)]⟩

/-- One-shore factor `F_u(c)` read from `sideD` and the single full-ray pocket `incident c s.sign`. -/
def profileShoreF (k : ℝ) (u : Wall) (s : Side) (c : Curve) : ℝ :=
  let q := incident c s.sign
  Profile.shoreF k u.bottom u.diff
    (fun i => sideD c (s.sign * u.pos i))
    (fun i => s.sign * q.realInv (s.sign * u.pos i))

/-- Two-shore factor `F_u(c)` over the required sides of `p`. -/
def profileF (p : Profile) (k : ℝ) (u : Side → Wall) (c : Curve) : ℝ :=
  (if p.required .left then profileShoreF k (u .left) .left c else 1) *
  (if p.required .right then profileShoreF k (u .right) .right c else 1)

/-- Measurable surrogate for `profileShoreF` via `sideDMeas` and `sideRatioMeas`. -/
def profileShoreFMeas (k : ℝ) (u : Wall) (s : Side) (c : Curve) : ℝ :=
  let x := fun i : u.Idx => s.sign * u.pos i
  (∏ i : u.Idx, sideDMeas s (x i) c ^ hExponent k (u.diff i)) *
  (∏ i : u.Idx, ∏ j : u.Idx, if i < j then
    (1 - sideRatioMeas s (x i) (x j) c) ^ (u.diff i * u.diff j / (2 * k)) else 1) *
  (∏ i : u.Idx, sideRatioMeas s (x i) s.sign c ^
    (hExponent k (u.bottom + ∑ r : u.Idx, if r ≤ i then u.diff r else 0) -
     hExponent k (u.bottom + ∑ r : u.Idx, if r < i then u.diff r else 0)))

def profileFMeas (p : Profile) (k : ℝ) (u : Side → Wall) (c : Curve) : ℝ :=
  (if p.required .left then profileShoreFMeas k (u .left) .left c else 1) *
  (if p.required .right then profileShoreFMeas k (u .right) .right c else 1)

theorem measurable_profileShoreFMeas (k : ℝ) (u : Wall) (s : Side) :
    Measurable (profileShoreFMeas k u s) := by
  unfold profileShoreFMeas
  refine ((Finset.measurable_prod (Finset.univ : Finset u.Idx) fun i _ =>
      (measurable_sideDMeas s _).pow_const _).mul
    (Finset.measurable_prod (Finset.univ : Finset u.Idx) fun i _ =>
      Finset.measurable_prod (Finset.univ : Finset u.Idx) fun j _ => ?_)).mul
    (Finset.measurable_prod (Finset.univ : Finset u.Idx) fun i _ => (measurable_sideRatioMeas s _ _).pow_const _)
  split_ifs
  · exact (measurable_const.sub (measurable_sideRatioMeas s _ _)).pow_const _
  · exact measurable_const

theorem measurable_profileFMeas (p : Profile) (k : ℝ) (u : Side → Wall) :
    Measurable (profileFMeas p k u) := by
  unfold profileFMeas
  have hL : Measurable fun c : Curve => if p.required .left then profileShoreFMeas k (u .left) .left c else 1 := by
    split_ifs
    · exact measurable_profileShoreFMeas k _ _
    · exact measurable_const
  have hR : Measurable fun c : Curve => if p.required .right then profileShoreFMeas k (u .right) .right c else 1 := by
    split_ifs
    · exact measurable_profileShoreFMeas k _ _
    · exact measurable_const
  exact hL.mul hR

theorem profileShoreFMeas_eq {k : ℝ} {u : Wall} (hu : u.valid) {s : Side} {c : Curve}
    (hs : c.Simple) (hc : halfChord c) (hdisj : Disjoint c.trace s.physicalRay) :
    profileShoreFMeas k u s c = profileShoreF k u s c := by
  have hray : ∀ i : u.Idx, s.sign * u.pos i ∈ s.ray := fun i => by
    show 0 < s.sign * (s.sign * u.pos i); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hu.2 i
  have hsray : s.sign ∈ s.ray := by
    show 0 < s.sign * s.sign; rw [Side.sign_sq]; exact one_pos
  obtain ⟨hHpos, -, -⟩ := full_ray_realInv_props hs hc hdisj
  obtain ⟨hq, hqside, -⟩ := full_ray_pocket hs hc hdisj
  have hq1 : s.sign * (incident c s.sign).realInv s.sign = 1 := by
    rw [N6_6.realInv_at hq, hqside, Side.sign_sq]
  have hratio_eq : ∀ i j : u.Idx,
      sideRatioMeas s (s.sign * u.pos i) (s.sign * u.pos j) c =
      (s.sign * (incident c s.sign).realInv (s.sign * u.pos i)) /
        (s.sign * (incident c s.sign).realInv (s.sign * u.pos j)) := fun i j => by
    rw [sideRatioMeas_eq hs hc hdisj (hray i) (hray j),
      sideRatio_eq_single hs hc hdisj (hray i) (hray j)]
    have h1 := hHpos (u.pos i) (hu.2 i)
    have h2 := hHpos (u.pos j) (hu.2 j)
    rw [← mul_div_mul_left _ _ (N6_6Pocket.sign_ne_zero s), abs_of_pos (div_pos h1 h2)]
  have hH_eq : ∀ i : u.Idx,
      sideRatioMeas s (s.sign * u.pos i) s.sign c =
      s.sign * (incident c s.sign).realInv (s.sign * u.pos i) := fun i => by
    rw [sideRatioMeas_eq hs hc hdisj (hray i) hsray,
      sideRatio_eq_single hs hc hdisj (hray i) hsray]
    have h1 := hHpos (u.pos i) (hu.2 i)
    rw [← mul_div_mul_left _ _ (N6_6Pocket.sign_ne_zero s), hq1, div_one, abs_of_pos h1]
  dsimp only [profileShoreFMeas, profileShoreF, Profile.shoreF]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [sideDMeas_eq hs hc hdisj (hray i)]
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      split_ifs
      · rw [hratio_eq i j]
      · rfl
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [hH_eq i]

theorem profileShoreF_pos {k : ℝ} {u : Wall} (hu : u.valid) {s : Side} {c : Curve}
    (hs : c.Simple) (hc : halfChord c) (hdisj : Disjoint c.trace s.physicalRay) :
    0 < profileShoreF k u s c := by
  have hray : ∀ i : u.Idx, s.sign * u.pos i ∈ s.ray := fun i => by
    show 0 < s.sign * (s.sign * u.pos i); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hu.2 i
  obtain ⟨hHpos, hHmono, -⟩ := full_ray_realInv_props hs hc hdisj
  exact Profile.shoreF_pos k _ _ _ _
    (fun i => sideD_pos_of_avoid hs hc hdisj (hray i))
    (fun i => hHpos (u.pos i) (hu.2 i))
    (fun i j hij => hHmono (hu.2 i) (hu.2 j) (hu.1 hij))

theorem profileFMeas_eq_of_isMiddle {k : ℝ} {p : Profile} {u : Side → Wall}
    (hu : ∀ s, p.required s → (u s).valid) {c : Curve} (hc : p.isMiddle c) :
    profileFMeas p k u c = profileF p k u c := by
  unfold profileFMeas profileF
  congr 1 <;> split_ifs with hs
  · exact profileShoreFMeas_eq (hu .left hs) hc.2.1 hc.1 (hc.2.2.2 .left hs)
  · rfl
  · exact profileShoreFMeas_eq (hu .right hs) hc.2.1 hc.1 (hc.2.2.2 .right hs)
  · rfl

theorem profileF_pos_of_isMiddle {k : ℝ} {p : Profile} {u : Side → Wall}
    (hu : ∀ s, p.required s → (u s).valid) {c : Curve} (hc : p.isMiddle c) :
    0 < profileF p k u c := by
  unfold profileF
  refine mul_pos ?_ ?_ <;> split_ifs with hs
  · exact profileShoreF_pos (hu .left hs) hc.2.1 hc.1 (hc.2.2.2 .left hs)
  · exact one_pos
  · exact profileShoreF_pos (hu .right hs) hc.2.1 hc.1 (hc.2.2.2 .right hs)
  · exact one_pos

/-- Protected wall family `u_prot s = (p.wall s).change (avoid k + |·|)`. -/
def protWalls (p : Profile) (k : ℝ) (s : Side) : Wall :=
  (p.wall s).change fun x => avoid k + |x|

/-- Actual wall family `u_act s = (p.wall s).change (avoid k + ·)`. -/
def actWalls (p : Profile) (k : ℝ) (s : Side) : Wall :=
  (p.wall s).change fun x => avoid k + x

/-- Single-jump protected wall family `u_sing s = singleWall k (p.wall s)`. -/
def singWalls (p : Profile) (k : ℝ) (s : Side) : Wall :=
  Profile.singleWall k (p.wall s)

theorem wallWord_protWalls (p : Profile) (k : ℝ) :
    wallWord p (protWalls p k) = p.protectedWord k := rfl

theorem wallWord_actWalls (p : Profile) (k : ℝ) :
    wallWord p (actWalls p k) = p.actual k := rfl

theorem wallWord_singWalls (p : Profile) (k : ℝ) :
    wallWord p (singWalls p k) = Profile.singleProtectedWord p k := rfl

/-- On `p.isMiddle c`, `profileF p k (actWalls p k) c / profileF p k (protWalls p k) c = p.density k c`. -/
theorem profileF_act_div_prot_eq_density {k : ℝ} {p : Profile} (hp : p.valid) {c : Curve}
    (hc : p.isMiddle c) :
    profileF p k (actWalls p k) c / profileF p k (protWalls p k) c = p.density k c := by
  have hshore : ∀ s : Side,
      (if p.required s then profileShoreF k (actWalls p k s) s c else 1) /
      (if p.required s then profileShoreF k (protWalls p k s) s c else 1) =
      p.factor k s c := by
    intro s
    unfold Profile.factor
    split_ifs with hs
    · set u := p.wall s
      have hu : u.valid := hp.1 s
      have hdisj := hc.2.2.2 s hs
      have hray : ∀ i : u.Idx, s.sign * u.pos i ∈ s.ray := fun i => by
        show 0 < s.sign * (s.sign * u.pos i); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hu.2 i
      obtain ⟨hHpos, hHmono, -⟩ := full_ray_realInv_props hc.2.1 hc.1 hdisj
      set q := incident c s.sign
      -- Reindex both `actWalls` and `protWalls` back to `u.Idx`
      have hact_eq : profileShoreF k (actWalls p k s) s c =
          Profile.shoreF k (avoid k + u.bottom) u.diff
            (fun i => sideD c (s.sign * u.pos i))
            (fun i => s.sign * q.realInv (s.sign * u.pos i)) := by
        dsimp only [profileShoreF, actWalls, Profile.shoreF]
        have hlen : (u.change fun x => avoid k + x).steps.length = u.steps.length := List.length_map ..
        have hdiff_act : ∀ i : (u.change fun x => avoid k + x).Idx,
            (u.change fun x => avoid k + x).diff i = u.diff (Fin.cast hlen i) := fun i => by
          rw [Wall.diff_change_eq, add_sub_add_left_eq_sub, Wall.val_sub_prior_pos hu]; rfl
        have hpos_act : ∀ i : (u.change fun x => avoid k + x).Idx,
            (u.change fun x => avoid k + x).pos i = u.pos (Fin.cast hlen i) :=
          Wall.val_change_pos_eq _
        congr 1
        · congr 1
          · refine Fintype.prod_equiv (finCongr hlen) _ _ fun i => ?_
            change sideD c (s.sign * (u.change fun x => avoid k + x).pos i) ^
                hExponent k ((u.change fun x => avoid k + x).diff i) =
              sideD c (s.sign * u.pos (Fin.cast hlen i)) ^ hExponent k (u.diff (Fin.cast hlen i))
            rw [hpos_act i, hdiff_act i]
          · refine Fintype.prod_equiv (finCongr hlen) _ _ fun i =>
              Fintype.prod_equiv (finCongr hlen) _ _ fun j =>
              if_congr Iff.rfl ?_ rfl
            change (1 - s.sign * q.realInv (s.sign * (u.change fun x => avoid k + x).pos i) /
                (s.sign * q.realInv (s.sign * (u.change fun x => avoid k + x).pos j))) ^
                ((u.change fun x => avoid k + x).diff i * (u.change fun x => avoid k + x).diff j / (2 * k)) =
              (1 - s.sign * q.realInv (s.sign * u.pos (Fin.cast hlen i)) /
                (s.sign * q.realInv (s.sign * u.pos (Fin.cast hlen j)))) ^
                (u.diff (Fin.cast hlen i) * u.diff (Fin.cast hlen j) / (2 * k))
            rw [hpos_act i, hpos_act j, hdiff_act i, hdiff_act j]
        · refine Fintype.prod_equiv (finCongr hlen) _ _ fun i => ?_
          have h1 : s.sign * q.realInv (s.sign * (u.change fun x => avoid k + x).pos i) =
              s.sign * q.realInv (s.sign * u.pos (finCongr hlen i)) := by
            rw [hpos_act i]; rfl
          have h2 : (∑ r, if r ≤ i then (u.change fun x => avoid k + x).diff r else 0) =
              ∑ r, if r ≤ finCongr hlen i then u.diff r else 0 :=
            Fintype.sum_equiv (finCongr hlen) _ _ fun r => if_congr Iff.rfl (hdiff_act r) rfl
          have h3 : (∑ r, if r < i then (u.change fun x => avoid k + x).diff r else 0) =
              ∑ r, if r < finCongr hlen i then u.diff r else 0 :=
            Fintype.sum_equiv (finCongr hlen) _ _ fun r => if_congr Iff.rfl (hdiff_act r) rfl
          have hbot : (u.change fun x => avoid k + x).bottom = avoid k + u.bottom := rfl
          rw [h1, h2, h3, hbot]
      have hprot_eq : profileShoreF k (protWalls p k s) s c =
          Profile.shoreF k (avoid k + |u.bottom|) u.protectedDiff
            (fun i => sideD c (s.sign * u.pos i))
            (fun i => s.sign * q.realInv (s.sign * u.pos i)) := by
        dsimp only [profileShoreF, protWalls, Profile.shoreF]
        have hlen : (u.change fun x => avoid k + |x|).steps.length = u.steps.length := List.length_map ..
        have hdiff_prot : ∀ i : (u.change fun x => avoid k + |x|).Idx,
            (u.change fun x => avoid k + |x|).diff i = u.protectedDiff (Fin.cast hlen i) := fun i => by
          rw [Wall.diff_change_eq, add_sub_add_left_eq_sub]; rfl
        have hpos_prot : ∀ i : (u.change fun x => avoid k + |x|).Idx,
            (u.change fun x => avoid k + |x|).pos i = u.pos (Fin.cast hlen i) :=
          Wall.val_change_pos_eq _
        congr 1
        · congr 1
          · refine Fintype.prod_equiv (finCongr hlen) _ _ fun i => ?_
            change sideD c (s.sign * (u.change fun x => avoid k + |x|).pos i) ^
                hExponent k ((u.change fun x => avoid k + |x|).diff i) =
              sideD c (s.sign * u.pos (Fin.cast hlen i)) ^ hExponent k (u.protectedDiff (Fin.cast hlen i))
            rw [hpos_prot i, hdiff_prot i]
          · refine Fintype.prod_equiv (finCongr hlen) _ _ fun i =>
              Fintype.prod_equiv (finCongr hlen) _ _ fun j =>
              if_congr Iff.rfl ?_ rfl
            change (1 - s.sign * q.realInv (s.sign * (u.change fun x => avoid k + |x|).pos i) /
                (s.sign * q.realInv (s.sign * (u.change fun x => avoid k + |x|).pos j))) ^
                ((u.change fun x => avoid k + |x|).diff i * (u.change fun x => avoid k + |x|).diff j / (2 * k)) =
              (1 - s.sign * q.realInv (s.sign * u.pos (Fin.cast hlen i)) /
                (s.sign * q.realInv (s.sign * u.pos (Fin.cast hlen j)))) ^
                (u.protectedDiff (Fin.cast hlen i) * u.protectedDiff (Fin.cast hlen j) / (2 * k))
            rw [hpos_prot i, hpos_prot j, hdiff_prot i, hdiff_prot j]
        · refine Fintype.prod_equiv (finCongr hlen) _ _ fun i => ?_
          have h1 : s.sign * q.realInv (s.sign * (u.change fun x => avoid k + |x|).pos i) =
              s.sign * q.realInv (s.sign * u.pos (finCongr hlen i)) := by
            rw [hpos_prot i]; rfl
          have h2 : (∑ r, if r ≤ i then (u.change fun x => avoid k + |x|).diff r else 0) =
              ∑ r, if r ≤ finCongr hlen i then u.protectedDiff r else 0 :=
            Fintype.sum_equiv (finCongr hlen) _ _ fun r => if_congr Iff.rfl (hdiff_prot r) rfl
          have h3 : (∑ r, if r < i then (u.change fun x => avoid k + |x|).diff r else 0) =
              ∑ r, if r < finCongr hlen i then u.protectedDiff r else 0 :=
            Fintype.sum_equiv (finCongr hlen) _ _ fun r => if_congr Iff.rfl (hdiff_prot r) rfl
          have hbot : (u.change fun x => avoid k + |x|).bottom = avoid k + |u.bottom| := rfl
          rw [h1, h2, h3, hbot]
      rw [hact_eq, hprot_eq, Profile.shoreF_ratio_eq_factor]
      · congr 1
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        split_ifs with hij
        · rw [sideRatio_eq_single hc.2.1 hc.1 hdisj (hray i) (hray j)]
          have h1 : 0 < s.sign * q.realInv (s.sign * u.pos i) := hHpos (u.pos i) (hu.2 i)
          have h2 : 0 < s.sign * q.realInv (s.sign * u.pos j) := hHpos (u.pos j) (hu.2 j)
          have heq : (s.sign * q.realInv (s.sign * u.pos i)) / (s.sign * q.realInv (s.sign * u.pos j)) =
              q.realInv (s.sign * u.pos i) / q.realInv (s.sign * u.pos j) :=
            mul_div_mul_left _ _ (N6_6Pocket.sign_ne_zero s)
          rw [← heq, abs_of_pos (div_pos h1 h2)]
        · rfl
      · exact fun i => sideD_pos_of_avoid hc.2.1 hc.1 hdisj (hray i)
      · exact fun i => hHpos (u.pos i) (hu.2 i)
      · exact fun i j hij => hHmono (hu.2 i) (hu.2 j) (hu.1 hij)
      · exact (hExponent_avoid_abs k u.bottom).symm
      · intro i
        have hsum_act : avoid k + u.bottom + ∑ r : u.Idx, (if r ≤ i then u.diff r else 0) =
            avoid k + u.val (u.pos i) := by
          rw [Wall.val_pos_eq_sum_le hu i]; ring
        have hsum_prot : avoid k + |u.bottom| + ∑ r : u.Idx, (if r ≤ i then u.protectedDiff r else 0) =
            avoid k + |u.val (u.pos i)| := by
          let ic : (u.change fun x => avoid k + |x|).Idx := ⟨i.1, by simp [Wall.change]⟩
          have hpos_i : (u.change fun x => avoid k + |x|).pos ic = u.pos i :=
            Wall.val_change_pos_eq _ _
          have h1' : (u.change fun x => avoid k + |x|).bottom +
              ∑ j : (u.change fun x => avoid k + |x|).Idx,
                (if j ≤ ic then (u.change fun x => avoid k + |x|).diff j else 0) =
              avoid k + |u.val (u.pos i)| := by
            rw [← Wall.val_pos_eq_sum_le (Wall.valid_change hu _) ic, hpos_i,
              Wall.val_change_eq hu (fun x => avoid k + |x|) (u.pos i)]
          have hsum_eq : ∑ j : (u.change fun x => avoid k + |x|).Idx,
              (if j ≤ ic then (u.change fun x => avoid k + |x|).diff j else 0) =
              ∑ r : u.Idx, if r ≤ i then u.protectedDiff r else 0 :=
            Fintype.sum_equiv (finCongr (List.length_map ..)) _ _ fun j =>
              if_congr Iff.rfl (by
                rw [Wall.diff_change_eq u (fun x => avoid k + |x|) j, add_sub_add_left_eq_sub]; rfl) rfl
          rw [hsum_eq] at h1'
          exact h1'
        rw [hsum_act, hsum_prot, hExponent_avoid_abs]
    · simp
  unfold profileF Profile.density
  rw [mul_div_mul_comm, hshore .left, hshore .right]

/-- On `p.isMiddle c`, `profileF p.turned k (actWalls p.turned k) (changeEnds c) = profileF p k (actWalls p k) c`. -/
theorem profileF_act_turned_eq {k : ℝ} {p : Profile} (hp : p.valid) {c : Curve}
    (hc : p.isMiddle c) :
    profileF p.turned k (actWalls p.turned k) (changeEnds c) = profileF p k (actWalls p k) c := by
  have hshore : ∀ s : Side,
      (if p.turned.required s.opp then profileShoreF k (actWalls p.turned k s.opp) s.opp (changeEnds c) else 1) =
      (if p.required s then profileShoreF k (actWalls p k s) s c else 1) := by
    intro s
    have hreq : p.turned.required s.opp ↔ p.required s := by
      rw [Profile.required_turned, Side.opp_opp]
    by_cases hs : p.required s
    · rw [if_pos (hreq.2 hs), if_pos hs]
      set u := p.wall s
      have hu : u.valid := hp.1 s
      have hdisj := hc.2.2.2 s hs
      have hray : ∀ i : u.Idx, s.sign * u.pos i ∈ s.ray := fun i => by
        show 0 < s.sign * (s.sign * u.pos i); rw [← mul_assoc, Side.sign_sq, one_mul]; exact hu.2 i
      obtain ⟨hHpos, -, -⟩ := full_ray_realInv_props hc.2.1 hc.1 hdisj
      obtain ⟨-, -, hreal_ce⟩ := full_ray_pocket_changeEnds hc.2.1 hc.1 hdisj
      set q := incident c s.sign
      set q' := incident (changeEnds c) s.opp.sign
      -- Both `actWalls p k s` and `actWalls p.turned k s.opp` reindexed to `u.Idx`!
      have hlen1 : (actWalls p k s).steps.length = u.steps.length := by
        change (u.change fun x => avoid k + x).steps.length = u.steps.length
        exact List.length_map ..
      have hlen2 : (actWalls p.turned k s.opp).steps.length = u.steps.length := by
        simp [actWalls, Profile.turned, Side.opp_opp, Wall.change, Wall.flip, Wall.reverse, u]
      have hR : profileShoreF k (actWalls p k s) s c =
          Profile.shoreF k (avoid k + u.bottom) u.diff
            (fun i => sideD c (s.sign * u.pos i))
            (fun i => s.sign * q.realInv (s.sign * u.pos i)) := by
        dsimp only [profileShoreF, actWalls, Profile.shoreF]
        have hdiff_act : ∀ i : (u.change fun x => avoid k + x).Idx,
            (u.change fun x => avoid k + x).diff i = u.diff (Fin.cast hlen1 i) := fun i => by
          rw [Wall.diff_change_eq, add_sub_add_left_eq_sub, Wall.val_sub_prior_pos hu]; rfl
        have hpos_act : ∀ i : (u.change fun x => avoid k + x).Idx,
            (u.change fun x => avoid k + x).pos i = u.pos (Fin.cast hlen1 i) := fun i =>
          Wall.val_change_pos_eq _ i
        congr 1
        · congr 1
          · refine Fintype.prod_equiv (finCongr hlen1) _ _ fun i => ?_
            change sideD c (s.sign * (u.change fun x => avoid k + x).pos i) ^
                hExponent k ((u.change fun x => avoid k + x).diff i) =
              sideD c (s.sign * u.pos (Fin.cast hlen1 i)) ^ hExponent k (u.diff (Fin.cast hlen1 i))
            rw [hpos_act i, hdiff_act i]
          · refine Fintype.prod_equiv (finCongr hlen1) _ _ fun i =>
              Fintype.prod_equiv (finCongr hlen1) _ _ fun j =>
              if_congr Iff.rfl ?_ rfl
            change (1 - s.sign * q.realInv (s.sign * (u.change fun x => avoid k + x).pos i) /
                (s.sign * q.realInv (s.sign * (u.change fun x => avoid k + x).pos j))) ^
                ((u.change fun x => avoid k + x).diff i * (u.change fun x => avoid k + x).diff j / (2 * k)) =
              (1 - s.sign * q.realInv (s.sign * u.pos (Fin.cast hlen1 i)) /
                (s.sign * q.realInv (s.sign * u.pos (Fin.cast hlen1 j)))) ^
                (u.diff (Fin.cast hlen1 i) * u.diff (Fin.cast hlen1 j) / (2 * k))
            rw [hpos_act i, hpos_act j, hdiff_act i, hdiff_act j]
        · refine Fintype.prod_equiv (finCongr hlen1) _ _ fun i => ?_
          have h1 : s.sign * q.realInv (s.sign * (u.change fun x => avoid k + x).pos i) =
              s.sign * q.realInv (s.sign * u.pos (finCongr hlen1 i)) := by
            rw [hpos_act i]; rfl
          have h2 : (∑ r, if r ≤ i then (u.change fun x => avoid k + x).diff r else 0) =
              ∑ r, if r ≤ finCongr hlen1 i then u.diff r else 0 :=
            Fintype.sum_equiv (finCongr hlen1) _ _ fun r => if_congr Iff.rfl (hdiff_act r) rfl
          have h3 : (∑ r, if r < i then (u.change fun x => avoid k + x).diff r else 0) =
              ∑ r, if r < finCongr hlen1 i then u.diff r else 0 :=
            Fintype.sum_equiv (finCongr hlen1) _ _ fun r => if_congr Iff.rfl (hdiff_act r) rfl
          have hbot : (u.change fun x => avoid k + x).bottom = avoid k + u.bottom := rfl
          change (s.sign * q.realInv (s.sign * (u.change fun x => avoid k + x).pos i)) ^
              (hExponent k ((u.change fun x => avoid k + x).bottom +
                  ∑ r, if r ≤ i then (u.change fun x => avoid k + x).diff r else 0) -
                hExponent k ((u.change fun x => avoid k + x).bottom +
                  ∑ r, if r < i then (u.change fun x => avoid k + x).diff r else 0)) =
            (s.sign * q.realInv (s.sign * u.pos (finCongr hlen1 i))) ^
              (hExponent k (avoid k + u.bottom + ∑ r, if r ≤ finCongr hlen1 i then u.diff r else 0) -
                hExponent k (avoid k + u.bottom + ∑ r, if r < finCongr hlen1 i then u.diff r else 0))
          rw [h1, h2, h3, hbot]
      have hL : profileShoreF k (actWalls p.turned k s.opp) s.opp (changeEnds c) =
          Profile.shoreF k (avoid k - (u.bottom + ∑ i : u.Idx, u.diff i))
            (fun i => u.diff (Fin.rev i))
            (fun i => sideD c (s.sign * u.pos (Fin.rev i)))
            (fun i => (s.sign * q.realInv (s.sign * u.pos (Fin.rev i)))⁻¹) := by
        have hbot : (actWalls p.turned k s.opp).bottom = avoid k - (u.bottom + ∑ i : u.Idx, u.diff i) := by
          simp [actWalls, Profile.turned, Side.opp_opp, Wall.change, Wall.bottom_flip_eq, Wall.top, sub_eq_add_neg, u]
        have htw : actWalls p.turned k s.opp = u.flip.change fun x => avoid k + x := by
          simp [actWalls, Profile.turned, Side.opp_opp, u]
        have hpos_t : ∀ i : (actWalls p.turned k s.opp).Idx,
            (actWalls p.turned k s.opp).pos i = (u.pos (Fin.rev (Fin.cast hlen2 i)))⁻¹ := fun i => by
          have hi_flip : (i : ℕ) < u.flip.steps.length := by
            have := i.2; simpa [actWalls, Profile.turned, Side.opp_opp, Wall.change] using this
          have h1 : (actWalls p.turned k s.opp).pos i = u.flip.pos ⟨i.1, hi_flip⟩ := by
            have := Wall.val_change_pos_eq (u := u.flip) (fun x => avoid k + x)
              (Fin.cast (by rw [htw]) i)
            change ((actWalls p.turned k s.opp).steps[i.1]'i.2).1 = (u.flip.steps[i.1]'hi_flip).1
            simp_rw [htw]; exact this
          rw [h1]
          have hi_u : (i : ℕ) < u.steps.length := by
            have := i.2; simpa [actWalls, Profile.turned, Side.opp_opp, Wall.change, Wall.flip, Wall.reverse] using this
          have h2 := congrArg (fun l : List (ℝ × ℝ) => l[i.1]?) (Wall.flip_steps_eq hu)
          rw [List.getElem?_eq_getElem hi_flip,
            List.getElem?_eq_getElem (by simpa using hi_u), Option.some.injEq] at h2
          have h3 := congrArg Prod.fst h2
          change (u.flip.steps[i.1]'hi_flip).1 = _
          rw [h3]
          have hidx : u.steps.length - 1 - (i : ℕ) = u.steps.length - ((i : ℕ) + 1) := by omega
          unfold Wall.pos
          rw [List.get_eq_getElem]
          simp only [List.getElem_map, List.getElem_reverse, Fin.val_rev, hidx]
          rfl
        have hdiff_t : ∀ i : (actWalls p.turned k s.opp).Idx,
            (actWalls p.turned k s.opp).diff i = u.diff (Fin.rev (Fin.cast hlen2 i)) := fun i => by
          have hi_flip : (i : ℕ) < u.flip.steps.length := by
            have := i.2; simpa [actWalls, Profile.turned, Side.opp_opp, Wall.change] using this
          have h1 : (actWalls p.turned k s.opp).diff i = u.flip.diff ⟨i.1, hi_flip⟩ := by
            have := Wall.diff_change_eq u.flip (fun x => avoid k + x) (Fin.cast (by rw [htw]) i)
            rw [add_sub_add_left_eq_sub, Wall.val_sub_prior_pos (Wall.valid_flip hu)] at this
            change ((actWalls p.turned k s.opp).steps[i.1]'i.2).2 = (u.flip.steps[i.1]'hi_flip).2
            simp_rw [htw]; exact this
          rw [h1]
          have hi_u : (i : ℕ) < u.steps.length := by
            have := i.2; simpa [actWalls, Profile.turned, Side.opp_opp, Wall.change, Wall.flip, Wall.reverse] using this
          have h2 := congrArg (fun l : List (ℝ × ℝ) => l[i.1]?) (Wall.flip_steps_eq hu)
          rw [List.getElem?_eq_getElem hi_flip,
            List.getElem?_eq_getElem (by simpa using hi_u), Option.some.injEq] at h2
          have h3 := congrArg Prod.snd h2
          change (u.flip.steps[i.1]'hi_flip).2 = _
          rw [h3]
          have hidx : u.steps.length - 1 - (i : ℕ) = u.steps.length - ((i : ℕ) + 1) := by omega
          unfold Wall.diff
          rw [List.get_eq_getElem]
          simp only [List.getElem_map, List.getElem_reverse, Fin.val_rev, hidx]
          rfl
        have hsideD_t : ∀ i : (actWalls p.turned k s.opp).Idx,
            sideD (changeEnds c) (s.opp.sign * (actWalls p.turned k s.opp).pos i) =
            sideD c (s.sign * u.pos (Fin.rev (Fin.cast hlen2 i))) := fun i => by
          rw [hpos_t i]
          have hrew : s.opp.sign * (u.pos (Fin.rev (Fin.cast hlen2 i)))⁻¹ =
              -(s.sign * u.pos (Fin.rev (Fin.cast hlen2 i)))⁻¹ := by
            rw [Side.opp_sign, mul_inv, show (s.sign)⁻¹ = s.sign by cases s <;> norm_num [Side.sign]]; ring
          rw [hrew]
          exact sideD_changeEnds hc.2.1 hc.1 hdisj (hray _)
        have hH_t : ∀ i : (actWalls p.turned k s.opp).Idx,
            s.opp.sign * q'.realInv (s.opp.sign * (actWalls p.turned k s.opp).pos i) =
            (s.sign * q.realInv (s.sign * u.pos (Fin.rev (Fin.cast hlen2 i))))⁻¹ := fun i => by
          rw [hpos_t i]
          have hray' : s.opp.sign * (u.pos (Fin.rev (Fin.cast hlen2 i)))⁻¹ ∈ s.opp.ray := by
            show 0 < s.opp.sign * (s.opp.sign * (u.pos _ )⁻¹)
            rw [← mul_assoc, Side.sign_sq, one_mul]; exact inv_pos.2 (hu.2 _)
          rw [hreal_ce _ hray']
          have hrew : -(s.opp.sign * (u.pos (Fin.rev (Fin.cast hlen2 i)))⁻¹)⁻¹ =
              s.sign * u.pos (Fin.rev (Fin.cast hlen2 i)) := by
            rw [mul_inv, inv_inv, Side.opp_sign, show (-s.sign)⁻¹ = -s.sign by cases s <;> norm_num [Side.sign]]; ring
          rw [hrew, Side.opp_sign, mul_inv, show (s.sign)⁻¹ = s.sign by cases s <;> norm_num [Side.sign]]; ring
        dsimp only [profileShoreF, Profile.shoreF]
        rw [hbot]
        congr 1
        · congr 1
          · refine Fintype.prod_equiv (finCongr hlen2) _ _ fun i => ?_
            simp only [finCongr_apply, hdiff_t, hsideD_t]
          · refine Fintype.prod_equiv (finCongr hlen2) _ _ fun i =>
              Fintype.prod_equiv (finCongr hlen2) _ _ fun j =>
              if_congr Iff.rfl ?_ rfl
            change (1 - s.opp.sign * q'.realInv (s.opp.sign * (actWalls p.turned k s.opp).pos i) /
                (s.opp.sign * q'.realInv (s.opp.sign * (actWalls p.turned k s.opp).pos j))) ^
                ((actWalls p.turned k s.opp).diff i * (actWalls p.turned k s.opp).diff j / (2 * k)) =
              (1 - (s.sign * q.realInv (s.sign * u.pos (Fin.rev (Fin.cast hlen2 i))))⁻¹ /
                (s.sign * q.realInv (s.sign * u.pos (Fin.rev (Fin.cast hlen2 j))))⁻¹) ^
                (u.diff (Fin.rev (Fin.cast hlen2 i)) * u.diff (Fin.rev (Fin.cast hlen2 j)) / (2 * k))
            rw [hH_t i, hH_t j, hdiff_t i, hdiff_t j]
        · refine Fintype.prod_equiv (finCongr hlen2) _ _ fun i => ?_
          have h1 : s.opp.sign * q'.realInv (s.opp.sign * (actWalls p.turned k s.opp).pos i) =
              (s.sign * q.realInv (s.sign * u.pos (Fin.rev (finCongr hlen2 i))))⁻¹ := by
            simpa only [finCongr_apply] using hH_t i
          have h2 : (∑ r, if r ≤ i then (actWalls p.turned k s.opp).diff r else 0) =
              ∑ r, if r ≤ finCongr hlen2 i then u.diff (Fin.rev r) else 0 :=
            Fintype.sum_equiv (finCongr hlen2) _ _ fun r => if_congr Iff.rfl (hdiff_t r) rfl
          have h3 : (∑ r, if r < i then (actWalls p.turned k s.opp).diff r else 0) =
              ∑ r, if r < finCongr hlen2 i then u.diff (Fin.rev r) else 0 :=
            Fintype.sum_equiv (finCongr hlen2) _ _ fun r => if_congr Iff.rfl (hdiff_t r) rfl
          rw [h1, h2, h3]
      rw [hL, hR]
      exact Profile.shoreF_turned_actual_eq k u.bottom u.diff
        (fun i => sideD c (s.sign * u.pos i))
        (fun i => s.sign * q.realInv (s.sign * u.pos i))
        (fun i => hHpos (u.pos i) (hu.2 i))
    · rw [if_neg (fun h => hs (hreq.1 h)), if_neg hs]
  unfold profileF
  rw [mul_comm]
  have hL : (if p.turned.required Side.left then profileShoreF k (actWalls p.turned k Side.left) Side.left (changeEnds c) else 1) =
      (if p.required Side.right then profileShoreF k (actWalls p k Side.right) Side.right c else 1) :=
    (if_congr Iff.rfl rfl rfl).trans (hshore .right)
  have hR : (if p.turned.required Side.right then profileShoreF k (actWalls p.turned k Side.right) Side.right (changeEnds c) else 1) =
      (if p.required Side.left then profileShoreF k (actWalls p k Side.left) Side.left c else 1) :=
    (if_congr Iff.rfl rfl rfl).trans (hshore .left)
  rw [hR, hL]

/-- On `p.isMiddle c`, `profileF p k (singWalls p k) c / profileF p.turned k (singWalls p.turned k) (changeEnds c)`
equals `powers k (p.singleProtectedWord k) (changeEnds c)`! -/
theorem profileF_sing_div_turned_eq_powers {k : ℝ} {p : Profile} (hp : p.valid) {c : Curve}
    (hc : p.isMiddle c) :
    profileF p k (singWalls p k) c /
      profileF p.turned k (singWalls p.turned k) (changeEnds c) =
    powers k (Profile.singleProtectedWord p k) (changeEnds c) := by
  have hshore : ∀ s : Side,
      (if p.required s then profileShoreF k (singWalls p k s) s c else 1) /
      (if p.turned.required s.opp then profileShoreF k (singWalls p.turned k s.opp) s.opp (changeEnds c) else 1) =
      sideTilt k ((Profile.singleProtectedWord p k).atSide s) (changeEnds c) := by
    intro s
    have hreq : p.turned.required s.opp ↔ p.required s := by
      rw [Profile.required_turned, Side.opp_opp]
    have hat : (Profile.singleProtectedWord p k).atSide s =
        if p.required s then (Profile.singleWall k (p.wall s)).marks s else [(0, p.r)] := by
      cases s <;> rfl
    by_cases hs : p.required s
    · rw [if_pos hs, if_pos (hreq.2 hs), hat, if_pos hs]
      set u := p.wall s
      have hu : u.valid := hp.1 s
      have hdisj := hc.2.2.2 s hs
      have hray : s.sign * 1 ∈ s.ray := by
        show 0 < s.sign * (s.sign * 1); rw [← mul_assoc, Side.sign_sq, one_mul]; exact one_pos
      have hD_ce : sideD (changeEnds c) (-(s.sign * 1)⁻¹) = sideD c (s.sign * 1) :=
        sideD_changeEnds hc.2.1 hc.1 hdisj hray
      simp only [mul_one] at hD_ce
      have hD_pos : 0 < sideD c (s.sign * 1) := sideD_pos_of_avoid hc.2.1 hc.1 hdisj hray
      obtain ⟨hq, hqside, -⟩ := full_ray_pocket hc.2.1 hc.1 hdisj
      have hq1 : s.sign * (incident c s.sign).realInv (s.sign * 1) = 1 := by
        rw [mul_one, N6_6.realInv_at hq, hqside, Side.sign_sq]
      simp only [mul_one] at hq1
      obtain ⟨hq', hq'side, -⟩ := full_ray_pocket (N6_6Pocket.simple_changeEnds hc.2.1) (by
        refine ⟨?_, ?_, ?_⟩
        · rw [N17_2Ends.start_changeEnds, hc.1.2.1]; exact N6_3.exchange_pole
        · rw [N17_2Ends.finish_changeEnds, hc.1.1]; exact N6_3.exchange_zero
        · rw [N6_6Pocket.trace_changeEnds]
          exact (image_mono hc.1.2.2).trans (by
            rintro _ ⟨z, hz, rfl⟩; exact exchange_mem_closure_half hz)) (by
        rw [N6_6Pocket.trace_changeEnds, ← exchange_physicalRay_eq_opp s]
        exact hdisj.image N7_1C.exchange_injective.injOn (subset_univ _) (subset_univ _))
      have hq'1 : s.opp.sign * (incident (changeEnds c) s.opp.sign).realInv (s.opp.sign * 1) = 1 := by
        rw [mul_one, N6_6.realInv_at hq', hq'side, Side.sign_sq]
      simp only [mul_one] at hq'1
      have hbot_t : |(p.turned.wall s.opp).bottom| = |u.top| := by
        simp [Profile.turned, Side.opp_opp, Wall.bottom_flip_eq, abs_neg, u]
      have htop_t : |(p.turned.wall s.opp).top| = |u.bottom| := by
        simp [Profile.turned, Side.opp_opp, Wall.top_flip_eq hu, abs_neg, u]
      have h1 : profileShoreF k (singWalls p k s) s c =
          sideD c (s.sign * 1) ^ hExponent k (|u.top| - |u.bottom|) := by
        dsimp only [profileShoreF, singWalls, Profile.singleWall, Profile.shoreF, Wall.pos, Wall.diff]
        change ((∏ x : Fin 1, _) * ∏ x : Fin 1, ∏ y : Fin 1, _) * ∏ x : Fin 1, _ = _
        simp only [Fin.prod_univ_one, Fin.sum_univ_one, lt_self_iff_false, ↓reduceIte, mul_one,
          List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, hq1, Real.one_rpow,
          le_refl, sub_self, mul_zero]
        dsimp only [u]
      have h2 : profileShoreF k (singWalls p.turned k s.opp) s.opp (changeEnds c) =
          sideD c (s.sign * 1) ^ hExponent k (-(|u.top| - |u.bottom|)) := by
        dsimp only [profileShoreF, singWalls, Profile.singleWall, Profile.shoreF, Wall.pos, Wall.diff]
        have hrew : s.opp.sign = -s.sign⁻¹ := by
          cases s <;> norm_num [Side.opp, Side.sign]
        change ((∏ x : Fin 1, _) * ∏ x : Fin 1, ∏ y : Fin 1, _) * ∏ x : Fin 1, _ = _
        simp only [Fin.prod_univ_one, Fin.sum_univ_one, lt_self_iff_false, ↓reduceIte, mul_one,
          List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, hbot_t, htop_t, hq'1, Real.one_rpow,
          le_refl, sub_self, mul_zero]
        rw [hrew, hD_ce]; simp only [show |u.bottom| - |u.top| = -(|u.top| - |u.bottom|) by ring]
      have h3 : sideTilt k ((Profile.singleWall k u).marks s) (changeEnds c) =
          sideD c (s.sign * 1) ^ reversalExponent k (-(|u.top| - |u.bottom|)) := by
        dsimp only [sideTilt, Profile.singleWall, Wall.marks]
        change (∏ i : Fin 2, _) = _
        rw [Fin.prod_univ_two]
        have hne : s.sign ≠ 0 := N6_6Pocket.sign_ne_zero s
        simp only [Fin.isValue, Fin.val_zero, Fin.val_one, List.get_eq_getElem,
          List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.map_nil,
          mul_zero, mul_one, hne, ↓reduceIte, one_mul, hD_ce]
      rw [h1, h2, h3, ← Real.rpow_sub hD_pos, hExponent_sub_neg]
    · rw [if_neg hs, if_neg (fun h => hs (hreq.1 h)), div_one, hat, if_neg hs]
      unfold sideTilt; simp
  unfold profileF powers
  rw [mul_comm (if p.turned.required .left then _ else 1), mul_div_mul_comm]
  have hL : (if p.required Side.left then profileShoreF k (singWalls p k Side.left) Side.left c else 1) /
      (if p.turned.required Side.right then profileShoreF k (singWalls p.turned k Side.right) Side.right (changeEnds c) else 1) =
      sideTilt k ((Profile.singleProtectedWord p k).atSide Side.left) (changeEnds c) :=
    (congrArg (fun d => _ / d) (if_congr Iff.rfl rfl rfl)).trans (hshore .left)
  have hR : (if p.required Side.right then profileShoreF k (singWalls p k Side.right) Side.right c else 1) /
      (if p.turned.required Side.left then profileShoreF k (singWalls p.turned k Side.left) Side.left (changeEnds c) else 1) =
      sideTilt k ((Profile.singleProtectedWord p k).atSide Side.right) (changeEnds c) :=
    (congrArg (fun d => _ / d) (if_congr Iff.rfl rfl rfl)).trans (hshore .right)
  rw [hL, hR, mul_comm]; rfl

end IGBlueprint.Lib.N7_2Pocket
