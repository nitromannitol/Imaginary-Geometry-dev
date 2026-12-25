import IGBlueprint.Lib.PrintedP16CutoffClosing

/-!
# Components cut off by the path: the mean on the component

`theoremB_of` is `TheoremB` from the pieces `K6`, `Step8` and `Step10`. The explicit limit of
`Step10` gives harmonicity and boundedness. The boundary values come from `Step8` on compact arcs of
the two sides; one arc through the mark shows that the two sides have the same constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric InnerProductSpace
open scoped NNReal Real

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib

/-! ### The angle `arg (1 - x / w)` -/

theorem one_sub_div_mem {w x : ℂ} (hw : ‖w‖ = 1) (hx : ‖x‖ ≤ 1) (hne : x ≠ w) :
    1 - x / w ∈ Complex.slitPlane := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
  have hz : ‖x / w‖ ≤ 1 := by rwa [norm_div, hw, div_one]
  refine Or.inl ?_
  rw [Complex.sub_re, Complex.one_re, sub_pos]
  by_contra hcon
  have hre : (x / w).re = 1 :=
    le_antisymm ((Complex.re_le_norm _).trans hz) (not_lt.1 hcon)
  have him : (x / w).im = 0 := by
    have h1 : Complex.normSq (x / w) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg _) hz
    rw [Complex.normSq_apply, hre] at h1
    exact mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg _))
  have h1 : x / w = 1 := Complex.ext hre him
  exact hne ((div_eq_one_iff_eq hw0).1 h1)

theorem harmonicAt_angle {w x : ℂ} (hw : ‖w‖ = 1) (hx : ‖x‖ < 1) :
    HarmonicAt (fun y : ℂ => (1 - y / w).arg) x := by
  have hne : x ≠ w := fun h => by
    rw [h, hw] at hx
    exact lt_irrefl _ hx
  have h : AnalyticAt ℂ (fun y : ℂ => Complex.log (1 - y / w)) x :=
    (analyticAt_const.sub (analyticAt_id.div_const)).clog (one_sub_div_mem hw hx.le hne)
  have e : (fun y : ℂ => (1 - y / w).arg) = fun y => (Complex.log (1 - y / w)).im :=
    funext fun y => (Complex.log_im _).symm
  rw [e]
  exact h.harmonicAt_im

theorem continuousAt_angle {w x : ℂ} (hw : ‖w‖ = 1) (hx : ‖x‖ ≤ 1) (hne : x ≠ w) :
    ContinuousAt (fun y : ℂ => (1 - y / w).arg) x :=
  ContinuousAt.comp (g := Complex.arg) (f := fun y : ℂ => 1 - y / w)
    (Complex.continuousAt_arg (one_sub_div_mem hw hx hne))
    (continuousAt_const.sub (continuousAt_id.div_const w))

/-! ### One constant for one side -/

theorem bdry_unique_real {f : ℂ → ℝ} {u a b : ℝ} (ha : BdryValue f u a) (hb : BdryValue f u b) :
    a = b := by
  have := neBot_circle (cis_on_circle u)
  exact tendsto_nhds_unique ha hb

/-- If each compact arc of `(a, b)` has the data `f` up to a period, then one period serves the
whole interval. -/
theorem one_constant {p : Seed} {H : ℝ → ℂ → ℝ} {S a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (h : ∀ α β, a < α → α ≤ β → β < b → ∃ c, period p c ∧
      ∀ᶠ t in 𝓝[<] S, ∀ u ∈ Icc α β, BdryValue (H t) u (f u + c)) :
    ∃ c, period p c ∧ ∀ u ∈ Ioo a b, ∀ᶠ t in 𝓝[<] S, BdryValue (H t) u (f u + c) := by
  obtain ⟨u₀, ha, hb⟩ := exists_between hab
  obtain ⟨c, hc, h0⟩ := h u₀ u₀ ha le_rfl hb
  refine ⟨c, hc, fun u hu => ?_⟩
  obtain ⟨c', -, h1⟩ := h (min u u₀) (max u u₀) (lt_min hu.1 ha) min_le_max (max_lt hu.2 hb)
  obtain ⟨t, ht0, ht1⟩ := (h0.and h1).exists
  have e : c = c' := by
    have := bdry_unique_real (ht0 u₀ ⟨le_rfl, le_rfl⟩) (ht1 u₀ ⟨min_le_right _ _, le_max_right _ _⟩)
    linarith
  rw [e]
  exact h1.mono fun t ht => ht u ⟨min_le_left _ _, le_max_left _ _⟩

/-! ### `TheoremB` -/

theorem theoremB_of (h6 : K6) (h8 : Step8) (h10 : Step10) : TheoremB := by
  intro p e s V F LF LD uP m hp hadm _ hV hF hB hsides
  obtain ⟨hSs, h⟩ := atCutOf e s V F hadm.1 hV hF
  obtain ⟨hunif, k, hk⟩ := h10 p e s V F LF LD uP m hp hadm hV hF hB hsides
  set S := e.loss (F 0) with hS
  have hc : e.coherentTo S := fun a b hab hb => hadm.2 a b hab (hb.trans hSs)
  obtain ⟨hm1, hm2⟩ := hsides.2.1
  have hgood : ∀ Z ∈ circle, Z ≠ cis uP → ∃ t < S, Z ∈ good e F S t := by
    obtain ⟨uQ, -, -, hg, -, -⟩ := h6 e F S h
    rw [closingEnd e F S uP m uQ h hsides hg]
    exact hg
  set G : ℂ → ℝ := corrected p F LF LD (e.mean p s) with hG
  set Φ : ℂ → ℝ := fun x => k - 2 / Real.sqrt p.q * (1 - x / cis uP).arg -
    p.ρ / Real.sqrt p.q * (1 - x / cis m).arg + 2 * p.a * (1 - x / cis uP).arg with hΦ
  -- the values on the circle pass to the limit
  have transfer : ∀ u v : ℝ, cis u ≠ cis uP → cis u ≠ cis m →
      (∀ᶠ t in 𝓝[<] S, BdryValue (Ht p e F LF LD t) u v) → BdryValue G u v := by
    intro u v h1 h2 hev
    have := neBot_circle (cis_on_circle u)
    have hcont : ContinuousAt Φ (cis u) := by
      have a1 := continuousAt_angle (norm_cis_one uP) (norm_cis_one u).le h1
      have a2 := continuousAt_angle (norm_cis_one m) (norm_cis_one u).le h2
      exact ((continuousAt_const.sub (a1.const_mul _)).sub (a2.const_mul _)).add
        (a1.const_mul _)
    have hL : Tendsto G (𝓝[D] cis u) (𝓝 (Φ (cis u))) := by
      refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (hk x hx).symm
    have heq : Φ (cis u) = v := by
      refine eq_of_forall_dist_le fun ε hε => ?_
      set δ : ℝ := min (dist (cis u) (cis uP)) (dist (cis u) (cis m)) / 2 with hδdef
      have hd1 : 0 < dist (cis u) (cis uP) := dist_pos.2 h1
      have hd2 : 0 < dist (cis u) (cis m) := dist_pos.2 h2
      have hδ : 0 < δ := half_pos (lt_min hd1 hd2)
      have hfar : ∀ w, δ < dist (cis u) w → w ∉ closedBall (cis u) δ := fun w hw hmem => by
        rw [mem_closedBall, dist_comm] at hmem
        exact absurd hmem (not_le.2 hw)
      have hJ : closedBall (cis u) δ ∩ closure D ⊆ closure D \ {cis uP, cis m} := by
        rintro x ⟨hx, hxD⟩
        refine ⟨hxD, ?_⟩
        rintro (rfl | rfl)
        · refine hfar _ ?_ hx
          have := min_le_left (dist (cis u) (cis uP)) (dist (cis u) (cis m))
          linarith
        · refine hfar _ ?_ hx
          have := min_le_right (dist (cis u) (cis uP)) (dist (cis u) (cis m))
          linarith
      have hU := Metric.tendstoUniformlyOn_iff.1
        (hunif _ ((isCompact_closedBall (cis u) δ).inter_right isClosed_closure) hJ) ε hε
      obtain ⟨t, htU, htv⟩ := (hU.and hev).exists
      refine le_of_tendsto (hL.dist htv) ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (closedBall_mem_nhds (cis u) hδ)] with x hxD hxb
      exact (htU x ⟨⟨hxb, subset_closure hxD⟩, hxD⟩).le
    rwa [heq] at hL
  -- the data of one side on a compact arc
  have times : ∀ α β, uP < α → β < uP + fullTurn → ∃ t < S, ∀ u ∈ Icc α β, cis u ∈ good e F S t :=
    fun α β hα hβ => common_time h fun u hu =>
      hgood _ (cis_on_circle u) (cis_ne (hα.trans_le hu.1) (hu.2.trans_lt hβ))
  have arcR : ∀ α β, uP < α → α ≤ β → β < m → ∃ c, period p c ∧
      ∀ᶠ t in 𝓝[<] S, ∀ u ∈ Icc α β,
        BdryValue (Ht p e F LF LD t) u (rightData p u - p.r + c) := by
    intro α β hα hαβ hβ
    obtain ⟨t₁, ht₁, hg⟩ := times α β hα (hβ.trans_le hm2)
    obtain ⟨t₀, ho, ht₀⟩ :=
      ((hsides.2.2.1 α β hα hαβ hβ).and (Ioo_mem_nhdsLT ht₁)).exists
    have hg0 : ∀ u ∈ Icc α β, cis u ∈ good e F S t₀ :=
      fun u hu => k3 e F S t₁ t₀ h ht₀.1.le ht₀.2 (hg u hu)
    obtain ⟨-, x, -, -, hx⟩ := ho
    obtain ⟨c, hcp, hv⟩ := (h8 p e F LF LD S t₀ α β hp h hc hB ht₀.2 hαβ (by linarith) hg0).2.1
      fun u hu => ⟨x u, (hx u hu).1, (hx u hu).2.1⟩
    refine ⟨c, hcp, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht using hv t ⟨ht.1.le, ht.2⟩
  have arcL : ∀ α β, m < α → α ≤ β → β < uP + fullTurn → ∃ c, period p c ∧
      ∀ᶠ t in 𝓝[<] S, ∀ u ∈ Icc α β,
        BdryValue (Ht p e F LF LD t) u (leftData p u + c) := by
    intro α β hα hαβ hβ
    obtain ⟨t₁, ht₁, hg⟩ := times α β (hm1.trans_lt hα) hβ
    obtain ⟨t₀, ho, ht₀⟩ :=
      ((hsides.2.2.2.1 α β hα hαβ hβ).and (Ioo_mem_nhdsLT ht₁)).exists
    have hg0 : ∀ u ∈ Icc α β, cis u ∈ good e F S t₀ :=
      fun u hu => k3 e F S t₁ t₀ h ht₀.1.le ht₀.2 (hg u hu)
    obtain ⟨-, x, -, -, hx⟩ := ho
    obtain ⟨c, hcp, hv⟩ := (h8 p e F LF LD S t₀ α β hp h hc hB ht₀.2 hαβ (by linarith) hg0).1
      fun u hu => ⟨x u, (hx u hu).1, (hx u hu).2.1⟩
    refine ⟨c, hcp, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht using hv t ⟨ht.1.le, ht.2⟩
  -- one constant for both sides
  have period_zero : period p 0 := ⟨0, 0, by simp⟩
  have sides : ∃ c, period p c ∧
      (∀ u ∈ Ioo uP m, ∀ᶠ t in 𝓝[<] S,
        BdryValue (Ht p e F LF LD t) u (rightData p u - p.r + c)) ∧
      ∀ u ∈ Ioo m (uP + fullTurn), ∀ᶠ t in 𝓝[<] S,
        BdryValue (Ht p e F LF LD t) u (leftData p u + c) := by
    have R : uP < m → ∃ c, period p c ∧ ∀ u ∈ Ioo uP m, ∀ᶠ t in 𝓝[<] S,
        BdryValue (Ht p e F LF LD t) u (rightData p u - p.r + c) :=
      fun hlt => one_constant (f := fun u => rightData p u - p.r) hlt arcR
    have L : m < uP + fullTurn → ∃ c, period p c ∧ ∀ u ∈ Ioo m (uP + fullTurn),
        ∀ᶠ t in 𝓝[<] S, BdryValue (Ht p e F LF LD t) u (leftData p u + c) :=
      fun hlt => one_constant (f := leftData p) hlt arcL
    rcases hm1.lt_or_eq with hlt1 | heq1
    · rcases hm2.lt_or_eq with hlt2 | heq2
      · obtain ⟨cR, hcR, hR⟩ := R hlt1
        obtain ⟨cL, -, hL⟩ := L hlt2
        have hmne : cis m ≠ cis uP := cis_ne hlt1 hlt2
        obtain ⟨t₁, ht₁, hg⟩ := hgood _ (cis_on_circle m) hmne
        obtain ⟨d, hd, hdsub⟩ := Metric.eventually_nhds_iff.1 (good_nhds h ht₁ hg)
        set δ : ℝ := min (min (d / 2) (min (m - uP) (uP + fullTurn - m) / 2)) 1 with hδdef
        have hδ : 0 < δ :=
          lt_min (lt_min (half_pos hd) (half_pos (lt_min (by linarith) (by linarith)))) one_pos
        have hδd : δ ≤ d / 2 := (min_le_left _ _).trans (min_le_left _ _)
        have hδm : δ ≤ min (m - uP) (uP + fullTurn - m) / 2 :=
          (min_le_left _ _).trans (min_le_right _ _)
        have hδR : δ ≤ (m - uP) / 2 := by
          have := min_le_left (m - uP) (uP + fullTurn - m)
          linarith
        have hδL : δ ≤ (uP + fullTurn - m) / 2 := by
          have := min_le_right (m - uP) (uP + fullTurn - m)
          linarith
        have hδ1 : δ ≤ 1 := min_le_right _ _
        have hturn : 2 < fullTurn := by
          unfold fullTurn
          linarith [Real.pi_gt_three]
        obtain ⟨t₀, hmark, ht₀⟩ :=
          ((hsides.2.2.2.2 ⟨hlt1, hlt2⟩).and (Ioo_mem_nhdsLT ht₁)).exists
        have hg0 : ∀ u ∈ Icc (m - δ) (m + δ), cis u ∈ good e F S t₀ := by
          intro u hu
          refine k3 e F S t₁ t₀ h ht₀.1.le ht₀.2 (hdsub ?_)
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hu.1, hu.2]
        obtain ⟨c, -, hv⟩ := (h8 p e F LF LD S t₀ (m - δ) (m + δ) hp h hc hB ht₀.2
          (by linarith) (by linarith) hg0).2.2 m ⟨by linarith, by linarith⟩ hmark
        have hev : ∀ᶠ t in 𝓝[<] S, t ∈ Ico t₀ S := by
          filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht using ⟨ht.1.le, ht.2⟩
        have eR : cR = c := by
          obtain ⟨t, hta, htb⟩ := ((hR (m - δ / 2) ⟨by linarith, by linarith⟩).and hev).exists
          have := bdry_unique_real hta ((hv t htb).1 (m - δ / 2) ⟨by linarith, by linarith⟩)
          linarith
        have eL : cL = c := by
          obtain ⟨t, hta, htb⟩ := ((hL (m + δ / 2) ⟨by linarith, by linarith⟩).and hev).exists
          have := bdry_unique_real hta ((hv t htb).2 (m + δ / 2) ⟨by linarith, by linarith⟩)
          linarith
        refine ⟨cR, hcR, hR, ?_⟩
        rw [eR, ← eL]
        exact hL
      · obtain ⟨cR, hcR, hR⟩ := R hlt1
        exact ⟨cR, hcR, hR, fun u hu => absurd (hu.1.trans hu.2) (heq2 ▸ lt_irrefl _)⟩
    · have hlt2 : m < uP + fullTurn := by
        rw [← heq1]
        linarith [fullTurn_pos]
      obtain ⟨cL, hcL, hL⟩ := L hlt2
      exact ⟨cL, hcL, fun u hu => absurd (hu.1.trans hu.2) (heq1 ▸ lt_irrefl _), hL⟩
  obtain ⟨c, hcp, hR, hL⟩ := sides
  refine ⟨c, hcp, ?_, ?_, ⟨fun u hu => ?_, fun u hu => ?_⟩, ⟨hR, hL⟩⟩
  · -- harmonic
    show HarmonicOnNhd G D
    intro x hx
    have hx1 := mem_D.1 hx
    have a1 := harmonicAt_angle (norm_cis_one uP) hx1
    have a2 := harmonicAt_angle (norm_cis_one m) hx1
    have hΦh : HarmonicAt Φ x :=
      (((harmonicAt_const k).sub (a1.const_smul (c := 2 / Real.sqrt p.q))).sub
        (a2.const_smul (c := p.ρ / Real.sqrt p.q))).add (a1.const_smul (c := 2 * p.a))
    refine (harmonicAt_congr_nhds ?_).1 hΦh
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using (hk y hy).symm
  · -- bounded
    refine ⟨|k| + |2 / Real.sqrt p.q| * π + |p.ρ / Real.sqrt p.q| * π + |2 * p.a| * π,
      fun x hx => ?_⟩
    show |G x| ≤ _
    rw [hk x hx]
    have b : ∀ (a : ℝ) (z : ℂ), |a * z.arg| ≤ |a| * π := fun a z => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi z) (abs_nonneg a)
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add le_rfl (b _ _))) (b _ _))) (b _ _))
  · -- the right side
    refine transfer u _ (cis_ne hu.1 (hu.2.trans_le hm2)) ?_ (hR u hu)
    exact (cis_ne hu.2 (by linarith [hu.1])).symm
  · -- the left side
    refine transfer u _ (cis_ne (hm1.trans_lt hu.1) hu.2) ?_ (hL u hu)
    exact cis_ne hu.1 (by linarith [hu.2])

end IGBlueprint.PrintedIV.Cutoff
