import IGBlueprint.Lib.N34_4SlotDefs
import IGBlueprint.Lib.CurveMeasCore

/-!
# Node 34.4: every slot of the full lines is read by a code on the visible passages

`code_of_slot44` moves a slot of the two gate lines at a captured contact to the visible passages
of a corridor. The clock `uq` on the observed receiver arc and the radius `r` are chosen before the
slot; the time `q` before the landing is chosen after it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4

theorem tendsto_gt_of_sub44 {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto φ (𝓝[>] s) (𝓝[>] (φ s)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(h.φ_tendsto_nhds hs).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs)] with x hx hx1
  exact h.hφ_mono ⟨hs.1.le, hs.2.le⟩ ⟨hx1.1.le, hx1.2.le⟩ hx

theorem tendsto_lt_of_sub44 {a' a : Passage} {φ ψ : ℝ → ℝ} {T s : ℝ}
    (h : MonoSubPassage a' a φ ψ T) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Tendsto φ (𝓝[<] s) (𝓝[<] (φ s)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(h.φ_tendsto_nhds hs).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs)] with x hx hx1
  exact h.hφ_mono ⟨hx1.1.le, hx1.2.le⟩ ⟨hs.1.le, hs.2.le⟩ hx

/-- A simple curve which passes through a finite point before the time `u` stays away from it
after `u`. -/
theorem far_tail44 {c : Curve} (hc : c.Simple) {s u : ℝ} (hs : 0 ≤ s) (hsu : s < u) (hu : u ≤ 1)
    {p0 : ℂ} (hp0 : p0 ≠ 0) (hval : value (c.run s) = p0) :
    ∃ r > 0, ∀ x ∈ Icc u 1, value (c.run x) ∉ ball p0 r := by
  have hcs : c.run s = pt p0 := by
    revert hval
    generalize c.run s = w
    induction w using OnePoint.rec with
    | infty => exact fun h => absurd h.symm hp0
    | coe z => exact fun h => congrArg _ h
  set K : Set Sph := c.run '' Icc u 1 with hK
  have hKc : IsClosed K :=
    (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed
  have hmem : pt p0 ∉ K := by
    rintro ⟨x, hx, hxp⟩
    have h1 : x = s := hc ⟨(hs.trans hsu.le).trans hx.1, hx.2⟩ ⟨hs, hsu.le.trans hu⟩
      (hxp.trans hcs.symm)
    exact absurd (h1 ▸ hx.1) (not_le.2 hsu)
  have hopen : IsOpen ((fun z : ℂ => (pt z : Sph)) ⁻¹' Kᶜ) :=
    hKc.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen p0 hmem
  refine ⟨min r ‖p0‖, lt_min hr (norm_pos_iff.2 hp0), fun x hx hmem' => ?_⟩
  have h2 : ∀ w : Sph, c.run x = w → value w ∈ ball p0 (min r ‖p0‖) → False := by
    intro w hw hv
    induction w using OnePoint.rec with
    | infty =>
      have h0 : (0 : ℂ) ∈ ball p0 (min r ‖p0‖) := hv
      rw [mem_ball, dist_zero_left] at h0
      exact absurd (h0.trans_le (min_le_right _ _)) (lt_irrefl _)
    | coe z =>
      exact hball (ball_subset_ball (min_le_left _ _) hv) ⟨x, hx, hw⟩
  exact h2 _ rfl hmem'

/-- The visible record of a full record whose times lie in the visible clocks. -/
theorem valid_pull44 {a' a b' b : Passage} {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ} {T₁ T₂ : ℝ} {e : Side}
    (ha : MonoSubPassage a' a φ₁ ψ₁ T₁) (hb : MonoSubPassage b' b φ₂ ψ₂ T₂) (R : RecordCap)
    (hval : R.valid e a b) {o i f uq : ℝ} (ho : o ∈ Ioo (0 : ℝ) 1) (hi : i ∈ Ioo (0 : ℝ) 1)
    (hf : f ∈ Ioo (0 : ℝ) 1) (hoq : o < uq) (hq : a'.gateArc uq)
    (hφo : φ₁ o = R.old) (hφi : φ₂ i = R.incoming) (hφf : φ₂ f = R.finish)
    (hdisj : Disjoint (R.chart.f '' halfDisk 2)
      (a'.pos '' Icc 0 uq ∪ b'.pos '' Icc 0 i))
    (hopp : R.chart.f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-2) 2)) ⊆ a'.pos '' Ioc o uq)
    (hray : R.chart.f '' (Complex.ofReal '' (e.ray ∩ Icc (-2) 2)) ⊆ b'.pos '' Ico 0 i) :
    (⟨R.chart, R.arg, o, i, f⟩ : RecordCap).valid e a' b' := by
  obtain ⟨hr2, hlift, haold, hbfin, hinc, ⟨x, y, hreal, hcal⟩, hmapsH, -, -, hball, hcirc⟩ := hval
  have hou : o ∈ unitInterval := ⟨ho.1.le, ho.2.le⟩
  have hiu : i ∈ unitInterval := ⟨hi.1.le, hi.2.le⟩
  have hfu : f ∈ unitInterval := ⟨hf.1.le, hf.2.le⟩
  have hif : i < f := by
    refine (hb.hφ_mono.lt_iff_lt hiu hfu).1 ?_
    rw [hφi, hφf]
    exact hinc.2
  obtain ⟨hVr, hVc, hVi, hVd, hVL, hfa0, hfb0, htx, hty, hfx, hfy⟩ := hreal
  refine ⟨hr2, hlift, (ha.gateArc_iff ho.1.le ho.2).2 (hφo.symm ▸ haold),
    (hb.gateArc_iff hf.1.le hf.2).2 (hφf.symm ▸ hbfin), ⟨hi.1, hif⟩,
    ⟨x ∘ φ₁, y ∘ φ₂, ?_, ?_⟩, hmapsH, ⟨uq, hoq, hq, hdisj, hopp⟩, hray, ?_, ?_⟩
  · refine ⟨hVr, hVc, hVi, hVd, hVL, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfa0, ha.hpos o hou, hφo]
    · rw [hfb0, hb.hpos i hiu, hφi]
    · exact htx.comp (hφo ▸ tendsto_gt_of_sub44 ha ho)
    · exact hty.comp (hφi ▸ tendsto_lt_of_sub44 hb hi)
    · filter_upwards [(hφo ▸ tendsto_gt_of_sub44 ha ho).eventually hfx,
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ho)] with v hv hv1
      exact ⟨hv.1, hv.2.trans (ha.hpos v ⟨hv1.1.le, hv1.2.le⟩).symm⟩
    · filter_upwards [(hφi ▸ tendsto_lt_of_sub44 hb hi).eventually hfy,
        nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hi)] with v hv hv1
      exact ⟨hv.1, hv.2.trans (hb.hpos v ⟨hv1.1.le, hv1.2.le⟩).symm⟩
  · have hlt : ∀ᶠ v in 𝓝[<] i, v < i := self_mem_nhdsWithin
    filter_upwards [(hφi ▸ tendsto_lt_of_sub44 hb hi).eventually hcal, hlt,
      nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hi)] with v hv hv2 hv1
    change b'.arg v i - _ = _
    rw [hb.harg v i hv1.1.le hv2 hi.2, hφi]
    exact hv
  · intro t ht
    have htu : t ∈ unitInterval := ⟨hi.1.le.trans ht.1, ht.2.le.trans hf.2.le⟩
    change b'.pos t ∈ _
    rw [hb.hpos t htu]
    refine hball _ ⟨?_, ?_⟩
    · rw [← hφi]
      exact hb.hφ_mono.monotoneOn hiu htu ht.1
    · rw [← hφf]
      exact hb.hφ_mono htu hfu ht.2
  · change b'.pos f ∈ _
    rw [hb.hpos f hfu, hφf]
    exact hcirc

/-- Every slot of the full lines at a captured contact is read by a code on the visible passages.
The clock `uq` and the three constants are chosen before the slot. -/
theorem code_of_slot44 {δ_col k : ℝ} {g : GatePair} (p : CorridorNestSpec g δ_col) (F : Policy44)
    (e : Side) {a' b' : Passage} (h : HField) {φ₁ φ₂ : ℝ → ℝ}
    (hC : PairClock p a' b' (g.first k h) (g.second k h) φ₁ φ₂)
    (hsim : (g.steps.line k g.x g.α h).Simple)
    (hinj : InjOn (g.first k h).pos (Ico 0 1)) (hTa : Tame44 a') (hTb : Tame44 b')
    {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hq : (s, t) ∈ a'.gateContacts b') (hcap : p.captures a' b' (s, t))
    (hu : ∃ u > φ₁ s, (g.first k h).gateArc u) (hv : ∃ v > φ₂ t, (g.second k h).gateArc v) :
    ∃ uq : ℚ, ∃ u > φ₁ s, ∃ v > φ₂ t, ∃ r > 0,
      (g.first k h).gateArc u ∧ (g.second k h).gateArc v ∧
      ∀ (C : GateChart) (O : Window), C.good O → ∀ (M P : Set ℂ) (i : ℕ) (R : RecordCap),
        slot44At F C e M P i (g.first k h) (g.second k h) (φ₁ s) (φ₂ t) u v r R →
        ∃ q : ℚ, ∀ φ : ℂ → ℂ, EqOn φ C.map M →
          vrel44 F φ e k g.β p.obsWin M P i uq q a' b' (restrictField p.obsWin h)
            (R.segment (g.second k h), R.field k g.β h) := by
  obtain ⟨ψ₁, T₁, M₁, E₁⟩ := id hC.first
  obtain ⟨ψ₂, T₂, M₂, E₂⟩ := id hC.second
  set a := g.first k h with ha_def
  set b := g.second k h with hb_def
  have h0u : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have hsu : s ∈ unitInterval := ⟨hs.1.le, hs.2.le⟩
  have htu : t ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
  have hφs := M₁.φ_mem_Ioo hs
  have hφt := M₂.φ_mem_Ioo ht
  -- the two visible clocks just past the contact
  have hstep : ∀ {a' a : Passage} {φ ψ : ℝ → ℝ} {T s u₀ : ℝ}, MonoSubPassage a' a φ ψ T →
      s ∈ Ioo (0 : ℝ) 1 → φ s < u₀ → ∃ c, s < c ∧ c ≤ 1 ∧ ∀ x ∈ Ioo s c, φ x < u₀ := by
    intro a' a φ ψ T s u₀ M hs hlt
    have h1 : ∀ᶠ x in 𝓝 s, φ x < u₀ := (M.φ_tendsto_nhds hs).eventually_lt_const hlt
    have h2 : ∀ᶠ x in 𝓝[>] s, φ x < u₀ ∧ x < 1 :=
      nhdsWithin_le_nhds (h1.and (eventually_lt_nhds hs.2))
    obtain ⟨c, hc, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
    refine ⟨min c 1, lt_min hc hs.2, min_le_right _ _, fun x hx => ?_⟩
    exact (hsub ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩).1
  obtain ⟨u₀, hu₀, hau₀⟩ := hu
  obtain ⟨v₀, hv₀, hbv₀⟩ := hv
  obtain ⟨c₁, hsc₁, hc₁, hlt₁⟩ := hstep M₁ hs hu₀
  obtain ⟨c₂, htc₂, hc₂, hlt₂⟩ := hstep M₂ ht hv₀
  obtain ⟨uq, huq1, huq2⟩ := exists_rat_btwn hsc₁
  obtain ⟨σ, hσ1, hσ2⟩ := exists_between htc₂
  have huqm : (uq : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans huq1, huq2.trans_le hc₁⟩
  have hσm : σ ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans hσ1, hσ2.trans_le hc₂⟩
  have huqu : (uq : ℝ) ∈ unitInterval := ⟨huqm.1.le, huqm.2.le⟩
  have hσu : σ ∈ unitInterval := ⟨hσm.1.le, hσm.2.le⟩
  set u := φ₁ uq with hu_def
  set v := φ₂ σ with hv_def
  have hsu' : φ₁ s < u := M₁.hφ_mono hsu huqu huq1
  have htv : φ₂ t < v := M₂.hφ_mono htu hσu hσ1
  have hdown : ∀ {a : Passage} {x y : ℝ}, a.gateArc y → 0 < x → x ≤ y → a.gateArc x := by
    intro a x y hy hx hxy
    exact ⟨hx, hxy.trans_lt hy.2.1, hy.2.2.1.mono (Icc_subset_Icc le_rfl hxy),
      hy.2.2.2.mono_left (Ioc_subset_Ioc le_rfl hxy)⟩
  have hgu : a.gateArc u := hdown hau₀ (hφs.1.trans hsu') (hlt₁ uq ⟨huq1, huq2⟩).le
  have hgv : b.gateArc v := hdown hbv₀ (hφt.1.trans htv) (hlt₂ σ ⟨hσ1, hσ2⟩).le
  have hgq : a'.gateArc uq := (M₁.gateArc_iff huqm.1.le huqm.2).2 hgu
  have hu1 : u < 1 := hgu.2.1
  -- the contact point lies in the observation window and away from the tail of the first line
  set p0 := a.pos (φ₁ s) with hp0_def
  have hps : a'.pos s = p0 := M₁.hpos s hsu
  have hp0H : p0 ∈ H := by
    have h1 := (M₁.gateArc_iff hs.1.le hs.2).1 hq.1
    exact h1.2.2.2 ⟨hφs.1, le_rfl⟩
  have hp0ne : p0 ≠ 0 := fun h0 => by
    have h1 : (0 : ℂ) ∈ H := h0 ▸ hp0H
    have h2 : (0 : ℝ) < (0 : ℂ).im := h1
    exact lt_irrefl (0 : ℝ) (by simpa using h2)
  have hp0W : p0 ∈ points p.obsWin := by
    have h1 : a'.pos s - (g.x : ℂ) ∈ points p.nx.toNest.inner.inside :=
      hcap.1 s ⟨hs.1, le_rfl⟩
    have h2 : onSphere p.nx.toNest.inner.inside ⊆ onSphere p.nx.toNest.middle.inside :=
      p.nx.toNest_valid.2.2.2.1.2.2.1
    have h3 : a'.pos s - (g.x : ℂ) ∈ points p.nx.toNest.middle.inside :=
      (OnePoint.coe_injective.mem_set_image).1 (h2 ⟨_, h1, rfl⟩)
    rw [p.obsWin_points]
    refine p.hsub_x ⟨_, h3, ?_⟩
    rw [hps]
    exact sub_add_cancel _ _
  obtain ⟨r₁, hr₁, hW⟩ : ∃ r > 0, ball p0 r ⊆ points p.obsWin :=
    Metric.isOpen_iff.1 p.obsWin.2 p0 hp0W
  obtain ⟨r₂, hr₂, hfar⟩ := far_tail44 (c := g.steps.line k g.x g.α h) hsim hφs.1.le hsu' hu1.le
    hp0ne rfl
  refine ⟨uq, u, hsu', v, htv, min r₁ r₂, lt_min hr₁ hr₂, hgu, hgv, ?_⟩
  intro C O hgood M P i R hslot
  obtain ⟨hval, hcov, hfinv, hev, f, hMbox, hMsub, hMball, hPbox, hPsub, hfmaps, hfeq, hfc, hfi,
    hfd, hfM, hfopp, hfray, hfdisj, hfread⟩ := hslot
  have hval' := hval
  obtain ⟨hr2, -, haold, -, hinc, -, -, -, -, -, -⟩ := hval'
  obtain ⟨holds, htmem, -, -⟩ := hcov
  -- the visible times of the record
  have htime : ∀ {a' a : Passage} {φ ψ : ℝ → ℝ} {T x y : ℝ}, MonoSubPassage a' a φ ψ T →
      y ∈ Ioo (0 : ℝ) 1 → 0 < x → x < φ y → ∃ z ∈ Ioo (0 : ℝ) 1, φ z = x ∧ z < y := by
    intro a' a φ ψ T x y M hy hx hxy
    have hxT : x < T := hxy.trans (M.φ_mem_Ioo hy).2
    obtain ⟨z, hz, hzx⟩ := M.exists_time hx hxT
    refine ⟨z, hz, hzx, (M.hφ_mono.lt_iff_lt ⟨hz.1.le, hz.2.le⟩ ⟨hy.1.le, hy.2.le⟩).1 ?_⟩
    rw [hzx]
    exact hxy
  obtain ⟨o, ho, hφo, hoq⟩ := htime M₁ huqm haold.1 (holds.trans_lt hsu')
  have hfin_pos : 0 < R.finish := hinc.1.trans hinc.2
  obtain ⟨fn, hfn, hφf, -⟩ := htime M₂ hσm hfin_pos hfinv
  obtain ⟨ic, hic, hφi, -⟩ := htime M₂ hσm hinc.1 (hinc.2.trans hfinv)
  have hou : o ∈ unitInterval := ⟨ho.1.le, ho.2.le⟩
  have hicu : ic ∈ unitInterval := ⟨hic.1.le, hic.2.le⟩
  have hfnu : fn ∈ unitInterval := ⟨hfn.1.le, hfn.2.le⟩
  have hA : a.pos '' Icc 0 u = a'.pos '' Icc 0 (uq : ℝ) := by
    simpa only [M₁.hφ0] using M₁.image_Icc h0u huqu
  have hB : b.pos '' Icc 0 R.incoming = b'.pos '' Icc 0 ic := by
    simpa only [M₂.hφ0, hφi] using M₂.image_Icc h0u hicu
  have hB' : b.pos '' Ico 0 R.incoming = b'.pos '' Ico 0 ic := by
    simpa only [M₂.hφ0, hφi] using M₂.image_Ico h0u hicu
  have hO : a.pos '' Ioc R.old u = a'.pos '' Ioc o (uq : ℝ) := by
    simpa only [hφo] using M₁.image_Ioc hou huqu
  have h2sub : halfDisk 2 ⊆ halfDisk 4 := inter_subset_inter_right _ (ball_subset_ball (by norm_num))
  have hray2 : ∀ S : Set ℝ, Complex.ofReal '' (S ∩ Icc (-2) 2) ⊆ closure (halfDisk 2) →
      R.chart.f '' (Complex.ofReal '' (S ∩ Icc (-2) 2)) ⊆
        f '' (Complex.ofReal '' (S ∩ Icc (-4) 4)) := by
    rintro S hS w ⟨z, hz, rfl⟩
    refine ⟨z, ?_, hfeq (hS hz)⟩
    refine image_mono (inter_subset_inter_right _ (Icc_subset_Icc ?_ ?_)) hz <;> norm_num
  have hclH : closure H = {z : ℂ | 0 ≤ z.im} := by
    change closure {z : ℂ | 0 < z.im} = _
    exact Complex.closure_setOfPred_lt_im 0
  have hcl : ∀ S : Set ℝ, Complex.ofReal '' (S ∩ Icc (-2) 2) ⊆ closure (halfDisk 2) := by
    rintro S _ ⟨x, hx, rfl⟩
    have hH : (x : ℂ) ∈ closure H := by
      rw [hclH]
      simp
    have hcl2 : (x : ℂ) ∈ closure (ball (0 : ℂ) 2) := by
      rw [closure_ball (0 : ℂ) (by norm_num : (2 : ℝ) ≠ 0), mem_closedBall_zero_iff,
        Complex.norm_real]
      exact abs_le.2 hx.2
    have hpos : closure H ∩ closure (ball (0 : ℂ) 2) ⊆ closure (H ∩ ball 0 2) := by
      intro z hz
      have h4 : Convex ℝ (closure (H ∩ ball (0 : ℂ) 2)) := by
        refine Convex.closure (Convex.inter ?_ (convex_ball _ _))
        exact convex_halfSpace_im_gt 0
      have hz1 : 0 ≤ z.im := by rw [hclH] at hz; exact hz.1
      have hz2 : ‖z‖ ≤ 2 := by
        rw [closure_ball (0 : ℂ) (by norm_num : (2 : ℝ) ≠ 0)] at hz
        exact mem_closedBall_zero_iff.1 hz.2
      have htend : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • z +
          (1 / ((n : ℝ) + 2)) • Complex.I) atTop (𝓝 z) := by
        have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop))
        have h5 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).smul (tendsto_const_nhds (x := z))
        have h6 := h0.smul (tendsto_const_nhds (x := Complex.I))
        simpa using h5.add h6
      refine mem_closure_of_tendsto htend (Eventually.of_forall fun n => ?_)
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hn1 : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      refine ⟨?_, ?_⟩
      · change 0 < ((1 - 1 / ((n : ℝ) + 2)) • z + (1 / ((n : ℝ) + 2)) • Complex.I).im
        rw [Complex.add_im, Complex.smul_im, Complex.smul_im, Complex.I_im, smul_eq_mul,
          smul_eq_mul, mul_one]
        have := mul_nonneg (sub_nonneg.2 hn1.le) hz1
        linarith
      · rw [mem_ball_zero_iff]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, norm_smul, Complex.norm_I, Real.norm_of_nonneg (sub_nonneg.2 hn1.le),
          Real.norm_of_nonneg hn.le, mul_one]
        have := mul_le_mul_of_nonneg_left hz2 (sub_nonneg.2 hn1.le)
        linarith
    exact hpos ⟨hH, hcl2⟩
  set R' : RecordCap := ⟨R.chart, R.arg, o, ic, fn⟩ with hR'
  have hR'val : R'.valid e a' b' := by
    refine valid_pull44 M₁ M₂ R hval ho hic hfn hoq hgq hφo hφi hφf ?_ ?_ ?_
    · rw [← hA, ← hB]
      refine hfdisj.mono_left ?_
      rintro w ⟨z, hz, rfl⟩
      exact ⟨z, h2sub hz, hfeq (subset_closure hz)⟩
    · rw [← hO]
      exact (hray2 _ (hcl _)).trans hfopp
    · rw [← hB']
      exact (hray2 _ (hcl _)).trans hfray
  have hRR : R'.reparamTimes φ₁ φ₂ = R := by
    change (⟨R.chart, R.arg, φ₁ o, φ₂ ic, φ₂ fn⟩ : RecordCap) = R
    rw [hφo, hφi, hφf]
  -- the landing
  have hev' : ∀ᶠ x in 𝓝[<] ic, b'.pos x ∉ a'.pos '' Icc 0 (uq : ℝ) := by
    have h1 := (hφi ▸ tendsto_lt_of_sub44 M₂ hic).eventually hev
    filter_upwards [h1, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hic)] with x hx hx1
    rw [M₂.hpos x ⟨hx1.1.le, hx1.2.le⟩, ← hA]
    exact hx
  obtain ⟨c, hc, hcsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev'
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c < ic from hc)
  refine ⟨q, fun φ hφ => ?_⟩
  have hMW : M ⊆ points p.obsWin :=
    hMball.trans ((ball_subset_ball (min_le_left _ _)).trans hW)
  have hfmem : ∀ z ∈ closure (halfDisk 4), f z ∈ M := fun z hz => interior_subset (hfM hz)
  have hbinc : b.pos R.incoming ∈ M := by
    have h0 : (0 : ℂ) ∈ closure (halfDisk 2) := by
      simpa using hcl univ ⟨0, ⟨mem_univ _, by norm_num, by norm_num⟩, rfl⟩
    have h1 : R.chart.f 0 = b.pos R.incoming := by
      obtain ⟨-, -, -, -, -, ⟨x, y, hreal, -⟩, -⟩ := hval
      exact hreal.2.2.2.2.2.2.1
    rw [← h1, ← hfeq h0]
    exact hfmem 0 (closure_mono h2sub h0)
  have hK : φ '' (M ∩ (a'.pos '' Icc 0 (uq : ℝ) ∪ b'.pos '' Icc 0 ic)) =
      C.map '' (M ∩ (a.pos '' Icc 0 u ∪ b.pos '' Icc 0 R.incoming)) := by
    rw [← hA, ← hB]
    exact image_congr (hφ.mono inter_subset_left)
  have htail : Disjoint (f '' halfDisk 4) (a'.pos '' Icc 0 1) := by
    rw [Set.disjoint_left]
    rintro w ⟨z, hz, rfl⟩ ⟨x, hx, hxw⟩
    have hxu : x ∈ unitInterval := hx
    rw [M₁.hpos x hxu] at hxw
    have hφx := M₁.φ_maps hxu
    by_cases hle : φ₁ x ≤ u
    · exact Set.disjoint_left.1 hfdisj ⟨z, hz, rfl⟩ (Or.inl ⟨_, ⟨hφx.1, hle⟩, hxw⟩)
    · have h1 : f z ∈ ball p0 r₂ := ball_subset_ball (min_le_right _ _)
        (hMball (hfmem z (subset_closure hz)))
      rw [← hxw] at h1
      exact hfar _ ⟨(not_le.1 hle).le, hφx.2.trans M₁.hT.2⟩ h1
  refine ⟨hTa, hTb, R', f, hR'val, hoq.le, hq2, fun x hx => hcsub ⟨hq1.trans_le hx.1, hx.2⟩, hMW,
    hgood.2.2.2.1.mono hMsub |>.congr hφ.symm,
    (hgood.2.2.1.mono (interior_subset.trans hMsub)).congr (hφ.mono interior_subset),
    hPsub.trans (image_congr (hφ.mono interior_subset)).symm.subset, ?_, hfeq, hfc, hfi, hfd, hfM,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    change φ (f z) ∈ _
    rw [hφ (hfmem z hz)]
    exact hfmaps hz
  · exact hfopp.trans hO.subset
  · exact hfray.trans hB'.subset
  · rw [← hB]
    refine Disjoint.union_right htail (hfdisj.mono_right subset_union_right)
  · intro z hz
    have h1 : φ (b'.pos ic) = C.map (b.pos R.incoming) := by
      have h2 : b'.pos ic = b.pos R.incoming := by rw [M₂.hpos ic hicu, hφi]
      rw [h2]
      exact hφ hbinc
    change φ (f z) = F i (φ '' (M ∩ (a'.pos '' Icc 0 (uq : ℝ) ∪ b'.pos '' Icc 0 ic)) ∩ P)
      (φ (b'.pos ic)) z
    rw [hK, h1, hφ (hfmem z (subset_closure hz))]
    exact hfread hz
  · have hseg : R.segment b = R'.segment b' := by
      have h1 := hC.segment_eq hR'val
      rwa [hRR] at h1
    have hfield : R.field k g.β h = coordField (hCap 2) R.chart.f R.arg (chi k)
        (shift (restrictField p.obsWin h) (g.β * chi k)) := by
      refine (recordCap_field_restrict p.obsWin_sub_H hval (fun z hz => ?_) k g.β h).symm
      have hz2 : z ∈ halfDisk 2 := mem_points_hCap.1 hz
      rw [← hfeq (subset_closure hz2)]
      exact hMW (hfmem z (subset_closure (h2sub hz2)))
    exact Prod.ext hseg hfield

end IGBlueprint.Lib.N34_4
