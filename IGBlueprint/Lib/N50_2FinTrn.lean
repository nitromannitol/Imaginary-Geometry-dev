import IGBlueprint.Lib.N48_4FinDor

/-!
# Node 50.2: the block and the property `Door` at any target

`trc c u`: the contour translated so that the target `u` is the origin. `exists_blk_at`, `door_at`: the two facts of node 48.4 at the target `u`
(the proofs are those of `N48_4Fin.exists_blk` and `N48_4Fin.door`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N36_2Fin IGBlueprint.Lib.N48_4Fin

local notation "I" => unitInterval

/-- The contour translated so that `u` is the origin. -/
def trc (c : Contour) (u : ℂ) : Contour := ⟨fun t => c.η t - u⟩

variable {c : Contour} {u : ℂ} {l : Lens}

theorem trc_through (c : Contour) (u : ℂ) : (trc c u).through 0 = c.through u := by
  show sInf {t | c.η t - u = 0} = sInf {t | c.η t = u}
  simp only [sub_eq_zero]

theorem chart_tr (l : Lens) (u : ℂ) (x : Sph) : l.chartAt u x = translate u (l.chartAt 0 x) := by
  show translate u (expPacked (l.chart x)) = translate u (translate 0 (expPacked (l.chart x)))
  congr 1
  induction expPacked (l.chart x) using OnePoint.rec with
  | infty => rfl
  | coe w => show pt w = pt (w + 0); rw [add_zero]

theorem chart_back {x : Sph} {w : ℂ} (h : l.chartAt u x = pt w) : l.chartAt 0 x = pt (w - u) := by
  rw [chart_tr] at h
  induction hx : l.chartAt 0 x using OnePoint.rec with
  | infty => rw [hx] at h; exact absurd h (OnePoint.infty_ne_coe _)
  | coe v =>
    rw [hx] at h
    have h1 : v + u = w := OnePoint.coe_injective h
    show pt v = _
    rw [← h1, add_sub_cancel_right]

theorem chart_ne_at (hc : IsCompact (closure (points l.dom))) (hf : Extended (l.chartAt 0) half (vis l 0)) {x : Sph} (hx : x ∈ closure half) :
    ∃ w, l.chartAt u x = pt (Complex.exp w + u) := by
  obtain ⟨w, hw⟩ := chart_ne hc hf hx
  exact ⟨w, by rw [chart_tr, hw]; rfl⟩

theorem win_tr {w : ℂ} (h : w ∈ points (l.window 0)) : w + u ∈ points (l.window u) := by
  rw [N34_5FinPrj.points_window] at h ⊢
  obtain ⟨v, hv, e⟩ := h
  have e : v + 0 = w := e
  exact ⟨v, hv, by show v + u = _; rw [← e, add_zero]⟩

theorem vis_tr {y : Sph} (h : l.chartAt 0 y ∈ pt '' points (l.window 0)) : l.chartAt u y ∈ vis l u := by
  obtain ⟨w, hw, e⟩ := h
  exact ⟨w + u, win_tr hw, by rw [chart_tr, ← e]; rfl⟩

/-- **A disk of the past.** -/
theorem exists_blk_at (ha : c.atArea) (hm : ∀ t, c.η t = u ↔ t = c.through u) (hv : l.valid) (hc : IsCompact (closure (points l.dom)))
    (hf0 : Extended (l.chartAt 0) half (vis l 0))
    (hf : Extended (l.chartAt u) half (vis l u)) (ho : l.orderedBlock u (c.outward u .left)) :
    ∃ θ, Blk (trc c u) (l.chartAt 0 ∘ exchange) (points (l.window 0)) (l.lowerBlock u c) θ := by
  have ew := outward_bwc hm
  have eT := bwc_through hm
  set T := c.through u with hT
  have eT0 : (trc c u).through 0 = T := trc_through c u
  have hcn := fib_countable hv hc u
  obtain ⟨g, K⟩ := link' (bwc_area (z := u) ha) hf (ew ▸ ho) hcn
  unfold Lens.lowerBlock
  rw [ew]
  set A := l.traversalOf u ((bwc c u).side u .right) with hA
  have hne : A.start ≠ A.finish := by rw [K.start, K.finish]; exact OnePoint.coe_ne_infty _
  obtain ⟨e, he⟩ := N48_3Fin.rev_run hne
  rw [← N48_1Fin.rev_exchange]
  set a := (A.map exchange).rev with ha'
  have he' : ∀ s : I, a.run s = exchange (A.run (unitInterval.symm (e.symm s) : I)) := fun s => by
    have := he (e.symm s)
    rwa [e.apply_symm_apply] at this
  have hAc : ∀ s : I, A.run s ∈ closure half := fun s => K.trace ▸ ⟨s, s.2, rfl⟩
  have hg0 : ∀ s : I, 0 < (g s : ℝ) := fun s => by
    refine lt_of_le_of_ne (g s).2.1 fun h => ?_
    obtain ⟨w, hw⟩ := chart_ne_at (u := u) hc hf0 (hAc s)
    have h1 := K.eq s
    rw [hw, ← h, fw_lt zero_lt_one, eT, zero_div, add_zero] at h1
    have h2 : Complex.exp w + u = c.η (2 * T - T) := OnePoint.coe_injective h1
    rw [show 2 * T - T = T by ring, (hm T).2 rfl] at h2
    exact Complex.exp_ne_zero w (by simpa using h2)
  have hg1 : ∀ s : I, (g s : ℝ) < 1 := fun s => by
    refine lt_of_le_of_ne (g s).2.2 fun h => ?_
    obtain ⟨w, hw⟩ := chart_ne_at (u := u) hc hf0 (hAc s)
    have h1 := K.eq s
    rw [hw, h, fw_one] at h1
    exact OnePoint.coe_ne_infty _ h1
  have hE : ∀ s : I, l.chartAt u (A.run s) = pt (c.η (T - g s / (1 - g s))) := fun s => by
    rw [K.eq s, fw_lt (hg1 s), eT]
    show pt (c.η (2 * T - (T + _))) = _
    rw [show 2 * T - (T + (g s:ℝ) / (1 - g s)) = T - g s / (1 - g s) by ring]
  set v : I → I := fun s => unitInterval.symm (e.symm s) with hvd
  have hva : StrictAnti v := fun s t hst => unitInterval.symm_lt_symm.2 (e.symm.strictMono hst)
  have hvc : Continuous v := unitInterval.continuous_symm.comp e.symm.continuous
  have hvs : ∀ x : I, v (e (unitInterval.symm x)) = x := fun x => by
    show unitInterval.symm (e.symm (e (unitInterval.symm x))) = x
    rw [e.symm_apply_apply, unitInterval.symm_symm]
  have mex := N16_1Fin.mob_exchange
  have hpre := mex.pre hf0
  refine ⟨fun s => T - g (v s) / (1 - g (v s)), ?_⟩
  refine ⟨(l.window 0).2, fun s t hst => ?_, ?_, fun s => ?_, fun t ht hC => ?_, fun s => ?_, hpre.1, hpre.2, fun x hx h => ?_, fun p => ?_, ?_,
    ?_, fun s t hst => ?_⟩
  · have := inv_lt (K.mono (hva hst)) (hg1 (v s))
    show T - _ < T - _
    linarith
  · have h1 : Continuous fun s : I => (g (v s) : ℝ) := continuous_subtype_val.comp (K.cont.comp hvc)
    exact continuous_const.sub (h1.div (continuous_const.sub h1) fun s => by have := hg1 (v s); linarith)
  · show l.chartAt 0 (exchange (a.run s)) = _
    rw [he', N3_2.exchange_exchange]
    exact chart_back (hE _)
  · have h0 : 0 ≤ T - t := sub_nonneg.2 (eT0 ▸ ht)
    obtain ⟨m1, m2⟩ := usr_mem h0
    have h1 : fw (bwc c u) u (usr (T - t)) = pt (c.η t) := by
      rw [fw_lt m2, usr_inv h0, eT]
      show pt (c.η (2 * T - (T + (T - t)))) = _
      rw [show 2 * T - (T + (T - t)) = t by ring]
    obtain ⟨x, hx⟩ := K.ran ⟨_, m1⟩ (by show fw (bwc c u) u (usr (T - t)) ∈ _; rw [h1]; exact ⟨_, sub_add_cancel (c.η t) u ▸ win_tr (u := u) hC, rfl⟩)
    refine ⟨e (unitInterval.symm x), ?_⟩
    show T - (g (v (e (unitInterval.symm x))) : ℝ) / (1 - g (v (e (unitInterval.symm x)))) = t
    rw [hvs, hx]
    show T - usr (T - t) / (1 - usr (T - t)) = t
    rw [usr_inv h0]; ring
  · have := div_pos (hg0 (v s)) (sub_pos.2 (hg1 (v s)))
    rw [eT0]
    show T - _ < T
    linarith
  · have h1 := K.bd _ (mex.closed hx) (vis_tr h)
    have := mex.half.mapsTo h1
    rwa [N3_2.exchange_exchange] at this
  · refine ((fib_countable hv hc 0 p).image exchange).mono ?_
    rintro x ⟨hx, h⟩
    exact ⟨exchange x, ⟨mex.closed hx, h⟩, N3_2.exchange_exchange x⟩
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨r, hr, rfl⟩
      have := he' ⟨r, hr⟩
      rw [this]
      exact mex.closed (hAc _)
    · obtain ⟨r, hr, h⟩ : exchange x ∈ A.trace := K.trace.symm ▸ mex.closed hx
      refine ⟨_, (e (unitInterval.symm ⟨r, hr⟩)).2, ?_⟩
      rw [he']
      show exchange (A.run (v (e (unitInterval.symm ⟨r, hr⟩)))) = x
      rw [hvs]
      show exchange (A.run r) = x
      rw [h, N3_2.exchange_exchange]
  · have := he' 0
    rw [map_bot e.symm |> fun h => (show e.symm 0 = 0 from h), unitInterval.symm_zero] at this
    show a.run ((0:I):ℝ) = _
    rw [this, show A.run ((1:I):ℝ) = pole from K.finish, N17_2Ends.exchange_pole]
  · have h1 : v t < v s := hva hst
    obtain ⟨x, x1, x2⟩ := exists_between h1
    obtain ⟨y, ⟨y1, y2⟩, hy⟩ := mem_closure_iff.1 (K.ends x) (Ioo (g (v t)) (g (v s))) isOpen_Ioo ⟨K.mono x1, K.mono x2⟩
    obtain ⟨w, rfl⟩ := K.ran y hy
    have w1 := K.mono.lt_iff_lt.1 y1
    have w2 := K.mono.lt_iff_lt.1 y2
    refine ⟨e (unitInterval.symm w), ?_, ?_, ?_⟩
    · exact hva.lt_iff_gt.1 (by rw [hvs]; exact w2)
    · exact hva.lt_iff_gt.1 (by rw [hvs]; exact w1)
    · rw [he']
      show exchange (A.run (v (e (unitInterval.symm w)))) ∈ _
      rw [hvs]
      refine mex.half.mapsTo (K.bd _ (hAc w) ?_)
      rw [K.eq w]; exact hy

section Door
open Function Metric IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N32_3Fin (future_eq tr_closure)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap
open InteractingSLE.WangWu (jordanIn jordanOut)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {d : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ : ℝ} {θ : I → ℝ}

/-- **Boundary points near the closing end which the past visits in this lens only.** -/
theorem door_at (W : World k e e' S) (hS : Dense S) (F : Full e e' S c c.through) (hv : u ∈ S) (hd : Alt (e u) (e' u) d) (H : Str A P)
    (ha : A.pos = line (e u) 0) (hc : P.pos = line (e' u) (0 + 1 - d)) (hl : l.valid) (hK : IsCompact (closure (points l.dom)))
    (hG : points l.dom ⊆ upSet A.pos ∩ downSet P.pos)
    (hC : Cof A P l s₀ s₁ t₀ t₁) (hθ : Continuous θ) (ran : ∀ t ≤ c.through u, c.η t - u ∈ Complex.exp '' points l.dom → t ∈ range θ) :
    Door (trc c u) (l.chartAt 0 ∘ exchange) θ := by
  intro r
  have nL := W.nL u hv
  have hcη : Continuous c.η := F.area.1.1
  have hT0 : c.η (c.through u) = u := F.thru.val u hv
  -- arc points near the entry have a small coordinate
  obtain ⟨y₀, hy₀, hy₀s⟩ : ∃ y₀ ∈ Ioo s₀ s₁, ∀ y ∈ Ioo s₀ y₀, ∀ x : ℝ, l.chart (realPt x) = pt (lineArc A.pos y) → |x| < 1 / (|r| + 1) := by
    set O : Set ℂ := ball 0 (1 / (|r| + 1)) with hO
    have h1 : IsCompact (closure half \ pt '' O) := isClosed_closure.isCompact.diff (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
    have h2 : IsClosed (l.chart '' (closure half \ pt '' O)) := (h1.image_of_continuousOn (hl.2.2.1.mono sdiff_subset)).isClosed
    have hr0 : 0 < 1 / (|r| + 1) := by positivity
    have h0 : pt 0 ∈ closure half := by simpa [realPt] using real_mem 0
    have h3 : pt (lineArc A.pos s₀) ∈ (l.chart '' (closure half \ pt '' O))ᶜ := by
      rintro ⟨p, hp, ep⟩
      have : p = pt 0 := hl.2.2.2.1.injOn hp.1 h0 (ep.trans hC.en.symm)
      exact hp.2 ⟨0, mem_ball_self hr0, this.symm⟩
    have h4 : ContinuousWithinAt (fun y => pt (lineArc A.pos y)) (Icc 0 1) s₀ :=
      OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (lineArc_continuousOn H.la s₀ hC.cell.s0I)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 (h4 (h2.isOpen_compl.mem_nhds h3))
    obtain ⟨y₀, h5, h6⟩ := exists_between (lt_min hC.cell.slt (show s₀ < s₀ + ε by linarith))
    have h7 := h6.trans_le (min_le_left _ _)
    have h8 := h6.trans_le (min_le_right _ _)
    refine ⟨y₀, ⟨h5, h7⟩, fun y hy x ex => ?_⟩
    have h9 := hb (show y ∈ ball s₀ ε ∩ Icc 0 1 from ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2],
      hC.cell.sIcc ⟨hy.1.le, (hy.2.trans h7).le⟩⟩)
    by_contra hn
    refine h9 ⟨realPt x, ⟨real_mem x, ?_⟩, ex⟩
    rintro ⟨w, hw, ew⟩
    have : w = (x:ℂ) := OnePoint.coe_injective ew
    rw [this, hO, mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at hw
    exact hn hw
  -- a free time
  obtain ⟨y₁, h1, h2⟩ := exists_between hy₀.1
  obtain ⟨y₂, h3, h4⟩ := exists_between h2
  have i1 : y₁ ∈ Ioo (0:ℝ) 1 := ⟨hC.cell.s0.trans_lt h1, (h2.trans hy₀.2).trans_le hC.cell.s1⟩
  have i2 : y₂ ∈ Ioo (0:ℝ) 1 := ⟨hC.cell.s0.trans_lt (h1.trans h3), (h4.trans hy₀.2).trans_le hC.cell.s1⟩
  obtain ⟨s, hs, f1, f2⟩ := exists_free W hv (lt_strictMono i1 i2 h3)
  obtain ⟨y, hyi, rfl⟩ := N29_5Fin.exists_lt s
  have hy : y ∈ Ioo s₀ y₀ := ⟨h1.trans_le ((lt_strictMono.le_iff_le i1 hyi).1 hs.1), ((lt_strictMono.le_iff_le hyi i2).1 hs.2).trans_lt h4⟩
  have hyC : y ∈ Ioo s₀ s₁ := ⟨hy.1, hy.2.trans hy₀.2⟩
  obtain ⟨x, hx0, ex⟩ := exists_real H hl hC hyC
  have hxr := hy₀s y hy x ex
  set z : ℂ := A.pos (lt y) with hz
  rw [lineArc_mid hyi, ← hz] at ex
  have hsh : ∀ (j i : ℤ) (E : PlaneRay), range (deck j ∘ line E i) = range (line E (i + j)) := fun j i E => by
    congr 1; funext t; simp only [comp, line, deck]; push_cast; ring
  obtain ⟨N₁, o1, m1, g1⟩ := sheet_pt (s := lt y) H (by rw [ha, hsh]; exact f1 _ (by norm_num)) (by rw [ha, hc, hsh]; exact f2 _)
  obtain ⟨N₂, o2, m2, g2⟩ := loc_cell (s := lt y) H hC (by rw [sig_lt hyi]; exact hyC)
  have hex : exchange (realPt (-x⁻¹)) = realPt x := by
    have : (((-x⁻¹ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast neg_ne_zero.2 (inv_ne_zero hx0)
    rw [show realPt (-x⁻¹) = pt ((-x⁻¹ : ℝ) : ℂ) from rfl, N33_1Fin.exchange_pt this]
    show pt _ = pt _
    congr 1; push_cast; field_simp
  have hcp : ∀ p ∈ closure half, l.chartAt 0 p = pt (Complex.exp (unpack (l.chart p))) := fun p hp => by
    obtain ⟨g3, -⟩ := lens_point hl hK hp
    show translate 0 (expPacked (l.chart p)) = _
    rw [← g3, packed_eq, N34_5FinPrj.expPacked_pk, unpack_pk]
    show pt (_ + 0) = _
    rw [add_zero]
  have hfx : (l.chartAt 0 ∘ exchange) (realPt (-x⁻¹)) = pt (Complex.exp z) := by
    show l.chartAt 0 (exchange _) = _
    rw [hex, hcp _ (real_mem x), ex, unpack_pk]
  have hzP : Complex.exp z + u = pth e u (lt y) := by
    have := N31_6Fin.exp_line (v := u) nL 0 (lt y)
    rw [hz, ha]; exact this
  have hz0 : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  have eT0 := trc_through c u
  refine ⟨-x⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [abs_neg, abs_inv]
    have h5 : 0 < |x| := abs_pos.2 hx0
    have h6 : |x| * (|r| + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hxr
    have h7 : |r| + 1 < |x|⁻¹ := by rw [← one_div, lt_div_iff₀ h5]; linarith
    linarith [le_abs_self r]
  · intro p hp ep
    rw [hfx] at ep
    have hp' := exch_closure hp
    change l.chartAt 0 (exchange p) = _ at ep
    rw [hcp _ hp'] at ep
    obtain ⟨g3, g4⟩ := lens_point hl hK hp'
    obtain ⟨n, hn⟩ := exp_eq_deck (OnePoint.coe_injective ep).symm
    have h5 : unpack (l.chart (exchange p)) ∉ downSet A.pos := (mem_closure_upSet H.la).1 (closure_mono (hG.trans inter_subset_left) g4)
    have h6 : unpack (l.chart (exchange p)) ∉ upSet P.pos := (mem_closure_downSet H.lc).1 (closure_mono (hG.trans inter_subset_right) g4)
    have h7 := g1 _ h5 h6 n (hn ▸ m1)
    rw [h7] at hn
    have h8 : z = unpack (l.chart (exchange p)) := by rw [hn]; simp [deck]
    have h9 : exchange p = realPt x := hl.2.2.2.1.injOn hp' (real_mem x) (by rw [ex, ← g3, ← h8]; rfl)
    rw [← N3_2.exchange_exchange p, h9, ← hex, N3_2.exchange_exchange]
  · intro t ht et
    rw [hfx] at et
    have et : c.η t - u = Complex.exp z := OnePoint.coe_injective et
    have ht : t ≤ c.through u := eT0 ▸ ht
    have htlt : t < c.through u := lt_of_le_of_ne ht fun h => hz0 (by rw [← et, h, hT0, sub_self])
    by_contra hn
    have hR : IsOpen (range θ)ᶜ := (isCompact_range hθ).isClosed.isOpen_compl
    have hO : IsOpen (Complex.exp '' (N₁ ∩ N₂)) := Complex.isOpenMap_exp _ (o1.inter o2)
    have h5 : ∀ᶠ t' in 𝓝 t, t' ∈ (range θ)ᶜ ∧ c.η t' - u ∈ Complex.exp '' (N₁ ∩ N₂) ∧ t' < c.through u :=
      (Filter.eventually_iff.2 (hR.mem_nhds hn)).and (((hcη.sub continuous_const).continuousAt.eventually_mem (hO.mem_nhds ⟨z, ⟨m1, m2⟩, et.symm⟩)).and
        (Iio_mem_nhds htlt))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h5
    obtain ⟨-, ⟨q, hq, rfl⟩, h6, h7⟩ := F.thru.dense.exists_between (show t - ε < t by linarith)
    obtain ⟨h8, ⟨n', hn', en⟩, h9⟩ := hb (y := c.through q) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [F.thru.val q hq] at en
    obtain ⟨w, ⟨w1, w2⟩, ew⟩ := lf_of_lt W hq hv hd ((F.thru.lt q hq u hv).2 h9)
    have ew : Complex.exp w = q - u := eq_sub_of_add_eq ew
    rw [← ha] at w1
    rw [← hc] at w2
    obtain ⟨j, hj⟩ := exp_eq_deck (en.trans ew.symm)
    have h10 := g1 w (disjoint_left.1 H.la.sides'.2.2.1 w1) (fun h => disjoint_left.1 H.lc.sides'.2.2.1 h w2) j (hj ▸ hn'.1)
    rw [h10, show deck 0 w = w by simp [deck]] at hj
    exact h8 (ran _ h9.le (by rw [F.thru.val q hq]; exact ⟨w, g2 w (hj ▸ hn'.2) ⟨w1, w2⟩, ew⟩))
  · have h5 : Complex.exp z + u ∈ c.η '' Ici (c.through u) := by
      rw [future_eq W hS F hv hd]
      exact (tr_closure W hv hd (.inl (.inr ⟨lt y, hzP.symm⟩))).2
    obtain ⟨t, ht, et⟩ := h5
    refine ⟨t, eT0 ▸ lt_of_le_of_ne ht fun h => hz0 (by rw [← h, hT0] at et; exact left_eq_add.1 (et.trans (add_comm _ _))), ?_⟩
    rw [hfx]
    show pt (c.η t - u) = _
    rw [et, add_sub_cancel_right]

end Door

end IGBlueprint.Lib.N50_2Fin
