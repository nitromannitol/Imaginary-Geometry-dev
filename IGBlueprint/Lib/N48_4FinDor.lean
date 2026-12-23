import IGBlueprint.Lib.N48_4FinFre
import IGBlueprint.Lib.N48_4FinBwd

/-!
# Node 48.4: the property `Door`

Near the closing end of a lens there are boundary points which the past visits in this lens only, and which the future visits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function Metric

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_2 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N32_3Fin (future_eq tr_closure)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl Gap
open InteractingSLE.WangWu (jordanIn jordanOut)

local notation "I" => unitInterval

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {d : ℤ} {A P : Passage} {l : Lens} {s₀ s₁ t₀ t₁ : ℝ} {c : Contour} {θ : I → ℝ}

/-- The coordinate of a point of the first boundary arc. -/
theorem exists_real (H : Str A P) (hv : l.valid) (hC : Cof A P l s₀ s₁ t₀ t₁) {y : ℝ} (hy : y ∈ Ioo s₀ s₁) :
    ∃ x : ℝ, x ≠ 0 ∧ l.chart (realPt x) = pt (lineArc A.pos y) := by
  have hj := H.jor hC.cell
  have hyI := hC.cell.sIcc (Ioo_subset_Icc_self hy)
  have h1 : pt (lineArc A.pos y) ∈ closure l.room := by
    rw [hC.closure_room H]
    exact mem_image_of_mem _ (InteractingSLE.WangWu.mem_closure_jordanIn hj (.inl ⟨y, Ioo_subset_Icc_self hy, rfl⟩))
  obtain ⟨p, hp, ep⟩ := hv.2.2.2.1.surjOn h1
  have hinj := lineArc_injOn H.la
  have h2 : p ∉ half := fun h => by
    have h3 : l.chart p ∈ l.room := hv.2.1 h
    rw [ep, hC.room] at h3
    obtain ⟨w, hw, ew⟩ := h3
    have h4 : w = lineArc A.pos y := OnePoint.coe_injective ew
    exact disjoint_left.1 (disjoint_frontier_iff_isOpen.2 (InteractingSLE.WangWu.isOpen_jordanIn hj))
      (by rw [InteractingSLE.WangWu.frontier_jordanIn hj]; exact .inl ⟨y, Ioo_subset_Icc_self hy, h4.symm⟩) hw
  rcases bdry_cases hp h2 with rfl | ⟨x, rfl⟩
  · exact absurd (hinj hyI hC.cell.s1I (OnePoint.coe_injective (ep.symm.trans hC.ex))) hy.2.ne
  · refine ⟨x, ?_, ep⟩
    rintro rfl
    have h3 : l.chart (realPt 0) = l.entry := by simp [Lens.entry, realPt]
    exact absurd (hinj hyI hC.cell.s0I (OnePoint.coe_injective (ep.symm.trans (h3.trans hC.en)))) hy.1.ne'

/-- **Boundary points near the closing end which the past visits in this lens only.** -/
theorem door (W : World k e e' S) (hS : Dense S) (F : Full e e' S c c.through) (hv : (0:ℂ) ∈ S) (hd : Alt (e 0) (e' 0) d) (H : Str A P)
    (ha : A.pos = line (e 0) 0) (hc : P.pos = line (e' 0) (0 + 1 - d)) (hl : l.valid) (hK : IsCompact (closure (points l.dom)))
    (hG : points l.dom ⊆ upSet A.pos ∩ downSet P.pos)
    (hC : Cof A P l s₀ s₁ t₀ t₁) (hθ : Continuous θ) (ran : ∀ t ≤ c.through 0, c.η t ∈ Complex.exp '' points l.dom → t ∈ range θ) :
    Door c (l.chartAt 0 ∘ exchange) θ := by
  intro r
  have nL := W.nL 0 hv
  have hcη : Continuous c.η := F.area.1.1
  have hT0 : c.η (c.through 0) = 0 := F.thru.val 0 hv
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
  have hzP : Complex.exp z = pth e 0 (lt y) := by
    have := N31_6Fin.exp_line (v := 0) nL 0 (lt y)
    rw [add_zero] at this
    rw [hz, ha]; exact this
  have hz0 : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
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
    have et : c.η t = Complex.exp z := OnePoint.coe_injective et
    have htlt : t < c.through 0 := lt_of_le_of_ne ht fun h => hz0 (by rw [← et, h, hT0])
    by_contra hn
    have hR : IsOpen (range θ)ᶜ := (isCompact_range hθ).isClosed.isOpen_compl
    have hO : IsOpen (Complex.exp '' (N₁ ∩ N₂)) := Complex.isOpenMap_exp _ (o1.inter o2)
    have h5 : ∀ᶠ t' in 𝓝 t, t' ∈ (range θ)ᶜ ∧ c.η t' ∈ Complex.exp '' (N₁ ∩ N₂) ∧ t' < c.through 0 :=
      (Filter.eventually_iff.2 (hR.mem_nhds hn)).and ((hcη.continuousAt.eventually_mem (hO.mem_nhds (et ▸ ⟨z, ⟨m1, m2⟩, rfl⟩))).and
        (Iio_mem_nhds htlt))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h5
    obtain ⟨-, ⟨q, hq, rfl⟩, h6, h7⟩ := F.thru.dense.exists_between (show t - ε < t by linarith)
    obtain ⟨h8, ⟨n', hn', en⟩, h9⟩ := hb (y := c.through q) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [F.thru.val q hq] at en
    obtain ⟨w, ⟨w1, w2⟩, ew⟩ := lf_of_lt W hq hv hd ((F.thru.lt q hq 0 hv).2 h9)
    have ew : Complex.exp w + 0 = q := ew
    rw [add_zero] at ew
    rw [← ha] at w1
    rw [← hc] at w2
    obtain ⟨j, hj⟩ := exp_eq_deck (en.trans ew.symm)
    have h10 := g1 w (disjoint_left.1 H.la.sides'.2.2.1 w1) (fun h => disjoint_left.1 H.lc.sides'.2.2.1 h w2) j (hj ▸ hn'.1)
    rw [h10, show deck 0 w = w by simp [deck]] at hj
    exact h8 (ran _ h9.le (by rw [F.thru.val q hq]; exact ⟨w, g2 w (hj ▸ hn'.2) ⟨w1, w2⟩, ew⟩))
  · have h5 : Complex.exp z ∈ c.η '' Ici (c.through 0) := by
      rw [future_eq W hS F hv hd]
      exact (tr_closure W hv hd (.inl (.inr ⟨lt y, hzP.symm⟩))).2
    obtain ⟨t, ht, et⟩ := h5
    refine ⟨t, lt_of_le_of_ne ht fun h => hz0 (by rw [← et, ← h, hT0]), ?_⟩
    rw [hfx, et]

end IGBlueprint.Lib.N48_4Fin
