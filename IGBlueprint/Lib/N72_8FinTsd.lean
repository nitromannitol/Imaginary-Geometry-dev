import IGBlueprint.Lib.N72_8FinTsdArg
import IGBlueprint.Lib.N72_8FinTsdClk
import IGBlueprint.Lib.N72_8FinTsdWrd

/-!
# Node 72.8, `SideStep`

`std_of`: the stage of `CapSlit` stands on the right of the path of a clean word. `Std.match_of`: the transition to the pocket is a `Match`. `sideStep`: **the base ahead, seen from the
right side of the lap.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tsd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N72_8Fin.Ttl (Nice Clean Turned exists_nice)
open IGBlueprint.Lib.N72_8Fin.Tsn (CapSlit FullS StS Match)

/-- The path of a clean word misses the line on the right. -/
theorem miss_right {k : ℝ} (hk : flowing k) {v : Word} {X : Stage} {h : HField} (nX : Nice k v X h) (hv : v.ordered) (hcl : Clean k v) (h1 : X.path.run 1 = pole) :
    Disjoint X.path.realTrace Side.right.ray := by
  refine Set.disjoint_left.2 fun y hy hy' => ?_
  have hy0 : 0 < y := by have : 0 < (1 : ℝ) * y := hy'; linarith
  obtain ⟨t, ht, e⟩ := hy
  rcases ht.1.eq_or_lt with rfl | h0
  · rw [nX.start] at e
    have h2 : (0 : ℂ) = (y : ℂ) := OnePoint.coe_injective e
    exact hy0.ne' (by exact_mod_cast h2.symm)
  rcases ht.2.eq_or_lt with rfl | h3
  · rw [h1] at e; exact OnePoint.coe_ne_infty _ e.symm
  have h4 := (nX.hit t ⟨h0, h3⟩ .right y hy' e (hcl y hy0).1).2
  rw [abs_of_pos hy0, clean_cum hk.1 hv hcl hy0] at h4
  unfold avoid at h4
  linarith [hk.2]

theorem std_of {k d : ℝ} {v w : Word} {XL Y : Stage} {h' g : HField} {p : Pocket} (K : Rgt p XL.path) {ℋ : Set ℝ} {Γ : ℂ → ℂ} {a : ℂ → ℝ} {r q T₁ t t₁ y₀ : ℝ} {ν : ℝ → ℝ}
    (hC : CapSlit k d ℋ v XL h' w Y g Γ a r q T₁ t t₁ y₀ ν) : Std p XL.path Γ a r := by
  have hr := hC.rad
  have hν : ∀ x ∈ Ioo (-r) 0, ν x ∈ Ioo 0 T₁ := fun x hx => by rw [← hC.onto]; exact ⟨x, hx, rfl⟩
  have hpos : ∀ x ∈ Ioo 0 r, ∃ y : ℝ, 0 < y ∧ Γ x = y := fun x hx => ⟨_, (hC.behind x hx).2.1, Complex.ext (by simp) (by simp [(hC.behind x hx).1])⟩
  refine ⟨K, hr, hC.cont, hC.inj, hC.diff, hC.maps, hC.lift, hC.zero, fun x hx => ⟨ν x, ⟨(hν x hx).1, (hν x hx).2.trans hC.time.2⟩, hC.ahead x hx⟩, hpos,
    fun x hx => (hC.behind x hx).2.2.1, fun x hx => ?_⟩
  -- the rest of the path is at a positive distance
  have hcl : IsClosed (XL.path.run '' Icc T₁ 1) := (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
  have hT0 := hC.time.1
  have hI : ∀ {s : ℝ}, s ∈ Icc T₁ 1 → s ∈ unitInterval := fun hs => ⟨hT0.le.trans hs.1, hs.2⟩
  have hnot : pt (Γ x) ∉ XL.path.run '' Icc T₁ 1 := by
    rintro ⟨s, hs, e⟩
    rcases lt_trichotomy x 0 with h | rfl | h
    · obtain ⟨h1, h2⟩ := hν x ⟨hx.1, h⟩
      have := K.simple (hI hs) ⟨h1.le, h2.le.trans hC.time.2.le⟩ (e.trans (hC.ahead x ⟨hx.1, h⟩).symm)
      linarith [hs.1]
    · rw [Complex.ofReal_zero, hC.zero] at e
      have := K.simple (hI hs) ⟨le_rfl, zero_le_one⟩ (e.trans K.chord.1.symm)
      linarith [hs.1]
    · obtain ⟨y, hy, e'⟩ := hpos x ⟨h, hx.2⟩
      exact Set.disjoint_left.1 K.miss (show y ∈ XL.path.realTrace from ⟨s, hI hs, by rw [e, e']; rfl⟩) (show 0 < (1 : ℝ) * y by linarith)
  have h3 : ContinuousWithinAt (fun z => pt (Γ z)) (cp r) x := OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (hC.cont _ (base_real hx))
  obtain ⟨ε, hε, h4⟩ := Metric.mem_nhdsWithin_iff.1 (h3 (hcl.isOpen_compl.mem_nhds hnot))
  have hx' := abs_lt.2 hx
  refine ⟨min ε (r - |x|), lt_min hε (by linarith), fun z hz => ?_⟩
  have h5 : z ∈ halfDisk r := ⟨hz.1, by
    have h6 : dist z x < r - |x| := (mem_ball.1 hz.2).trans_le (min_le_right _ _)
    have h7 : dist (x : ℂ) 0 = |x| := by rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact mem_ball.2 (by linarith [dist_triangle z (x : ℂ) 0])⟩
  refine ⟨h5, ?_⟩
  rintro ⟨s, hs, e⟩
  rcases le_total s T₁ with h | h
  · exact hC.off z h5 s ⟨hs.1, h⟩ e
  · exact h4 ⟨ball_subset_ball (min_le_left _ _) hz.2, half_base h5⟩ ⟨s, ⟨h, hs.2⟩, e⟩

/-- The points of the diameter without the marks. -/
def good (p : Pocket) (Γ : ℂ → ℂ) (r : ℝ) (w vP : Word) : Set ℝ := Ioo (-r) r \ ((w.marks ∪ {x ∈ Ioo (-r) r | (iv p (Γ x)).re ∈ vP.marks}) \ {0})

/-- **The transition is a `Match`.** -/
theorem Std.match_of {p : Pocket} {C : Curve} {Γ : ℂ → ℂ} {a : ℂ → ℝ} {r : ℝ} (S : Std p C Γ a r) {k : ℝ} {w vP : Word} {g G : HField}
    (hg : restrictField (hCap r) g = coordField (hCap r) Γ a (chi k) G) :
    Match k w vP g (p.inPocket k G) (iv p ∘ Γ) (bg p Γ a) (wd p Γ r) (good p Γ r w vP) := by
  have hJ : good p Γ r w vP ⊆ Ioo (-r) r := sdiff_subset
  have hD : wd p Γ r ∪ Complex.ofReal '' good p Γ r w vP ⊆ wd p Γ r ∪ Complex.ofReal '' Ioo (-r) r := union_subset_union_right _ (image_mono hJ)
  have hfin : ({x ∈ Ioo (-r) r | (iv p (Γ x)).re ∈ vP.marks} : Set ℝ).Finite := by
    refine Set.Finite.of_finite_image (f := fun x : ℝ => (iv p (Γ x)).re) ((N7_1H.finite_marks vP).subset (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)) fun x hx y hy e => ?_
    have h1 : (iv p ∘ Γ) x = (iv p ∘ Γ) y := Complex.ext e ((S.real_val hx.1).1.trans (S.real_val hy.1).1.symm)
    exact_mod_cast S.tr_inj (Or.inr ⟨x, hx.1, rfl⟩) (Or.inr ⟨y, hy.1, rfl⟩) h1
  have ho : IsOpen (good p Γ r w vP) := isOpen_Ioo.sdiff (((N7_1H.finite_marks w).union hfin).subset sdiff_subset).isClosed
  have hpW : points (win (wd p Γ r)) = wd p Γ r := S.wd_open.interior_eq
  have hpC : points (hCap r) = halfDisk r := (half_opn r).interior_eq
  have hle : win (wd p Γ r) ≤ hCap r := fun z hz => by
    have h1 : z ∈ wd p Γ r := by rw [← hpW]; exact hz
    show z ∈ points (hCap r); rw [hpC]; exact h1.1
  refine ⟨S.wd_open, fun z hz => hz.1.1, S.tr_diff, S.tr_inj.mono hD, S.tr_maps, S.tr_lift, ?_, fun x hx => ?_, S.tr_cont.mono hD, fun x hx => ?_, fun x hx hx0 => ?_⟩
  · -- the field
    have hiC : InjOn Γ (halfDisk r) := S.inj.mono half_base
    rw [← N28_2Fin.restrict_restrict hle (show hCap r ≤ hWin from fun z hz => by
      have h1 : z ∈ halfDisk r := by rw [← hpC]; exact hz
      exact h1.1) g, hg]
    have e1 : restrictField (win (wd p Γ r)) (coordField (hCap r) Γ a (chi k) G) = coordField (win (wd p Γ r)) Γ a (chi k) G :=
      N21_2.restrictField_pullAdd hle (by rw [hpC]; exact S.diff) (by rw [hpC]; exact hiC) (by rw [hpC]; exact S.maps) (by rw [hpC]; exact continuousOn_const.mul S.lift.1) G
    rw [e1]
    obtain ⟨c1, c2, c3⟩ := S.K.chart_diff
    refine (N14_1.coordField_comp_on (U := hWin) (V := hWin) (chi k) c1 c3 (fun z hz => N9_8.dom_subset S.K.hp (c2 hz) |>.1) S.K.lift.1 (by rw [hpW]; exact S.tr_diff)
      (by rw [hpW]; exact S.tr_inj.mono subset_union_left) (by rw [hpW]; exact S.tr_maps) (by rw [hpW]; exact S.tr_lift.1) (by rw [hpW]; exact fun z hz => S.K.iv_dom.2.2 _ hz.2)
      (fun z _ => ?_) G).symm
    show p.arg (iv p (Γ z)) + (a z - p.arg (iv p (Γ z))) = a z
    ring
  · obtain ⟨ε, hε, h1⟩ := S.near_dom x (hJ hx)
    obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 ho x hx
    rw [Real.ball_eq_Ioo] at h2
    exact ⟨min ε δ, lt_min hε hδ, (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))).trans h1,
      (Ioo_subset_Ioo (by linarith [min_le_right ε δ]) (by linarith [min_le_right ε δ])).trans h2⟩
  · obtain ⟨h1, h2, h3⟩ := S.real_val (hJ hx)
    exact ⟨h1, S.arg_zero (hJ hx), h2, h3⟩
  · exact ⟨fun h => hx.2 ⟨Or.inl h, hx0⟩, fun h => hx.2 ⟨Or.inr ⟨hx.1, h⟩, hx0⟩⟩

end IGBlueprint.Lib.N72_8Fin.Tsd

namespace IGBlueprint.Lib.N72_8Fin.Ttl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N72_8Fin.Tsd

/-- **`SideStep`.** -/
theorem sideStep : SideStep := by
  intro k hk E₀ hE₀
  obtain ⟨En, hEn, hn⟩ := exists_nice hk
  refine ⟨E₀ ∩ En, ⟨hE₀.1.inter hEn.1, fun w hw => by filter_upwards [hE₀.2 w hw, hEn.2 w hw] with z h1 h2 using ⟨h1, h2⟩⟩, inter_subset_left, ?_⟩
  intro d hd hd' v XL XR h' hv hlow hcl hT w Y g hY ℋ Γ a r q T₁ t t₁ y₀ ν hC R hR
  obtain ⟨hTL, hTR, sL, cL, sR, cR, hpock⟩ := hT
  have nY := hn _ _ _ hY.2
  have nL := hn _ _ _ hTL.2
  have hmiss := miss_right hk nL hv.1 hcl cL.2.1
  -- the pocket
  obtain ⟨P, hP, hPs, -⟩ := N14_1.exists_side_pocket sL cL.1 cL.2.1 cL.2.2 .right hmiss
  obtain ⟨p, hp, hps, -, hfol, vP, XP, hrd, -, hbr, hE⟩ := hpock P hP hPs
  have K : Rgt p XL.path := ⟨hp, hps, sL, cL, hmiss⟩
  have S := std_of K hC
  have nP := hn _ _ _ hE.2
  obtain ⟨c, c', hc, hc', hinv, hrun⟩ := K.clocks sR cR hfol
  rw [← hbr] at hrun
  obtain ⟨-, hrL, hrR⟩ := hrd
  rw [hps] at hrL hrR
  have hr := hC.rad
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  -- the paths in the two charts
  have hiff : ∀ s ∈ Ico (0 : ℝ) 1, ∀ z ∈ wd p Γ r ∪ Complex.ofReal '' Ioo (-r) r, XP.path.run s = pt ((iv p ∘ Γ) z) ↔ XR.path.run (c s) = pt (Γ z) := fun s hs z hz => by
    obtain ⟨h1, h2, -⟩ := K.spec (S.sub_cl hz)
    obtain ⟨h3, h4⟩ := hrun s hs
    rw [h4, ← h2]
    exact ⟨fun h => by rw [h]; rfl, fun h => K.inj h3 (N4_5.pt_mem_closure_half h1) h⟩
  refine ⟨vP, XP, _, hE.1, ?_, iv p ∘ Γ, bg p Γ a, wd p Γ r, good p Γ r w vP, S.match_of hC.fld, ⟨h0, fun h => h.2 rfl⟩, ?_, inter_subset_left, sdiff_subset, fun x hx => ?_,
    c, c', hc, hc', hinv, fun s hs z hz => hiff s hs z (union_subset_union_right _ (image_mono sdiff_subset) hz)⟩
  · -- the opening weights
    have hq := q_eq hk.1 nY nL hv.1 hcl hC
    have e1 : w.cum .left 0 = q := cum_open hr fun y hy => by
      have := hC.fwd.2.2.2 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rwa [abs_neg, abs_of_pos hy.1] at this
    have e2 : w.cum .right 0 = -2 - q := cum_open hr fun y hy => by
      have := hC.back.2.2.2 y hy
      rwa [abs_of_pos hy.1] at this
    have e3 : vP.cum .left 0 = d / lam k - 2 := hrL 0 le_rfl
    have e4 : vP.cum .right 0 = -(d / lam k) := cum_open one_pos fun y hy => by
      have hyr : y ∈ Side.right.ray := show 0 < (1 : ℝ) * y by linarith [hy.1]
      have h1 := hrR y hyr
      rw [abs_of_pos hy.1] at h1
      have h2 : p.atReal y ∈ Side.right.ray := by
        obtain ⟨z, hz, e⟩ := hp.2.2.2.2.2.1 (show p.chart (realPt y) ∈ p.base from ⟨_, ⟨y, by rw [hps]; exact hyr, rfl⟩, rfl⟩)
        rw [hps] at hz
        have h3 : p.atReal y = z := by unfold Pocket.atReal; rw [← e]; simp [realPt, value, pt]
        rw [h3]; exact hz
      have h3 : 0 < p.atReal y := by have : 0 < (1 : ℝ) * p.atReal y := h2; linarith
      rw [h1]; unfold Pocket.read
      rw [hps, abs_of_pos h3]; exact low_right hk.1 hv.1 hcl h3
    unfold openingWord
    rw [e1, e2, e3, e4, hq]; congr 1; ring
  · show iv p (Γ ((0 : ℝ) : ℂ)) = 0
    rw [Complex.ofReal_zero, hC.zero]; exact K.iv_zero.2
  · have hxr : x ∈ Ioo (-r) r := ⟨by linarith [hx.1, hR.2], by linarith [hx.2]⟩
    by_cases h1 : x ∈ w.marks
    · exact Or.inr (Or.inl (nY.passive .left _ _ hC.fwd x ⟨hxr.1, hx.2⟩ h1))
    by_cases h2 : (iv p (Γ x)).re ∈ vP.marks
    · refine Or.inr (Or.inr fun u hu e => ?_)
      have hu' : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      obtain ⟨h3, -, h5⟩ := S.real_val hxr
      have h6 : c' u ∈ Ioo (0 : ℝ) 1 := ⟨by rw [← hc'.zero]; exact hc'.mono ⟨le_rfl, one_pos⟩ hu' hu.1, (hc'.maps hu').2⟩
      have h7 : XP.path.run (c' u) = pt ((iv p ∘ Γ) x) := (hiff _ (hc'.maps hu') _ (Or.inr ⟨x, hxr, rfl⟩)).2 (by rw [(hinv u hu').1, e])
      have h8 : OpenReading vP .left (Iio 0) (d / lam k - 2) := ⟨isOpen_Iio, isConnected_Iio, fun y hy => show 0 < (-1 : ℝ) * y by linarith [show y < 0 from hy],
        fun y _ => hrL _ (abs_nonneg y)⟩
      refine nP.passive .left _ _ h8 _ (h5.1 hx.2) h2 _ h6 (h7.trans ?_)
      show pt (iv p (Γ x)) = pt _
      congr 1
      exact Complex.ext (by simp) (by simpa using h3)
    · refine Or.inl ⟨hxr, fun h => ?_⟩
      rcases h.1 with h | h
      · exact h1 h
      · exact h2 h.2

end IGBlueprint.Lib.N72_8Fin.Ttl
