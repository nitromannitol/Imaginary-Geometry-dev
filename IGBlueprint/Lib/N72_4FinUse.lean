import IGBlueprint.Lib.N72_4FinUsePrf
import IGBlueprint.Lib.N72_4FinPrbJoi
import IGBlueprint.Lib.N72_4FinMrgTur

/-!
# Node 72.4: `OrdStep` from `Merge`

At the end `t` of an excursion of the wall, a probe from a rational point right of `t` joins the wall before `t` (`Merge`). It is a sample of the flat word, so its restarts are
ordinary graphs (`rst`): shortly before the landing (`Fine.rise`) and at the landing (`Fine.land`). The pieces are pieces of the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)

/-- **The two graphs from one probe.** -/
theorem Use.two_graphs {k h : ℝ} {T : TestFamily} {c : ℝ} {A : Curve} {t z R : ℝ} {f : Fld (hb z R)} {C : Curve} {G : HField} {B : Curve} {v b c₁ c₂ : ℝ} {θ : ℝ → ℝ}
    (hJ : Prb.Jn k h T c A t z R f C G B v b c₁ c₂ θ) (hR : 0 < R) {x a₀ : ℝ} (hx : A.run t = realPt x) (hxz : x < z) (ha₀ : a₀ < t)
    (hup : ∀ r ∈ Ioo a₀ t, A.run r ∈ half) :
    (∃ a ∈ Ioo (0:ℝ) t, ∃ W : Word, Rg k T f W (A.part a t) (Lands W h (A.run t))) ∧
      ∃ b' ∈ Ioo t 1, Rg k T f (.adjacent h 0) (A.part t b') fun _ _ _ _ => True := by
  have hM := hJ.mv
  have mt : t ∈ Icc v b := ⟨hJ.vt.le, hJ.tb.le⟩
  have mv : v ∈ Icc v b := ⟨le_rfl, (hJ.vt.trans hJ.tb).le⟩
  have mb : b ∈ Icc v b := ⟨(hJ.vt.trans hJ.tb).le, le_rfl⟩
  have h1 : c₁ < θ t := by rw [← hM.left]; exact hM.mono mv mt hJ.vt
  have h2 : θ t < c₂ := by rw [← hM.right]; exact hM.mono mt mb hJ.tb
  have hτ : θ t ∈ Ioo (0:ℝ) 1 := ⟨hM.pos.trans h1, h2.trans hM.lt⟩
  have hrun := hM.run t mt
  have hreal : C.run (θ t) = realPt (x - z) := Prb.tr_real (hrun.trans hx)
  have hneg : x - z < 0 := by linarith
  have hsm : (C.part 0 (θ t)).trace ⊆ pt '' Metric.ball 0 (R/c) := by
    refine Subset.trans ?_ hJ.small
    rw [N60_4Fin.part_tr C le_rfl hτ.1.le hτ.2.le, N60_4Fin.part_tr C le_rfl (hM.pos.trans hJ.lt).le hM.lt.le]
    exact image_mono (Icc_subset_Icc le_rfl h2.le)
  have hld : LandsNeg C (θ t) := by
    have ma : max v a₀ ∈ Icc v b := ⟨le_max_left _ _, (max_lt hJ.vt ha₀).le.trans hJ.tb.le⟩
    refine ⟨⟨_, hneg, hreal⟩, θ (max v a₀), ⟨hM.pos.le.trans (hM.mem ma).1, hM.mono ma mt (max_lt hJ.vt ha₀)⟩, fun r hr => ?_⟩
    obtain ⟨r', hr', rfl⟩ := hM.surj ⟨(hM.mem ma).1.trans hr.1.le, hr.2.le.trans h2.le⟩
    have q1 := (hM.mono.lt_iff_lt ma hr').1 hr.1
    have q2 := (hM.mono.lt_iff_lt hr' mt).1 hr.2
    exact Prb.tr_half (by rw [hM.run r' hr']; exact hup r' ⟨(le_max_right _ _).trans_lt q1, q2⟩)
  constructor
  · obtain ⟨a, ha, W, hW⟩ := hJ.good.fine.rise z R f hR hJ.field (θ t) hτ hld hsm c₁ h1
    have ha1 := (le_max_left _ _).trans_lt ha.1
    obtain ⟨a', ha', rfl⟩ := hM.surj ⟨ha1.le, ha.2.le.trans h2.le⟩
    have q2 := (hM.mono.lt_iff_lt ha' mt).1 ha.2
    refine ⟨a', ⟨hJ.v0.trans_le ha'.1, q2⟩, W, ?_⟩
    rwa [hM.part a' ha' t mt q2, hrun] at hW
  · obtain ⟨η, h3, h4, h5⟩ := hJ.good.fine.land z R f hR hJ.field (θ t) hτ ⟨_, hneg, hreal⟩ hsm
    have hg := h5 (θ t) ⟨by linarith, le_rfl⟩ hld
    have hFc : Continuous (translate (z : ℂ)) := N5_2.continuous_translate _
    have hFi : Function.Injective (translate (z : ℂ)) := N5_2L.translate_injective _
    obtain ⟨φ, p1, p2, -, p4⟩ := Prb.clk_map hJ.good.goes.simple hFc hFi
    set e := min (θ t + η) c₂ with he
    have e1 : θ t < e := lt_min (by linarith) h2
    have e2 : e ≤ θ t + η := min_le_left _ _
    have e3 : e ≤ c₂ := min_le_right _ _
    obtain ⟨b', hb', hbe⟩ := hM.surj ⟨h1.le.trans e1.le, e3⟩
    have q : t < b' := (hM.mono.lt_iff_lt mt hb').1 (by rw [hbe]; exact e1)
    have m0 : θ t ∈ Icc (0:ℝ) 1 := ⟨hτ.1.le, hτ.2.le⟩
    have m1 : e ∈ Icc (0:ℝ) 1 := ⟨m0.1.trans e1.le, e2.trans h4.le⟩
    have m2 : θ t + η ∈ Icc (0:ℝ) 1 := ⟨by linarith [m0.1], h4.le⟩
    rw [← p4 _ _ m0.1 (by linarith) h4.le] at hg
    have h6 := Prb.rg_short (Prb.map_simple hJ.good.goes.simple hFc hFi) (p2.maps m0).1 (p1 m0 m1 e1) (p2.mono m1 m2 e2) (p2.maps m2).2 hg
    rw [p4 _ _ m0.1 e1.le m1.2, ← hbe, hM.part t mt b' hb' q] at h6
    exact ⟨b', ⟨q, hb'.2.trans_lt hJ.b1⟩, h6⟩

/-- **The graphs at the ends of the excursions**, from the probes of the rationals. -/
theorem u2 (hM : Merge) (_ : GeoStep) : OrdStep := by
  intro p hF w T hT
  obtain ⟨c, hc, hfine⟩ := rst
  have hk := flow hF
  obtain ⟨zz, hz⟩ := exists_surjective_nat ℚ
  have hS : Countable Side := N62_8Fin.countable_side
  have key : ∀ (s : Side) (j : ℕ), ∀ᵐ u ∂one p w, ∀ d, Fut p u d → ∀ t, 1 ≤ j → 0 < gap p s j → excursionRecord d s j t → ordinaryRecord d p T s j t := by
    intro s j
    set h := gap p s j / lam (dual p.K) - 2 with hh
    have hT' : ∃ T', Full (dual p.K) T' ∧ ((Word.adjacent h (-2-h)).ready → ∀ v : Curve × HField, (Word.adjacent h (-2-h), v) ∈ T' → Prb.Good (dual p.K) h T c v.1 v.2) := by
      by_cases hr : (Word.adjacent h (-2-h)).ready
      · obtain ⟨T', h1, h2⟩ := Lnd.full_one (Prb.ae_good hk hr (hfine _ h T hk hr hT))
        exact ⟨T', h1, fun _ => h2⟩
      · exact ⟨univ, ⟨MeasurableSet.univ, fun _ _ => ae_of_all _ fun _ => mem_univ _⟩, fun a => absurd a hr⟩
    obtain ⟨T', hT', hTl⟩ := hT'
    filter_upwards [hM p hF w (fun i => (zz i : ℝ)) T' hT'] with u hu d hd t hj hg he
    obtain ⟨δ, hδ, hoff⟩ := Lnd.near_off hd hj he
    have hv := visit_real he.1
    have hxI : d.reading s t ∈ Ioo ((j : ℝ) - 1) (j + d.foot) := by
      obtain ⟨y, hy, e⟩ := he.1.2
      rw [hv] at e; exact N43_3Fin.realPt_injective e ▸ hy
    have hfoot : d.foot < 0 := hd.root.foot.2
    set x := d.reading s t with hxd
    set R₀ := min (x - (j - 1)) ((j + d.foot - x)/2) / 2 with hR₀
    have hR0 : 0 < R₀ := half_pos (lt_min (by linarith [hxI.1]) (by linarith [hxI.2]))
    have hc0 : 0 < c := by linarith
    set ε := R₀ / c / 2 with hεd
    have hε : 0 < ε := by positivity
    obtain ⟨δ', hδ', hm⟩ := hu d hd s j t hj hg he.1 ε hε
    have hδ₁ : 0 < min (min δ δ') (min ε ((j + d.foot - x)/2)) := lt_min (lt_min hδ hδ') (lt_min hε (by linarith [hxI.2]))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + min (min δ δ') (min ε ((j + d.foot - x)/2)) by linarith)
    obtain ⟨i, rfl⟩ := hz q
    have l1 := (min_le_left (min δ δ') (min ε ((j + d.foot - x)/2))).trans (min_le_left _ _)
    have l2 := (min_le_left (min δ δ') (min ε ((j + d.foot - x)/2))).trans (min_le_right _ _)
    have l3 := (min_le_right (min δ δ') (min ε ((j + d.foot - x)/2))).trans (min_le_left _ _)
    have l4 := (min_le_right (min δ δ') (min ε ((j + d.foot - x)/2))).trans (min_le_right _ _)
    obtain ⟨C, G, hP, hJ⟩ := hm i ⟨hq1, by linarith⟩ (hoff _ ⟨hq1, by linarith⟩)
    have hrad : R₀ ≤ rad (zz i : ℝ) := Prb.rad_low hfoot hxI ⟨hq1, by linarith⟩
    have hzx : |(zz i : ℝ) - x| < ε := by rw [abs_lt]; constructor <;> linarith
    have h2ε : 2 * ε ≤ rad (zz i : ℝ) / c := by
      have : 2 * ε = R₀ / c := by rw [hεd]; ring
      rw [this]; exact div_le_div_of_nonneg_right hrad hc0.le
    obtain ⟨B, v, b, c₁, c₂, θ, hJn⟩ := Prb.joined (hTl hP.ready) (wall_half hd s).1 hzx h2ε hP hJ
    obtain ⟨ht, a₀, hat, ha, hop, -⟩ := he
    obtain ⟨⟨a, ha', W, h5⟩, b', hb', h6⟩ := Use.two_graphs hJn (hR0.trans_le hrad) hv hq1 hat
      fun r hr => Lnd.open_mem (wall_half hd s).1 ha.1 hat ht.1.2.le hop hr
    replace h5 := Mg.rg_turn (n := 1) (by rw [Int.cast_one, one_mul]; exact h5)
    replace h6 := Mg.rg_turn (n := 1) (by rw [Int.cast_one, one_mul]; exact h6)
    rw [← hd.W, ← hd.field] at h5 h6
    exact ⟨⟨a, ha', W, pullStep d p T s W _ _ _ (hb_H _ _) (raw_hb (Prb.rad_half _)) hF h5⟩, b', hb',
      pullStep d p T s _ _ _ (fun _ _ _ => True) (hb_H _ _) (raw_hb (Prb.rad_half _)) hF h6⟩
  filter_upwards [ae_all_iff.2 fun s => ae_all_iff.2 fun j => key s j] with u hu d hd s j t hj hg he
  exact hu s j d hd t hj hg he

end IGBlueprint.Lib.N72_4Fin

