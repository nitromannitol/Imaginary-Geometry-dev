import IGBlueprint.Lib.S2_N11_4FrDCut
import IGBlueprint.Lib.S2_N11_4FreWin
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 11.4, the departure of a walk: the arc for the cut, moved off the line

A central arc of a shield label may touch the line. `push_arc`: it can be moved into the open half plane without moving
its part in the box, and off a given closed set which it misses.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint
namespace Lib.N11_4Wlk

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4FrD

/-- `Straight` of a function gives `Straight` of its curve. -/
theorem straight_ofFun {B : EndBox} {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1))
    (h1 : ∃ u ∈ Icc (0:ℝ) 1, F u ∈ B.line 4 ∧ ∀ v ∈ Icc 0 u, F v ∈ B.F '' {z ∈ EndBox.frame | |z.im| < 1})
    (h2 : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, u ≤ v → F u ∈ B.line (9 / 4) →
      F v ∉ B.F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2}) : Straight B (Curve.ofFun F) := by
  obtain ⟨φ, k⟩ := N62_7Fin.exists_clocked hF
  constructor
  · obtain ⟨u, hu, h4, hst⟩ := h1
    refine ⟨φ u, k.maps hu, by rw [k.run u hu]; exact h4, fun v hv => ?_⟩
    obtain ⟨w, hw, rfl⟩ := k.surj ⟨hv.1, hv.2.trans (k.maps hu).2⟩
    rcases le_total w u with h | h
    · rw [k.run w hw]; exact hst w ⟨hw.1, h⟩
    · rw [le_antisymm hv.2 (k.mono hu hw h), k.run u hu]; exact hst u ⟨hu.1, le_rfl⟩
  · intro u hu v hv huv h9
    obtain ⟨a, ha, rfl⟩ := k.surj hu
    obtain ⟨b, hb, rfl⟩ := k.surj hv
    rw [k.run a ha] at h9
    rcases le_total a b with h | h
    · rw [k.run b hb]; exact h2 a ha b hb h h9
    · rw [← le_antisymm huv (k.mono hb ha h), k.run a ha]; exact h2 a ha a ha le_rfl h9

theorem trace_ofFun {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) {q : Sph} (hq : q ∈ (Curve.ofFun F).trace) :
    ∃ u ∈ Icc (0:ℝ) 1, F u = q := by
  obtain ⟨φ, k⟩ := N62_7Fin.exists_clocked hF
  obtain ⟨t, ht, rfl⟩ := hq
  obtain ⟨u, hu, rfl⟩ := k.surj ht
  exact ⟨u, hu, (k.run u hu).symm⟩

/-- Room between a compact and a closed set. -/
theorem room_ok {K C : Set ℂ} (hK : IsCompact K) (hC : IsClosed C) (h : Disjoint K C) :
    ∃ δ > 0, ∀ a ∈ K, ∀ b, ‖b - a‖ < δ → b ∉ C := by
  obtain ⟨δ, hδ, hs⟩ := hK.exists_thickening_subset_open hC.isOpen_compl (disjoint_left.1 h)
  exact ⟨δ, hδ, fun a ha b hb => hs (mem_thickening_iff.2 ⟨a, ha, by rwa [dist_eq_norm]⟩)⟩

/-- **A central arc, moved off the line.** -/
theorem push_arc {B : EndBox} (hB : B.valid) {e : End} {L : ℝ} (hL : 0 < L) (hBW : B.area ⊆ e.near (-(12 * L)))
    {y : Curve} (hv : y.start ∈ B.v) (hch : y.trace ⊆ closure half) (hfin : y.finish ∉ e.near (-(20 * L)))
    (hS : Straight B y) {G : Set Sph} (hG : IsClosed G) (hGn : e.turn (pt 0) ∈ G) (hGy : Disjoint G y.trace) :
    ∃ γ : Curve, γ.start ∈ B.v ∧ γ.trace ⊆ half ∧ Disjoint G γ.trace ∧ Straight B γ ∧
      γ.finish ∉ e.near (-(12 * L)) := by
  have hc : ContinuousOn y.run (Icc 0 1) := N11_3Fin.run_cont y
  obtain ⟨⟨a, ha, h4, hst⟩, hret⟩ := hS
  obtain ⟨u₂, hu₂, h9⟩ := hit_nine hB hv ha h4 hst
  have hS1 : B.F '' {z ∈ EndBox.frame | |z.im| < 1} ⊆ B.area := image_mono fun z hz => hz.1
  have pc : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  -- the first time beyond `13L`
  set A : Set ℝ := Icc 0 1 ∩ y.run ⁻¹' (e.near (-(13 * L)))ᶜ with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc (isOpen_near e _).isClosed_compl) inter_subset_left
  have hAne : A.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, fun h => hfin (near_sub e (by linarith) h)⟩
  set t₀ := sInf A with ht₀
  have t0A : t₀ ∈ A := hAc.sInf_mem hAne
  have t0I := t0A.1
  have hbef : ∀ t ∈ Ico 0 t₀, y.run t ∈ e.near (-(13 * L)) := fun t ht => by
    by_contra k
    exact absurd (csInf_le hAc.bddBelow ⟨⟨ht.1, ht.2.le.trans t0I.2⟩, k⟩) (not_le.2 ht.2)
  have hsub : Icc 0 t₀ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right t0I.2
  have hat : a < t₀ := by
    by_contra k
    exact t0A.2 (near_sub e (by linarith) (hBW (hS1 (hst t₀ ⟨t0I.1, not_lt.1 k⟩))))
  have t0p : 0 < t₀ := ha.1.trans_lt hat
  have hne : ∀ t ∈ Icc 0 t₀, y.run t ≠ pole := by
    intro t ht h
    cases e
    · have h1 : y.run t ∈ closure (End.bottom.near (-(13 * L))) := by
        rcases ht.2.eq_or_lt with h2 | h2
        · have h3 := ((hc t₀ t0I).mono (s := Ico 0 t₀) (Ico_subset_Icc_self.trans hsub)).mem_closure
            (by rw [closure_Ico t0p.ne]; exact ⟨t0p.le, le_rfl⟩) hbef
          rwa [h2]
        · exact subset_closure (hbef t ⟨ht.1, h2⟩)
      exact goal_out .bottom (14 * L) (show pole ∈ _ from h ▸ closure_near .bottom (by linarith) h1)
    · refine disjoint_left.1 hGy hGn ⟨t, hsub ht, h.trans ?_⟩
      show pole = dilation (-1) (invert (pt 0))
      rw [show invert (pt 0) = pole from ite_eq_left rfl]
      rfl
  -- the path in the plane
  have hex : ∀ t, ∃ z : ℂ, t ∈ Icc 0 t₀ → pt z = y.run t := fun t => by
    by_cases ht : t ∈ Icc 0 t₀
    · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hne t ht)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose w hw using hex
  have hwc : ContinuousOn w (Icc 0 t₀) := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
    exact (hc.mono hsub).congr fun t ht => hw t ht
  have hwim : ∀ t ∈ Icc 0 t₀, 0 ≤ (w t).im := fun t ht =>
    mem_closure_pt.1 (by rw [hw t ht]; exact hch ⟨t, hsub ht, rfl⟩)
  -- how far a point is moved
  set D : Set ℂ := pt ⁻¹' B.area with hD
  have hDc : IsClosed D := (N11_3Fin.frame_compact.image_of_continuousOn hB.1).isClosed.preimage pc
  have hDn : D.Nonempty := ⟨w 0, by
    show pt (w 0) ∈ B.area
    rw [hw 0 ⟨le_rfl, t0p.le⟩]
    exact hS1 (hst 0 ⟨le_rfl, ha.1⟩)⟩
  set φ : ℂ → ℝ := fun z => min 1 (infDist z D) with hφ
  have φc : Continuous φ := continuous_const.min (continuous_infDist_pt D)
  have φ0 : ∀ z, 0 ≤ φ z := fun z => le_min zero_le_one infDist_nonneg
  have φ1 : ∀ z, φ z ≤ 1 := fun z => min_le_left _ _
  have φD : ∀ z ∈ D, φ z = 0 := fun z hz => by
    show min 1 (infDist z D) = 0
    rw [infDist_zero_of_mem hz]
    exact min_eq_right zero_le_one
  have φp : ∀ z ∉ D, 0 < φ z := fun z hz => lt_min one_pos ((hDc.notMem_iff_infDist_pos hDn).1 hz)
  -- the first time on the line `9/4`
  set T : Set ℝ := Icc 0 a ∩ y.run ⁻¹' B.line (9 / 4) with hT
  have hline : IsClosed (B.line (9 / 4)) := (box_compact hB
    (N11_3Fin.frame_compact.isClosed.inter (isClosed_eq continuous_re continuous_const)) fun _ h => h.1).isClosed
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset
    ((hc.mono (Icc_subset_Icc_right ha.2)).preimage_isClosed_of_isClosed isClosed_Icc hline) inter_subset_left
  set u₁ := sInf T with hu₁
  have u1T : u₁ ∈ T := hTc.sInf_mem ⟨u₂, hu₂, h9⟩
  -- the three margins
  have hG2 : IsClosed (B.F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2}) := (box_compact hB
    (N11_3Fin.frame_compact.isClosed.inter ((isClosed_le continuous_re continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_im) continuous_const))) fun _ h => h.1).isClosed
  obtain ⟨δ₁, hδ₁, H1⟩ := room_ok (isCompact_Icc.image_of_continuousOn hwc) (hG.preimage pc) (by
    rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ h
    exact disjoint_left.1 hGy (show pt (w t) ∈ G from h) (by rw [hw t ht]; exact ⟨t, hsub ht, rfl⟩))
  obtain ⟨δ₂, hδ₂, H2⟩ := room_ok (isCompact_singleton (x := w t₀))
    ((isClosed_closure (s := e.near (-(12 * L)))).preimage pc) (by
      rw [disjoint_singleton_left]
      intro h
      have h' : pt (w t₀) ∈ closure (e.near (-(12 * L))) := h
      rw [hw t₀ ⟨t0p.le, le_rfl⟩] at h'
      exact t0A.2 (closure_near e (by linarith) h'))
  obtain ⟨δ₃, hδ₃, H3⟩ := room_ok (isCompact_Icc.image_of_continuousOn
    (hwc.mono (Icc_subset_Icc_left u1T.1.1 : Icc u₁ t₀ ⊆ Icc 0 t₀))) (hG2.preimage pc) (by
      rw [disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ h
      have h' : pt (w t) ∈ B.F '' {z ∈ EndBox.frame | z.re ≤ 2 ∧ |z.im| ≤ 2} := h
      have ht' : t ∈ Icc 0 t₀ := ⟨u1T.1.1.trans ht.1, ht.2⟩
      rw [hw t ht'] at h'
      exact hret u₁ ⟨u1T.1.1, u1T.1.2.trans ha.2⟩ t (hsub ht') ht.1 u1T.2 h')
  set ε := min δ₁ (min δ₂ δ₃) / 2 with hε
  have hεp : 0 < ε := half_pos (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  have hεl : ε < min δ₁ (min δ₂ δ₃) := half_lt_self (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  -- the moved path
  set g : ℝ → ℂ := fun t => w t + ((ε * φ (w t) : ℝ) : ℂ) * I with hg
  have hgc : ContinuousOn g (Icc 0 t₀) :=
    hwc.add ((continuous_ofReal.comp_continuousOn (continuousOn_const.mul (φc.comp_continuousOn hwc))).mul continuousOn_const)
  have hgw : ∀ t, ‖g t - w t‖ < min δ₁ (min δ₂ δ₃) := fun t => by
    rw [show g t - w t = ((ε * φ (w t) : ℝ) : ℂ) * I from add_sub_cancel_left _ _, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg (mul_nonneg hεp.le (φ0 _))]
    exact (mul_le_of_le_one_right hεp.le (φ1 _)).trans_lt hεl
  have hgim : ∀ t, (g t).im = (w t).im + ε * φ (w t) := fun t => by simp [hg]
  have hgD : ∀ t ∈ Icc 0 t₀, y.run t ∈ B.area → pt (g t) = y.run t := fun t ht h => by
    have h1 : w t ∈ D := show pt (w t) ∈ B.area from (hw t ht).symm ▸ h
    rw [← hw t ht]
    simp only [hg, φD _ h1, mul_zero, ofReal_zero, zero_mul, add_zero]
  have hgh : ∀ t ∈ Icc 0 t₀, pt (g t) ∈ half := fun t ht => by
    by_cases h : y.run t ∈ B.area
    · rw [hgD t ht h]; exact hB.2.2 h
    · refine ⟨g t, ?_, rfl⟩
      show 0 < (g t).im
      rw [hgim]
      exact add_pos_of_nonneg_of_pos (hwim t ht) (mul_pos hεp (φp _ fun k => h (hw t ht ▸ (show pt (w t) ∈ B.area from k))))
  -- the curve
  set F : ℝ → Sph := fun u => pt (g (t₀ * u)) with hF
  have hm : ∀ u ∈ Icc (0:ℝ) 1, t₀ * u ∈ Icc 0 t₀ := fun u hu =>
    ⟨mul_nonneg t0p.le hu.1, mul_le_of_le_one_right t0p.le hu.2⟩
  have hFc : ContinuousOn F (Icc 0 1) := pc.comp_continuousOn (hgc.comp (by fun_prop) hm)
  obtain ⟨e0, e1⟩ := N11_3Fin.ends_ofFun hFc
  refine ⟨Curve.ofFun F, ?_, ?_, ?_, straight_ofFun hFc ?_ ?_, ?_⟩
  · rw [e0]
    show pt (g (t₀ * 0)) ∈ _
    rw [mul_zero, hgD 0 ⟨le_rfl, t0p.le⟩ (hS1 (hst 0 ⟨le_rfl, ha.1⟩))]
    exact hv
  · intro q hq
    obtain ⟨u, hu, rfl⟩ := trace_ofFun hFc hq
    exact hgh _ (hm u hu)
  · rw [disjoint_left]
    intro q hqG hq
    obtain ⟨u, hu, rfl⟩ := trace_ofFun hFc hq
    exact H1 _ ⟨_, hm u hu, rfl⟩ _ ((hgw _).trans_le (min_le_left _ _)) hqG
  · have e2 : t₀ * (a / t₀) = a := mul_div_cancel₀ _ t0p.ne'
    have key : ∀ v ∈ Icc 0 a, pt (g v) = y.run v := fun v hv =>
      hgD v ⟨hv.1, hv.2.trans hat.le⟩ (hS1 (hst v hv))
    refine ⟨a / t₀, ⟨div_nonneg ha.1 t0p.le, (div_le_one t0p).2 hat.le⟩, ?_, fun v hv => ?_⟩
    · show pt (g (t₀ * (a / t₀))) ∈ _
      rw [e2, key a ⟨ha.1, le_rfl⟩]
      exact h4
    · have hv' : t₀ * v ∈ Icc 0 a := ⟨mul_nonneg t0p.le hv.1, by
        rw [← e2]; exact mul_le_mul_of_nonneg_left hv.2 t0p.le⟩
      show pt (g (t₀ * v)) ∈ _
      rw [key _ hv']
      exact hst _ hv'
  · intro u hu v hv huv h
    have hle : t₀ * u ≤ t₀ * v := mul_le_mul_of_nonneg_left huv t0p.le
    have h1 : u₁ ≤ t₀ * u := by
      by_contra k
      have h2 : t₀ * u ∈ Icc 0 a := ⟨(hm u hu).1, (not_le.1 k).le.trans u1T.1.2⟩
      have h3 : pt (g (t₀ * u)) = y.run (t₀ * u) := hgD _ (hm u hu) (hS1 (hst _ h2))
      have h4' : y.run (t₀ * u) ∈ B.line (9 / 4) := h3 ▸ h
      exact k (csInf_le hTc.bddBelow ⟨h2, h4'⟩)
    exact H3 _ ⟨_, ⟨h1.trans hle, (hm v hv).2⟩, rfl⟩ _
      ((hgw _).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  · rw [e1]
    show pt (g (t₀ * 1)) ∉ _
    rw [mul_one]
    exact fun h => H2 _ (mem_singleton _) _ ((hgw _).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      (subset_closure h)

end Lib.N11_4Wlk
end IGBlueprint
