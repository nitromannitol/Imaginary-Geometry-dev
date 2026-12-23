import IGBlueprint.Lib.N11_4WlkRchCrs
import IGBlueprint.Lib.S2_N11_4FreAsm
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, `ChartStepR`: the first part of each side of the line

`Ctx.exists_end`: the first point `ℓ` of a side which goes to `K₁`. `Ctx.shore`: before it the side `s` lies on its own shore.
`Ctx.rest`: after it all is in `K₁` or beyond the level `5L`.

Copy of `N11_4RchShr` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Wlk.Rch

open IGBlueprint.Lib.N11_4Rch

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg
open IGBlueprint.Lib.N11_4FrC (wl on_line line_off line_cl pole_off U_half turn_ne turn_cl line_turn turn_win line_K)

variable {J : Junction} {r₀ : ℝ} {K₁ U₀ S : Set Sph} {k : Key} {U : Set Sph} {f : SphereMap}

theorem shore_wall {t : Side} (ht : J.e.wallValue (J.p.wall t) = 0) : shoreOf J k t = closure t.physicalRay := ite_eq_left ht

theorem shore_bar {t : Side} (ht : J.e.wallValue (J.p.wall t) ≠ 0) : shoreOf J k t = bar J k t := ite_eq_right ht

theorem shore_closed (J : Junction) (k : Key) (t : Side) : IsClosed (shoreOf J k t) := by
  by_cases ht : J.e.wallValue (J.p.wall t) = 0
  · rw [shore_wall ht]; exact isClosed_closure
  · rw [shore_bar ht]; exact bar_closed J k t

theorem real_cont : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem ray_mem (s : Side) {y : ℝ} : y ∈ s.ray ↔ ∃ η : ℝ, 0 < η ∧ y = s.sign * η := by
  cases s
  · refine ⟨fun h => ⟨-y, ?_, by simp [Side.sign]⟩, ?_⟩
    · have : 0 < (-1 : ℝ) * y := h
      linarith
    · rintro ⟨η, h, rfl⟩
      show 0 < (-1 : ℝ) * (-1 * η)
      linarith
  · refine ⟨fun h => ⟨y, ?_, by simp [Side.sign]⟩, ?_⟩
    · have : 0 < (1 : ℝ) * y := h
      linarith
    · rintro ⟨η, h, rfl⟩
      show 0 < (1 : ℝ) * (1 * η)
      linarith

theorem abs_sign (s : Side) {η : ℝ} (h : 0 ≤ η) : |s.sign * η| = η := by
  cases s <;> simp [Side.sign, abs_of_nonneg h]

theorem between (s : Side) {η η' : ℝ} (h0 : 0 < η) (h : η < η') :
    (0 < s.sign * η ∧ s.sign * η < s.sign * η') ∨ (s.sign * η' < s.sign * η ∧ s.sign * η < 0) := by
  cases s
  · right; simp only [Side.sign]; constructor <;> linarith
  · left; simp only [Side.sign]; constructor <;> linarith

/-- A point of the line of the sphere is on one of the two closed rays; if it is on both and in the window, it is the end. -/
theorem two_rays {p : Sph} (hc : p ∈ closure half) (hn : p ∉ half) (t : Side) :
    p ∈ closure t.physicalRay ∨ p ∈ closure t.opp.physicalRay := by
  have h0 : ∀ x : ℝ, ∀ t : Side, 0 ≤ t.sign * x → realPt x ∈ closure t.physicalRay := by
    intro x t hx
    have h1 : x ∈ closure t.ray := by
      rcases hx.eq_or_lt with h | h
      · have hx0 : x = 0 := by cases t <;> simp [Side.sign] at h <;> linarith
        have h2 : Tendsto (fun η : ℝ => t.sign * η) (𝓝[>] 0) (𝓝 x) := by
          rw [hx0]
          exact ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto h2 ?_
        filter_upwards [self_mem_nhdsWithin] with η hη using (ray_mem t).2 ⟨η, hη, rfl⟩
      · exact subset_closure h
    exact image_closure_subset_closure_image real_cont (mem_image_of_mem realPt h1)
  rcases on_line hc hn with rfl | ⟨x, rfl⟩
  · left
    refine mem_closure_of_tendsto (f := fun η : ℝ => realPt (t.sign * η)) (b := atTop) ((N77_3Fin.real_far t).mono_right nhdsWithin_le_nhds) ?_
    filter_upwards [eventually_gt_atTop 0] with η hη
    exact mem_image_of_mem _ ((ray_mem t).2 ⟨η, hη, rfl⟩)
  · rcases le_total 0 (t.sign * x) with h | h
    · exact Or.inl (h0 x t h)
    · refine Or.inr (h0 x t.opp ?_)
      have : t.opp.sign = -t.sign := by cases t <;> simp [Side.opp, Side.sign]
      rw [this]; linarith

theorem both_rays {p : Sph} {t : Side} (h1 : p ∈ closure t.physicalRay) (h2 : p ∈ closure t.opp.physicalRay) (hw : p ∈ Win J) :
    p = J.e.turn (pt 0) := by
  have key : ∀ q : Sph, q ∈ closure t.physicalRay → q ∈ closure t.opp.physicalRay → q = pt 0 ∨ q = pole := by
    intro q h1 h2
    rcases N14_1.closure_physicalRay t h1 with rfl | ⟨x, hx, rfl⟩
    · exact Or.inr rfl
    · rcases (show (0 : ℝ) ≤ t.sign * x from hx).eq_or_lt with h | h
      · have hx0 : x = 0 := by cases t <;> simp [Side.sign] at h <;> linarith
        exact Or.inl (by rw [hx0]; simp [realPt])
      · exact absurd h2 (N11_4Fre.ray_off t (mem_image_of_mem realPt h))
  have hg := goal_out J.e (12 * J.L)
  rcases key p h1 h2 with h | h
  · cases he : J.e
    · exact h
    · exfalso
      rw [he] at hg
      refine hg ?_
      have e1 : End.top.turn pole = pt 0 := N33_1Fin.exchange_pole
      rw [e1, ← h, ← he]; exact hw
  · cases he : J.e
    · exfalso
      rw [he] at hg
      refine hg ?_
      rw [show End.bottom.turn pole = p from h.symm, ← he]; exact hw
    · rw [h]; exact N33_1Fin.exchange_zero.symm

namespace Ctx

variable (X : Ctx J r₀ K₁ U₀ S k U f)
include X

/-- The first point of a side which goes to `K₁`. -/
theorem exists_end (s : Side) {b : ℝ} (hb : 0 < b) (hK : f (realPt (s.sign * b)) ∈ K₁) :
    ∃ ℓ, 0 < ℓ ∧ ℓ ≤ b ∧ f (realPt (s.sign * ℓ)) ∈ K₁ ∧ ∀ η, 0 ≤ η → η < ℓ → f (realPt (s.sign * η)) ∉ K₁ := by
  have hc : Continuous fun η : ℝ => realPt (s.sign * η) := real_cont.comp (by fun_prop)
  have hc' : ContinuousOn (fun η : ℝ => f (realPt (s.sign * η))) (Icc 0 b) := X.chart.1.2.comp hc.continuousOn fun η _ => line_cl _
  have hT : IsCompact (Icc 0 b ∩ (fun η : ℝ => f (realPt (s.sign * η))) ⁻¹' K₁) :=
    isCompact_Icc.of_isClosed_subset (hc'.preimage_isClosed_of_isClosed isClosed_Icc X.dom.closed) inter_subset_left
  obtain ⟨ℓ, ⟨h1, h2⟩, h3⟩ := hT.exists_isLeast ⟨b, ⟨hb.le, le_rfl⟩, hK⟩
  refine ⟨ℓ, lt_of_le_of_ne h1.1 fun e => ?_, h1.2, h2, fun η h0 h4 h5 => not_le.2 h4 (h3 ⟨⟨h0, h4.le.trans h1.2⟩, h5⟩)⟩
  refine X.end_off ?_
  have h2' : f (realPt (s.sign * ℓ)) ∈ K₁ := h2
  rw [← e, mul_zero] at h2'
  simpa [realPt] using h2'

theorem ne_end {y : ℝ} (hy : y ≠ 0) : f (realPt y) ≠ J.e.turn (pt 0) := fun h => by
  have h3 := X.uniq_off (u := pt 0) (v := realPt y) N11_4.zero_mem_closure_half (line_cl y) X.end_off (h.trans X.chart.2.1.symm)
  have h4 : (y : ℂ) = 0 := OnePoint.coe_injective h3
  exact hy (by exact_mod_cast h4)

theorem K_win {p : Sph} (hp : p ∈ K₁) (hw : p ∈ Win J) : p ∈ half := by_contra fun h => line_K X.dom h hw hp

theorem K_U : Disjoint K₁ U := disjoint_left.2 fun _ h h' => R_sub X.red h' (mem_rcut.2 (Or.inl (Or.inr h)))

theorem end_K : J.e.turn (pt 0) ∉ K₁ := X.chart.2.1 ▸ X.end_off

/-- **Beyond the first point in `K₁`** everything is in `K₁` or beyond the level `5L`. -/
theorem rest (s : Side) {ℓ η : ℝ} (hℓ : 0 < ℓ) (hK : f (realPt (s.sign * ℓ)) ∈ K₁) (h : ℓ ≤ η) :
    f (realPt (s.sign * η)) ∈ off6 J K₁ := by
  rcases h.eq_or_lt with rfl | h
  · exact Or.inl hK
  by_cases hn : f (realPt (s.sign * η)) ∈ K₁
  · exact Or.inl hn
  have hbt := between s hℓ h
  have hη0 : s.sign * η ≠ 0 := fun e => by rcases hbt with k | k <;> linarith [k.1, k.2]
  obtain ⟨hw, hc⟩ := X.line_im hn
  have hline : f (realPt (s.sign * η)) ∉ half → False := fun h1 =>
    X.cross_line hbt h1 hw X.dom.conn.isPreconnected X.K_U (fun p hp hp' => subset_closure (X.K_win hp hp')) X.end_K hn hK X.pole_K
  rcases hc with hc | ⟨t, ht⟩
  · exact (hline hc).elim
  by_cases hwt : J.e.wallValue (J.p.wall t) = 0
  · exact (hline (ray_off t (X.bars.wall t hwt _ ht (win_19 X.ok hw)))).elim
  obtain ⟨hbh, g, g1, g2, g3, g4, g5, g6⟩ := X.bars.arc t hwt
  obtain ⟨v, hv, hve⟩ := (g3.symm ▸ ht : f (realPt (s.sign * η)) ∈ g '' Icc 0 1)
  by_cases hex : ∃ v' ∈ Icc 0 v, g v' ∈ K₁
  · obtain ⟨v', hv', hk⟩ := hex
    have hv1 : v' ∈ Icc (0 : ℝ) 1 := ⟨hv'.1, hv'.2.trans hv.2⟩
    right
    rw [mem_compl_iff, ← hve]
    exact g6 v' hv1 v hv hv'.2 fun h1 => X.bars.off t _ (g3 ▸ mem_image_of_mem g hv1) h1 hk
  exfalso
  push Not at hex
  have hv0 : 0 < v := lt_of_le_of_ne hv.1 fun e => X.ne_end hη0 (by rw [← hve, ← e, g4])
  have m : ∀ u ∈ Icc (0 : ℝ) 1, v * u ∈ Icc 0 v := fun u hu => ⟨mul_nonneg hv.1 hu.1, mul_le_of_le_one_right hv.1 hu.2⟩
  have m' : ∀ u ∈ Icc (0 : ℝ) 1, v * u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨(m u hu).1, (m u hu).2.trans hv.2⟩
  have hfin : ∀ u ∈ Icc (0 : ℝ) 1, J.e.turn (g (v * u)) ≠ pole := fun u hu e => by
    have h1 := off_cut_win X.dom (hex _ (m u hu))
    rw [← turn_turn J.e (g (v * u)), e] at h1
    exact goal_out J.e _ h1
  have hτ : ∀ u ∈ Icc (0 : ℝ) 1, J.e.turn (pt (value (J.e.turn (g (v * u))))) = g (v * u) := fun u hu => by
    rw [N17_2Chart.pt_value (hfin u hu), turn_turn]
  refine X.cross hbt (τ := fun u => value (J.e.turn (g (v * u)))) ?_ ?_ ?_ ?_ (fun u hu => ?_) X.dom.conn.isPreconnected X.K_U
    (fun u hu => ?_) hK X.pole_K
  · intro u hu
    refine ContinuousAt.comp_continuousWithinAt (g := value) (N4_5.continuousAt_value (hfin u hu)) ?_
    exact (turnHomeo J.e).continuous.continuousAt.comp_continuousWithinAt
      ((g1.comp (f := fun u : ℝ => v * u) (by fun_prop) m') u hu)
  · intro u hu u' hu' e
    have h1 : g (v * u) = g (v * u') := by rw [← hτ u hu, ← hτ u' hu', show value _ = value _ from e]
    exact mul_left_cancel₀ hv0.ne' (g2 (m' u hu) (m' u' hu') h1)
  · show value (J.e.turn (g (v * 0))) = 0
    rw [mul_zero, g4, turn_turn]; rfl
  · show _ = J.e.turn (pt (value (J.e.turn (g (v * 1)))))
    rw [hτ 1 ⟨zero_le_one, le_rfl⟩, mul_one, hve]
  · show J.e.turn (pt (value (J.e.turn (g (v * u))))) ∉ U
    rw [hτ u hu]
    exact fun h1 => R_sub X.red h1 (mem_rcut.2 (Or.inr ⟨t, g3 ▸ mem_image_of_mem g (m' u hu)⟩))
  · show J.e.turn (pt (value (J.e.turn (g (v * u))))) ∉ K₁
    rw [hτ u hu]
    exact hex _ (m u hu)

/-- **Before the first point in `K₁`** each side of the line lies on its own shore. -/
theorem shore (s t : Side) (hor : ∀ δ > 0, ∃ η, 0 < η ∧ η < δ ∧ f (realPt (s.sign * η)) ∈ shoreOf J k t) {ℓ η : ℝ}
    (hK : ∀ η, 0 ≤ η → η < ℓ → f (realPt (s.sign * η)) ∉ K₁) (h0 : 0 < η) (h1 : η < ℓ) :
    f (realPt (s.sign * η)) ∈ shoreOf J k t := by
  have hc : ContinuousOn (fun η : ℝ => f (realPt (s.sign * η))) univ :=
    X.chart.1.2.comp (real_cont.comp (by fun_prop : Continuous fun η : ℝ => s.sign * η)).continuousOn fun η _ => line_cl _
  have hc' : Continuous fun η : ℝ => f (realPt (s.sign * η)) := continuousOn_univ.1 hc
  have hT : IsCompact (Icc 0 η ∩ (fun η : ℝ => f (realPt (s.sign * η))) ⁻¹' shoreOf J k t) :=
    isCompact_Icc.inter_right ((shore_closed J k t).preimage hc')
  obtain ⟨η₀, h2, h3, h4⟩ := hor η h0
  obtain ⟨m, ⟨⟨m0, m1⟩, hm⟩, hmax⟩ := hT.exists_isGreatest ⟨η₀, ⟨h2.le, h3.le⟩, h4⟩
  have hmpos : 0 < m := h2.trans_le (hmax ⟨⟨h2.le, h3.le⟩, h4⟩)
  rcases m1.eq_or_lt with rfl | hlt
  · exact hm
  exfalso
  have hm' : f (realPt (s.sign * m)) ∈ shoreOf J k t := hm
  have sne : s.sign ≠ 0 := by cases s <;> simp [Side.sign]
  have hmK := hK m m0 (hlt.trans h1)
  have hmw := off_cut_win X.dom hmK
  have hme := X.ne_end (mul_ne_zero sne hmpos.ne')
  have hop : f (realPt (s.sign * m)) ∉ bar J k t.opp := fun h =>
    hme (X.bars.apart t _ (X.im_half (line_cl _)) hmw hm' h)
  -- the closed set which has to be left
  set Z : Set Sph := bar J k t.opp ∪ (if J.e.wallValue (J.p.wall t) = 0 then closure t.opp.physicalRay else ∅) with hZ
  have hZc : IsClosed Z := (bar_closed J k _).union (by split_ifs <;> [exact isClosed_closure; exact isClosed_empty])
  have hmZ : f (realPt (s.sign * m)) ∉ Z := by
    rintro (h | h)
    · exact hop h
    · split_ifs at h with hwt
      · rw [shore_wall hwt] at hm'
        exact hme (both_rays hm' h hmw)
      · exact h
  have hev : ∀ᶠ x in 𝓝[>] m, f (realPt (s.sign * x)) ∉ Z :=
    nhdsWithin_le_nhds (hc'.continuousAt.eventually (hZc.isOpen_compl.mem_nhds hmZ))
  obtain ⟨x, hx, hmx, hxη⟩ := (hev.and (Ioo_mem_nhdsGT hlt)).exists
  have hxn : f (realPt (s.sign * x)) ∉ shoreOf J k t := fun h =>
    not_le.2 hmx (hmax ⟨⟨m0.trans hmx.le, hxη.le⟩, h⟩)
  have hxK := hK x (m0.trans hmx.le) (hxη.trans h1)
  obtain ⟨hxw, hxc⟩ := X.line_im hxK
  by_cases hwt : J.e.wallValue (J.p.wall t) = 0
  · -- no shield: the line
    rw [shore_wall hwt] at hxn
    have hxo : f (realPt (s.sign * x)) ∉ closure t.opp.physicalRay := fun h => hx (Or.inr (by rw [ite_eq_left hwt]; exact h))
    rcases hxc with h | ⟨t', h⟩
    · rcases two_rays (X.im_half (line_cl _)) h t with k | k
      · exact hxn k
      · exact hxo k
    · by_cases e : t' = t
      · subst e
        exact hxn (X.bars.wall _ hwt _ h (win_19 X.ok hxw))
      · have e' : t' = t.opp := by cases t <;> cases t' <;> simp_all [Side.opp]
        exact hx (Or.inl (e' ▸ h))
  · -- a shield: the chart would leave the flank for the line
    rw [shore_bar hwt] at hxn hm'
    have hxh : f (realPt (s.sign * x)) ∉ half := by
      rcases hxc with h | ⟨t', h⟩
      · exact h
      · by_cases e : t' = t
        · exact absurd (e ▸ h) hxn
        · have e' : t' = t.opp := by cases t <;> cases t' <;> simp_all [Side.opp]
          exact absurd (Or.inl (e' ▸ h)) hx
    obtain ⟨hbh, g, g1, g2, g3, g4, g5, -⟩ := X.bars.arc t hwt
    obtain ⟨v, hv, hve⟩ := (g3.symm ▸ hm' : f (realPt (s.sign * m)) ∈ g '' Icc 0 1)
    have hv0 : 0 < v := lt_of_le_of_ne hv.1 fun e => hme (by rw [← hve, ← e, g4])
    have hsub : Icc v 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hv.1
    have hgb : g '' Icc v 1 ⊆ bar J k t := g3 ▸ image_mono hsub
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine X.cross_line (between s hmpos hmx) hxh hxw (N := K₁ ∪ g '' Icc v 1) ?_ ?_ ?_ ?_ ?_ (Or.inr ⟨v, ⟨le_rfl, hv.2⟩, hve⟩)
      (Or.inl X.pole_K)
    · exact X.dom.conn.isPreconnected.union (g 1) (X.dom.far fun h => g5 (win_19 X.ok h)) ⟨1, ⟨hv.2, le_rfl⟩, rfl⟩
        (isPreconnected_Icc.image _ (g1.mono hsub))
    · exact X.K_U.union_left (disjoint_left.2 fun p hp hp' => R_sub X.red hp' (mem_rcut.2 (Or.inr ⟨t, hgb hp⟩)))
    · rintro p (hp | hp) hpw
      · exact subset_closure (X.K_win hp hpw)
      · exact hbh (hgb hp)
    · rintro (h | ⟨w, hw, e⟩)
      · exact X.end_K h
      · have := g2 (hsub hw) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (e.trans g4.symm)
        linarith [hw.1]
    · rintro (h | h)
      · exact hxK h
      · exact hxn (hgb h)

end Ctx

end Lib.N11_4Wlk.Rch
end IGBlueprint
