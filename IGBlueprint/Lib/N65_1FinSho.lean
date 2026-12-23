import IGBlueprint.Lib.N65_1FinRwd
import IGBlueprint.Lib.N65_1FinPri
import IGBlueprint.Lib.N65_1FinShr

/-!
# Node 65.1: the shore line

`shore_main`: with the almost sure input `Shore`, near a visit of the opposite side the line from a first point of the cell is a beginning of the line behind
the cut. `shoreStep : ShoreStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zip_plate trace_eta pt_zip)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (later later_active)
open IGBlueprint.Lib.N47_3Fin (mem_cl)
open IGBlueprint.Lib.N63_6Fin (Sym lft hd lft_cont hd_ball)
open QuantumZipper (Hbar fwdHull)

variable {U : Set (Word × (Curve × HField))} {d : Fusion} {c : Candidate}

/-- **The held turn runs behind a cut in the open half-plane.** -/
theorem cut_runs (hk : flowing (dual d.K)) (hF : Fit d c) {m : ℚ × ℚ × ℚ} {t' : ℝ≥0} (hC : IsCut d c m t') (hl : (t' : ℝ≥0∞) < (str d c).life) {b : ℝ}
    (hb : b ∈ gaps (dual d.K)) : (run d c m b 1).state.runs (dual d.K) (heldT d b).θ := by
  have hreg := hF.ok.reg
  have hw : (strW d c).ordered := hF.runs.2.1
  have cut := run_one (b := b) hF hC hl
  obtain ⟨cw, -⟩ := cutd_word (b := b) hF hC hl
  have hχ := (chi_pos hk).ne'
  have hturn : (run d c m b 1).state.turn (dual d.K) (heldT d b).θ = tw (dual d.K) (Fusion.side d) b ((str d c).reword (strW d c) t') := by
    have e : (heldT d b).θ - (Fusion.side d).θ = -((Fusion.side d).sign * b / chi (dual d.K)) := by
      show (Fusion.side d).θ - (Fusion.side d).sign * b / chi (dual d.K) - (Fusion.side d).θ = _
      ring
    unfold SwitchState.turn tw turnW
    rw [cut.last, cw, e]
  have hwo : ((str d c).reword (strW d c) t').ordered := by
    obtain ⟨W, -, -, -, -, -, -, h5⟩ := hreg.alive hC.pos hl.le
    exact h5 hw
  obtain ⟨ρ, hρ, hz⟩ := cum_tip hreg hC.pos hl hw hC.inner
  have hl' := lam_pos hk.1
  have h1 : 0 < b / lam (dual d.K) := div_pos hb.1.1 hl'
  have h2 : b / lam (dual d.K) < 2 := by rw [div_lt_iff₀ hl']; exact hb.1.2
  refine ⟨cut.done, ?_⟩
  rw [hturn]
  refine ready_iff.2 ⟨tw_ordered hwo, fun s => ?_⟩
  rw [tw_cum hk _ b _ s le_rfl, hz s 0 hρ]
  cases Fusion.side d <;> cases s <;> simp only [Side.sign] <;> linarith

/-- **The shore line for one configuration.** -/
theorem shore_main (hk : flowing (dual d.K)) (hU : MarkSet (dual d.K) U) (S : Shore U d c) (hc : c ∈ radialComparisons d.K d.w d.u) {T : ℝ≥0}
    (hT : (T : ℝ≥0∞) < (str d c).life) {x : ℝ} (hx : x ∈ (Fusion.side d).opp.ray) (he : (str d c).η T = (x : ℝ))
    (hcon : ∀ s₂ < T, ∃ s₁, s₂ < s₁ ∧ s₁ < T ∧ ((str d c).η s₁).im = 0) {b : ℝ} (hb : b ∈ gaps (dual d.K)) :
    ∃ t₃ > T, ∀ t₁ < t₃, ∀ y₀ p₀ ρ₀ e₀ E₀ θ₀, Chart d c y₀ T t₁ p₀ ρ₀ e₀ E₀ θ₀ → ∃ ε > 0, ∀ ξ ∈ Prior d y₀ ε, ∀ m, ∀ t' < T, IsCut d c m t' →
      zipMap (str d c) t₁ (p₀ + E₀ (((ξ - y₀)/ρ₀ : ℝ) : ℂ)) = (str d c).η t' → ∀ ρ > 0, |ξ - y₀| + ρ < ε → ∀ D, Line U d b ξ ρ D →
        Ran d c m b (spread ξ ρ D) := by
  obtain ⟨t₀, t₃, h0, h0T, hT3, h3l, R, hb', T', w', a', h', V, X, hVo, hA, hsame, hV0, hKV, htest⟩ := shore_base hU S hc hT hx he hcon
  have hF := S.fit
  have hreg := hF.ok.reg
  refine ⟨t₃, hT3, fun t₁ ht1 y₀ p₀ ρ₀ e₀ E₀ θ₀ hC => ?_⟩
  have h01 : t₀ < t₁ := h0T.trans hC.lt
  have hadd : t₀ + (t₁ - t₀) = t₁ := add_tsub_cancel_of_le h01.le
  obtain ⟨r, hr, hrs⟩ := sym_covers hC.sym p₀
  have hO : Over (str d c) t₁ (Ioo (p₀ - r) (p₀ + r)) := ⟨hC.traced.inj.mono hrs, fun x hx => hC.traced.into x (hrs hx)⟩
  obtain ⟨r', hr', hO'⟩ := over_base hreg R hb' h0T hC.lt hC.life.le hr hC.ray hO hC.hit
  have hs1 : ∀ s ≤ t₁ - t₀, (later (str d c) (strW d c) t₀).η s = a'.η s ∧ (later (str d c) (strW d c) t₀).W s = a'.W s := fun s hs =>
    hsame s (hs.trans (tsub_le_tsub_right ht1.le _))
  have hz1 : zipMap (later (str d c) (strW d c) t₀) (t₁ - t₀) = zipMap a' (t₁ - t₀) := same_zip hb' X.reg fun s hs => (hs1 s hs).2
  have hO2 : Over a' (t₁ - t₀) (Ioo (p₀ - r') (p₀ + r')) := by
    refine ⟨?_, fun x hx => ?_⟩
    · have := hO'.inj; rwa [hz1] at this
    · obtain ⟨s, hs, e⟩ := hO'.into x hx
      exact ⟨s, hs, by rw [← hz1, ← e, (hs1 s hs.2).1]⟩
  have hit : zipMap a' (t₁ - t₀) p₀ = a'.η (T - t₀) := by
    rw [← hz1, late_zip hreg R hb' h01 hC.life.le hC.ray h0T hC.lt.le hC.hit, (hs1 _ (tsub_le_tsub_right hC.lt.le _)).1]
  obtain ⟨r₁, hr₁, t₂, ht2, ht2T, core⟩ := shore_core hk.1 hU hb' X hVo hA (tsub_pos_of_lt h0T) (tsub_lt_tsub_right_of_le h0T.le hC.lt)
    (N59_1Fin.later_le R (by rw [hadd]; exact hC.life.le)) hs1 hV0 hKV hb hb.1.1 hb.1.2 hr' hC.ray hO2 hit
  obtain ⟨r₂, hr₂, near⟩ := over_later hreg hC.lt hC.life.le hr hC.ray hO hC.hit (lt_tsub_iff_left.1 ht2T)
  obtain ⟨δ, hδ, hδ1, small⟩ := sym_small hC.sym (lt_min hr₁ hr₂)
  refine ⟨δ*ρ₀, mul_pos hδ hC.rho, fun ξ hξ m t' ht' hcut hzip ρ hρ hlt D hL => ?_⟩
  set u : ℝ := (ξ - y₀)/ρ₀ with hu
  set q : ℝ := ρ/ρ₀ with hq
  have hρ0 := hC.rho.ne'
  have huq : |u| + q < δ := by rw [hu, hq, abs_div, abs_of_pos hC.rho, ← add_div, div_lt_iff₀ hC.rho]; exact hlt
  have hq0 : 0 < q := div_pos hρ hC.rho
  have hu1 : |u| < δ := by linarith
  have hu2 : u ∈ Ioo (-1:ℝ) 1 := abs_lt.1 (hu1.trans_le hδ1)
  set p : ℝ := p₀ + (E₀ u).re with hpd
  have hp : (p:ℂ) = p₀ + E₀ u := by rw [hC.sym.real hu2, hpd]; push_cast; simp
  have hpp : |p - p₀| < r₂ := by
    have h3 := small u (by rw [norm_real, Real.norm_eq_abs]; exact hu1)
    rw [hC.sym.real hu2, norm_real, Real.norm_eq_abs] at h3
    rw [hpd, add_sub_cancel_left]; exact h3.trans_le (min_le_right _ _)
  have hl' : (t' : ℝ≥0∞) < (str d c).life := (ENNReal.coe_lt_coe.2 ht').trans hT
  obtain ⟨hpσ, s, n1, n2, n3⟩ := near p hpp
  obtain rfl : s = t' := hreg.inj (show (s : ℝ≥0∞) ≤ _ from (ENNReal.coe_le_coe.2 n2).trans hC.life.le) hl'.le (n3.symm.trans (by rw [hp]; exact hzip))
  have n0 : t₀ < s := le_self_add.trans_lt n1
  have n4 : t₂ ≤ s - t₀ := le_tsub_of_add_le_left n1.le
  have n5 : s - t₀ < T - t₀ := tsub_lt_tsub_right_of_le n0.le ht'
  obtain ⟨i, hi⟩ := htest m s n0 (ht'.trans hT3) hcut
  have hpz : zipMap a' (t₁ - t₀) p = a'.η (s - t₀) := by
    rw [← hz1, late_zip hreg R hb' h01 hC.life.le hpσ n0 n2 n3, (hs1 _ (tsub_le_tsub_right n2 _)).1]
  have SE := sub_sym hC.sym hq0 (huq.le.trans hδ1)
  have hin : ∀ z ∈ ball (0:ℂ) 1, ‖(u:ℂ) + (q:ℂ)*z‖ < δ := fun z hz => by
    refine lt_of_le_of_lt (norm_add_le _ _) (lt_of_le_of_lt ?_ huq)
    rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq0]
    have := mem_ball_zero_iff.1 hz
    nlinarith
  obtain ⟨v, β, g, L, θ, e, r₃, s₃, SL, hg, hval, hfield, hr₃, hs₃, hD, -, hDL⟩ := hL
  have cut := run_one (b := b) hF hcut hl'
  obtain ⟨-, ch⟩ := cutd_word (b := b) hF hcut hl'
  have hruns := cut_runs hk hF hcut hl' hb
  obtain ⟨hU2, hok⟩ := S.cut m b hb hruns
  have hχ := (chi_pos hk).ne'
  have hsh : shift (run d c m b 1).state.h ((heldT d b).θ * chi (dual d.K)) =
      tf (Fusion.side d) b ((later (str d c) (strW d c) t₀).active (dual d.K) ((str d c).active (dual d.K) (strF d c) t₀) (s - t₀)) := by
    rw [later_active hreg, add_tsub_cancel_of_le n0.le, ch]
    unfold strF tf
    rw [active_shift hreg hl'.le, N27_3K8.shift_shift]
    congr 1
    show ((Fusion.side d).θ - (Fusion.side d).sign * b / chi (dual d.K)) * chi (dual d.K) = _
    field_simp; ring
  rw [hsh] at hU2
  have hξu : y₀ + ρ₀*u = ξ := by rw [hu]; field_simp; ring
  have hρq : ρ₀*q = ρ := by rw [hq]; field_simp
  have hF1 := sub_field hC hq0 (huq.le.trans hδ1) hξu hρq hp e
  rw [show (str d c).active (dual d.K) (strF d c) t₁ = (later (str d c) (strW d c) t₀).active (dual d.K) ((str d c).active (dual d.K) (strF d c) t₀) (t₁ - t₀) by
    rw [later_active hreg, hadd]] at hF1
  obtain ⟨M, hMc, hMz, s₄, hs₄, hDM⟩ := core (s - t₀) n4 n5 i hi p hpz _ _ SE (fun z hz => by
      have h3 := small _ (hin z hz)
      rw [hp]
      have e : (p₀:ℂ) + E₀ u + (E₀ ((u:ℂ) + (q:ℂ)*z) - E₀ u) - p₀ = E₀ ((u:ℂ) + (q:ℂ)*z) := by ring
      rw [e]; exact h3.trans_le (min_le_left _ _)) v β g hg hval L θ SL (e₀ + e) (hfield.trans hF1) r₃ hr₃ s₃ hs₃ D hD hDL _ _ hU2
  -- the maps
  have g1 := hreg.geo (pos_of_gt h01) hC.life.le
  have gs := hreg.geo hcut.pos hl'.le
  set P : ℂ → Sph := fun z => place d c (pt (zipMap (str d c) t₁ (p₀ + E₀ ((u:ℂ) + (q:ℂ)*z)))) with hP
  have hb1 : ∀ z ∈ hd r₃, z ∈ ball (0:ℂ) 1 := fun z hz => hd_ball hr₃.2 hz
  have up0 : ∀ z ∈ hd r₃, (u:ℂ) + (q:ℂ)*z ∈ ball (0:ℂ) 1 ∧ 0 ≤ ((u:ℂ) + (q:ℂ)*z).im := fun z hz => by
    refine ⟨mem_ball_zero_iff.2 ((hin z (hb1 z hz)).trans_le hδ1), ?_⟩
    rw [add_im, ofReal_im, zero_add, im_ofReal_mul]; exact mul_nonneg hq0.le hz.1
  have hbar : ∀ z ∈ hd r₃, (p₀:ℂ) + E₀ ((u:ℂ) + (q:ℂ)*z) ∈ Hbar := fun z hz => sym_bar hC.sym p₀ (up0 z hz).1 (up0 z hz).2
  have key1 : ∀ z ∈ hd r₃, outChart d (pt ((ξ:ℂ) + ρ*z)) = P z := fun z hz => by
    rw [hP]; dsimp only
    rw [← hC.chart _ (up0 z hz).1 (up0 z hz).2]
    congr 2
    rw [← hξu, ← hρq]; push_cast; ring
  have key2 : ∀ z ∈ hd r₃, place d c ((str d c).zipChart s (pt (M z))) = P z := fun z hz => by
    obtain ⟨m1, m2⟩ := hMz z (hb1 z hz) hz.1
    have e1 : (p:ℂ) + (E₀ ((u:ℂ) + (q:ℂ)*z) - E₀ u) = p₀ + E₀ ((u:ℂ) + (q:ℂ)*z) := by rw [hp]; ring
    have e2 := N59_1Fin.zip_comp hreg R hb' (tsub_pos_of_lt n0) (N59_1Fin.later_le R (by rw [add_tsub_cancel_of_le n0.le]; exact hl'.le)) _ m1
    have e3 := N59_1Fin.zip_comp hreg R hb' (tsub_pos_of_lt h01) (N59_1Fin.later_le R (by rw [hadd]; exact hC.life.le)) _ (hbar z hz)
    have e4 : zipMap (later (str d c) (strW d c) t₀) (s - t₀) = zipMap a' (s - t₀) :=
      same_zip hb' X.reg fun s' hs => (hs1 s' (hs.trans (tsub_le_tsub_right n2 _))).2
    rw [e1] at m2
    rw [add_tsub_cancel_of_le n0.le, e4, m2, ← hz1] at e2
    rw [hadd] at e3
    rw [hP]; dsimp only
    rw [e3, ← e2, pt_zip gs m1]
  have cP : ContinuousOn P (hd r₃) := by
    refine ((place_cont hF).comp OnePoint.continuous_coe.continuousOn fun z hz => mem_cl hz).comp
      ((zip_plate hreg (pos_of_gt h01) hC.life.le).cont.comp ?_ hbar) fun z hz => (zip_plate hreg (pos_of_gt h01) hC.life.le).maps (hbar z hz)
    exact continuousOn_const.add (hC.sym.hol.continuousOn.comp (by fun_prop) fun z hz => (up0 z hz).1)
  have cL : ContinuousOn (lft fun z => (ξ:ℂ) + ρ*z) D.trace := (lft_cont (by fun_prop) hr₃.2).mono hD
  have cO : ContinuousOn (outChart d) (lft (fun z => (ξ:ℂ) + ρ*z) '' D.trace) := by
    have hρ' : (ρ:ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
    have hinv : ∀ z : ℂ, (value (pt ((ξ:ℂ) + ρ*z)) - ξ)/ρ = z := fun z => by
      show ((ξ:ℂ) + ρ*z - ξ)/ρ = z
      field_simp; ring
    have h1 : ContinuousOn (fun y : Sph => P ((value y - ξ)/ρ)) (lft (fun z => (ξ:ℂ) + ρ*z) '' D.trace) := by
      refine cP.comp ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hD hy
        exact (((N4_5.continuousAt_value (OnePoint.coe_ne_infty _)).sub continuousAt_const).div_const _).continuousWithinAt
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hD hy
        show (value (pt ((ξ:ℂ) + ρ*z)) - ξ)/ρ ∈ hd r₃
        rw [hinv]; exact hz
    refine h1.congr ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hD hy
    show outChart d (pt ((ξ:ℂ) + ρ*z)) = P ((value (pt ((ξ:ℂ) + ρ*z)) - ξ)/ρ)
    rw [hinv, key1 z hz]
  have cM : ContinuousOn (lft M) D.trace := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hD hy
    have h3 : ContinuousWithinAt M (ball 0 1 ∩ Hbar) (value (pt z)) := hMc z ⟨hb1 z hz, hz.1⟩
    have h4 : ContinuousWithinAt value D.trace (pt z) := (N4_5.continuousAt_value (OnePoint.coe_ne_infty _)).continuousWithinAt
    have h5 : ContinuousWithinAt (M ∘ value) D.trace (pt z) := h3.comp h4 fun y hy => by
      obtain ⟨z', hz', rfl⟩ := hD hy
      exact ⟨hb1 z' hz', hz'.1⟩
    exact OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt h5
  have hMcl : MapsTo id (lft M '' D.trace) (closure half) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hD hy
    exact mem_cl (hMz z (hb1 z hz) hz.1).1
  have cZ : ContinuousOn (place d c ∘ (str d c).zipChart s) (lft M '' D.trace) :=
    ((place_cont hF).comp gs.cont fun y hy => gs.maps hy).mono hMcl
  refine ⟨?_, hruns, hok, s₄, hs₄, ?_⟩
  · unfold spread
    rw [N67_1Fin.trace_map' cL]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hD hy
    refine mem_cl (z := (ξ:ℂ) + ρ*z) ?_
    rw [add_im, ofReal_im, zero_add, im_ofReal_mul]; exact mul_nonneg hρ.le hz.1
  · unfold spread
    rw [cut.chart, ← hDM, N67_1Fin.map_map' cL cO, N67_1Fin.map_map' cM cZ]
    refine N67_1Fin.map_congr' (cO.comp cL (mapsTo_image _ _)) fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := hD hy
    exact (key1 z hz).trans (key2 z hz).symm

/-- **The shore line.** -/
theorem shoreStep : ShoreStep := by
  intro h35 h47 K w u hK hw hu U hU
  filter_upwards [ae_shore h35 h47 hK hw hu hU] with g hg
  intro d c hc hbf T h0 hT him n b hb hb2
  have S := hg c hc hbf
  have hk : flowing (dual K) := N47_2Fin.dual_flowing hK.1
  have hlam : lam K ≤ lam (dual K) := by
    rw [(N47_2Fin.consts hK.1).1]
    exact mul_le_of_le_one_left (lam_pos hk.1).le (by linarith [hk.2])
  have hbg : b ∈ gaps (dual K) := ⟨⟨hb, hb2.trans_le (by linarith)⟩, n, rfl⟩
  have hF := S.fit
  by_cases h1 : ∃ x ∈ (Fusion.side d).opp.ray, (str d c).η T = (x : ℝ)
  · by_cases h2 : ∀ s₂ < T, ∃ s₁, s₂ < s₁ ∧ s₁ < T ∧ ((str d c).η s₁).im = 0
    · obtain ⟨x, hx, he⟩ := h1
      obtain ⟨t₃, ht₃, h3⟩ := shore_main hk hU S hc hT hx he h2 hbg
      exact ⟨t₃, ht₃, fun t₁ ht y₀ p₀ ρ₀ e₀ E₀ θ₀ hC _ => h3 t₁ ht y₀ p₀ ρ₀ e₀ E₀ θ₀ hC⟩
    · exact ⟨T + 1, lt_add_of_pos_right _ one_pos, fun t₁ _ y₀ p₀ ρ₀ e₀ E₀ θ₀ hC hacc => (h2 fun s₂ hs => prior_real hF hC hacc hs).elim⟩
  · refine ⟨T + 1, lt_add_of_pos_right _ one_pos, fun t₁ _ y₀ p₀ ρ₀ e₀ E₀ θ₀ hC _ => (h1 ?_).elim⟩
    obtain ⟨r, hr, hrs⟩ := sym_covers hC.sym p₀
    exact sideStep _ _ _ T t₁ p₀ r hF.ok.reg (fun t₂ h => hF.dense h hT) h0 hC.lt hC.life him hC.hit hC.ray hr
      ⟨hC.traced.inj.mono hrs, fun x hx => hC.traced.into x (hrs hx)⟩

end IGBlueprint.Lib.N65_1Fin
