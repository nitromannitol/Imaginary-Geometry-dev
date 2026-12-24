import IGBlueprint.Lib.N11_4TfaCut
import IGBlueprint.Lib.N11_4TfaClk
import IGBlueprint.Lib.N11_4TgbOrd

/-! # Node 11.4, `TrimLaneStep`: the levels of one flank near an end, and two flanks with the same key

`Low J t D c s α τ`: on the clock of the path from the end of `J`, the flank `c` passes its cut for the last time at `s`, the level `10L` for the first time at `α` and
`20L` at `τ`; before `s` it is within `5L`, after `α` never within `6L`. `exists_low`: every flank of a chord has such times. `clocks`: two flanks with the same near arc pass
the same points up to `τ`, with the same times `s` and `α`. `low_trace`: `lowPart` is the piece up to `α`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tgm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg
  IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Tfa

local notation "I" => unitInterval

/-- The times and levels of a flank near the end of `J`. -/
structure Low (J : Junction) (t : Side) (D : ℝ) (c : Curve) (s α τ : ℝ) : Prop where
  pos : 0 < J.L
  s0 : 0 ≤ s
  sα : s < α
  ατ : α < τ
  τ1 : τ ≤ 1
  cut : c.run (N11_4Tfa.dir J s) ∈ cutOf J .redraw t D
  after : ∀ u ∈ I, s < u → c.run (N11_4Tfa.dir J u) ∉ cutOf J .redraw t D
  near : ∀ u ∈ Icc 0 s, path J D c u ∈ lev J 5
  rise : ∀ u ∈ Ico 0 α, path J D c u ∈ lev J 10
  top : path J D c α ∈ extendedLevel J.e (-(10 * J.L))
  reach : ∀ u ∈ Ico 0 τ, path J D c u ∈ lev J 20
  top' : path J D c τ ∈ extendedLevel J.e (-(20 * J.L))
  late : ∀ u ∈ Icc α 1, path J D c u ∉ lev J 6
  arc : ∀ u ∈ Icc s 1, path J D c u ∈ lev J 15 → path J D c u ∈ arcQ J t
  wall : J.e.wallValue (J.p.wall t) = 0 → ∀ u ∈ Icc 0 τ, path J D c u ∈ closure t.physicalRay

variable {J : Junction} {t : Side} {D : ℝ} {c : Curve}

theorem rad_top {a : ℝ} {p : Sph} (h : p ∈ extendedLevel J.e (-(a * J.L))) : rad J p = Real.exp (a * J.L) := ((mem_level J).1 h).2

theorem top_not {a b : ℝ} (hL : 0 < J.L) (hab : b ≤ a) {p : Sph} (h : p ∈ extendedLevel J.e (-(a * J.L))) : p ∉ lev J b := fun k => by
  have h1 := ((mem_lev J).1 k).2
  rw [rad_top h, Real.exp_lt_exp] at h1
  nlinarith

theorem wall_low (hJ : J.OK) (h : J.e.wallValue (J.p.wall t) = 0) (hc : halfChord c) (sc : c.Simple)
    (hf : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c) : ∃ s α τ, Low J t D c s α τ := by
  have hL := hJ.pos
  obtain ⟨τ, W⟩ := wall_of hJ h hc sc hf
  obtain ⟨s, hs, e, S⟩ := W.strand (ε := 0) fun _ _ _ _ => by rw [mul_zero]; exact norm_nonneg _
  have hg : ∀ u, c.run (N11_4Tfa.dir J u) ∈ cutOf J .redraw t D ↔ path J D c u ∈ extendedLevel J.e 0 := fun u => by
    unfold cutOf; rw [flank_none h]; exact level_deep hL
  obtain ⟨α, hα, hr, -, ht⟩ := first_time J W.cont W.τI W.start (top_not hL (by norm_num : (10 : ℝ) ≤ 20) W.top)
  have hατ : α < τ := hα.2.lt_of_ne fun k => by
    have h1 := rad_top ht
    rw [k, rad_top W.top, Real.exp_eq_exp] at h1
    nlinarith
  have hsτ : s ∈ Icc 0 τ := ⟨S.s0, hs.le⟩
  have one : ∀ {a : ℝ}, 0 < a → (1 : ℝ) < Real.exp (a * J.L) := fun ha => Real.one_lt_exp_iff.2 (mul_pos ha hL)
  have hsα : s < α := by
    refine (W.mono.lt_iff_lt hsτ hα).1 ?_
    show rad J (path J D c s) < rad J (path J D c α)
    rw [e, rad_top ht]; exact one (by norm_num)
  have big : ∀ u ∈ Icc s τ, 1 ≤ rad J (path J D c u) := fun u hu => by
    have := (W.mono.le_iff_le hsτ ⟨S.s0.trans hu.1, hu.2⟩).2 hu.1
    exact e.symm.le.trans this
  refine ⟨s, α, τ, hL, S.s0, hsα, hατ, W.τI.2, ?_, fun u hu hsu => ?_, fun u hu => ?_, hr, ht, W.reach, W.top, fun u hu k => ?_, fun u hu k => ?_, fun _ u hu => W.on_ray hu⟩
  · rw [hg, level_zero]; exact ⟨(W.cap hsτ).1, e⟩
  · rw [hg, level_zero]
    rintro ⟨k1, k2⟩
    rcases le_total u τ with h1 | h1
    · have := W.mono hsτ ⟨hu.1, h1⟩ hsu
      exact (this.trans_eq (k2.trans e.symm)).false
    · exact W.gone hu h1 ((mem_lev J).2 ⟨k1, k2 ▸ one (by norm_num)⟩)
  · have h1 : u ∈ Icc 0 τ := ⟨hu.1, hu.2.trans hs.le⟩
    refine (W.lev_iff h1).2 (((W.mono.le_iff_le h1 hsτ).2 hu.2).trans_lt ?_)
    show rad J (path J D c s) < _
    rw [e]; exact one (by norm_num)
  · rcases le_total u τ with h1 | h1
    · have h2 := (W.mono.le_iff_le hα ⟨hα.1.trans hu.1, h1⟩).2 hu.1
      have h3 := h2.trans_lt ((mem_lev J).1 k).2
      change rad J (path J D c α) < _ at h3
      rw [rad_top ht, Real.exp_lt_exp] at h3
      nlinarith
    · exact W.gone ⟨hα.1.trans hu.1, hu.2⟩ h1 (lev_mono hL (by norm_num) k)
  · have h1 : u ≤ τ := le_of_not_ge fun h1 => W.gone ⟨S.s0.trans hu.1, hu.2⟩ h1 (lev_mono hL (by norm_num) k)
    unfold arcQ
    rw [ite_eq_left h]
    refine ⟨W.on_ray ⟨S.s0.trans hu.1, h1⟩, lev_cap J _ (lev_mono hL (by norm_num) k), fun k' => ?_⟩
    have h2 := ((mem_lev J).1 k').2
    rw [zero_mul, Real.exp_zero] at h2
    exact (big u ⟨hu.1, h1⟩).not_gt h2

theorem shield_low (hJ : J.OK) (h : J.e.wallValue (J.p.wall t) ≠ 0) (hc : halfChord c) (sc : c.Simple)
    (hf : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c) : ∃ s α τ, Low J t D c s α τ := by
  have hL := hJ.pos
  rw [flank_some h] at hf
  obtain ⟨⟨-, -, u3⟩, h2⟩ := hf
  have hB := hJ.models.edgeBox J.h t h
  have hK := (hJ.central.edgeCompact J.h t h).2
  obtain ⟨s, T, P, hv, hv', -, h20, -⟩ := flank_more hL (hB.box ▸ hB.valid.1) (hJ.models.edgeThrough J.h t h) (fun y hy => (hK y hy).2.2.2.1) hc sc u3 h2
  have P' : N11_4Rfl.FlankPath (J.A.edge J.h t) J.e J.L (J.edgeK J.h t) (path J D c) s T := P
  have h20' : path J D c T ∉ lev J 20 := h20
  obtain ⟨τ, hτ, hr, -, ht⟩ := first_time J P'.cont P'.t_mem P'.start h20'
  obtain ⟨α, hα, hr', -, ht'⟩ := first_time J P'.cont P'.t_mem P'.start fun k => h20' (lev_mono hL (by norm_num : (10 : ℝ) ≤ 20) k)
  have hs4 : ∀ u ∈ Icc 0 s, path J D c u ∈ lev J 4 := P.near
  have hατ : α < τ := by
    by_contra k
    rcases (not_lt.1 k).eq_or_lt with k | k
    · have h1 := rad_top ht'
      rw [← k, rad_top ht, Real.exp_eq_exp] at h1
      nlinarith
    · exact top_not hL (by norm_num) ht (hr' τ ⟨hτ.1, k⟩)
  have hsα : s < α := by
    by_contra k
    exact top_not hL (by norm_num) ht' (hs4 α ⟨hα.1, not_lt.1 k⟩)
  have hsI : s ∈ I := ⟨P.s_mem.1, P.s_mem.2.trans P.t_mem.2⟩
  have hg : cutOf J .redraw t D = (J.A.edge J.h t).gate J.e (J.deep D) := by unfold cutOf; rw [flank_some h]; rfl
  refine ⟨s, α, τ, hL, hsI.1, hsα, hατ, hτ.2.trans P.t_mem.2, ?_, fun u hu hsu => ?_, fun u hu => lev_mono hL (by norm_num) (hs4 u hu), hr', ht', hr, ht, fun u hu => ?_,
    fun u hu k => ?_, fun k => absurd k h⟩
  · rw [hg, mem_gate]; exact hv
  · rw [hg, mem_gate]; exact hv' u hu hsu
  · exact P'.late α ⟨hα.1, hα.2.trans P.t_mem.2⟩ u ⟨hα.1.trans hu.1, hu.2⟩ hu.1 (top_not hL (by norm_num) ht')
  · have huT : u ≤ T := le_of_not_ge fun k' => P'.far u ⟨k', hu.2⟩ k
    obtain ⟨θ, -, -, h3, -, -, h6⟩ := run_seg P'.cont P'.inj hsI.1 (hsα.trans_le hα.2) P.t_mem.2
    obtain ⟨x, hx, rfl⟩ := h3 ⟨hu.1, huT⟩
    unfold arcQ
    rw [ite_eq_right h]
    exact ⟨P'.half _ ⟨hsI.1.trans hu.1, hu.2⟩, ⟨_, P'.arc, x, hx, h6 x hx⟩, lev_cap J _ (lev_mono hL (by norm_num) k)⟩

/-- **The times of a flank.** -/
theorem exists_low (hJ : J.OK) (hc : halfChord c) (sc : c.Simple) (hf : J.flankOK (J.flank .redraw t) t D (D + (J.box .redraw).off) c) :
    ∃ s α τ, Low J t D c s α τ := by
  by_cases h : J.e.wallValue (J.p.wall t) = 0
  · exact wall_low hJ h hc sc hf
  · exact shield_low hJ h hc sc hf

end IGBlueprint.Lib.N11_4Tgm
