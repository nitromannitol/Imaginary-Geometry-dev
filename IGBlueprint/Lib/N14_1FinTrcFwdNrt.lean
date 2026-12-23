import IGBlueprint.Lib.N14_1FinTrcFwdNor
import IGBlueprint.Lib.N14_1FinTrcFwdRou
import IGBlueprint.Lib.N14_1FinTrcFwdImg
import IGBlueprint.Lib.N14_1FinTrcTrfFlk
import IGBlueprint.Lib.N14_1FinTrcRomChr

/-!
# No return after the first visit of a level

* `Stp`: an inward chord which is stopped at its first visit of the level `-b`, at a place with a clear way to the wall.
* `Stp.sto`, `Stp.beh`: the rest of the chord in the chart behind the slit.
* **`noRet`**: the rest does not come back to the level `-b + g`, up to the probability `1 / 2`, if `g` is large and all marks are above this level.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint.Lib.N10_7Fin (Zp)

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {s : Side} {X : Curve} {d : ChordData} {b φ g : ℝ} {a : Stage} {t : ℝ≥0} {ζ₀ : ℂ}

/-- The chord `d` is stopped at its first visit of the level `-b`. -/
structure Stp (s : Side) (X : Curve) (d : ChordData) (b φ : ℝ) (a : Stage) (t : ℝ≥0) (ζ₀ : ℂ) : Prop where
  cur : Cur s X
  ch : InS s X d
  use : N11_3Fin.Usable d.w a
  rat : Rat d.w a
  pos : 0 < t
  clear : ∀ ζ ∈ Zone s φ, -b - 1 ≤ ζ.re → ζ.re ≤ -b → logPoint ζ ∉ X.trace
  mem : ζ₀ ∈ Zone s φ
  im0 : 0 < ζ₀.im
  im1 : ζ₀.im < π
  re : ζ₀.re = -b
  fin : ((a.segment t).map d.f).finish = logPoint ζ₀
  first : ∀ p ∈ ((a.segment t).map d.f).trace, p = logPoint ζ₀ ∨ high (-b) p

theorem Stp.sto (h : Stp s X d b φ a t ζ₀) : Sto s X d.f (a.zipChart t) (a.segment t) b φ ζ₀ := by
  have hD := N14_1FinTrcRom.inS_dom h.cur h.ch
  have hg := h.rat.reg.geo h.pos (N65_1Fin.le_top' h.rat.life t)
  have hZ := N10_7Fin.zp_stage (a := a) ⟨h.use.good.1, h.use.good.2.2.1.1, h.use.good.2.2.2⟩ h.pos (N65_1Fin.lt_top' h.rat.life t)
  have hc := hD.cht.cont.comp (N11_3Fin.run_cont (a.segment t)) fun v hv => hg.sub ⟨v, hv, rfl⟩
  have hf : d.f (a.segment t).finish = logPoint ζ₀ := ((N11_3Fin.ends_ofFun hc).2.symm.trans h.fin : _)
  have e : (a.segment t).finish = pt (a.η t) := hg.tip.symm.trans hZ.2.1
  refine ⟨hD, hg, hZ.1, fun p hp hp' => ?_, ?_, hf, h.mem, h.im0, h.im1, h.re, h.clear⟩
  · refine hZ.2.2.2.2.2 (fun r hr' e' => absurd (h.use.inj e') hr'.ne) ?_ p hp (hp'.trans e)
    -- the tip is in the open half plane
    have h1 : (a.segment t).finish ∈ closure half := hg.sub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have h2 : logPoint ζ₀ ∈ half := log_half h.im0 h.im1
    rw [← hf] at h2
    have hX : d.f (a.segment t).finish ∉ X.trace := hf ▸ h.clear ζ₀ h.mem (by linarith [h.re]) h.re.le
    rcases hD.cases (mem_image_of_mem _ h1) with h3 | h3 | h3
    · obtain ⟨p', hp1, hp2⟩ := h3
      rw [hD.cht.inj (subset_closure hp1) h1 hp2, e] at hp1
      exact N17_2Chart.mem_half.1 hp1
    · exact absurd h2 (ray_pt h3).2.2
    · exact absurd h3 hX
  · intro p hp
    refine h.first _ ?_
    show _ ∈ (Curve.ofFun _).trace
    rw [N5_2.trace_ofFun hc]
    obtain ⟨u, hu, rfl⟩ := hp
    exact ⟨u, hu, rfl⟩

theorem ray_abs {i : Side} {y : ℝ} (hy : y ∈ i.ray) : |y| = i.sign * y := by
  have h1 := abs_of_pos (show 0 < i.sign * y from hy)
  rwa [abs_mul, sgn_abs, one_mul] at h1

/-- **The rest of the chord behind a low route.** -/
theorem Stp.beh (h : Stp s X d b φ a t ζ₀) (_hg : 0 < g) (hF : Far (-b + g) d) : ∃ K, Beh (d.after a t).f (d.after a t).w s.opp (-b) g K := by
  have hS := h.sto
  obtain ⟨K, hK⟩ := hS.route
  have ho : d.w.ordered := h.ch.legal.1
  have hz : Zp (d.f ∘ a.zipChart t) := N10_4Fin.zp_comp hS.dom.cht hS.zp
  have mk : ∀ m ∈ (d.after a t).w.atSide s.opp, ∃ m' ∈ d.w.atSide s.opp, m.1 = img a t s.opp m'.1 := fun m hm => by
    have e : (d.after a t).w.atSide s.opp = (d.w.atSide s.opp).map fun p => (a.imageOf s.opp p.1 t - a.W t, p.2) := by cases s <;> rfl
    rw [e] at hm
    obtain ⟨m', h1, rfl⟩ := List.mem_map.1 hm
    exact ⟨m', h1, rfl⟩
  have ray : ∀ m ∈ (d.after a t).w.atSide s.opp, m.1 ∈ s.opp.ray := fun m hm => by
    obtain ⟨m', h1, e⟩ := mk m hm
    obtain ⟨⟨y, hy⟩, h2⟩ := img_real h.use.good h.pos s.opp (N8_2Fin.mark_side ho h1)
    rw [← e] at hy h2
    refine show 0 < s.opp.sign * m.1 from lt_of_le_of_ne h2 fun h3 => ?_
    rw [(mul_eq_zero.1 h3.symm).resolve_left (sgn_ne _), N7_3Fin.realPt_zero, hS.geo.tip] at hy
    exact real_not _ (hy ▸ hS.fin_half)
  refine ⟨K, hz, N10_4Fin.zp_comp N9_3Fin.cht_exchange hz, hK, ?_, ray, fun m hm m' hm' x hx h1 h2 => ?_⟩
  · show ¬ high (-b) (d.f (a.zipChart t pole))
    rw [hS.geo.inf, hS.dom.f1]; exact not_high_zero _
  · obtain ⟨n, hn, e⟩ := mk m hm
    obtain ⟨n', hn', e'⟩ := mk m' hm'
    have ab : ∀ {y : ℝ}, y ∈ s.opp.ray → |y| = s.opp.sign * y := fun hy => ray_abs hy
    rw [ab (ray m hm), ab hx, e] at h1
    rw [ab (ray m' hm'), ab hx, e'] at h2
    obtain ⟨z, z1, z2, ez⟩ := img_between h.use.good h.pos s.opp (N8_2Fin.mark_side ho hn) (N8_2Fin.mark_side ho hn') h1 h2
    have hz' : z ∈ s.opp.ray := (N8_2Fin.mark_side ho hn).trans_lt z1
    have hn0 : n'.1 ∈ s.opp.ray := lt_of_lt_of_le hz' z2
    obtain ⟨r, hr, er⟩ := hS.dom.wall_pt hz'
    obtain ⟨r', hr', er'⟩ := hS.dom.wall_pt hn0
    have h3 := hS.dom.wall_order hz' hn0 er er' (by rw [ab hz', ab hn0]; exact z2)
    show high (-b + g) (d.f (a.zipChart t (realPt x)))
    rw [ez, er]
    have h4 := (hF _ n' hn').resolve_left (ray_ne hn0)
    rw [er'] at h4
    by_contra h5
    exact not_high_real (ray_ne hr) (ray_ne hr') h3 h5 h4

/-- **No return.** -/
theorem noRet {k : ℝ} (hk : ordinary k) (L : ℕ) (B r : ℝ) (hB : 0 < B) (hr : -2 < r) : ∃ g₀ : ℝ, 1 ≤ g₀ ∧ ∀ g, g₀ ≤ g →
    ∀ (s : Side) (X : Curve) (d : ChordData) (b φ : ℝ) (a : Stage) (t : ℝ≥0) (ζ₀ : ℂ), Stp s X d b φ a t ζ₀ → d.bounded L B → Far (-b + g) d →
      d.w.total s.opp = r → (d.after a t).law k {c | ∃ p ∈ c.trace, high (-b + g) p} ≤ 1 / 2 := by
  obtain ⟨g₀, h1, h2⟩ := no_ret hk L B r hB hr
  refine ⟨g₀, h1, fun g hg s X d b φ a t ζ₀ h hN hF ht => ?_⟩
  obtain ⟨K, hK⟩ := h.beh (one_pos.trans_le (h1.trans hg)) hF
  have ho : d.w.ordered := h.ch.legal.1
  have hw : (d.after a t).w = a.reword d.w t := N11_3Fin.after_word ho h.use.good h.use.word t
  have hl : (d.after a t).w.legal := hw ▸ h.use.legal t
  have hrd := N5_2.ready_of_legal hl
  have hb := N11_3Fin.after_lengths ho hN h.use.good h.use.word t
  have only : (d.after a t).w.atSide s.opp.opp = [] := by
    have e : (d.after a t).w.atSide s = (d.w.atSide s).map fun p => (a.imageOf s p.1 t - a.W t, p.2) := by cases s <;> rfl
    rw [N9_3Fin.opp_opp, e, h.ch.only]; rfl
  have tot : (d.after a t).w.total s.opp = r := by
    rw [← ht]
    have h3 : ∀ w : Word, w.total s.opp = ((w.atSide s.opp).map Prod.snd).sum := fun w => by
      unfold Word.total; exact Fin.sum_univ_fun_getElem (w.atSide s.opp) Prod.snd
    have e : (d.after a t).w.atSide s.opp = (d.w.atSide s.opp).map fun p => (a.imageOf s.opp p.1 t - a.W t, p.2) := by cases s <;> rfl
    rw [h3, h3, e, List.map_map]; rfl
  have key := h2 g hg _ _ _ _ K hK hl (fun _ => hb) only tot
  refine le_trans ?_ key
  have hS : MeasurableSet {c : Curve | (c.trace ∩ {p | low (-b + g) p}ᶜ).Nonempty} := by
    have := (N19_1Rep.meas_miss (N14_1.isOpen_low (-b + g)).isClosed_compl).compl
    convert this using 1
    ext c; exact not_disjoint_iff_nonempty_inter.symm
  have hz := hK.zp
  have hae := ae_path hk hrd hl
  refine (measure_mono (t := {c : Curve | (c.trace ∩ {p | low (-b + g) p}ᶜ).Nonempty}) fun c hc => ?_).trans ?_
  · obtain ⟨p, hp, hp'⟩ := hc
    exact ⟨p, hp, N10_8Fin.high_not_low hp'⟩
  show (chordal k (d.after a t).w).map (fun c => c.map (d.after a t).f) _ ≤ _
  rw [Measure.map_apply_of_aemeasurable (N17_2Chart.aemeasurable_map isClosed_closure.isCompact hz.cont (hae.mono fun c hc => hc.1)) hS]
  refine measure_mono_ae ?_
  filter_upwards [hae] with c hc hc'
  obtain ⟨p, hp, hp'⟩ := hc'
  have e : (c.map (d.after a t).f).trace = (d.after a t).f '' c.trace := by
    show (Curve.ofFun ((d.after a t).f ∘ c.run)).trace = _
    rw [N5_2.trace_ofFun (hz.cont.comp (N11_3Fin.run_cont c) fun s hs => hc.1 ⟨s, hs, rfl⟩), image_comp]; rfl
  rw [e] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨q, hq, hc.1 hq, hp'⟩

end IGBlueprint.Lib.N14_1FinTrcFwd
