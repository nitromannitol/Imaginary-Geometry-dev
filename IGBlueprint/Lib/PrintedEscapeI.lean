import IGBlueprint.Lib.PrintedEscapeG
import IGBlueprint.Lib.PrintedEscapeF
import IGBlueprint.Lib.PrintedEscapeA
import IGBlueprint.Lib.N32_2FinAsm
import IGBlueprint.Lib.N32_2FinGap
import IGBlueprint.Lib.N32_2FinLine
import IGBlueprint.Lib.N32_2FinFill
import IGBlueprint.Lib.N32_2FinClock
import IGBlueprint.Lib.N32_2FinNull
import IGBlueprint.Lib.N32_2FinArea
import IGBlueprint.Lib.N32_3FinWs
import IGBlueprint.Lib.N53_1FinConRs

/-!
# A line of the plane field leaves every bounded strip

If the ray from `u` had a limit point, it would cross a small annulus round that point again and
again. The arcs of these crossings are arcs of lines of one plane field, and for `κ ≤ 2` they are
disjoint. A space-filling curve bounds the number of such crossings.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.PrintedEscape

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N46_1
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N31_7Fin (tr)

/-- **One plane field for a compact set** on which `exp` is injective: a followed path which is
in the set follows a line of that field, and has there the germ of a line from a rational point. -/
theorem ae_local_field (p : Seed) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    {F : WPField (sd p.q).r → PlaneRay} (φ : ℝ) (w : ℂ) (Q : PlaneField → Prop)
    (hQ : ∀ᵐ g ∂plaw (sd p.q), (Gd hk hG F φ w g ∧ ∀ i s, ln F φ (sk w i) g s ≠ 0) ∧ Q g) :
    ∀ᵐ h ∂plaw p, ∀ K O : Set ℂ, IsCompact K → IsPreconnected K → K.Nonempty → IsOpen O →
      K ⊆ O → InjOn Complex.exp O → ∃ g, (Gd hk hG F φ w g ∧ ∀ i s, ln F φ (sk w i) g s ≠ 0) ∧
        Q g ∧ ∀ (z : ℝ → ℂ) (r : ℝ), Fl hk hG F φ w p h z r → z r ∈ K →
          ∃ j v, Germ (fun r => Complex.exp (z r)) (ln F φ (rs j) g) r v := by
  have hfits : (Background.plane p.r).fits p := by
    refine ⟨Or.inr ⟨rfl, rfl, N21_2.seed_r_pos hp⟩, ?_, fun _ => rfl⟩
    change IsConnected (univ : Set ℂ)
    exact isConnected_univ
  have hlift : ∀ᵐ h ∂plaw p, ∀ (t t' : Finset (ℚ × ℚ × ℚ)) (n : ℤ), (points (uwin t')).Nonempty →
      IsCompact (closure (points (uwin t'))) → closure (points (uwin t')) ⊆ points (uwin t) →
      (usheet t n).over (uwin t) → ∃ g,
        ((Gd hk hG F φ w g ∧ ∀ i s, ln F φ (sk w i) g s ≠ 0) ∧ Q g) ∧
        fieldCongr (sd p.q).r ((usheet t n).field (uwin t') p h) (restrictField (uwin t') g) := by
    refine ae_all_iff.2 fun t => ae_all_iff.2 fun t' => ae_all_iff.2 fun n => ?_
    by_cases hc : (points (uwin t')).Nonempty ∧ IsCompact (closure (points (uwin t'))) ∧
        closure (points (uwin t')) ⊆ points (uwin t) ∧ (usheet t n).over (uwin t)
    swap
    · exact ae_of_all _ fun x a b c d => absurd ⟨a, b, c, d⟩ hc
    obtain ⟨c1, c2, c3, c4⟩ := hc
    have h1 := ae_lift_win hk hp hfits hQ (uwin_greenian (c1.mono (subset_closure.trans c3)))
      (show uwin t ≤ (Background.plane p.r).U from fun _ _ => trivial) c1 c2 c3 c4
    exact h1.mono fun x hx _ _ _ _ => hx
  filter_upwards [hlift] with h hL
  intro K O hKc hKcon hKne hO hKO hinjO
  set E := Complex.exp '' O with hE
  have hEo : IsOpen E := Complex.isOpenMap_exp _ hO
  have h0E : (0 : ℂ) ∉ E := fun ⟨y, _, hy⟩ => Complex.exp_ne_zero _ hy
  set C := Complex.exp '' K with hC
  have hCc : IsCompact C := hKc.image Complex.continuous_exp
  have hCcon : IsConnected C :=
    ⟨hKne.image _, hKcon.image _ Complex.continuous_exp.continuousOn⟩
  obtain ⟨t, t1, t2, t3⟩ := exists_uwin hEo h0E hCc hCcon (image_mono hKO)
  obtain ⟨δ, hδ, hδt⟩ := hCc.exists_cthickening_subset_open (uwin t).isOpen t1
  obtain ⟨t', u1, u2, -⟩ := exists_uwin (E := Metric.thickening δ C) Metric.isOpen_thickening
    (fun h0 => h0E (t2 (hδt (Metric.thickening_subset_cthickening _ _ h0)))) hCc hCcon
    (Metric.self_subset_thickening hδ _)
  have hcl : closure (points (uwin t')) ⊆ Metric.cthickening δ C :=
    (closure_mono u2).trans (Metric.closure_thickening_subset_cthickening _ _)
  have hcpt : IsCompact (closure (points (uwin t'))) :=
    hCc.cthickening.of_isClosed_subset isClosed_closure hcl
  have hne' : (points (uwin t')).Nonempty := (hCcon.nonempty).mono u1
  have hVt : uwin t' ≤ uwin t := fun x hx => hδt (hcl (subset_closure hx))
  -- the inverse branch of `exp` on the window
  set f := Function.invFunOn Complex.exp O with hfdef
  have hfm : ∀ v ∈ E, f v ∈ O := fun v hv => Function.invFunOn_mem hv
  have hfe : ∀ v ∈ E, Complex.exp (f v) = v := fun v hv => Function.invFunOn_eq hv
  have hfK : ∀ y ∈ K, f (Complex.exp y) = y := fun y hy =>
    hinjO (hfm _ ⟨y, hKO hy, rfl⟩) (hKO hy) (hfe _ ⟨y, hKO hy, rfl⟩)
  have hfover : (Sheet.mk 0 f).over (uwin t) := by
    refine ⟨fun v0 hv0 => ?_, fun v hv => by rw [sub_zero]; exact hfe v (t2 hv)⟩
    have m1 := hfm v0 (t2 hv0)
    have m2 := hfe v0 (t2 hv0)
    set u0 := f v0 with hu0
    set G : ℂ → ℂ := fun v => u0 + Complex.log (v / Complex.exp u0) with hG'
    have hG0 : G v0 = u0 := by
      simp only [hG', ← m2, div_self (Complex.exp_ne_zero u0), Complex.log_one, add_zero]
    have hGd : DifferentiableAt ℂ G v0 := by
      refine (differentiableAt_const u0).add ((differentiableAt_id.div_const _).clog ?_)
      show v0 / Complex.exp u0 ∈ Complex.slitPlane
      rw [← m2, div_self (Complex.exp_ne_zero u0)]
      exact Complex.one_mem_slitPlane
    have h1 : ∀ᶠ v in 𝓝 v0, G v ∈ O := by
      refine hGd.continuousAt.preimage_mem_nhds (hO.mem_nhds ?_)
      rw [hG0]; exact m1
    have h2 : ∀ᶠ v in 𝓝 v0, f v = G v := by
      filter_upwards [h1, (uwin t).isOpen.mem_nhds hv0] with v a b
      have h0 : v ≠ 0 := fun h => h0E (h ▸ t2 b)
      refine hinjO (hfm v (t2 b)) a ?_
      rw [hfe v (t2 b)]
      simp only [hG', Complex.exp_add]
      rw [Complex.exp_log (div_ne_zero h0 (Complex.exp_ne_zero _)),
        mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
    exact (hGd.congr_of_eventuallyEq h2).differentiableWithinAt
  have heps : (Sheet.mk 0 (Classical.epsilon fun g : ℂ → ℂ => (Sheet.mk 0 g).over (uwin t))).over
      (uwin t) :=
    Classical.epsilon_spec (p := fun g : ℂ → ℂ => (Sheet.mk 0 g).over (uwin t)) ⟨_, hfover⟩
  obtain ⟨y0, hy0⟩ := hKne
  set w0 := Complex.exp y0 with hw0
  have hw0C : w0 ∈ C := ⟨y0, hy0, rfl⟩
  have hw0t : w0 ∈ points (uwin t) := t1 hw0C
  obtain ⟨n, hn⟩ : ∃ n : ℤ, f w0 = (usheet t n).log w0 := by
    have h1 : Complex.exp (f w0) =
        Complex.exp ((Classical.epsilon fun g : ℂ → ℂ => (Sheet.mk 0 g).over (uwin t)) w0) := by
      rw [show Complex.exp (f w0) = w0 - 0 from hfover.2 w0 hw0t]
      exact (heps.2 w0 hw0t).symm
    exact Complex.exp_eq_exp_iff_exists_int.1 h1
  have hovern : (usheet t n).over (uwin t) := by
    refine ⟨heps.1.add_const _, fun y hy => ?_⟩
    show Complex.exp (_ + (n : ℂ) * (2 * π * Complex.I)) = y - 0
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    exact heps.2 y hy
  have heq : EqOn f (usheet t n).log (points (uwin t)) :=
    sheet_eqOn (l := Sheet.mk 0 f) (l' := usheet t n) rfl hfover hovern t3 hw0t hn
  obtain ⟨g, ⟨⟨hg, hne⟩, hq⟩, hfit⟩ := hL t t' n hne' hcpt (fun x hx => hδt (hcl hx)) hovern
  refine ⟨g, ⟨hg, hne⟩, hq, fun z r hfl hr => ?_⟩
  have hbr : (usheet t n).log (Complex.exp (z r)) = z r := by
    have h1 : Complex.exp (z r) ∈ C := ⟨z r, hr, rfl⟩
    rw [← heq (t1 h1)]
    exact hfK _ hr
  have hv : Complex.exp (z r) ∈ points (uwin t') := u1 ⟨z r, hr, rfl⟩
  have hover' : (usheet t n).over (uwin t') := over_mono hVt hovern
  obtain ⟨L, hL', hxL, hEq⟩ := exists_lab (N := uwin t') (l := usheet t n) rfl hover' hv
    (Complex.exp_ne_zero _)
  have hlog : L.sh.log (Complex.exp (z r)) = z r := by rw [← hEq hxL]; exact hbr
  have hle : L.win ≤ uwin t' := hL'.le
  have hf : Fits p.q p (U := ⊤) h L g := by
    show fieldCongr _ (L.sh.field L.win p h) (restrictField L.win g)
    rw [← field_eq hEq]
    have h1 := fc_restrict hle hfit
    rw [N27_5.restrict_sheet (usheet t n) p hover' le_top hle h,
      N21_2.restrictField_trans hle le_top] at h1
    exact h1
  obtain ⟨j, v, -, -, -, gm, -⟩ := hfl.chart (hL'.mono le_top) hg hf hxL hlog one_pos
  exact ⟨j, v, gm⟩

set_option maxHeartbeats 1000000 in
/-- **A stretch of a followed path is an arc of one line**, from the germ at its first point. -/
theorem follow_arc {k : ℝ} {hk : flowing k} {hG : PlaneGraph (sd k)}
    {F : WPField (sd k).r → PlaneRay} {φ : ℝ} {w : ℂ} {g : PlaneField}
    (hg : Gd hk hG F φ w g) (hne : ∀ i s, ln F φ (sk w i) g s ≠ 0) {z : ℝ → ℂ}
    (hz : Continuous z) {a b : ℝ} (hab : a < b)
    (H : ∀ r ∈ Icc a b, Fl hk hG F φ w (sd k) (U := ⊤) g z r) {j : ℕ} {v : ℝ}
    (gm : Germ (fun r => Complex.exp (z r)) (ln F φ (rs j) g) a v) :
    ∃ β, v < β ∧ ln F φ (rs j) g v = Complex.exp (z a) ∧ ln F φ (rs j) g β = Complex.exp (z b) ∧
      (∀ s ∈ Icc v β, ∃ t ∈ Icc a b, ln F φ (rs j) g s = Complex.exp (z t)) ∧
      ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc a b) ∧ StrictMonoOn τ (Icc a b) ∧ τ a = v ∧ τ b = β ∧
        ∀ t ∈ Icc a b, ln F φ (rs j) g (τ t) = Complex.exp (z t) := by
  obtain ⟨ε, hε, σ, hσa, hσ⟩ := gm
  set l := ln F φ (rs j) g with hl
  have hR : Ridge l (rs j) := (hg.rd (j + 1)).ridge
  have hl0 : ∀ s, l s ≠ 0 := fun s => hne (j + 1) s
  have hlv : Complex.exp (z a) = l v := by
    have := hσ.pos a ⟨by linarith, by linarith⟩
    rw [hσa] at this
    exact this.symm
  obtain ⟨y, hy, hy0, hye⟩ := exists_log_path (l := fun s => l (v + s)) (c := z a)
    (hR.cont.comp (continuous_const.add continuous_id)) (fun s => hl0 _) (by rw [add_zero]; exact hlv)
  set x : ℝ → ℂ := fun r => z (a + r) with hx
  have hfy : ∀ s > 0, Fl hk hG F φ w (sd k) (U := ⊤) g y s := by
    intro s _
    refine fl_line hg (j + 1) (s := v + s) ⟨1, one_pos, fun r => v + r, rfl, ?_, ?_, fun r _ => ?_⟩
    · exact (continuous_const.add continuous_id).continuousOn
    · exact fun c _ d _ hcd => by simpa using hcd
    · exact (hye r).symm
  set s₀ := min ε (b - a) with hs₀
  have hs₀p : 0 < s₀ := lt_min hε (sub_pos.2 hab)
  have hσ₀ : Fol (fun r => Complex.exp (x r)) (fun r => Complex.exp (y r)) 0 s₀
      (fun r => σ (a + r) - v) := by
    have hmaps : MapsTo (fun r => a + r) (Icc 0 s₀) (Icc (a - ε) (a + ε)) := fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2, min_le_left ε (b - a)]⟩
    refine ⟨(hσ.cont.comp (continuous_const.add continuous_id).continuousOn hmaps).sub
      continuousOn_const, fun c hc d hd' hcd => ?_, fun r hr => ?_⟩
    · exact sub_lt_sub_right (hσ.mono (hmaps hc) (hmaps hd') (by linarith)) v
    · show Complex.exp (y (σ (a + r) - v)) = Complex.exp (z (a + r))
      rw [hye, add_sub_cancel]
      exact hσ.pos _ (hmaps hr)
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ : ℝ → ℝ, τ 0 = 0 ∧
      Fol (fun r => Complex.exp (x r)) (fun r => Complex.exp (y r)) 0 (b - a) τ := by
    refine IGBlueprint.Lib.N29_12Fin.follow_all (p := sd k) (hk := hk) (hG := hG) (F := F) (φ := φ) (w := w)
      (U := ⊤) (h := g) (x := x) (y := y) (B := b - a) (s₀ := s₀) (σ₀ := fun r => σ (a + r) - v)
      (hz.comp (continuous_const.add continuous_id)).continuousOn hy
      (by simp only [hx, add_zero, hy0]) (fun r hr => ?_) hfy (fun r _ hc => ?_) hs₀p
      (min_le_right _ _) (by simp [hσa]) hσ₀
    · exact fl_comp (c := fun r => a + r) (continuous_const.add continuous_id)
        (fun c d hcd => by simpa using hcd)
        (H (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    · have h1 : Tendsto (fun s => l (v + s)) atTop (Bornology.cobounded ℂ) :=
        hR.top.comp (tendsto_atTop_add_const_left _ v tendsto_id)
      have h2 : (fun s => Complex.exp (y s)) = fun s => l (v + s) := funext hye
      rw [h2] at hc
      have h3 := (tendsto_norm_cobounded_atTop.comp h1).eventually_gt_atTop
        (‖Complex.exp (x r)‖ + 1)
      have h4 := hc.norm.eventually_lt_const (lt_add_one ‖Complex.exp (x r)‖)
      obtain ⟨s, c, d⟩ := (h3.and h4).exists
      exact (lt_asymm c d).elim
  have hab' : (0 : ℝ) ≤ b - a := by linarith
  have h0m : (0 : ℝ) ∈ Icc 0 (b - a) := ⟨le_rfl, hab'⟩
  have h1m : b - a ∈ Icc 0 (b - a) := ⟨hab', le_rfl⟩
  have hpos : ∀ r ∈ Icc 0 (b - a), l (v + τ r) = Complex.exp (z (a + r)) := fun r hr =>
    (hye _).symm.trans (hτ.pos r hr)
  have hm : MapsTo (fun t => t - a) (Icc a b) (Icc 0 (b - a)) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨v + τ (b - a), ?_, hlv.symm, ?_, fun s hs => ?_, fun t => v + τ (t - a),
    continuousOn_const.add (hτ.cont.comp (continuous_id.sub continuous_const).continuousOn hm),
    fun c hc d hd' hcd => ?_, by simp [hτ0], rfl, fun t ht => ?_⟩
  · have := hτ.mono h0m h1m (sub_pos.2 hab)
    rw [hτ0] at this
    linarith
  · rw [hpos _ h1m, add_sub_cancel]
  · have h2 : s - v ∈ Icc (τ 0) (τ (b - a)) := by
      rw [hτ0]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨r, hr, hrs⟩ := intermediate_value_Icc hab' hτ.cont h2
    refine ⟨a + r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
    rw [← hpos r hr, hrs, add_sub_cancel]
  · have := hτ.mono (hm hc) (hm hd') (by linarith : c - a < d - a)
    linarith
  · have := hpos (t - a) (hm ht)
    rwa [add_sub_cancel] at this

/-- **The crossings of an annulus round a limit point are arcs of lines of one plane field.** A
followed path which comes back to the disc of radius `ρ` and leaves the disc of radius `2ρ` again
and again has such arcs, one after the other. Any almost sure property of the plane field may be
asked of that field. -/
theorem ae_crossing_arcs (p : Seed) (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q))
    {F : WPField (sd p.q).r → PlaneRay} (φ : ℝ) (w : ℂ) (Q : PlaneField → Prop)
    (hQ : ∀ᵐ g ∂plaw (sd p.q), (Gd hk hG F φ w g ∧ ∀ i s, ln F φ (sk w i) g s ≠ 0) ∧ Q g) :
    ∀ᵐ h ∂plaw p, ∀ z : ℝ → ℂ, Continuous z → (∀ t > 0, Fl hk hG F φ w p h z t) →
      ∀ (z0 : ℂ) (ρ T0 : ℝ), 0 < ρ → ρ ≤ 1 / 16 → 0 ≤ T0 →
      (∀ T : ℝ, ∃ t > T, ‖z t - z0‖ ≤ ρ) → (∀ T : ℝ, ∃ t > T, 2 * ρ ≤ ‖z t - z0‖) →
      ∃ g, (Gd hk hG F φ w g ∧ ∀ i s, ln F φ (sk w i) g s ≠ 0) ∧ Q g ∧
        ∃ (j : ℕ → ℕ) (α β a b : ℕ → ℝ),
          (∀ n, T0 < a n ∧ a n < b n) ∧ (∀ m n, m < n → b m < a n) ∧ (∀ n, α n < β n) ∧
          (∀ n, ln F φ (rs (j n)) g (α n) = Complex.exp (z (a n)) ∧
            ln F φ (rs (j n)) g (β n) = Complex.exp (z (b n))) ∧
          (∀ n, ‖z (a n) - z0‖ ≤ ρ ∧ 2 * ρ ≤ ‖z (b n) - z0‖ ∧
            ∀ t ∈ Icc (a n) (b n), ‖z t - z0‖ ≤ 2 * ρ) ∧
          (∀ n, ∀ s ∈ Icc (α n) (β n), ∃ t ∈ Icc (a n) (b n),
            ln F φ (rs (j n)) g s = Complex.exp (z t)) ∧
          ∀ n, ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc (a n) (b n)) ∧ StrictMonoOn τ (Icc (a n) (b n)) ∧
            τ (a n) = α n ∧ τ (b n) = β n ∧
            ∀ t ∈ Icc (a n) (b n), ln F φ (rs (j n)) g (τ t) = Complex.exp (z t) := by
  filter_upwards [ae_local_field p hp hk hG φ w Q hQ] with h hloc
  intro z hz hfl z0 ρ T0 hρ hρ1 hT0 hin hout
  -- one crossing after any time
  have step : ∀ T : ℝ, ∃ a b, T < a ∧ a < b ∧ ‖z a - z0‖ ≤ ρ ∧ 2 * ρ ≤ ‖z b - z0‖ ∧
      ∀ t ∈ Icc a b, ‖z t - z0‖ ≤ 2 * ρ := by
    intro T
    obtain ⟨a, haT, ha⟩ := hin T
    obtain ⟨t1, ht1, h1⟩ := hout a
    have hn : Continuous fun t => ‖z t - z0‖ := (hz.sub continuous_const).norm
    set S := Icc a t1 ∩ {t | 2 * ρ ≤ ‖z t - z0‖} with hS
    have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hn)
    have hSne : S.Nonempty := ⟨t1, ⟨le_of_lt ht1, le_rfl⟩, h1⟩
    have hSb : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
    have hb := hSc.csInf_mem hSne hSb
    set b := sInf S with hbdef
    have hab : a < b := by
      refine lt_of_le_of_ne hb.1.1 fun e => ?_
      have h2 : 2 * ρ ≤ ‖z b - z0‖ := hb.2
      rw [← e] at h2
      linarith
    refine ⟨a, b, haT, hab, ha, hb.2, fun t ht => ?_⟩
    have hsub : Ico a b ⊆ {t | ‖z t - z0‖ ≤ 2 * ρ} := by
      intro s hs
      by_contra hc
      have h5 : 2 * ρ ≤ ‖z s - z0‖ := le_of_lt (not_le.1 hc)
      have h3 : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hb.1.2⟩, h5⟩
      exact (lt_irrefl s) (hs.2.trans_le (csInf_le hSb h3))
    have h4 := closure_minimal hsub (isClosed_le hn continuous_const)
    rw [closure_Ico hab.ne] at h4
    exact h4 ht
  choose af bf haf hab hza hzb hmid using step
  set tm : ℕ → ℝ := fun n => Nat.rec (motive := fun _ => ℝ) T0 (fun _ t => bf t) n with htm
  set a : ℕ → ℝ := fun n => af (tm n) with had
  set b : ℕ → ℝ := fun n => bf (tm n) with hbd
  have htms : ∀ n, tm (n + 1) = b n := fun n => rfl
  have htmm : StrictMono tm := strictMono_nat_of_lt_succ fun n => (haf (tm n)).trans (hab (tm n))
  have ha0 : ∀ n, T0 < a n := fun n =>
    (htmm.monotone (Nat.zero_le n)).trans_lt (haf (tm n))
  have hsep : ∀ m n, m < n → b m < a n := by
    intro m n hmn
    have h1 : tm (m + 1) ≤ tm n := htmm.monotone (Nat.succ_le_of_lt hmn)
    rw [htms] at h1
    exact h1.trans_lt (haf (tm n))
  set K := Metric.closedBall z0 (2 * ρ) with hK
  have hKmem : ∀ t, ‖z t - z0‖ ≤ 2 * ρ → z t ∈ K := fun t ht => by
    rw [hK, Metric.mem_closedBall, dist_eq_norm]; exact ht
  have hinjO : InjOn Complex.exp (Metric.ball z0 1) := by
    intro c hc d hd' he
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have h1 : ‖c - d‖ < 2 := by
      rw [← dist_eq_norm]
      exact (dist_triangle_right c d z0).trans_lt
        (by linarith [Metric.mem_ball.1 hc, Metric.mem_ball.1 hd'])
    have h2 : ‖c - d‖ = |(n : ℝ)| * (2 * π) := by
      rw [hn, add_sub_cancel_left, norm_mul, Complex.norm_intCast]
      simp [abs_of_pos Real.pi_pos]
    have h3 : n = 0 := by
      by_contra h4
      have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h4
      nlinarith [Real.pi_gt_three]
    rw [hn, h3]; simp
  obtain ⟨g, ⟨hg, hne⟩, hq, hchart⟩ := hloc K (Metric.ball z0 1) (isCompact_closedBall _ _)
    (convex_closedBall _ _).isPreconnected ⟨z0, Metric.mem_closedBall_self (by linarith)⟩
    Metric.isOpen_ball (Metric.closedBall_subset_ball (by linarith)) hinjO
  have harc : ∀ n, ∃ (j : ℕ) (α β : ℝ), α < β ∧
      ln F φ (rs j) g α = Complex.exp (z (a n)) ∧ ln F φ (rs j) g β = Complex.exp (z (b n)) ∧
      (∀ s ∈ Icc α β, ∃ t ∈ Icc (a n) (b n), ln F φ (rs j) g s = Complex.exp (z t)) ∧
      ∃ τ : ℝ → ℝ, ContinuousOn τ (Icc (a n) (b n)) ∧ StrictMonoOn τ (Icc (a n) (b n)) ∧
        τ (a n) = α ∧ τ (b n) = β ∧
        ∀ t ∈ Icc (a n) (b n), ln F φ (rs j) g (τ t) = Complex.exp (z t) := by
    intro n
    have han : 0 < a n := hT0.trans_lt (ha0 n)
    have hfg : ∀ r ∈ Icc (a n) (b n), (∃ j v, Germ (fun r => Complex.exp (z r))
        (ln F φ (rs j) g) r v) := fun r hr =>
      hchart z r (hfl r (han.trans_le hr.1)) (hKmem r (hmid (tm n) r hr))
    have H : ∀ r ∈ Icc (a n) (b n), Fl hk hG F φ w (sd p.q) (U := ⊤) g z r := by
      intro r hr
      obtain ⟨j, v, gm⟩ := hfg r hr
      exact fl_line hg (j + 1) gm
    obtain ⟨j, v, gm⟩ := hfg (a n) ⟨le_rfl, (hab (tm n)).le⟩
    obtain ⟨β, h1, h2, h3, h4, h5⟩ := follow_arc hg hne hz (hab (tm n)) H gm
    exact ⟨j, v, β, h1, h2, h3, h4, h5⟩
  choose j α β h1 h2 h3 h4 h5 using harc
  exact ⟨g, ⟨hg, hne⟩, hq, j, α, β, a, b, fun n => ⟨ha0 n, hab (tm n)⟩, hsep, h1,
    fun n => ⟨h2 n, h3 n⟩, fun n => ⟨hza (tm n), hzb (tm n), hmid (tm n)⟩, h4, h5⟩



end IGBlueprint.Lib.PrintedEscape
