import IGBlueprint.Lib.N46_3FinGdXAra
import IGBlueprint.Lib.N46_2FinLocG

/-!
# Node 46.3, `GoodStep`: the regular paths at scale two

`fl_half`, `beg_half`, `reg_half`: a path which follows ordinary rays of `h`, moved by `- log 2`, follows ordinary rays of `dil p h`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N46_2Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w u₀ : ℂ}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : PlaneField}

/-- Every disc carries a plane field which is good at both scales. -/
def Gh2 (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ) (h : PlaneField) : Prop :=
  ∀ L : Lab, L.ok ⊤ → ∃ g, Qd hk hG F φ w g ∧ Fits p.q p h L g

/-- The path at scale two. -/
def hy (y : ℝ → ℂ) : ℝ → ℂ := fun t => y t - Real.log 2

theorem exp_hy (z : ℂ) : Complex.exp (z - Real.log 2) = Complex.exp z / 2 := by
  rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log two_pos]; norm_num

theorem mem_half {L : Lab} {z : ℂ} (h : Complex.exp z ∈ points L.win) : Complex.exp (z - Real.log 2) ∈ points (hal L).win := by
  rw [hal_mem, exp_hy, mul_div_cancel₀ _ two_ne_zero]; exact h

theorem log_half {L : Lab} (hL : L.ok ⊤) {z : ℂ} (h : L.sh.log (Complex.exp z) = z) :
    (hal L).sh.log (Complex.exp (z - Real.log 2)) = z - Real.log 2 := by
  rw [hal_log L hL, exp_hy, mul_div_cancel₀ _ two_ne_zero, h]

theorem fl_half (hh : Gh2 hk hG F φ w h) {y : ℝ → ℂ} {t : ℝ} (hf : Fl hk hG F φ w p h y t) :
    Fl hk hG F φ (w / 2) p (dil p h) (hy y) t := by
  have hf0 := hf
  obtain ⟨L, -, -, -, -, hL, -, -, hx, hlog, -, -, -⟩ := hf0
  obtain ⟨g, hg, hfit⟩ := hh L hL
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 L.win.isOpen _ hx
  obtain ⟨j, s, s', hs, -, ⟨d, hd, σ, hσ, hfol⟩, him⟩ := hf.chart hL hg.one hfit hx hlog hε
  obtain ⟨q, hq⟩ : ∃ q : ℚ × ℚ, rs j = ratC q := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ := rs_range (q.1 / 2, q.2 / 2)
  have hi' : rs i = rs j / 2 := by rw [hi, hq]; exact hal_q ⟨q, 1, 0⟩
  have hsl : ∀ r, ln F φ (rs i) (dil (sd p.q) g) r = ln F φ (rs j) g (r + Real.log 2) / 2 := by rw [hi']; exact hg.sl (j + 1)
  refine ⟨hal L, dil (sd p.q) g, i, s - Real.log 2, s' - Real.log 2, hal_ok hL, hg.two, fits_half hL hfit, mem_half hx, log_half hL hlog,
    by linarith, fun r hr => ?_, d, hd, fun r => σ r - Real.log 2, congrArg (· - Real.log 2) hσ, hfol.cont.sub continuousOn_const,
    fun a ha b hb hab => sub_lt_sub_right (hfol.mono ha hb hab) _, fun r hr => ?_⟩
  · rw [hsl, hal_mem, mul_div_cancel₀ _ two_ne_zero]; exact hsub (him _ (by linarith))
  · show ln F φ (rs i) _ (σ r - Real.log 2) = Complex.exp (y r - Real.log 2)
    rw [hsl, sub_add_cancel, hfol.pos r hr, exp_hy]

/-- The first reading may use any good plane field of the disc. -/
theorem beg_to {U : Window} {h : Fld U} {y : ℝ → ℂ} (hw : Complex.exp u₀ = w) (hb : Beg hk hG F φ w h u₀ y) :
    ∃ L : Lab, L.ok U ∧ Complex.exp u₀ ∈ points L.win ∧ L.sh.log (Complex.exp u₀) = u₀ ∧ ∀ g, Gd hk hG F φ w g → Fits p.q p h L g →
      ∃ ρ > 0, ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ Fol (ini w (ln F φ w g) 0) (fun r => Complex.exp (y r)) 0 ρ σ := by
  obtain ⟨L, g₀, T₀, hL, hg₀, hf₀, hx₀, hlog₀, ρ, hρ, σ, hσ0, hσ⟩ := hb
  refine ⟨L, hL, hx₀, hlog₀, fun g hg hf => ?_⟩
  have hxw : w ∈ points L.win := hw ▸ hx₀
  obtain ⟨δ, hδ, -, hN⟩ := common_ball hL hL hf₀ hf hxw hxw rfl
  have hR₀ : Ridge (ln F φ w g₀) w := (hg₀.rd 0).ridge
  obtain ⟨S, hS⟩ := eventually_atBot.1 (hR₀.bot.eventually (Metric.ball_mem_nhds w hδ))
  obtain ⟨A, A', hSA, e, he⟩ := start_same (hg₀.rd 0) (hg.rd 0) hN
    (by rw [points_ball]; exact Metric.mem_ball_self hδ) (t := S)
    (fun q hq => by rw [points_ball]; exact hS q hq)
  change ∀ r : Iic A, ln F φ w g (e r : ℝ) = ln F φ w g₀ (r : ℝ) at he
  let a₁ : Iic A := ⟨min A (T₀ + Real.log ρ), mem_Iic.2 (min_le_left _ _)⟩
  have hq₁ : Real.exp ((a₁ : ℝ) - T₀) ≤ ρ := by
    have h2 : (a₁ : ℝ) ≤ T₀ + Real.log ρ := min_le_right _ _
    rw [← Real.exp_log hρ]; exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨ψ, hψ0, hψ1, hψ⟩ := fol_ini_iso (z := w) (x := ln F φ w g) (y := ln F φ w g₀) e.symm
    (fun r => by rw [← he, e.apply_symm_apply]) 0 T₀ (e a₁)
  rw [e.symm_apply_apply] at hψ1
  refine ⟨_, Real.exp_pos _, σ ∘ ψ, ?_, fol_trans hψ ?_⟩
  · show σ (ψ 0) = 0; rw [hψ0, hσ0]
  · rw [hψ0, hψ1]; exact hσ.mono' le_rfl hq₁

theorem beg_half (hh : Gh2 hk hG F φ w h) {y : ℝ → ℂ} (hw : Complex.exp u₀ = w) (hb : Beg hk hG F φ w h u₀ y) :
    Beg hk hG F φ (w / 2) (dil p h) (u₀ - Real.log 2) (hy y) := by
  obtain ⟨L, hL, hx, hlog, H⟩ := beg_to hw hb
  obtain ⟨g, hg, hfit⟩ := hh L hL
  obtain ⟨ρ, hρ, σ, hσ0, hσ⟩ := H g hg.one hfit
  have hsl : ∀ r, ln F φ (w / 2) (dil (sd p.q) g) r = ln F φ w g (r + Real.log 2) / 2 := hg.sl 0
  refine ⟨hal L, dil (sd p.q) g, 0 - Real.log 2, hal_ok hL, hg.two, fits_half hL hfit, mem_half hx, log_half hL hlog, ρ, hρ, σ, hσ0,
    hσ.cont, hσ.mono, fun r hr => ?_⟩
  show Complex.exp (y (σ r) - Real.log 2) = _
  rw [exp_hy, hσ.pos r hr]
  rcases le_or_gt r 0 with h0 | h0
  · rw [ini_nonpos h0, ini_nonpos h0]
  · rw [ini_pos h0, ini_pos h0, hsl]; congr 2; ring

theorem reg_half (hh : Gh2 hk hG F φ w h) {y : ℝ → ℂ} (hr : Reg hk hG F φ w h u₀ y) :
    Reg hk hG F φ (w / 2) (dil p h) (u₀ - Real.log 2) (hy y) := by
  refine ⟨hr.cont.sub continuous_const, fun t ht => by show y t - _ = _; rw [hr.zero t ht], fun _ => trivial, fun t ht => fl_half hh (hr.fl t ht),
    fun z hz hT => hr.nolim (2 * z) ⟨trivial, mul_ne_zero two_ne_zero hz.2⟩ ?_⟩
  have h1 := hT.const_mul 2
  refine h1.congr fun r => ?_
  show 2 * Complex.exp (y r - Real.log 2) = _
  rw [exp_hy, mul_div_cancel₀ _ two_ne_zero]

/-- **The continuation at scale two.** -/
theorem cont_half (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) (hh2 : Gh2 hk hG F φ w h)
    (hd : Gh hk hG F φ (w / 2) (dil p h)) (hw : Complex.exp u₀ = w) {a : OffRay} (ha : a.continuation p u₀ v h) :
    (⟨hy a.u⟩ : OffRay).continuation p (u₀ - Real.log 2) v (dil p h) :=
  cont_of_reg hv hd (by rw [exp_hy, hw]) (reg_half hh2 (reg_of_cont hv hh ha)) (beg_half hh2 hw (beg_of_cont hv hh hw trivial ha))

theorem ae_gh2 (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hF : PlaneVersion (sd p.q) F) (φ : ℝ) (w : ℂ) :
    ∀ᵐ g ∂wpField p.r, Gh2 hk hG F φ w g.rep := by
  have h1 := ae_lift hk hp (fits_conic hp) (ae_qd frozen27_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hk hG hF φ w)
  rw [N28_3.plane_background_law hp] at h1
  exact ae_of_ae_map (N21_2.measurable_rep (N21_2.seed_r_pos hp)).aemeasurable h1

end IGBlueprint.Lib.N46_3Fin
