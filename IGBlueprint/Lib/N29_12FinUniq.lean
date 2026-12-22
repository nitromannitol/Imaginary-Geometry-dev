import IGBlueprint.Lib.N29_12FinPath

/-!
# Node 29.12: uniqueness of the regular continuation and its first readings

`same_of_cont`: two continuations have the same initial arcs. `front_read`: a regular path which
begins with the ordinary ray in one disc begins with the reading of every travel disc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w u₀ : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

/-- A maximal path which follows ordinary rays. -/
structure Reg (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay)
    (φ : ℝ) (w : ℂ) (h : Fld U) (u₀ : ℂ) (y : ℝ → ℂ) : Prop where
  cont : Continuous y
  zero : ∀ t ≤ 0, y t = u₀
  mem : ∀ t, Complex.exp (y t) ∈ points U
  fl : ∀ t > 0, Fl hk hG F φ w p h y t
  nolim : ∀ z ∈ points U \ {0}, ¬Tendsto (fun r => Complex.exp (y r)) atTop (𝓝 z)

theorem reg_of_cont (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) {a : OffRay}
    (ha : a.continuation p u₀ v h) : Reg hk hG F φ w h u₀ a.u :=
  ⟨ha.1.1, ha.1.2.1, fun t => (ha.1.2.2.1 ⟨t, rfl⟩).1, fun _ ht => fl_of_cont hv hh ha ht,
    ha.1.2.2.2.2⟩

theorem Reg.pos_cont {y : ℝ → ℂ} (h1 : Reg hk hG F φ w h u₀ y) :
    Continuous fun r => Complex.exp (y r) := Complex.continuous_exp.comp h1.cont

/-- Initial arcs of regular paths. -/
theorem fol_fronts {x y : ℝ → ℂ} (hx : Reg hk hG F φ w h u₀ x) (hy : Reg hk hG F φ w h u₀ y)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (he : arc (fun r => Complex.exp (x r)) 0 s =
      arc (fun r => Complex.exp (y r)) 0 t) {B : ℝ} (hB : 0 ≤ B) :
    ∃ t' ≥ 0, arc (fun r => Complex.exp (x r)) 0 B = arc (fun r => Complex.exp (y r)) 0 t' := by
  obtain ⟨σ, h0, h1, hσ⟩ := fol_of_arcs hs ht hx.pos_cont.continuousOn
    (fun q hq => (hx.fl q hq.1).locArc) hy.pos_cont.continuousOn
    (fun q hq => (hy.fl q hq.1).locArc) he
  have key : ∀ {B : ℝ} {τ : ℝ → ℝ}, 0 < B → τ 0 = 0 →
      Fol (fun r => Complex.exp (x r)) (fun r => Complex.exp (y r)) 0 B τ →
      ∃ t' ≥ 0, arc (fun r => Complex.exp (x r)) 0 B = arc (fun r => Complex.exp (y r)) 0 t' := by
    intro B τ hB h0 hτ
    refine ⟨τ B, ?_, ?_⟩
    · rw [← h0]; exact hτ.mono.monotoneOn ⟨le_rfl, hB.le⟩ ⟨hB.le, le_rfl⟩ hB.le
    · have := arc_of_fol hB hx.pos_cont.continuousOn hy.pos_cont.continuousOn hτ
      rwa [h0] at this
  rcases hB.lt_or_eq with hB | rfl
  · rcases le_total B s with hBs | hBs
    · exact key hB h0 (hσ.mono' le_rfl hBs)
    · obtain ⟨τ, t0, hτ⟩ := follow_all (hk := hk) (hG := hG) (F := F) (φ := φ) (w := w) (h := h)
        (x := x) (y := y) (B := B) (s₀ := s) hx.cont.continuousOn hy.cont
        ((hx.zero 0 le_rfl).trans (hy.zero 0 le_rfl).symm) (fun t ht => hx.fl t ht.1) hy.fl
        (fun r _ => hy.nolim _ ⟨hx.mem r, Complex.exp_ne_zero _⟩) hs hBs h0 hσ
      exact key hB t0 hτ
  · refine ⟨0, le_rfl, N17_2Chart.ofFun_congr fun q => ?_⟩
    rw [sub_zero, zero_mul, zero_add]
    show pt (Complex.exp (x 0)) = pt (Complex.exp (y 0))
    rw [hx.zero 0 le_rfl, hy.zero 0 le_rfl]

/-- **Uniqueness of the regular continuation.** -/
theorem same_of_cont (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h)
    (hU : Complex.exp u₀ ∈ points U) {a b : OffRay} (ha : a.continuation p u₀ v h)
    (hb : b.continuation p u₀ v h) : a.same b := by
  obtain ⟨d, l, hd, hin, hl0, hl, hlog, -⟩ := exists_travel hU (c := u₀) rfl
  obtain ⟨s, hs, h1⟩ := ha.2.1 d hd hin l hl0 hl hlog
  obtain ⟨t, ht, h2⟩ := hb.2.1 d hd hin l hl0 hl hlog
  have ra := reg_of_cont (hk := hk) (hG := hG) hv hh ha
  have rb := reg_of_cont (hk := hk) (hG := hG) hv hh hb
  have he : arc (fun r => Complex.exp (a.u r)) 0 s = arc (fun r => Complex.exp (b.u r)) 0 t :=
    h1.trans h2.symm
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨B, hB, rfl⟩
    obtain ⟨t', h3, h4⟩ := fol_fronts ra rb hs ht he hB
    exact ⟨t', h3, h4.symm⟩
  · rintro _ ⟨B, hB, rfl⟩
    obtain ⟨t', h3, h4⟩ := fol_fronts rb ra ht hs he.symm hB
    exact ⟨t', h3, h4.symm⟩

/-! ### The first readings -/

/-- The path begins with the ordinary ray from `w` in a good disc. -/
def Beg (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay)
    (φ : ℝ) (w : ℂ) (h : Fld U) (u₀ : ℂ) (y : ℝ → ℂ) : Prop :=
  ∃ (L : Lab) (g : PlaneField) (T : ℝ), L.ok U ∧ Gd hk hG F φ w g ∧ Fits p.q p h L g ∧
    Complex.exp u₀ ∈ points L.win ∧ L.sh.log (Complex.exp u₀) = u₀ ∧
    ∃ ρ > 0, ∃ σ : ℝ → ℝ, σ 0 = 0 ∧
      Fol (ini w (ln F φ w g) T) (fun r => Complex.exp (y r)) 0 ρ σ

/-- The ordinary ray from the regular point follows ordinary rays from rational seeds. -/
theorem fl_first {g : PlaneField} (hg : Gd hk hG F φ w g) {L : Lab} (hL : L.ok U)
    (hf : Fits p.q p h L g) {y : ℝ → ℂ} {t s : ℝ} (hx : Complex.exp (y t) ∈ points L.win)
    (hlog : L.sh.log (Complex.exp (y t)) = y t)
    (hgm : Germ (fun r => Complex.exp (y r)) (ln F φ w g) t s) : Fl hk hG F φ w p h y t := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 L.win.isOpen _ hx
  obtain ⟨j, τ, τ', hτ, -, hgm', him⟩ := hg.cov 0 s ε hε
  change Germ (ln F φ w g) _ s τ at hgm'
  change _ ⊆ Metric.ball (ln F φ w g s) ε at him
  rw [hgm.pos] at him
  exact ⟨L, g, j, τ, τ', hL, hg, hf, hx, hlog, hτ, fun q hq => hball (him ⟨q, hq, rfl⟩),
    hgm.trans hgm'⟩

/-- **The first readings.** -/
theorem front_read (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) {y : ℝ → ℂ}
    (hy : Reg hk hG F φ w h u₀ y) (hw : Complex.exp u₀ = w) (hbeg : Beg hk hG F φ w h u₀ y)
    {d : TravelDisk} (hd : d.allowed U) (hin : w ∈ points d.inside) {l : Sheet} (hl0 : l.z = 0)
    (hl : l.over d.collar) (hlog : l.log w = u₀) :
    ∃ t > 0, (⟨y⟩ : OffRay).front t = d.read p w v l h := by
  obtain ⟨L₀, g₀, T₀, hL₀, hg₀, hf₀, hx₀, hlog₀, ρ, hρ, σ, hσ0, hσ⟩ := hbeg
  obtain ⟨L, g, hL, hg, hf, hwin, hlogs, hread⟩ := reading (hk := hk) (hG := hG) hv hh hd hl0 hl
  obtain ⟨T, H⟩ := hread 0 hin
  change Rdg hk hG F φ w h d l w (d.read p w v l h) L g T at H
  have hwc : w ∈ points d.collar := inside_sub_collar d hd.1 (subset_closure hin)
  rw [hw] at hx₀ hlog₀
  have hR₀ : Ridge (ln F φ w g₀) w := (hg₀.rd 0).ridge
  have hR : Ridge (ln F φ w g) w := (hg.rd 0).ridge
  -- the two rays agree near `w`
  obtain ⟨δ, hδ, -, hN⟩ := common_ball hL₀ hL hf₀ hf hx₀ (by rw [hwin]; exact hwc)
    (hlog₀.trans (hlog.symm.trans (hlogs hwc)))
  obtain ⟨S, hS⟩ := eventually_atBot.1 (hR₀.bot.eventually (Metric.ball_mem_nhds w hδ))
  obtain ⟨A, A', hSA, e, he⟩ := start_same (hg₀.rd 0) (hg.rd 0) hN
    (by rw [points_ball]; exact Metric.mem_ball_self hδ) (t := S)
    (fun q hq => by rw [points_ball]; exact hS q hq)
  change ∀ r : Iic A, ln F φ w g (e r : ℝ) = ln F φ w g₀ (r : ℝ) at he
  -- a time where everything is matched
  obtain ⟨q₀, hq₀, hq₁⟩ : ∃ q₀ : Iic A', (q₀ : ℝ) ≤ T ∧
      Real.exp ((e.symm q₀ : Iic A) - T₀) ≤ ρ := by
    let a₁ : Iic A := ⟨min A (T₀ + Real.log ρ), mem_Iic.2 (min_le_left _ _)⟩
    let a₂ : Iic A' := ⟨min A' T, mem_Iic.2 (min_le_left _ _)⟩
    refine ⟨min a₂ (e a₁), ?_, ?_⟩
    · have h1 : min a₂ (e a₁) ≤ a₂ := min_le_left _ _
      exact (show ((min a₂ (e a₁) : Iic A') : ℝ) ≤ min A' T from h1).trans (min_le_right _ _)
    · have h1 : e.symm (min a₂ (e a₁)) ≤ a₁ :=
        (e.symm.monotone (min_le_right a₂ (e a₁))).trans (e.symm_apply_apply a₁).le
      have h2 : ((e.symm (min a₂ (e a₁)) : Iic A) : ℝ) ≤ T₀ + Real.log ρ :=
        (show ((e.symm (min a₂ (e a₁)) : Iic A) : ℝ) ≤ min A (T₀ + Real.log ρ) from h1).trans
          (min_le_right _ _)
      rw [← Real.exp_log hρ]; exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨ψ, hψ0, hψ1, hψ⟩ := fol_ini_iso (z := w) (x := ln F φ w g) (y := ln F φ w g₀) e.symm
    (fun r => by rw [← he, e.apply_symm_apply]) T T₀ q₀
  set s₀ := Real.exp ((q₀ : ℝ) - T) with hs₀
  have hs₀0 : 0 < s₀ := Real.exp_pos _
  have hs₀1 : s₀ ≤ 1 := by rw [hs₀, Real.exp_le_one_iff]; linarith
  -- the logarithm of the first strand of the disc
  set c : ℝ → ℂ := ini w (ln F φ w g) T with hc
  have hcc : Continuous c := ini_continuous hR T
  have hcm : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ points L.win := by
    have h1 : ∀ s ∈ Ico (0 : ℝ) 1, c s ∈ points d.inside := fun s hs => by
      rcases hs.1.lt_or_eq with h0 | h0
      · rw [hc, ini_pos h0]
        exact H.before _ (by have := Real.log_neg h0 hs.2; linarith)
      · rw [hc, ← h0, ini_nonpos le_rfl]; exact hin
    intro s hs
    rw [hwin]
    refine inside_sub_collar d hd.1 ?_
    have h2 : c '' closure (Ico (0 : ℝ) 1) ⊆ closure (points d.inside) :=
      (image_closure_subset_closure_image hcc).trans
        (closure_mono (image_subset_iff.2 fun s hs => h1 s hs))
    exact h2 ⟨s, by rwa [closure_Ico zero_ne_one], rfl⟩
  have hov := hL.over
  let X : ℝ → ℂ := fun s => L.sh.log (c s)
  have hXe : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (X s) = c s := fun s hs => by
    show Complex.exp (L.sh.log (c s)) = _
    rw [hov.2 _ (hcm s hs)]; exact sub_zero _
  have hc0 : c 0 = w := ini_nonpos le_rfl
  have hX0 : X 0 = u₀ := by
    show L.sh.log (c 0) = u₀
    rw [hc0, ← hlogs hwc, hlog]
  have hXc : ContinuousOn X (Icc 0 1) := hov.1.continuousOn.comp hcc.continuousOn hcm
  have hgX : ∀ t ∈ Ioo (0 : ℝ) 1, Germ (fun r => Complex.exp (X r)) (ln F φ w g) t (T + Real.log t) :=
    fun t ht => (germ_of_eq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr using
        (hXe r (Ioo_subset_Icc_self hr)).symm)).trans (germ_ini ht.1)
  have hXf : ∀ t ∈ Ioo (0 : ℝ) 1, Fl hk hG F φ w p h X t := fun t ht => by
    have h1 := hXe t (Ioo_subset_Icc_self ht)
    refine fl_first hg hL hf ?_ ?_ (hgX t ht)
    · rw [h1]; exact hcm t (Ioo_subset_Icc_self ht)
    · rw [h1]
  have hfol : Fol (fun r => Complex.exp (X r)) (fun r => Complex.exp (y r)) 0 s₀ (σ ∘ ψ) := by
    have h1 : Fol c (fun r => Complex.exp (y r)) 0 s₀ (σ ∘ ψ) := by
      refine fol_trans hψ ?_
      rw [hψ0, hψ1]
      exact hσ.mono' le_rfl hq₁
    exact ⟨h1.cont, h1.mono, fun r hr => by
      rw [hXe r ⟨hr.1, hr.2.trans hs₀1⟩]; exact h1.pos r hr⟩
  obtain ⟨τ, hτ0, hτ⟩ := follow_all (hk := hk) (hG := hG) (F := F) (φ := φ) (w := w) (h := h)
    (x := X) (y := y) (B := 1) (s₀ := s₀) hXc hy.cont (hX0.trans (hy.zero 0 le_rfl).symm) hXf hy.fl
    (fun r hr => hy.nolim _ ⟨by rw [hXe r hr]; exact hL.le (hcm r hr), Complex.exp_ne_zero _⟩)
    hs₀0 hs₀1 (by show σ (ψ 0) = 0; rw [hψ0, hσ0]) hfol
  have hm0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hm1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨τ 1, by rw [← hτ0]; exact hτ.mono hm0 hm1 zero_lt_one, ?_⟩
  have h1 := arc_of_fol zero_lt_one (hcc.continuousOn.congr hXe) hy.pos_cont.continuousOn hτ
  rw [hτ0] at h1
  rw [H.read]
  refine Eq.trans h1.symm (N17_2Chart.ofFun_congr fun q => ?_)
  show pt (Complex.exp (X (0 + (1 - 0) * q))) = pt (c (0 + (1 - 0) * q))
  rw [hXe _ (by simp)]

end IGBlueprint.Lib.N29_12Fin
