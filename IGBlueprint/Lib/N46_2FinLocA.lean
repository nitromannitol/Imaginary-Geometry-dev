import IGBlueprint.Lib.N29_12FinExist

/-!
# Node 46.2: a regular continuation does not see the field off its trace

`Off K h h'`: the two fields agree on every window off the closed set `K`. A path of ordinary rays of `h` which avoids
`K` is a path of ordinary rays of `h'` (`fl_move`), with the same beginning (`beg_move`). Hence `cont_move`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w u₀ : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h h' : Fld U} {K : Set ℂ}

/-- The two fields agree off `K`. -/
def Off (K : Set ℂ) (h h' : Fld U) : Prop :=
  ∀ N : Window, N ≤ U → Disjoint (points N) K → restrictField N h' = restrictField N h

theorem Off.symm (H : Off K h h') : Off K h' h := fun N hN hd => (H N hN hd).symm

/-- On a label the good plane fields of the two fields agree near a point off `K`. -/
theorem near_fields (hK : IsClosed K) (H : Off K h h') {L : Lab} (hL : L.ok U) {g g' : PlaneField}
    (hf : Fits p.q p h L g) (hf' : Fits p.q p h' L g') {x : ℂ} (hx : x ∈ points L.win) (hxK : x ∉ K) :
    ∃ δ > 0, Metric.ball x δ ⊆ points L.win ∧
      fieldCongr (sd p.q).r (restrictField (ballWin x δ) g) (restrictField (ballWin x δ) g') := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (L.win.isOpen.inter hK.isOpen_compl) x ⟨hx, hxK⟩
  have h1 : ballWin x δ ≤ L.win := by
    show points (ballWin x δ) ⊆ _
    rw [points_ball]; exact fun y hy => (hsub hy).1
  have h2 : Disjoint (points (ballWin x δ)) K := by
    rw [points_ball, Set.disjoint_left]; exact fun y hy => (hsub hy).2
  have e : L.sh.field (ballWin x δ) p h' = L.sh.field (ballWin x δ) p h := by
    unfold Sheet.field
    rw [H _ (h1.trans hL.le) h2]
  refine ⟨δ, hδ, fun y hy => (hsub hy).1, ?_⟩
  have h3 := hf'.restrict hL h1
  rw [e] at h3
  exact fc_trans (fc_symm (hf.restrict hL h1)) h3

theorem fl_move (hK : IsClosed K) (H : Off K h h') (hh : Gh hk hG F φ w h') {y : ℝ → ℂ} {t : ℝ}
    (hx : Complex.exp (y t) ∉ K) (hf : Fl hk hG F φ w p h y t) : Fl hk hG F φ w p h' y t := by
  obtain ⟨L, g, j, s, s', hL, hg, hfit, hx₀, hlog, -, -, hgm⟩ := hf
  obtain ⟨g', ⟨hg', -⟩, hfit'⟩ := hh L hL
  obtain ⟨δ, hδ, hsub, hN⟩ := near_fields hK H hL hfit hfit' hx₀ hx
  obtain ⟨i, v, v', h1, -, h3, h4⟩ := move_field hg hg' hN (i := j + 1) (s := s) hgm.pos
    (ε := δ / 2) (by linarith) (by linarith)
  exact ⟨L, g', i, v, v', hL, hg', hfit', hx₀, hlog, h1,
    fun q hq => hsub (Metric.ball_subset_ball (by linarith) (h4 q hq)), hgm.trans h3⟩

theorem beg_move (hK : IsClosed K) (H : Off K h h') (hh : Gh hk hG F φ w h') {y : ℝ → ℂ}
    (hw : Complex.exp u₀ = w) (hx : w ∉ K) (hb : Beg hk hG F φ w h u₀ y) : Beg hk hG F φ w h' u₀ y := by
  obtain ⟨L, g₀, T₀, hL, hg₀, hf₀, hx₀, hlog₀, ρ, hρ, σ, hσ0, hσ⟩ := hb
  obtain ⟨g, ⟨hg, -⟩, hf⟩ := hh L hL
  have hxw : w ∈ points L.win := hw ▸ hx₀
  obtain ⟨δ, hδ, -, hN⟩ := near_fields hK H hL hf₀ hf hxw hx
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
  refine ⟨L, g, 0, hL, hg, hf, hx₀, hlog₀, _, Real.exp_pos _, σ ∘ ψ, ?_, fol_trans hψ ?_⟩
  · show σ (ψ 0) = 0; rw [hψ0, hσ0]
  · rw [hψ0, hψ1]; exact hσ.mono' le_rfl hq₁

/-- **Locality of the continuation.** -/
theorem cont_move (hv : φ * (sd p.q).σ = v) (hK : IsClosed K) (H : Off K h h') (hh : Gh hk hG F φ w h)
    (hh' : Gh hk hG F φ w h') (hw : Complex.exp u₀ = w) {a : OffRay} (ha : a.continuation p u₀ v h)
    (hbeg : Beg hk hG F φ w h u₀ a.u) (hd : Disjoint (range a.pos) K) : a.continuation p u₀ v h' := by
  have hr := reg_of_cont (hk := hk) (hG := hG) hv hh ha
  have hp : ∀ t, Complex.exp (a.u t) ∉ K := fun t => Set.disjoint_left.1 hd ⟨t, rfl⟩
  have h0 : w ∉ K := by have := hp 0; rwa [hr.zero 0 le_rfl, hw] at this
  exact cont_of_reg (y := a.u) hv hh' hw
    ⟨hr.cont, hr.zero, hr.mem, fun t ht => fl_move hK H hh' (hp t) (hr.fl t ht), hr.nolim⟩
    (beg_move hK H hh' hw h0 hbeg)

end IGBlueprint.Lib.N46_2Fin
