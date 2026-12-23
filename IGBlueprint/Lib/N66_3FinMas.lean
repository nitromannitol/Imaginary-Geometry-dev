import IGBlueprint.Lib.N66_3FinLan
import IGBlueprint.Lib.N48_3FinShf

/-!
# Node 66.3: the mass at the edges is read from the force means

`solve_e`: given the driving value, the mass at the edges is read from the force mean at a high point if the edges differ. `mass_lab`: so it is known
at the observed times.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin
open IGBlueprint.Lib.N44_2Fin (Lab past Go Yc Yc_eq glue hk arg_solve cut_track data_congr)

theorem arg_ne {G : ℂ} (hG : 0 < G.im) {L R : ℝ} (h : L < R) : (G - R).arg - (G - L).arg ≠ 0 := fun e => by
  have h1 := arg_solve (W := R) hG
  have h2 := arg_solve (W := L) hG
  rw [sub_eq_zero.1 e] at h1
  linarith

section
variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → HalfPath} {G : Set Ω} (hG : MeasurableSet G) (hv : ∀ ω ∈ G, (Y ω).valid)
  (hm : ∀ s ≤ 1, Measurable fun ω => (Y ω).η s) {q b : ℝ} {w : Word}
include hG hv hm

/-- **The mass is read from the force means.** -/
theorem solve_e (hw : w.legal) (hq : 0 < q) {W e : Ω → ℝ} {N : ℕ → Ω → ℝ} (hW : Measurable (G.indicator W)) (hN : ∀ k, Measurable (N k))
    (h : ∀ ω ∈ G, ∀ k : ℕ, closedBall (hk k) 1 ⊆ (Y ω).exterior 1 → N k ω = Nz (Y ω) q w b 1 (W ω) (e ω) (hk k)) :
    Measurable ((G ∩ {ω | (Y ω).edge .left 1 < (Y ω).edge .right 1}).indicator e) := by
  classical
  set E : ℕ → Set Ω := fun k => G ∩ {ω | closedBall (hk k) 1 ⊆ (Y ω).exterior 1} with hE
  have hEm : ∀ k, MeasurableSet (E k) := fun k => N48_3Fin.surv_meas hG hv hm (isCompact_closedBall _ _)
  have hc := cc_pos hq
  have hin : ∀ k, ∀ ω ∈ E k, hk k ∈ (Y ω).exterior 1 := fun k ω hω => hω.2 (mem_closedBall_self zero_le_one)
  have hch := fun k => N48_3Fin.chart_meas hG hv hm (hEm k) (fun ω hω => hω.1) (hin k)
  have hV : ∀ i, Measurable fun ω => if ω ∈ G then VV (Y ω) w 1 i else 0 := fun i => measurable_mark hG hv hm (sd w i) (sign_xx hw i)
  have hL := measurable_edge hG hv hm .left
  have hR := measurable_edge hG hv hm .right
  have hG' : MeasurableSet (G ∩ {ω | (Y ω).edge .left 1 < (Y ω).edge .right 1}) := by
    have h1 := hG.inter (measurableSet_lt hL hR)
    convert h1 using 1
    ext ω; refine and_congr_right fun hω => ?_
    simp only [mem_ofPred_eq, hω, ite_true]
  set g : ℕ → Ω → ℂ := fun k ω => if ω ∈ E k then Gf (Y ω) 1 (hk k) else hk k with hg
  set D : ℕ → Ω → ℝ := fun k ω => if ω ∈ E k then (Y ω).argDeriv 1 (hk k) else 0 with hD
  have hgm : ∀ k, Measurable (g k) := fun k => (hch k).1
  have hDm : ∀ k, Measurable (D k) := fun k => (hch k).2
  have harg : ∀ (k : ℕ) {x : Ω → ℝ}, Measurable x → Measurable fun ω => (g k ω - (x ω : ℂ)).arg := fun k x hx =>
    Complex.measurable_arg.comp ((hgm k).sub (Complex.measurable_ofReal.comp hx))
  refine glue hG' hEm (g := fun k ω => ((b - N k ω - chi q * D k ω) / cc q - 2 * (g k ω - ((G.indicator W ω : ℝ) : ℂ)).arg
      - ∑ i, rr w i * (g k ω - ((if ω ∈ G then VV (Y ω) w 1 i else 0 : ℝ) : ℂ)).arg) /
      ((g k ω - ((if ω ∈ G then (Y ω).edge .right 1 else 0 : ℝ) : ℂ)).arg - (g k ω - ((if ω ∈ G then (Y ω).edge .left 1 else 0 : ℝ) : ℂ)).arg)) (fun k => ?_) (fun k ω hω hωE => ?_) fun ω hω => ?_
  · refine Measurable.div ?_ ((harg k hR).sub (harg k hL))
    refine ((((measurable_const.sub (hN k)).sub ((hDm k).const_mul _)).div_const _).sub ((harg k hW).const_mul 2)).sub ?_
    exact Finset.measurable_fun_sum _ fun i _ => (harg k (hV i)).const_mul _
  · have hω1 := hω.1
    have e1 : g k ω = Gf (Y ω) 1 (hk k) := ite_eq_left hωE
    have e2 : D k ω = (Lf (Y ω) 1 (hk k)).im := by
      rw [← argDeriv_eq (hv ω hω1) 1 (hin k ω hωE)]; exact ite_eq_left hωE
    have h1 : 0 < (Gf (Y ω) 1 (hk k)).im := (mapOut (hv ω hω1) 1).1.2.mapsTo (by have := hin k ω hωE; rwa [ext_eq (hv ω hω1)] at this)
    have h2 := h ω hω1 k hωE.2
    have h3 := arg_ne h1 hω.2
    simp only [e1, e2, h2, hω1, ite_true, indicator_of_mem hω1]
    rw [eq_div_iff h3]
    unfold Nz NN
    field_simp
    ring
  · obtain ⟨M, hM⟩ := (isCompact_Icc.image ((hv ω hω.1).1.norm)).isBounded.bddAbove (s := (fun s => ‖(Y ω).η s‖) '' Icc 0 1)
    obtain ⟨k, hk'⟩ := exists_nat_gt (2 * max M 1)
    refine ⟨k, hω.1, ball_ext (hv ω hω.1) (le_max_right M 1) (fun s hs => (hM ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans (le_max_left _ _)) ?_⟩
    unfold hk; simpa using hk'

end

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}

theorem nz_congr_e {a c : HalfPath} {s t : ℝ≥0} (h : a.track s = c.track t) (q b W e : ℝ) (w : Word) (z : ℂ) :
    Nz a q w b s W e z = Nz c q w b t W e z := by
  obtain ⟨-, -, -, -, h5, h6⟩ := data_congr h
  have h7 : Kf a s = Kf c t := congrArg InteractingSLE.fillH h
  unfold Nz VV Gf Lf
  rw [h7, h5, h5]
  simp only [h6]

/-- **The mass is known at the observed time.** -/
theorem mass_lab (h : Lab P 𝒢 B τ X) (i : ℕ) {q b : ℝ} {w : Word} (hw : w.legal) (hq : 0 < q) {W e : Ω → ℝ} {N : ℕ → Ω → ℝ}
    (hW : Measurable[𝒢 i] ((B i).indicator W)) (hN : ∀ k, Measurable[𝒢 i] (N k))
    (hNz : ∀ ω ∈ B i, ∀ k : ℕ, closedBall (hk k) 1 ⊆ (X ω).exterior (τ i ω) → N k ω = Nz (X ω) q w b (τ i ω) (W ω) (e ω) (hk k)) :
    Measurable[𝒢 i] ((B i ∩ {ω | 0 < τ i ω ∧ (X ω).edge .left (τ i ω) < (X ω).edge .right (τ i ω)}).indicator e) := by
  have hY : ∀ ω ∈ Go B τ i, (Yc X B τ i ω).track 1 = (X ω).track (τ i ω) := fun ω hω => by rw [Yc_eq hω]; exact cut_track _ _
  have e1 : B i ∩ {ω | 0 < τ i ω ∧ (X ω).edge .left (τ i ω) < (X ω).edge .right (τ i ω)} =
      Go B τ i ∩ {ω | (Yc X B τ i ω).edge .left 1 < (Yc X B τ i ω).edge .right 1} := by
    ext ω
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hd := (data_congr (hY ω ⟨h1, h2⟩)).2.2.2.2.1
      refine ⟨⟨h1, h2⟩, ?_⟩
      show (Yc X B τ i ω).edge .left 1 < (Yc X B τ i ω).edge .right 1
      rw [hd, hd]; exact h3
    · rintro ⟨h1, h3⟩
      have hd := (data_congr (hY ω h1)).2.2.2.2.1
      replace h3 : (Yc X B τ i ω).edge .left 1 < (Yc X B τ i ω).edge .right 1 := h3
      rw [hd, hd] at h3; exact ⟨h1.1, h1.2, h3⟩
  rw [e1]
  have hW' : Measurable[𝒢 i] ((Go B τ i).indicator W) := by
    have := hW.indicator (h.go i)
    rwa [indicator_indicator, inter_eq_left.2 (fun ω hω => hω.1 : Go B τ i ⊆ B i)] at this
  refine @solve_e Ω (𝒢 i) (Yc X B τ i) (Go B τ i) (h.go i) (h.yval i) (h.ym i) q b w hw hq W e N hW' hN fun ω hω k hk' => ?_
  rw [(data_congr (hY ω hω)).1] at hk'
  rw [hNz ω hω.1 k hk']
  exact (nz_congr_e (hY ω hω) _ _ _ _ _ _).symm

end IGBlueprint.Lib.N66_3Fin
