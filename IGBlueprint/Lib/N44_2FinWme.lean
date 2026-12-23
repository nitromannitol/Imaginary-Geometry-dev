import IGBlueprint.Lib.N44_2FinObs
import IGBlueprint.Lib.N44_2FinMea
import IGBlueprint.Lib.N44_2FinDrv
import IGBlueprint.Lib.N48_3FinKrc
import IGBlueprint.Lib.N29_4FinMeasB

/-!
# Node 44.2, step `EdgeStep`: the driving value is known

The force mean at a high point `z` is `b - c (2 arg (g z - W) + known) - known`, so `W` is read from it (`solve`). `Lab.wm_of`: if the force means at the
high points are known at the observed time, then so is the driving value.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin

/-- The high point `k i`. -/
def hk (k : ℕ) : ℂ := ((k : ℝ) : ℂ) * Complex.I

theorem arg_solve {G : ℂ} {W : ℝ} (hG : 0 < G.im) : G.re - G.im * (Real.cos (G - W).arg / Real.sin (G - W).arg) = W := by
  have h1 : (G - W).im = G.im := by simp
  have h2 : (G - W).re = G.re - W := by simp
  have h0 : G - W ≠ 0 := fun h => by rw [h] at h1; simp at h1; linarith
  have hn : ‖G - W‖ ≠ 0 := norm_ne_zero_iff.2 h0
  rw [Complex.cos_arg h0, Complex.sin_arg, h1, h2]
  field_simp
  ring

/-- Measurable functions which agree with one function on countably many events. -/
theorem glue {Ω : Type} [MeasurableSpace Ω] {G : Set Ω} (hG : MeasurableSet G) {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) {f : Ω → ℝ}
    {g : ℕ → Ω → ℝ} (hg : ∀ k, Measurable (g k)) (h : ∀ k, ∀ ω ∈ G, ω ∈ E k → f ω = g k ω) (hc : ∀ ω ∈ G, ∃ k, ω ∈ E k) :
    Measurable (G.indicator f) := by
  classical
  obtain ⟨N, hN, hN'⟩ := pick hE
  have h1 : Measurable fun ω => g (N ω) ω := by
    intro C hC
    have : (fun ω => g (N ω) ω) ⁻¹' C = ⋃ k, N ⁻¹' {k} ∩ g k ⁻¹' C := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨k, h2, h3⟩ => h2 ▸ h3⟩
    rw [this]
    exact .iUnion fun k => (hN (measurableSet_singleton k)).inter (hg k hC)
  convert h1.indicator hG using 1
  funext ω
  by_cases hω : ω ∈ G
  · rw [indicator_of_mem hω, indicator_of_mem hω]
    exact h _ ω hω (hN' ω (hc ω hω))
  · rw [indicator_of_notMem hω, indicator_of_notMem hω]

section
variable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → HalfPath} {G : Set Ω} (hG : MeasurableSet G) (hv : ∀ ω ∈ G, (Y ω).valid)
  (hm : ∀ s ≤ 1, Measurable fun ω => (Y ω).η s) {q b : ℝ} {w : Word}
include hG hv hm

/-- **The driving value is read from the force means.** -/
theorem solve (hw : w.legal) (hq : 0 < q) {W : Ω → ℝ} {N : ℕ → Ω → ℝ} (hN : ∀ k, Measurable (N k))
    (h : ∀ ω ∈ G, ∀ k : ℕ, closedBall (hk k) 1 ⊆ (Y ω).exterior 1 → N k ω = Nz (Y ω) q w b 1 (W ω) 0 (hk k)) : Measurable (G.indicator W) := by
  classical
  set E : ℕ → Set Ω := fun k => G ∩ {ω | closedBall (hk k) 1 ⊆ (Y ω).exterior 1} with hE
  have hEm : ∀ k, MeasurableSet (E k) := fun k => N48_3Fin.surv_meas hG hv hm (isCompact_closedBall _ _)
  have hc := cc_pos hq
  have hin : ∀ k, ∀ ω ∈ E k, hk k ∈ (Y ω).exterior 1 := fun k ω hω => hω.2 (mem_closedBall_self zero_le_one)
  have hch := fun k => N48_3Fin.chart_meas hG hv hm (hEm k) (fun ω hω => hω.1) (hin k)
  have hV : ∀ i, Measurable fun ω => if ω ∈ G then VV (Y ω) w 1 i else 0 := fun i => measurable_mark hG hv hm (sd w i) (sign_xx hw i)
  set g : ℕ → Ω → ℂ := fun k ω => if ω ∈ E k then Gf (Y ω) 1 (hk k) else hk k with hg
  set D : ℕ → Ω → ℝ := fun k ω => if ω ∈ E k then (Y ω).argDeriv 1 (hk k) else 0 with hD
  set θ : ℕ → Ω → ℝ := fun k ω => ((b - N k ω - chi q * D k ω) / cc q - ∑ i, rr w i * (g k ω - ((if ω ∈ G then VV (Y ω) w 1 i else 0 : ℝ) : ℂ)).arg) / 2 with hθ
  have hgm : ∀ k, Measurable (g k) := fun k => (hch k).1
  have hDm : ∀ k, Measurable (D k) := fun k => (hch k).2
  have hθm : ∀ k, Measurable (θ k) := fun k => by
    refine ((((measurable_const.sub (hN k)).sub ((hDm k).const_mul _)).div_const _).sub ?_).div_const _
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact (Complex.measurable_arg.comp ((hgm k).sub (Complex.measurable_ofReal.comp (hV i)))).const_mul _
  refine glue hG hEm (g := fun k ω => (g k ω).re - (g k ω).im * (Real.cos (θ k ω) / Real.sin (θ k ω))) (fun k => ?_) (fun k ω hω hωE => ?_) fun ω hω => ?_
  · exact (Complex.measurable_re.comp (hgm k)).sub ((Complex.measurable_im.comp (hgm k)).mul
      ((Real.measurable_cos.comp (hθm k)).div (Real.measurable_sin.comp (hθm k))))
  · have e1 : g k ω = Gf (Y ω) 1 (hk k) := ite_eq_left hωE
    have e2 : D k ω = (Lf (Y ω) 1 (hk k)).im := by
      rw [← argDeriv_eq (hv ω hω) 1 (hin k ω hωE)]; exact ite_eq_left hωE
    have h1 : 0 < (Gf (Y ω) 1 (hk k)).im := (mapOut (hv ω hω) 1).1.2.mapsTo (by have := hin k ω hωE; rwa [ext_eq (hv ω hω)] at this)
    have h2 := h ω hω k hωE.2
    have e3 : θ k ω = (Gf (Y ω) 1 (hk k) - W ω).arg := by
      simp only [hθ, e1, e2, h2, hω, ite_true]
      unfold Nz NN
      field_simp
      ring
    show W ω = (g k ω).re - (g k ω).im * (Real.cos (θ k ω) / Real.sin (θ k ω))
    rw [e3, e1, arg_solve h1]
  · obtain ⟨M, hM⟩ := (isCompact_Icc.image ((hv ω hω).1.norm)).isBounded.bddAbove (s := (fun s => ‖(Y ω).η s‖) '' Icc 0 1)
    obtain ⟨k, hk'⟩ := exists_nat_gt (2 * max M 1)
    refine ⟨k, hω, ball_ext (hv ω hω) (le_max_right M 1) (fun s hs => (hM ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans (le_max_left _ _)) ?_⟩
    unfold hk; simpa using hk'

end

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}

theorem nz_congr {a c : HalfPath} {s t : ℝ≥0} (h : a.track s = c.track t) (q b W : ℝ) (w : Word) (z : ℂ) :
    Nz a q w b s W 0 z = Nz c q w b t W 0 z := by
  obtain ⟨-, -, -, -, h5, h6⟩ := data_congr h
  have h7 : Kf a s = Kf c t := congrArg InteractingSLE.fillH h
  unfold Nz VV Gf Lf
  rw [h7, h5, h5]
  simp only [h6]

/-- **The driving value is known at the observed time.** -/
theorem Lab.wm_of (h : Lab P 𝒢 B τ X) (i : ℕ) (hτ : ∀ ω ∈ B i, 0 < τ i ω) {q b : ℝ} {w : Word} (hw : w.legal) (hq : 0 < q) {W : Ω → ℝ} {N : ℕ → Ω → ℝ}
    (hN : ∀ k, Measurable[𝒢 i] (N k))
    (hNz : ∀ ω ∈ B i, ∀ k : ℕ, closedBall (hk k) 1 ⊆ (X ω).exterior (τ i ω) → N k ω = Nz (X ω) q w b (τ i ω) (W ω) 0 (hk k)) :
    Measurable[𝒢 i] ((B i).indicator W) := by
  have e : B i = Go B τ i := by ext ω; exact ⟨fun h1 => ⟨h1, hτ ω h1⟩, fun h1 => h1.1⟩
  rw [e]
  refine @solve Ω (𝒢 i) (Yc X B τ i) (Go B τ i) (h.go i) (h.yval i) (h.ym i) q b w hw hq W N hN fun ω hω k hk' => ?_
  have h1 : (Yc X B τ i ω).track 1 = (X ω).track (τ i ω) := by rw [Yc_eq hω]; exact cut_track _ _
  rw [(data_congr h1).1] at hk'
  rw [hNz ω hω.1 k hk']
  exact (nz_congr h1 _ _ _ _ _).symm

end IGBlueprint.Lib.N44_2Fin
