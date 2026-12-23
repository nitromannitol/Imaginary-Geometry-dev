import IGBlueprint.Lib.N66_1FinCelArm
import IGBlueprint.Lib.N66_1FinCelNum
import IGBlueprint.Lib.N67_1FinLap
import IGBlueprint.Lib.N65_3FinCvt
import IGBlueprint.Lib.N57_2FinCev

/-!
# Node 66.1, the cells: the pieces of one side on the real line

`Edg`: the side `s` of a cell in the cover, `T v` its point at `s.sign * v`, and `P` its image with the time `ρ v`. The image has the local description of 65.4 at
its real points. Then at the pieces on the line the outward data are in the range of a cell (`Edg.bd`), only finitely many points lie at marks (`Edg.pre`), and only
finitely many pieces end (`Edg.ends_fin`): the image leaves the line only at a mark, and in one lap it is at each mark once.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin (clean clean_value Near)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N67_1Fin (RealTurn)

/-- **One side of a cell with the local description at the real points.** -/
structure Edg (K : ℝ) (w : Word) (u : ℂ) (g : HField) (C : Set Sample) (s : Side) (P : Curve) (T : ℝ → Sph) (ρ : ℝ → ℝ) : Prop where
  leaves : Leaves C
  len : 0 < N1_1.Lc P
  cts : ContinuousOn ρ (Ioi 0)
  mono : StrictMonoOn ρ (Ioi 0)
  mem : ∀ v > 0, ρ v ∈ Ioo (0 : ℝ) 1
  run : ∀ v > 0, P.run (ρ v) = coverOut u (T v)
  ne : ∀ v > 0, coverOut u (T v) ≠ pole
  turn : ∀ v > 0, ∀ y, coverOut u (T v) = realPt y → ∃ m σ, RealTurn C K (clean (w.outerSteps K)) s g P (ρ v) y m σ ∧
    σ.sign * lapOf (T v) ∈ Ioo (-(m + 1 : ℝ)) (-m)
  tcts : ContinuousOn T (Ioi 0)
  tinj : InjOn T (Ioi 0)
  tcl : ∀ v > 0, T v ∈ closure half ∧ T v ≠ pt 0 ∧ T v ≠ pole

variable {K : ℝ} {w : Word} {u : ℂ} {g : HField} {C : Set Sample} {s : Side} {P : Curve} {T : ℝ → Sph} {ρ : ℝ → ℝ}

/-- The point is on the real line. -/
def Rl (u : ℂ) (T : ℝ → Sph) (v : ℝ) : Prop := coverOut u (T v) ∈ range realPt

theorem Edg.ccts (h : Edg K w u g C s P T ρ) : ContinuousOn (fun v => coverOut u (T v)) (Ioi 0) :=
  ((N17_2Window.continuous_run P).comp_continuousOn h.cts).congr fun v hv => (h.run v hv).symm

theorem Edg.realOn (h : Edg K w u g C s P T ρ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hr : ∀ v ∈ Ioo a b, Rl u T v) : RealOn P (ρ a) (ρ b) := fun r hr' => by
  obtain ⟨v, hv, rfl⟩ := intermediate_value_Ioo hab.le (h.cts.mono fun x hx => lt_of_lt_of_le ha hx.1) hr'
  rw [h.run v (ha.trans hv.1)]; exact hr v hv

/-- The point of the cover is real. -/
theorem Edg.real (h : Edg K w u g C s P T ρ) (hu : u ∈ H) {v : ℝ} (hv : 0 < v) (hr : Rl u T v) : ∃ x ≠ 0, T v = realPt x := by
  obtain ⟨h1, h2, h3⟩ := h.tcl v hv
  have h4 : T v ∉ half := fun h5 => not_half hr (N57_2Fin.out_half hu h5)
  obtain ⟨z, hz⟩ : ∃ z : ℂ, T v = pt z := by
    induction hT : T v using OnePoint.rec with
    | infty => exact absurd hT h3
    | coe z => exact ⟨z, rfl⟩
  have h5 : 0 ≤ z.im := N9_4Fin.mem_shut.1 (hz ▸ h1)
  have h6 : z.im = 0 := le_antisymm (not_lt.1 fun h7 => h4 (hz ▸ ⟨z, h7, rfl⟩)) h5
  have h7 : z = (z.re : ℂ) := Complex.ext rfl (by simp [h6])
  exact ⟨z.re, fun e => h2 (by rw [hz, h7, e]; simp), by rw [hz]; exact congrArg pt h7⟩

theorem lapOf_real (x : ℝ) : lapOf (realPt x) = coverLap x := by unfold lapOf; exact congrArg coverLap (Complex.ofReal_re x)

/-- **In one lap the image is at each point once.** -/
theorem Edg.once (h : Edg K w u g C s P T ρ) (hu : u ∈ H) {v v' y : ℝ} (hv : 0 < v) (hv' : 0 < v') (e : coverOut u (T v) = realPt y) (e' : coverOut u (T v') = realPt y)
    (hl : s.sign * lapOf (T v) ∈ Ioo (-1 : ℝ) 0) (hl' : s.sign * lapOf (T v') ∈ Ioo (-1 : ℝ) 0) : v = v' := by
  obtain ⟨x, hx, h1⟩ := h.real hu hv ⟨y, e.symm⟩
  obtain ⟨x', hx', h1'⟩ := h.real hu hv' ⟨y, e'.symm⟩
  rw [h1, lapOf_real] at hl
  rw [h1', lapOf_real] at hl'
  refine h.tinj hv hv' ?_
  rw [h1, h1']
  refine congrArg _ (N65_3Fin.lap_inj hu (σ := -s.sign) (by cases s <;> simp [Side.sign]) hx hx' ?_ ?_ (by rw [← h1, ← h1', e, e']))
  · rw [neg_mul]; exact ⟨by linarith [hl.2], by linarith [hl.1]⟩
  · rw [neg_mul]; exact ⟨by linarith [hl'.2], by linarith [hl'.1]⟩

/-- The reading off the marks. -/
theorem near_at {b : Steps} {k φ : ℝ} {σ : Side} {y : ℝ} {p : ℝ → Prop} (h : Near b k φ σ y p) {Q : ℝ → Prop} (hQ : ∀ᶠ x in 𝓝 y, Q x) : ∃ x, p (b.reading k φ σ x) ∧ Q x ∧ x ≠ y := by
  have h1 : (𝓝[{x | 0 < σ.sign * (x - y)}] y).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ⟨y + σ.sign * (ε / 2), ?_, ?_⟩)
    · show 0 < σ.sign * (y + σ.sign * (ε / 2) - y)
      cases σ <;> simp [Side.sign] <;> linarith
    · rw [Real.dist_eq]; cases σ <;> simp [Side.sign, abs_of_pos (half_pos hε)] <;> linarith
  obtain ⟨x, ⟨h2, h3⟩, h4⟩ := (((show ∀ᶠ x in 𝓝[_] y, p (b.reading k φ σ x) from h).and (hQ.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  exact ⟨x, h2, h3, fun e => by rw [e] at h4; have : 0 < σ.sign * (y - y) := h4; simp at this⟩

/-- **Inside a piece.** -/
theorem Edg.inside (h : Edg K w u g C s P T ρ) (hK : 4 < K) (hw : w.branching K) {v y : ℝ} (hv : 0 < v) (hr : ∀ᶠ r in 𝓝 v, Rl u T r) (hy : coverOut u (T v) = realPt y) :
    s.sign * lapOf (T v) ∈ Ioo (-1 : ℝ) 0 ∧ (y ∉ (w.outerSteps K).changes →
      -(lam K * (crit K + 3)) < s.sign * (w.outerSteps K).value y ∧ s.sign * (w.outerSteps K).value y ≤ -lam K) := by
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhds_iff.1 (inter_mem hr (Ioi_mem_nhds hv))
  rw [Real.ball_eq_Ioo] at h1
  obtain ⟨m, σ, h2, h3⟩ := h.turn v hv y hy
  have ha : 0 < v - δ / 2 := (h1 (show v - δ / 2 ∈ _ from ⟨by linarith, by linarith⟩)).2
  obtain ⟨rfl, h4⟩ := turn_in h.leaves h2 h.len (h.mem v hv) ((h.run v hv).trans hy) (h.mono ha hv (by linarith))
    (h.realOn ha (by linarith) fun r hr => (h1 ⟨by linarith [hr.1], by linarith [hr.2]⟩).1) (h.mono hv (show 0 < v + δ / 2 by linarith) (by linarith))
    (h.realOn hv (by linarith) fun r hr => (h1 ⟨by linarith [hr.1], by linarith [hr.2]⟩).1)
  have hfin : ∀ y : ℝ, ∀ᶠ x in 𝓝 y, x = y ∨ x ∉ (w.outerSteps K).changes := fun y => by
    have h5 : ((w.outerSteps K).changes.erase y : Set ℝ)ᶜ ∈ 𝓝 y := (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [h5] with x hx
    by_contra hn
    push Not at hn
    exact hx (by simpa using hn.symm)
  obtain ⟨x, h5, h6, h7⟩ := near_at h4 (hfin y)
  obtain ⟨rfl, -⟩ := bd_of_reading hK hw (h6.resolve_left h7) h5
  refine ⟨by simpa using h3, fun hyc => ?_⟩
  obtain ⟨x, h5, ⟨h6, h8⟩, h7⟩ := near_at h4 ((hfin y).and (N47_2FinLaw.outer_valid K w y hyc))
  obtain ⟨-, h9⟩ := bd_of_reading hK hw (h6.resolve_left h7) h5
  rwa [h8] at h9

/-- **A piece ends at a mark.** -/
theorem Edg.at_end (h : Edg K w u g C s P T ρ) (hu : u ∈ H) (hK : 4 < K) (hw : w.branching K) {a e y : ℝ} (ha : 0 < a) (hae : a < e) (hr : ∀ v ∈ Ioo a e, Rl u T v)
    (hn : ¬ ∀ᶠ r in 𝓝 e, Rl u T r) (hy : coverOut u (T e) = realPt y) : y ∈ (w.outerSteps K).changes ∧ s.sign * lapOf (T e) ∈ Ioo (-1 : ℝ) 0 := by
  have he : 0 < e := ha.trans hae
  obtain ⟨m, σ, h2, h3⟩ := h.turn e he y hy
  have h0 : Rl u T e := ⟨y, hy.symm⟩
  obtain ⟨rfl, h4⟩ := turn_end h2 h.len (h.mem e he) ((h.run e he).trans hy) (h.mono ha he hae) (h.realOn ha hae hr) fun a' ha' hR => by
    have h5 : ∀ᶠ v in 𝓝 e, 0 < v ∧ ρ v < a' :=
      (show ∀ᶠ v in 𝓝 e, 0 < v from Ioi_mem_nhds he).and ((h.cts.continuousAt (Ioi_mem_nhds he)).eventually_lt continuousAt_const ha')
    refine hn ?_
    filter_upwards [h5, Ioi_mem_nhds hae] with v hv hav
    rcases lt_trichotomy v e with h6 | h6 | h6
    · exact hr v ⟨hav, h6⟩
    · rw [h6]; exact h0
    · have := hR (ρ v) ⟨h.mono he hv.1 h6, hv.2⟩
      rwa [h.run v hv.1] at this
  have hin : ∀ v ∈ Ioo a e, ∀ᶠ r in 𝓝 v, Rl u T r := fun v hv => by filter_upwards [Ioo_mem_nhds hv.1 hv.2] with r hr' using hr r hr'
  have hne : (𝓝[Ioo a e] e).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hae]; infer_instance
  -- the side
  obtain ⟨x, hx, hTx⟩ := h.real hu he h0
  have hlc : ContinuousAt (fun v => s.sign * lapOf (T v)) e := by
    have h6 : ContinuousAt lapOf (T e) := by
      have h7 : ContinuousAt (fun p : Sph => (value p).re) (T e) := Complex.continuous_re.continuousAt.comp (N59_2Fin.continuousAt_value' (h.tcl e he).2.2)
      refine ContinuousAt.comp (g := coverLap) ?_ h7
      have h8 : (value (T e)).re = x := by rw [hTx]; exact Complex.ofReal_re x
      rw [h8]
      unfold coverLap
      exact continuousAt_const.div (continuousAt_const.mul continuousAt_id) (mul_ne_zero (by unfold fullTurn; positivity) hx)
    exact continuousAt_const.mul (h6.comp (h.tcts.continuousAt (Ioi_mem_nhds he)))
  have hl0 : s.sign * lapOf (T e) ≤ 0 := by
    refine le_of_tendsto (x := 𝓝[Ioo a e] e) (hlc.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    obtain ⟨y', h6⟩ := hr v hv
    exact (h.inside hK hw (ha.trans hv.1) (hin v hv) h6.symm).1.2.le
  have hσ : σ = s := by
    have h6 : σ.sign * lapOf (T e) < 0 := by simpa using h3.2
    cases s <;> cases σ <;> simp only [Side.sign] at hl0 h6 ⊢ <;> linarith
  subst hσ
  refine ⟨?_, by simpa using h3⟩
  by_contra hyc
  have hval := N47_2FinLaw.outer_valid K w y hyc
  have hch : ∀ᶠ x in 𝓝 y, x ∉ (w.outerSteps K).changes := (Finset.finite_toSet (w.outerSteps K).changes).isClosed.isOpen_compl.mem_nhds hyc
  obtain ⟨x₁, h5, ⟨h6, h7⟩, -⟩ := near_at h4 (hval.and hch)
  have hyv : ContinuousAt (fun v => (value (coverOut u (T v))).re) e := Complex.continuous_re.continuousAt.comp
    (ContinuousAt.comp (g := value) (N59_2Fin.continuousAt_value' (h.ne e he)) (h.ccts.continuousAt (Ioi_mem_nhds he)))
  have hye : (value (coverOut u (T e))).re = y := by rw [hy]; exact Complex.ofReal_re y
  have h8 := hyv.tendsto
  rw [hye] at h8
  obtain ⟨v, ⟨h9, h10⟩, hv⟩ := (((h8.mono_left nhdsWithin_le_nhds).eventually (hval.and hch)).and (self_mem_nhdsWithin (a := e) (s := Ioo a e))).exists
  obtain ⟨y', h11⟩ := hr v hv
  have h12 : (value (coverOut u (T v))).re = y' := by rw [← h11]; exact Complex.ofReal_re y'
  rw [h12] at h9 h10
  have h13 := (h.inside hK hw (ha.trans hv.1) (hin v hv) h11.symm).2 h10
  -- the reading at `x₁` is at most `-2`
  obtain ⟨c1, c2, c3⟩ := N47_2Fin.consts hK
  unfold Steps.reading at h5
  rw [clean_value (N47_2FinLaw.outer_valid K w) h7, h6, ← h9, Side.θ] at h5
  have h14 : -1 < σ.sign * ((w.outerSteps K).value y' + -σ.sign * π / 2 * chi (dual K)) / lam (dual K) := by linarith
  rw [lt_div_iff₀ c3] at h14
  have h15 := h13.2
  rw [c1] at h15
  cases σ <;> simp only [Side.sign] at h14 h15 <;> nlinarith

end IGBlueprint.Lib.N66_1Fin
