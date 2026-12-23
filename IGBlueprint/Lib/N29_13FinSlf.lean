import IGBlueprint.Lib.N29_13FinDefs
import IGBlueprint.Lib.N28_4FinPolar
import IGBlueprint.Lib.N37_1FinSheet

/-!
# Node 29.13: the lines, and the path with itself

`Fl.deck`: a deck translate of a flow path is a flow path of another angle. `selfStep`, `lineStep`: the steps `SelfStep` and
`LineStep`, from the rules of node 29.12.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N37_1Fin (angUp fl_up)

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay}
  {φ : ℝ} {w : ℂ} {H : PlaneField} {z : ℝ → ℂ} {t : ℝ}

theorem ex_deck (i : ℤ) (z : ℝ → ℂ) : ex (deck i ∘ z) = ex z := funext fun _ => N29_1.exp_deck _ _

theorem deck_turn (i : ℤ) (x : ℂ) : deck i x = x + N31_6Fin.turn i := by
  unfold deck N31_6Fin.turn; ring

theorem Fl.deck (h : Fl hk hG F φ w p H z t) (i : ℤ) : Fl hk hG F (angUp p φ i) w p H (deck i ∘ z) t := by
  obtain ⟨L, g, j, s, s', hL, hg, hf, hx, hlog, -, -, hgm⟩ := h
  have e : Complex.exp ((IGBlueprint.deck i ∘ z) t) = Complex.exp (z t) := N29_1.exp_deck _ _
  refine fl_up hL hg hf i (i := j + 1) (t := s) ?_ (by rw [e]; exact hx) ?_
  · rw [ex_deck]; exact hgm
  · rw [e, hlog]; exact (deck_turn i _).symm

/-- The heights of two translates are different modulo the period. -/
theorem no_period (hp : p.good) (hk : flowing p.q) {i : ℤ} (hi : i ≠ 0) (hr : |(i : ℝ)| * p.r < period p.q) (β : ℝ) :
    ¬ ∃ n : ℤ, (β - angUp p β i) * chi p.q = n * period p.q := by
  rintro ⟨n, hn⟩
  have hσ := (σ_pos hp hk.2).ne'
  have hP := period_pos' hk
  have h1 : (β - angUp p β i) * chi p.q = i * period p.q - i * p.r := by
    rw [N37_1Fin.angUp_eq hp hk]
    show _ * p.σ = _
    field_simp; push_cast; ring
  rw [h1] at hn
  have h2 : (i : ℝ) * p.r = ((i - n : ℤ) : ℝ) * period p.q := by push_cast; linarith
  have h3 : |((i - n : ℤ) : ℝ)| * period p.q < period p.q := by
    rw [← abs_of_pos hP, ← abs_mul, ← h2, abs_mul, abs_of_pos (r_pos hp), abs_of_pos hP]; exact hr
  have h4 : |((i - n : ℤ) : ℝ)| < 1 := by
    by_contra h; nlinarith [not_lt.1 h]
  have h5 : i - n = 0 := by
    rw [← Int.cast_abs] at h4
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  rw [h5] at h2
  have h6 : (i : ℝ) * p.r = 0 := by rw [h2]; simp
  rcases mul_eq_zero.1 h6 with h | h
  · exact hi (by exact_mod_cast h)
  · exact (r_pos hp).ne' h

/-- **The step `SelfStep`.** -/
theorem selfStep (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) {Φ : WPField p.r → PlaneRay}
    {S : ℝ → PlaneField → Ray} (φ : ℝ) (w : ℂ) (hp : p.good) (hF : PlaneVersion (sd p.q) F) (hΦ : PlaneVersion p Φ)
    (hS : ∀ α, Smp p Φ α (S α)) : SelfStep p hk hG F φ w := by
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  have h29 : N29_11Fin.Frozen29_2 := N29_2Closed.n29_2_of @frozen27_5 h28
  have h1 : ∀ᵐ H ∂plaw p, ∀ j i : ℤ, ∀ L : Lab, L.ok ⊤ → ∃ g,
      Two hk hG F (φ + j * p.r / p.σ) (angUp p (φ + j * p.r / p.σ) i) w g ∧ Fits p.q p H L g :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i =>
      ae_lift hk hp (fits_conic hp) (ae_two frozen27_3 frozen27_5 h28 hk hG hF _ _ w)
  filter_upwards [h1, ae_pln frozen27_3 frozen27_5 h28 h29 hp hk hG hF hΦ hS φ 0 w] with H h1 h2 j u₀ z hz
  refine ⟨fun i hi hr => ⟨(φ + j * p.r / p.σ - angUp p (φ + j * p.r / p.σ) i) * chi p.q, fun s u hsu => ?_⟩,
    fun s u hx => pln_self hp h2 hz.cont hz.fl hx⟩
  have h3 := con_of_fl (h1 j i) (hz.fl s) (Fl.deck (hz.fl u) i) hsu
  have h4 := h3.2 (no_period hp hk hi hr _)
  rwa [ex_deck] at h4

theorem lines_off (hp : p.good) (hk : p.q < 4) {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray}
    (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α)) {w : ℂ} (hw : w ≠ 0) (t : ℝ) :
    ∀ᵐ H ∂plaw p, ∀ s, Complex.exp (pl p S H t s) ≠ w := by
  have a1 : IsEntrance p (entrance p) := Classical.epsilon_spec (IGBlueprint.n21_2 _ hp).2
  have a2 : ∀ᵐ y ∂entrance p, w ∉ range y.1.η :=
    ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (a1.1.1 ▸ ae_notMem_range hp hk hw)
  filter_upwards [ae_read hp hΦ 0 (ang p t * p.σ) a2, ae_con hp hk hΦ (ang p t), (hS (ang p t)).seq]
    with H h1 h2 h3 s hs
  have h4 : ex (pl p S H t) s = pos (con Φ (ang p t) H) 0 s := by rw [ex_pl h2 h3]
  refine h1 ⟨s, ?_⟩
  rw [← hs]
  show _ = ex (pl p S H t) s
  rw [h4]; exact (add_zero _).symm

/-- **The step `LineStep`.** -/
theorem lineStep (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) {Φ : WPField p.r → PlaneRay}
    {S : ℝ → PlaneField → Ray} (φ : ℝ) {w : ℂ} (hw : w ≠ 0) (hp : p.good) (hF : PlaneVersion (sd p.q) F)
    (hΦ : PlaneVersion p Φ) (hS : ∀ α, Smp p Φ α (S α)) : LineStep p hk hG F φ w S := by
  have h28 : Frozen28_2 := N28_2Proof.n28_2
  have h29 : N29_11Fin.Frozen29_2 := N29_2Closed.n29_2_of @frozen27_5 h28
  have hT := hts_countable p
  have h1 : ∀ᵐ H ∂plaw p, ∀ t ∈ hts p, ∀ j : ℤ, Rule hk hG F (φ + j * p.r / p.σ) w S H (ang p t) (idx p t) :=
    (ae_ball_iff hT).2 fun t _ => ae_all_iff.2 fun j => ae_rule frozen27_3 frozen27_5 h28 hp hk hG hF hΦ hS _ w _ _
  filter_upwards [h1, ae_grid h29 hp hk.2 hΦ hS hT fun t ht n => hts_add ht n,
    (ae_ball_iff hT).2 fun t _ => lines_off hp hk.2 hΦ hS hw t] with H h1 h2 h3
  refine ⟨h2, fun j u₀ z hz t ht => ⟨_, fun s u hsu => h1 t ht j z u (hz.fl u) s hsu⟩, ?_⟩
  rintro u₀ hu t ht ⟨s, hs⟩
  exact h3 t ht s (by rw [hs]; exact hu)

end IGBlueprint.Lib.N29_13Fin
