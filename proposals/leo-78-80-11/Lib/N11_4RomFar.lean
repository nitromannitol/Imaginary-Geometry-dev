import IGBlueprint.Lib.N11_4RomHm
import IGBlueprint.Lib.N14_1FinTrcRomCir
import IGBlueprint.Lib.N14_1FinTrcCorFn
import IGBlueprint.Lib.N10_9FinBan

/-!
# Node 11.4, the room lemma: beyond the lane

`Ψ` is a chart read towards the end (`Ψ = e.turn ∘ Φ`), so that `low (-d) (Ψ p)` says that `Φ p` lies beyond the
level `d`. `ζ` is a point beyond the level `d₃`, up to which the lane is known.

* `hm_le`, `hm_ge`: the harmonic measure of the part of the line below a level, at a point which is high or low;
* `sep_ratio`: if the far part of one bank and the near part of the other are disjoint closed sets, their
  first and last points are comparable;
* `core_y`: both banks are high from a multiple of `‖ζ‖` on;
* `core`: every point far from `0`, and every point near the ray through `ζ` beyond `ζ`, lies beyond `d₀`.
  The constant depends on the two pairs of closed sets only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.R11w.Rom

open IGBlueprint.Lib.N10_7Fin (Zp)
open IGBlueprint.Lib.N9_3Fin (ext)
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)
open QuantumZipper (H)

variable {Ψ : SphereMap} {d d₀ d₁ d₂ d₃ g : ℝ}

theorem low_val (h : Zp Ψ) {w : ℂ} (hw : 0 < w.im) :
    low (-d) (Ψ (pt w)) ↔ ‖localCoord Ψ w‖ < Real.exp (-d) := by
  have h1 := h.up (show pt w ∈ half from ⟨w, hw, rfl⟩)
  have h2 := h.pt_eq hw
  have h3 : localCoord Ψ w ∈ H := by
    rw [h2] at h1
    exact Lib.N17_2Chart.mem_half.1 h1
  have h4 : 0 < ‖localCoord Ψ w‖ := norm_pos_iff.2 fun e => by
    have : 0 < (localCoord Ψ w).im := h3
    rw [e] at this; simp at this
  rw [h2]
  constructor
  · rintro (h5 | ⟨-, h5⟩)
    · have := OnePoint.coe_injective h5
      rw [this]; simpa using Real.exp_pos _
    · exact (Real.log_lt_iff_lt_exp h4).1 h5
  · exact fun h5 => Or.inr ⟨OnePoint.coe_ne_infty _, (Real.log_lt_iff_lt_exp h4).2 h5⟩

theorem coord_maps (h : Zp Ψ) : MapsTo (localCoord Ψ) H H := fun w hw => by
  have h1 := h.up (show pt w ∈ half from ⟨w, hw, rfl⟩)
  rw [h.pt_eq hw] at h1
  exact Lib.N17_2Chart.mem_half.1 h1

/-- An open condition at a point of the line holds near it. -/
theorem ev_line (h : Zp Ψ) {O : Set Sph} (hO : IsOpen O) {t : ℝ} (ht : Ψ (realPt t) ∈ O) :
    ∀ᶠ z in 𝓝[H] (t : ℂ), Ψ (pt z) ∈ O := by
  have h1 : Tendsto (fun z : ℂ => pt z) (𝓝[H] (t : ℂ)) (𝓝[closure half] (realPt t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact subset_closure ⟨z, hz, rfl⟩
  exact ((h.cont _ (Lib.N2_9.realPt_mem_closure_half t)).tendsto.comp h1) (hO.mem_nhds ht)

theorem excl {h : ℝ} {q : Sph} (h1 : high h q) (h2 : low h q) : False := by
  rcases h1 with rfl | ⟨q0, hq⟩ <;> rcases h2 with e0 | ⟨qp, hq'⟩
  · exact OnePoint.infty_ne_coe 0 e0
  · exact qp rfl
  · exact q0 e0
  · exact lt_asymm hq hq'

/-- From a point beyond `d₃` the part of the line below `d₂` is seen under a small angle. -/
theorem hm_le (h : Zp Ψ) (hg : Real.exp (-g) ≤ 1 / 16) (h23 : d₂ + 2 * g ≤ d₃) {a b : ℝ} (hab : -a ≤ b)
    (hI : ∀ t : ℝ, -a < t → t < b → high (-d₂) (Ψ (realPt t))) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hlow : low (-d₃) (Ψ (pt ζ))) : ang a b ζ ≤ π / 15 := by
  set ε := Real.exp (-g) with hε
  set R := Real.exp (-(d₂ + g)) with hR
  have hR0 : 0 < R := Real.exp_pos _
  have hε0 : 0 < ε := Real.exp_pos _
  have key := compare (f := fun z => gau R (localCoord Ψ z)) (gau_harm hR0 h.diff (coord_maps h)) (C := 1)
    (fun z hz => (gau_mem hR0 (coord_maps h hz)).2) (α := ε) (β := 1) hab ?_
    (fun t _ => by filter_upwards [self_mem_nhdsWithin] with z hz using (gau_mem hR0 (coord_maps h hz)).2) hζ
  · have h1 := gau_low hR0 (coord_maps h hζ)
    have h2 := (low_val h hζ).1 hlow
    have h3 : ‖localCoord Ψ ζ‖ / R ≤ ε := by
      rw [div_le_iff₀ hR0, hε, hR, ← Real.exp_add]
      exact h2.le.trans (Real.exp_le_exp.2 (by linarith))
    have h4 : (1 - ε) * (ang a b ζ / π) ≤ ε := by linarith
    have h5 : 0 ≤ ang a b ζ / π := div_nonneg (ang_nonneg hζ hab) Real.pi_pos.le
    have h6 : ang a b ζ / π ≤ 1 / 15 := by nlinarith
    rw [div_le_iff₀ Real.pi_pos] at h6
    linarith
  · intro t h1 h2
    filter_upwards [ev_line h (Lib.N14_1.isOpen_high _) (hI t h1 h2), self_mem_nhdsWithin] with z h3 hz
    have h4 : Real.exp (-d₂) ≤ ‖localCoord Ψ z‖ :=
      not_lt.1 fun k => excl h3 ((low_val h hz).2 k)
    have h5 := gau_up hR0 (coord_maps h hz)
    have h6 := (gau_mem hR0 (coord_maps h hz)).1
    have h7 : gau R (localCoord Ψ z) * Real.exp (-d₂) ≤ R := (mul_le_mul_of_nonneg_left h4 h6).trans h5
    rw [← le_div_iff₀ (Real.exp_pos _)] at h7
    refine h7.trans (le_of_eq ?_)
    rw [hR, hε, ← Real.exp_sub]; congr 1; ring

/-- A point from which the exceptional part of the line is seen under at most a right angle lies beyond `d₀`. -/
theorem hm_ge (h : Zp Ψ) (hg : Real.exp (-g) ≤ 1 / 16) (h01 : d₀ + 2 * g ≤ d₁) {a b : ℝ} (hab : -a ≤ b)
    (hI : ∀ t : ℝ, t < -a ∨ b < t → low (-d₁) (Ψ (realPt t))) {w : ℂ} (hw : 0 < w.im)
    (ha : ang a b w ≤ π / 2) : low (-d₀) (Ψ (pt w)) := by
  by_contra hcon
  set ε := Real.exp (-g) with hε
  set R := Real.exp (-(d₀ + g)) with hR
  have hR0 : 0 < R := Real.exp_pos _
  have hε0 : 0 < ε := Real.exp_pos _
  have hf : InnerProductSpace.HarmonicOnNhd (fun z => -gau R (localCoord Ψ z)) H := fun z hz =>
    (gau_harm hR0 h.diff (coord_maps h) z hz).neg
  have key := compare hf (C := 0)
    (fun z hz => neg_nonpos.2 (gau_mem hR0 (coord_maps h hz)).1) (α := 0) (β := -(1 - ε)) hab
    (fun t _ _ => by filter_upwards [self_mem_nhdsWithin] with z hz using neg_nonpos.2 (gau_mem hR0 (coord_maps h hz)).1)
    ?_ hw
  · have h1 := gau_up hR0 (coord_maps h hw)
    have h2 : Real.exp (-d₀) ≤ ‖localCoord Ψ w‖ := not_lt.1 fun k => hcon ((low_val h hw).2 k)
    have h3 := (gau_mem hR0 (coord_maps h hw)).1
    have h4 : gau R (localCoord Ψ w) * Real.exp (-d₀) ≤ R := (mul_le_mul_of_nonneg_left h2 h3).trans h1
    rw [← le_div_iff₀ (Real.exp_pos _)] at h4
    have h5 : R / Real.exp (-d₀) = ε := by rw [hR, hε, ← Real.exp_sub]; congr 1; ring
    rw [h5] at h4
    have h6 : ang a b w / π ≤ 1 / 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
    have h7 : 0 ≤ ang a b w / π := div_nonneg (ang_nonneg hw hab) Real.pi_pos.le
    nlinarith
  · intro t ht
    filter_upwards [ev_line h (Lib.N14_1.isOpen_low _) (hI t ht), self_mem_nhdsWithin] with z h3 hz
    have h1 := gau_low hR0 (coord_maps h hz)
    have h2 := (low_val h hz).1 h3
    have h4 : ‖localCoord Ψ z‖ / R ≤ ε := by
      rw [div_le_iff₀ hR0, hε, hR, ← Real.exp_add]
      exact h2.le.trans (Real.exp_le_exp.2 (by linarith))
    linarith

/-- A function which tells two disjoint closed sets of the sphere apart. -/
theorem sep_fn {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (h : Disjoint A B) :
    ∃ (u : ℂ → ℝ) (E c₀ c₁ : ℝ), Tfn u E ∧ (c₀ - c₁) ^ 2 = 1 ∧ (∀ p ∈ A, ext u p = c₀) ∧ ∀ p ∈ B, ext u p = c₁ := by
  have main : ∀ A B : Set Sph, IsClosed A → IsClosed B → Disjoint A B → pole ∉ A →
      ∃ (u : ℂ → ℝ) (E : ℝ), Tfn u E ∧ (∀ p ∈ A, ext u p = 1) ∧ ∀ p ∈ B, ext u p = 0 := by
    intro A B hA hB h hp
    have hK : IsCompact (pt ⁻¹' A) := by
      have h1 : IsCompact A := hA.isCompact
      refine (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_preimage_iff ?_).2 h1
      intro p hpA
      cases p using OnePoint.rec with
      | infty => exact (hp hpA).elim
      | coe z => exact ⟨z, rfl⟩
    obtain ⟨u, E, h1, h2, h3, -⟩ := Lib.N14_1FinTrcCor.smooth_cut hK
      (hB.isOpen_compl.preimage OnePoint.continuous_coe) (fun z hz => fun hzB => h.le_bot ⟨hz, hzB⟩)
    refine ⟨u, E, h1, fun p hpA => ?_, fun p hpB => ?_⟩
    · cases p using OnePoint.rec with
      | infty => exact (hp hpA).elim
      | coe z => exact h2 z hpA
    · cases p using OnePoint.rec with
      | infty => rfl
      | coe z => exact h3 z fun hn => hn hpB
  by_cases hp : pole ∈ A
  · obtain ⟨u, E, h1, h2, h3⟩ := main B A hB hA h.symm fun k => h.le_bot ⟨hp, k⟩
    exact ⟨u, E, 0, 1, h1, by norm_num, h3, h2⟩
  · obtain ⟨u, E, h1, h2, h3⟩ := main A B hA hB h hp
    exact ⟨u, E, 1, 0, h1, by norm_num, h2, h3⟩

theorem sgn_norm (s : Side) {r : ℝ} (hr : 0 < r) : ‖((s.sign * r : ℝ) : ℂ) - 0‖ = r := by
  rw [sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hr]
  cases s <;> simp [Side.sign]

/-- **Two banks which are apart** begin to be high at comparable points. -/
theorem sep_ratio {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (h : Disjoint A B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Φ : SphereMap, Zp Φ → ∀ (s : Side) (y z : ℝ), 0 < z →
      (∀ x, z < x → x < y → Φ (realPt (s.sign * x)) ∈ A) →
      (∀ x, z < x → x < y → Φ (realPt (s.opp.sign * x)) ∈ B) → y ≤ C * z := by
  obtain ⟨u, E, c₀, c₁, hu, hc, hA', hB'⟩ := sep_fn hA hB h
  refine ⟨max 1 (Real.exp (2 * π * E)), le_max_left _ _, fun Φ hΦ s y z hz h1 h2 => ?_⟩
  by_cases hzy : z < y
  · have h3 := Lib.N14_1FinTrcRom.ratio hΦ hu (c := 0) (by simp) hz hzy hc
      (fun r hr => ⟨((s.sign * r : ℝ) : ℂ), hA' _ (h1 r hr.1 hr.2), by simp, sgn_norm s (hz.trans hr.1)⟩)
      (fun r hr => ⟨((s.opp.sign * r : ℝ) : ℂ), hB' _ (h2 r hr.1 hr.2), by simp, sgn_norm _ (hz.trans hr.1)⟩)
    have h4 := (Real.log_le_iff_le_exp (div_pos (hz.trans hzy) hz)).1 h3
    rw [div_le_iff₀ hz] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hz.le)
  · nlinarith [le_max_left 1 (Real.exp (2 * π * E)), not_lt.1 hzy]

/-- Both sides are high from a multiple of `‖ζ‖` on. -/
theorem core_y (h : Zp Ψ) (hg : Real.exp (-g) ≤ 1 / 16) (h23 : d₂ + 2 * g ≤ d₃)
    {y z : Side → ℝ} (hyz : ∀ s, 0 < y s ∧ y s ≤ z s)
    (hz : ∀ s x, 0 ≤ x → x < z s → high (-d₂) (Ψ (realPt (s.sign * x))))
    {C : ℝ} (hC : 1 ≤ C) (hr : ∀ s : Side, y s.opp ≤ C * z s) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hlow : low (-d₃) (Ψ (pt ζ))) : ang (y .left) (y .right) ζ ≤ π / 15 ∧ ∀ s, y s ≤ 2 * C * ‖ζ‖ := by
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun e => by rw [e] at hζ; simp at hζ
  have hz0 : ∀ s, 0 < z s := fun s => (hyz s).1.trans_le (hyz s).2
  have hzz : ∀ t : ℝ, -(z .left) < t → t < z .right → high (-d₂) (Ψ (realPt t)) := by
    intro t h2 h3
    rcases le_total 0 t with h4 | h4
    · simpa [Side.sign] using hz .right t h4 h3
    · simpa [Side.sign] using hz .left (-t) (by linarith) (by linarith)
  have a1 := hm_le h hg h23 (by linarith [hz0 .left, hz0 .right]) hzz hζ hlow
  have hpi := Real.pi_pos
  refine ⟨le_trans (sub_le_sub (at1_mono hζ (hyz _).2) (at1_mono hζ (neg_le_neg (hyz _).2))) a1, ?_⟩
  have hs : ∃ s, z s ≤ 2 * ‖ζ‖ := by
    by_contra hn
    push Not at hn
    have := ang_big hζ (hn .left).le (hn .right).le
    linarith
  obtain ⟨s, hs⟩ := hs
  have h2 : y s ≤ 2 * C * ‖ζ‖ := (hyz s).2.trans (hs.trans (by nlinarith))
  have h3 : y s.opp ≤ 2 * C * ‖ζ‖ := (hr s).trans (by nlinarith)
  intro s'
  cases s <;> cases s' <;> first | exact h2 | exact h3

/-- **Beyond the lane.** The two banks are low up to `z s` and high from `y s` on; `hr` compares the two sides. -/
theorem core (h : Zp Ψ) (hg : Real.exp (-g) ≤ 1 / 16) (h01 : d₀ + 2 * g ≤ d₁) (h23 : d₂ + 2 * g ≤ d₃)
    {y z : Side → ℝ} (hyz : ∀ s, 0 < y s ∧ y s ≤ z s)
    (hz : ∀ s x, 0 ≤ x → x < z s → high (-d₂) (Ψ (realPt (s.sign * x))))
    (hy : ∀ s x, y s < x → low (-d₁) (Ψ (realPt (s.sign * x))))
    {C : ℝ} (hC : 1 ≤ C) (hr : ∀ s : Side, y s.opp ≤ C * z s) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hlow : low (-d₃) (Ψ (pt ζ))) {w : ℂ} (hw : 0 < w.im)
    (h1 : 16 * C * ‖ζ‖ ≤ ‖w‖ ∨ ∃ t : ℝ, 1 ≤ t ∧ ‖w - t * ζ‖ ≤ (t * ζ : ℂ).im / 8) : low (-d₀) (Ψ (pt w)) := by
  have hζ0 : 0 < ‖ζ‖ := norm_pos_iff.2 fun e => by rw [e] at hζ; simp at hζ
  have hyy : ∀ t : ℝ, t < -(y .left) ∨ y .right < t → low (-d₁) (Ψ (realPt t)) := by
    rintro t (h2 | h2)
    · simpa [Side.sign] using hy .left (-t) (by linarith)
    · simpa [Side.sign] using hy .right t h2
  obtain ⟨a2, hM⟩ := core_y h hg h23 hyz hz hC hr hζ hlow
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  refine hm_ge h hg h01 (by linarith [(hyz .left).1, (hyz .right).1]) hyy hw ?_
  rcases h1 with h1 | ⟨t, ht, h1⟩
  · -- far away
    have hw0 : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) h1
    have h4 := ang_far (hyz .left).1.le (hyz .right).1.le (hM _) (hM _) hw (by linarith)
    have h5 : ang (y .left) (y .right) w ≤ 1 / 2 := by
      by_contra hn
      push Not at hn
      nlinarith
    linarith
  · have htζ : 0 < (t * ζ : ℂ).im := by rw [im_ofReal_mul]; exact mul_pos (by linarith) hζ
    have h2 := (ang_near htζ h1 (a := y .left) (b := y .right) (by linarith [(hyz .left).1, (hyz .right).1])).2
    have h3 := ang_ray (hyz .left).1.le (hyz .right).1.le ht hζ
    linarith

end IGBlueprint.R11w.Rom
