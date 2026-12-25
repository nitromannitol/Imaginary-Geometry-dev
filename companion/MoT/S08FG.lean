import IGBlueprint.Lib.N72_3FinNulDefs
import MoT.S08EH
import MoT.S08FB
import MoT.S08FE

/-!
# Piece 8f, part G: the chart in the disk is a good chart, and the disk case

`goodD`: the chart `F(· + m(v))` of piece 8e belongs to the curve and the force which are read from the driver after `v`.
`chart_disk`: the Borel functions of the driver, for each chart and cut.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped Real NNReal

namespace MoT.S08F
open Anc7 Anc8 S08E

/-- Points of the disk close to a point of the circle. -/
def betaD (V : ℂ) (n : ℕ) : ℂ := ((1 - 1 / ((n : ℝ) + 2) : ℝ) : ℂ) * V

theorem measurable_betaD (n : ℕ) : Measurable fun V => betaD V n := measurable_const.mul measurable_id

theorem betaD_mem {V : ℂ} (hV : ‖V‖ = 1) (n : ℕ) : betaD V n ∈ D := by
  have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have h2 : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [D, mem_ball_zero_iff, betaD, norm_mul, hV, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

theorem betaD_lim (V : ℂ) : Tendsto (betaD V) atTop (𝓝 V) := by
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun m => ?_
    simp only [Function.comp_apply]; push_cast; ring
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)).mul_const V
  simp only [sub_zero, Complex.ofReal_one, one_mul] at h2
  exact h2

theorem points_disk : points Anc6.Frame.disk.win = D := Set.ext fun _ => mem_dWin

theorem image_shift (F : ℂ → ℂ) (m : ℝ) : (fun z : ℂ => F (z + m)) '' S = F '' S := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨_, add_mem_S m hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z + ((-m : ℝ) : ℂ), add_mem_S (-m) hz, ?_⟩
    show F _ = F z
    congr 1; push_cast; ring

/-- An ultrafilter which goes to a side after a shift. -/
theorem ultra_shift {𝒰 : Ultrafilter ℂ} {m X y : ℝ} (h : ((𝒰.map fun z : ℂ => z + m : Ultrafilter ℂ) : Filter ℂ) ≤ edge X y) :
    (𝒰 : Filter ℂ) ≤ edge (X - m) y := by
  have h1 : Tendsto (fun z : ℂ => z + m) 𝒰 (edge X y) := h
  have h2 := (tendsto_shift X y (-m)).comp h1
  refine (h2.congr fun z => ?_).trans_eq (by rw [sub_eq_add_neg]) |>.trans le_rfl
  show z + (m : ℂ) + ((-m : ℝ) : ℂ) = id z
  push_cast; simp

theorem map_shift_S {𝒰 : Ultrafilter ℂ} (h : S ∈ 𝒰) (m : ℝ) : S ∈ 𝒰.map fun z : ℂ => z + m :=
  Ultrafilter.mem_map.2 (mem_of_superset h fun _ hz => add_mem_S m hz)

variable {a : PlaneRay} {l : ℝ → ℂ} {s₀ u₀ s₁ u₁ : ℝ} {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} {v : ℝ} {F : ℂ → ℂ}

/-- The limits at the sides and at the ends, for an ultrafilter. -/
theorem ultra_tip (B : Chart a Ψ v F) (C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v) {τ : ℝ} (hτ : τ ∈ Ioo v (max s₁ u₁)) (hm : min s₁ u₁ < τ)
    (𝒰 : Ultrafilter ℂ) (hS : S ∈ 𝒰) (hF : Tendsto F 𝒰 (𝓝 ((a.inward v).tip (τ - v).toNNReal))) :
    ∃ X, ((𝒰 : Filter ℂ) ≤ edge X 0 ∧ Tendsto F (edge X 0) (𝓝 ((a.inward v).tip (τ - v).toNNReal))) ∨
      ((𝒰 : Filter ℂ) ≤ edge X π ∧ Tendsto F (edge X π) (𝓝 ((a.inward v).tip (τ - v).toNNReal))) := by
  rcases strip_ultra 𝒰 hS with ⟨z, hz, h⟩ | ⟨x, h | h⟩ | h | h
  · exact absurd (tendsto_nhds_unique (((B.diff.continuousOn.continuousAt (isOpen_S.mem_nhds hz)).tendsto).mono_left h) hF) (B.ne_tip C hz hτ.1.le)
  · obtain ⟨s, hs, rfl⟩ := Runs.exists_eq C.ch.run₁ x
    obtain ⟨ζ, -, -, h1⟩ := B.lim_of C (connBasis_edge _ _) (S_mem_edge _ _) (C.E_low hs)
    exact ⟨_, Or.inl ⟨h, tendsto_nhds_unique (h1.mono_left h) hF ▸ h1⟩⟩
  · obtain ⟨s, hs, rfl⟩ := Runs.exists_eq C.ch.run₂ x
    obtain ⟨ζ, -, -, h1⟩ := B.lim_of C (connBasis_edge _ _) (S_mem_edge _ _) (C.E_up hs)
    exact ⟨_, Or.inr ⟨h, tendsto_nhds_unique (h1.mono_left h) hF ▸ h1⟩⟩
  · have h1 := B.neg C
    exact absurd (tendsto_nhds_unique (h1.mono_left h) hF ▸ h1) (B.ends_ne C hτ hm).2
  · obtain ⟨P, -, -, h1⟩ := B.pos C
    exact absurd (tendsto_nhds_unique (h1.mono_left h) hF ▸ h1) (B.ends_ne C hτ hm).1

/-- **The closing wall**, for both cases. -/
theorem closing (B : Chart a Ψ v F) (C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v) : ∃ (x : ℝ → ℝ) (y c : ℝ), (y = 0 ∨ y = π) ∧
    Tendsto x (𝓝[<] (max s₁ u₁)) atBot ∧ v ≤ c ∧ c < max s₁ u₁ ∧ ∀ τ ∈ Ioo c (max s₁ u₁),
      Tendsto F (edge (x τ) y) (𝓝 ((a.inward v).tip (τ - v).toNNReal)) ∧
      ∀ 𝒰 : Ultrafilter ℂ, S ∈ 𝒰 → Tendsto F 𝒰 (𝓝 ((a.inward v).tip (τ - v).toNNReal)) → (𝒰 : Filter ℂ) ≤ edge (x τ) y := by
  have hv := C.mem.2
  rcases lt_or_gt_of_ne C.ne with hlt | hlt
  · rw [max_eq_right hlt.le] at hv ⊢
    refine ⟨x₂, π, max v s₁, Or.inr rfl, Runs.atBot C.ch.run₂, le_max_left _ _, max_lt hv hlt, fun τ hτ => ?_⟩
    obtain ⟨h1, h2, h3⟩ := B.closing_up C hlt hτ
    refine ⟨h1, fun 𝒰 hS hF => ?_⟩
    obtain ⟨X, ⟨-, h⟩ | ⟨h, h'⟩⟩ := ultra_tip B C (τ := τ) ⟨(le_max_left _ _).trans_lt hτ.1, by rw [max_eq_right hlt.le]; exact hτ.2⟩
      ((min_le_left _ _).trans_lt ((le_max_right _ _).trans_lt hτ.1)) 𝒰 hS hF
    · exact absurd h (h3 X)
    · rwa [← h2 X h']
  · rw [max_eq_left hlt.le] at hv ⊢
    refine ⟨x₁, 0, max v u₁, Or.inl rfl, Runs.atBot C.ch.run₁, le_max_left _ _, max_lt hv hlt, fun τ hτ => ?_⟩
    obtain ⟨h1, h2, h3⟩ := B.closing_low C hlt hτ
    refine ⟨h1, fun 𝒰 hS hF => ?_⟩
    obtain ⟨X, ⟨h, h'⟩ | ⟨-, h⟩⟩ := ultra_tip B C (τ := τ) ⟨(le_max_left _ _).trans_lt hτ.1, by rw [max_eq_left hlt.le]; exact hτ.2⟩
      ((min_le_right _ _).trans_lt ((le_max_right _ _).trans_lt hτ.1)) 𝒰 hS hF
    · rwa [← h2 X h']
    · exact absurd h (h3 X)

/-- The scaled time goes to the closing time. -/
theorem tendsto_scale {v M : ℝ} (h : v < M) : Tendsto (fun θ : ℝ≥0 => v + (θ * (M - v).toNNReal : ℝ≥0)) (𝓝[<] 1) (𝓝[<] M) := by
  have h0 : ((M - v).toNNReal : ℝ) = M - v := Real.coe_toNNReal _ (by linarith)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h1 : Continuous fun θ : ℝ≥0 => v + ((θ * (M - v).toNNReal : ℝ≥0) : ℝ) := by fun_prop
    have h2 := h1.tendsto 1
    rw [one_mul, h0, add_sub_cancel] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with θ hθ
    have h3 : (θ : ℝ) < 1 := by exact_mod_cast (show θ < 1 from hθ)
    show v + ((θ * (M - v).toNNReal : ℝ≥0) : ℝ) < M
    rw [NNReal.coe_mul, h0]
    nlinarith

theorem exists_left {P : ℝ≥0 → Prop} (h : ∀ᶠ θ in 𝓝[<] (1 : ℝ≥0), P θ) : ∃ s₀ < 1, ∀ s ∈ Ioo s₀ 1, P s := by
  obtain ⟨l, hl, h1⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show (0 : ℝ≥0) < 1 from one_pos)).1 h
  exact ⟨l, hl, fun s hs => h1 hs⟩

/-- **The chart of piece 8e is good.** -/
theorem goodD (B : Chart a Ψ v F) (C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v) {e : ℝ≥0 → ℂ}
    (he : ∀ θ ≤ 1, e θ = (a.inward v).tip (θ * (max s₁ u₁ - v).toNNReal)) :
    Good D betaD e (cis (a.v v)) fun z => F (z + cutCoord x₁ x₂ s₁ u₁ v) := by
  have hfe := B.freeEnd C
  rw [show rayForce a (-v) = cis (a.v v) by unfold rayForce; rw [neg_neg]] at hfe
  set m := cutCoord x₁ x₂ s₁ u₁ v with hm
  set M := max s₁ u₁ with hM
  have hvM : v < M := C.mem.2
  have hτ0 : 0 < (M - v).toNNReal := Real.toNNReal_pos.2 (sub_pos.2 hvM)
  have him : e '' Icc 0 1 = (a.inward v).tip '' Icc 0 (M - v).toNNReal := by
    ext w; constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨θ * (M - v).toNNReal, ⟨bot_le, mul_le_of_le_one_left bot_le hθ.2⟩, (he θ hθ.2).symm⟩
    · rintro ⟨t, ht, rfl⟩
      have h1 : t / (M - v).toNNReal ≤ 1 := div_le_one_of_le₀ ht.2 bot_le
      exact ⟨t / (M - v).toNNReal, ⟨bot_le, h1⟩, by rw [he _ h1, div_mul_cancel₀ _ hτ0.ne']⟩
  refine ⟨hfe.conf.diff, hfe.conf.inj, ?_, ?_, betaD_lim _, ?_, fun X hX y hy => ?_, fun X hX => ?_, ?_⟩
  · rw [him, image_shift]; exact B.isComp C
  · refine freeEnd_near hfe (Eventually.of_forall fun n => ?_) (betaD_lim _)
    rw [points_disk]; exact betaD_mem (ArcNonconstancy.norm_cis _) n
  · exact freeEnd_ultra hfe (by rw [points_disk]; exact convex_ball _ _)
  · have := freeEnd_right hfe hX hy; rwa [points_disk] at this
  · rcases S08E.cut_eq (x₁ := x₁) (x₂ := x₂) hvM with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · obtain ⟨s, hs, hsx⟩ := Runs.exists_eq C.ch.run₁ (X + m)
      have hvs : v < s := by
        by_contra hn
        have := C.ch.run₁.anti.antitoneOn hs ⟨(Chart.start_lt C).1, h1⟩ (not_lt.1 hn)
        rw [hsx, hm, h2] at this; linarith
      refine ⟨0, Or.inl rfl, _, C.tip_mem ⟨hvs, hs.2.trans_le (le_max_left _ _)⟩, ?_⟩
      have h3 := B.low_tip C hs hvs
      rw [hsx] at h3
      exact h3.comp (tendsto_shift X 0 m)
    · obtain ⟨s, hs, hsx⟩ := Runs.exists_eq C.ch.run₂ (X + m)
      have hvs : v < s := by
        by_contra hn
        have := C.ch.run₂.anti.antitoneOn hs ⟨(Chart.start_lt C).2, h1⟩ (not_lt.1 hn)
        rw [hsx, hm, h2] at this; linarith
      refine ⟨π, Or.inr rfl, _, C.tip_mem ⟨hvs, hs.2.trans_le (le_max_right _ _)⟩, ?_⟩
      have h3 := B.up_tip C hs hvs
      rw [hsx] at h3
      exact h3.comp (tendsto_shift X π m)
  · obtain ⟨x, y, c, hy, hx, hvc, hcM, H⟩ := closing B C
    have hsc := tendsto_scale hvM
    obtain ⟨θ₀, hθ₀, h1⟩ := exists_left (hsc.eventually (Ioo_mem_nhdsLT hcM))
    refine ⟨θ₀, hθ₀, fun θ => x (v + (θ * (M - v).toNNReal : ℝ≥0)) - m, y, hy,
      (tendsto_atBot_add_const_right _ (-m) (hx.comp hsc)).congr fun θ => (sub_eq_add_neg _ _).symm, fun θ hθ => ?_⟩
    obtain ⟨h2, h3⟩ := H _ (h1 θ hθ)
    rw [add_sub_cancel_left, Real.toNNReal_coe, ← he θ hθ.2.le] at h2 h3
    refine ⟨?_, fun 𝒰 hS hF => ultra_shift (h3 _ (map_shift_S hS m) hF)⟩
    have h4 := tendsto_shift (x (v + (θ * (M - v).toNNReal : ℝ≥0)) - m) y m
    rw [sub_add_cancel] at h4
    exact h2.comp h4

end MoT.S08F
