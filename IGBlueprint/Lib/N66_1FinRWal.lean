import IGBlueprint.Lib.N62_8FinBkOne
import IGBlueprint.Lib.N59_1FinFld
import IGBlueprint.Lib.N62_8FinPrHlp
import IGBlueprint.Lib.N27_1FinRdB

/-!
# Node 66.1, `ReadStep`: the value at a wall

`wall_read`: a half disc in the image of a chart, with its real points outside the image. If the field has one value near the point of the chart over the middle
point, it has one value near the middle point in the half disc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N62_8Fin

variable {Ξ : ℂ → ℂ} {α : ℂ → ℝ} {g : HField}

/-- A real point of a half disc is a limit of its inner points. -/
theorem real_closure {r x : ℝ} (hx : x ∈ Ioo (-r) r) : (x : ℂ) ∈ closure (halfDisk r) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have habs := abs_lt.2 hx
  set d := min (ε / 2) ((r - |x|) / 2) with hd
  have hd0 : 0 < d := by have : 0 < r - |x| := by linarith
                         positivity
  have hn : ‖(d : ℂ) * Complex.I‖ = d := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd0]
  refine ⟨x + d * Complex.I, ⟨by show (0 : ℝ) < ((x : ℂ) + d * Complex.I).im; simpa using hd0, ?_⟩, ?_⟩
  · rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [hn, Complex.norm_real, Real.norm_eq_abs]
    linarith [min_le_right (ε / 2) ((r - |x|) / 2)]
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hn]
    linarith [min_le_left (ε / 2) ((r - |x|) / 2)]

/-- **The germ at a wall.** `F` is a chart, and the half disc `Ξ` is in its image, with its real points outside: `Ξ` is `F` after a real germ `G`. -/
theorem wall_core {F : ℂ → ℂ} {β : ℂ → ℝ} (hP : Plate F β) {ρ : ℝ} (hρ : 0 < ρ) (hc : ContinuousOn Ξ (base ρ)) (hd : DifferentiableOn ℂ Ξ (halfDisk ρ))
    (hi : InjOn Ξ (halfDisk ρ)) (hgrab : Ξ '' halfDisk ρ ⊆ F '' H) (hre : ∀ x ∈ Ioo (-ρ) ρ, Ξ (x : ℝ) ∉ F '' H) (hα : Lift (halfDisk ρ) Ξ α) :
    ∃ G δ, ∃ n : ℤ, 0 < δ ∧ δ ≤ ρ ∧ N59_2Fin.RH G 0 δ ∧ (∀ z ∈ ball ((0 : ℝ) : ℂ) δ, z.im < 0 → (G z).im < 0) ∧ (∀ z ∈ ball ((0 : ℝ) : ℂ) δ, 0 < (deriv G z).re) ∧
      (∀ z ∈ base δ, F (G z) = Ξ z) ∧ ∀ z ∈ halfDisk δ, α z = β (G z) + (Complex.arg (deriv G z) + n * (2 * π)) := by
  have hR0 : ∀ {δ x : ℝ}, (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ ↔ x ∈ Ioo (-δ) δ := fun {δ x} => by
    rw [N59_2Fin.ofReal_mem_ball, sub_zero, abs_lt]; rfl
  obtain ⟨G, δ, hδ, hδr, hG, -, hGl, hGf, hGd, -⟩ := N59_1Fin.collar hP (ψ := Ξ) (p := 0) (r := ρ) hρ (by show ContinuousOn Ξ (ball _ _ ∩ N59_2Fin.Hc); rw [← base_ball]; exact hc)
    (by rw [← half_eq]; exact hd) (by rw [← half_eq]; exact fun z hz => hgrab ⟨z, hz, rfl⟩) (by rw [← half_eq]; exact hi)
    (fun y hy => hre y (hR0.1 hy))
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hGF : ∀ z ∈ base δ, F (G z) = Ξ z := fun z hz => hGf z (by rw [base_ball] at hz; exact hz.1) hz.1
  have hbb : base δ ⊆ ball ((0 : ℝ) : ℂ) δ := by rw [base_ball]; exact inter_subset_left
  have hhb : halfDisk δ ⊆ ball ((0 : ℝ) : ℂ) δ := half_base.trans hbb
  have hup : ∀ z ∈ halfDisk δ, G z ∈ QuantumZipper.H := fun z hz => N59_2Fin.im_pos_of_re hG hGd (hhb hz) hz.1
  -- the argument
  have hdζ : ∀ z ∈ halfDisk δ, deriv Ξ z = deriv (F) (G z) * deriv G z := fun z hz => by
    have h1 : Ξ =ᶠ[𝓝 z] F ∘ G := by
      filter_upwards [(half_open δ).mem_nhds hz] with y hy using (hGF y (half_base hy)).symm
    rw [h1.deriv_eq]
    exact deriv_comp z (hP.hol.differentiableAt (QuantumZipper.isOpen_H.mem_nhds (hup z hz))) (hG.diff.differentiableAt (isOpen_ball.mem_nhds (hhb hz)))
  have hGne : ∀ z ∈ halfDisk δ, deriv G z ≠ 0 := fun z hz h => by have := hGd z (hhb hz); rw [h] at this; simp at this
  have hlift : ∀ z ∈ halfDisk δ, ArgOf (α z - β (G z)) (deriv G z) ∧ ArgOf (Complex.arg (deriv G z)) (deriv G z) := fun z hz => by
    refine ⟨?_, N59_2Fin.argOf_principal (hGne z hz)⟩
    have h1 := N27_1Fin.argOf_div' (hα.2 z (half_mono hδr hz)) (hP.lift.2 _ (hup z hz))
    rw [hdζ z hz, mul_div_cancel_left₀] at h1
    · exact h1
    · exact (hP.lift.2 _ (hup z hz)).1
  have hz1 : ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ halfDisk δ := by
    refine ⟨by show (0 : ℝ) < (((δ / 2 : ℝ) : ℂ) * Complex.I).im; simpa using hδ, ?_⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  obtain ⟨n, hn⟩ := N4_1Gap.argOf_turns (hlift _ hz1).1 (hlift _ hz1).2
  have key : ∀ z ∈ halfDisk δ, α z = β (G z) + (Complex.arg (deriv G z) + n * (2 * π)) := fun z hz => by
    have h4 := N4_1Gap.lifts_sub_const (a := fun z => α z - β (G z)) (half_convex δ).isPreconnected
      ((hα.1.mono (half_mono hδr)).sub (hP.lift.1.comp (hG.diff.continuousOn.mono hhb) hup))
      ((N59_2Fin.continuousOn_arg_deriv hG hGd).mono hhb) hlift hz hz1
    rw [hn] at h4
    linarith
  exact ⟨G, δ, n, hδ, hδr, hG, hGl, hGd, hGF, key⟩

/-- **The value at a wall.** If near each real point `p` over the middle point the field has one value in the chart `F`, then it has one value near the middle point of
the half disc. -/
theorem wall_read {F : ℂ → ℂ} {β : ℂ → ℝ} (hP : Plate F β) {χ : ℝ} (hbv : ∀ p : ℝ, F p = Ξ (0 : ℝ) → ∃ J : Set ℝ, IsOpen J ∧ p ∈ J ∧ ∃ v,
    boundaryValue (coordField hWin F β χ g) J v) {ρ : ℝ} (hρ : 0 < ρ) (hc : ContinuousOn Ξ (base ρ)) (hd : DifferentiableOn ℂ Ξ (halfDisk ρ))
    (hi : InjOn Ξ (halfDisk ρ)) (hgrab : Ξ '' halfDisk ρ ⊆ F '' H) (hre : ∀ x ∈ Ioo (-ρ) ρ, Ξ (x : ℝ) ∉ F '' H) (hα : Lift (halfDisk ρ) Ξ α) :
    ∃ c, ∃ r' ∈ Ioc 0 ρ, boundaryValue (coordField (hCap r') Ξ α χ g) (Ioo (-r') r') c := by
  obtain ⟨G, δ, n, hδ, hδr, hG, hGl, hGd, hGF, key⟩ := wall_core hP hρ hc hd hi hgrab hre hα
  have hR0 : ∀ {δ x : ℝ}, (x : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ ↔ x ∈ Ioo (-δ) δ := fun {δ x} => by
    rw [N59_2Fin.ofReal_mem_ball, sub_zero, abs_lt]; rfl
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  -- the middle point
  have hG0 : G ((0 : ℝ) : ℂ) = (((G ((0 : ℝ) : ℂ)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simpa using hG.real 0 (hR0.2 h0δ))
  set p := (G ((0 : ℝ) : ℂ)).re with hp
  have hv0 : F p = Ξ (0 : ℝ) := by rw [← hG0]; exact hGF _ (mem_base h0δ)
  obtain ⟨J, hJ, hpJ, v, hbv⟩ := hbv p hv0
  obtain ⟨Φ, r₀, ρ₀, hr₀, -, gg⟩ := N59_2Fin.exists_germ hδ hG hGl hGd
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hJ _ hpJ
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨r', hr', hv⟩ := germ_read hP hbv hr₀ gg hε₀ hball hδ n (F' := Ξ) (L' := α) (fun z hz => (hGF z (half_base hz)).symm) key
  exact ⟨_, r', ⟨hr'.1, hr'.2.trans hδr⟩, hv⟩

/-- The germ at a wall on the real line has a positive derivative there. -/
theorem arg_lim {G : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hG : N59_2Fin.RH G 0 δ) (hGd : ∀ z ∈ ball ((0 : ℝ) : ℂ) δ, 0 < (deriv G z).re) {V : Set ℂ} :
    Tendsto (fun z => Complex.arg (deriv G z)) (𝓝[V] ((0 : ℝ) : ℂ)) (𝓝 0) := by
  have h1 := (N59_2Fin.continuousOn_arg_deriv hG hGd).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have h2 := h1.tendsto
  rw [N59_2Fin.arg_deriv_real hG hGd 0 (mem_ball_self hδ)] at h2
  exact h2.mono_left nhdsWithin_le_nhds

theorem plate_id : Plate (id : ℂ → ℂ) (fun _ => 0) := by
  refine ⟨continuousOn_id, differentiableOn_id, injOn_id _, mapsTo_id _, tendsto_norm_cobounded_atTop.mono_left inf_le_left, continuousOn_const, fun z _ => ?_⟩
  rw [deriv_id]
  exact ⟨one_ne_zero, by simp [cis]⟩

theorem plate_field (χ : ℝ) (h : HField) : coordField hWin id (fun _ => 0) χ h = h := by
  have e : (id : ℂ → ℂ) = fun w => w + 0 := by funext w; simp
  have e2 : (fun z : ℂ => -χ * (fun _ : ℂ => (0 : ℝ)) z) = fun _ => 0 := by funext z; simp
  show pullAdd hWin id (fun z => -χ * (fun _ : ℂ => (0 : ℝ)) z) h = _
  rw [e2, e]
  exact (move_zero le_rfl h).trans (N21_2.restrictField_self _)

/-- **The value at a flat wall.** The half disc has real points on the real line, and its argument tends to zero at the middle point. -/
theorem flat_read {χ v : ℝ} {J : Set ℝ} (hJ : IsOpen J) (hv : boundaryValue g J v) {ρ : ℝ} (hρ : 0 < ρ) (hc : ContinuousOn Ξ (base ρ))
    (hd : DifferentiableOn ℂ Ξ (halfDisk ρ)) (hi : InjOn Ξ (halfDisk ρ)) (hm : MapsTo Ξ (halfDisk ρ) H) (hre : ∀ x ∈ Ioo (-ρ) ρ, (Ξ (x : ℝ)).im = 0)
    (h0 : (Ξ (0 : ℝ)).re ∈ J) (hα : Lift (halfDisk ρ) Ξ α) (hl : Tendsto α (𝓝[halfDisk ρ] ((0 : ℝ) : ℂ)) (𝓝 0)) :
    ∃ r' ∈ Ioc 0 ρ, boundaryValue (coordField (hCap r') Ξ α χ g) (Ioo (-r') r') v := by
  have hP : Plate (id : ℂ → ℂ) (fun _ => 0) := plate_id
  obtain ⟨G, δ, n, hδ, hδr, hG, hGl, hGd, hGF, key⟩ := wall_core hP hρ hc hd hi (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hm hz, rfl⟩)
    (fun x hx => by rintro ⟨z, hz, e⟩; have h1 : 0 < z.im := hz; rw [show z = Ξ x from e, hre x hx] at h1; exact lt_irrefl _ h1) hα
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hne : (𝓝[halfDisk δ] ((0 : ℝ) : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_closure h0δ)
  have hn : (n : ℝ) * (2 * π) = 0 := by
    have h1 := hl.mono_left (nhdsWithin_mono _ (half_mono hδr))
    have h2 : Tendsto α (𝓝[halfDisk δ] ((0 : ℝ) : ℂ)) (𝓝 (0 + (0 + n * (2 * π)))) :=
      (((arg_lim hδ hG hGd).add_const (n * (2 * π))).const_add 0).congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (key z hz).symm)
    have := tendsto_nhds_unique h1 h2
    linarith
  obtain ⟨Φ, r₀, ρ₀, hr₀, -, gg⟩ := N59_2Fin.exists_germ hδ hG hGl hGd
  have hG0 : G ((0 : ℝ) : ℂ) = Ξ (0 : ℝ) := hGF _ (mem_base h0δ)
  rw [← hG0] at h0
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 hJ _ h0
  rw [Real.ball_eq_Ioo] at hball
  have hbv : boundaryValue (coordField hWin id (fun _ => 0) χ g) J v := by rw [plate_field]; exact hv
  obtain ⟨r', hr', hv'⟩ := germ_read hP hbv hr₀ gg hε₀ hball hδ n (F' := Ξ) (L' := α) (fun z hz => (hGF z (half_base hz)).symm) key
  rw [hn, mul_zero, sub_zero] at hv'
  exact ⟨r', ⟨hr'.1, hr'.2.trans hδr⟩, hv'⟩

end IGBlueprint.Lib.N66_1Fin
