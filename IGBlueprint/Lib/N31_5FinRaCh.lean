import IGBlueprint.Lib.N31_5FinDefs

/-!
# Node 31.5, step `ReadAll`: the heights from the mean of the field given the past

`Post k U z θ h γ q W m`: the mean `m` in `W` has the bank values, and the field has the boundary value of `m` through each
canonical chart of a rational disc which is a bank chart of `W`. `readable_of_post`: then the ray is readable. This
part is deterministic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fine)
open IGBlueprint.Lib.N27_1Fin (Bank Reads FlatAt BankValue exists_chart)
open IGBlueprint.Lib.N27_3Fin (DiskMap Mb)
open IGBlueprint.Lib.N27_3K2 (Mb_ball Mb_diff Mb_inj)
open IGBlueprint.Lib.N27_5FinHR (Pq Val)
open IGBlueprint.Lib.N30_2Fin (cell cell_subset)
open IGBlueprint.Lib.N24_3Fin (E)

/-! ### Canonical charts -/

theorem Pq_pos (q : ℂ) : 0 < (Pq q).2.1 := one_pos

section Cell

variable {K : Set ℂ} {c w : ℂ} {ρ β : ℝ} {f : ℂ → ℂ}

theorem CellChart.diff (h : CellChart K c ρ w β f) : DifferentiableOn ℂ f H := by
  obtain ⟨F, φ, hF, -, -, -, he⟩ := h
  exact (hF.dF.comp (Mb_diff (Pq_pos _)) fun u hu => Mb_ball (Pq_pos _) hu).congr he

theorem CellChart.inj (h : CellChart K c ρ w β f) : InjOn f H := by
  obtain ⟨F, φ, hF, -, -, -, he⟩ := h
  refine InjOn.congr (fun u hu v hv h => ?_) he.symm
  refine Mb_inj (Pq_pos (E β)) hu hv ?_
  rw [← hF.l _ (Mb_ball (Pq_pos _) hu), ← hF.l _ (Mb_ball (Pq_pos _) hv)]
  exact congrArg φ h

theorem CellChart.maps (h : CellChart K c ρ w β f) : MapsTo f H (cell c ρ w K) := by
  obtain ⟨F, φ, hF, -, -, -, he⟩ := h
  exact MapsTo.congr (fun u hu => hF.mF (Mb_ball (Pq_pos _) hu)) he.symm

theorem CellChart.maps_ball (h : CellChart K c ρ w β f) : MapsTo f H (ball c ρ \ K) := fun _ hu =>
  cell_subset _ _ _ _ (h.maps hu)

end Cell

/-! ### A flat change of the chart -/

section Flat

variable {G : ℂ → ℂ} {δ r x : ℝ}

theorem half_nhds {t : ℝ} (ht : t ∈ Ioo (-δ) δ) : (t : ℂ) ∈ ball (0 : ℂ) δ := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 ht

/-- A flat map sends the upper side of a real point to the upper side of a real point. -/
theorem flat_tendsto (hG : FlatAt G 0 δ) (hm : MapsTo G (ball 0 δ) (ball 0 r)) {t : ℝ} (ht : t ∈ Ioo (-δ) δ) :
    ∃ t' ∈ Ioo (-r) r, Tendsto G (𝓝[halfDisk δ] (t : ℂ)) (𝓝[halfDisk r] (t' : ℂ)) := by
  have h0 := half_nhds ht
  have h0' : (t : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ := by rw [Complex.ofReal_zero]; exact h0
  have h1 : G t = ((G t).re : ℂ) := Complex.ext (by simp) (by simpa using hG.real _ h0' (by simp))
  have h2 := mem_ball_zero_iff.1 (hm h0)
  rw [h1, Complex.norm_real, Real.norm_eq_abs] at h2
  refine ⟨(G t).re, abs_lt.1 h2, ?_⟩
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · rw [← h1]
    have h3 : ContinuousAt G t := hG.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds h0')
    exact h3.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact ⟨hG.up u (by rw [Complex.ofReal_zero]; exact hu.2) hu.1, hm hu.2⟩

/-- The argument of the derivative of a flat map vanishes at the real points. -/
theorem flat_arg (hG : FlatAt G 0 δ) {t : ℝ} (ht : t ∈ Ioo (-δ) δ) :
    Tendsto (fun u => (deriv G u).arg) (𝓝[halfDisk δ] (t : ℂ)) (𝓝 0) := by
  have h0' : (t : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ := by rw [Complex.ofReal_zero]; exact half_nhds ht
  obtain ⟨h1, h2⟩ := hG.pos t h0'
  have h3 : ContinuousAt (deriv G) t :=
    ((hG.diff.deriv isOpen_ball).continuousOn).continuousAt (isOpen_ball.mem_nhds h0')
  have h4 : deriv G t ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (.inl h2)
  have h5 := (Complex.continuousAt_arg h4).tendsto.comp h3.tendsto
  have h6 : (deriv G t).arg = 0 := by rw [Complex.arg_eq_zero_iff]; exact ⟨h2.le, h1⟩
  rw [h6] at h5
  exact h5.mono_left nhdsWithin_le_nhds

end Flat

/-! ### The heights -/

variable {k : ℝ} {U : Window} {z : ℂ} {θ : ℝ} {h : Fld U} {γ : Ray} {q : ℝ}

/-- The field has the boundary values of the mean `m` through the canonical charts. -/
def Post (k : ℝ) (U : Window) (z : ℂ) (θ : ℝ) (h : Fld U) (γ : Ray) (q : ℝ) (W : Window) (m : ℂ → ℝ) : Prop :=
  let a := Passage.ray U z γ k θ
  points W = points U \ a.earlier q ∧
  (∀ e : PlaneRay, N29_7Fin.Fine e → Ray.atClock (around U z) γ q = e.absolute q → BankValue k z θ a W m e q) ∧
  ∀ (c w : ℚ × ℚ) (ρ β : ℚ), ball (rp c) ρ ⊆ points U → z ∉ ball (rp c) ρ →
    ∀ f, CellChart (a.earlier q) (rp c) ρ (rp w) β f → ∀ τ, Lift H f τ → ∀ δ v : ℝ, bankChart (points W) δ f →
      (∀ t ∈ Ioo (-δ) δ, Tendsto (fun u => m (f u) - chi k * τ u) (𝓝[halfDisk δ] (t : ℂ)) (𝓝 v)) →
        Val (coordField hWin f τ (chi k) h) v

/-- **A ray with the values of the mean is readable.** -/
theorem readable_of_post {e : PlaneRay} (he : N29_7Fin.Fine e) (hR : Reads U z γ e q)
    (hc : Ray.atClock (around U z) γ q = e.absolute q) {W : Window} {m : ℂ → ℝ} (hP : Post k U z θ h γ q W m) :
    let a := Passage.ray U z γ k θ
    ∀ s < q, a.isolatedIn (a.I ∩ Iic q) s → ∀ F : Flattening, F.straight a s → ∀ d : Side,
      ∃ (r : ℝ) (φ : ℂ → ℂ) (A : ℂ → ℂ → ℝ) (T : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ ball (a.pos s) ε ⊆ points U ∧
        Bank d e ((Homeomorph.addRight z).trans F.F) (fun v w => F.L (v + z) (w + z)) q s r φ A T ∧
        Heights k z θ h (a.earlier q) d r φ A (ball (a.pos s) ε) := by
  intro a s hsq hs F hF d
  obtain ⟨hW, hbank, hval⟩ := hP
  have hpU : a.pos s ∈ points U := N27_3K13.ray_inside hR.fine (hR.low hsq.le)
  obtain ⟨r, φ, A, T, hB, hbc, hL, hlim, -, -⟩ := exists_chart hR he hsq hs hF hW (hbank e he hc) U.isOpen
    Subset.rfl hpU d
  have hpz : 0 < dist z (a.pos s) := by
    rw [dist_pos, hR.pos he hsq.le]
    intro h0
    exact he.ne s (by simpa using h0.symm)
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 U.isOpen _ hpU
  refine ⟨r, φ, A, T, min ε₁ (dist z (a.pos s)), lt_min hε₁ hpz,
    (ball_subset_ball (min_le_left _ _)).trans hb₁, hB, ?_⟩
  intro c w ρ β hsub f hf G δ x hδ hG hG0 hGm hfG τ hτ hτG
  have hcU : ball (rp c) ρ ⊆ points U := hsub.trans ((ball_subset_ball (min_le_left _ _)).trans hb₁)
  have hzc : z ∉ ball (rp c) ρ := fun h' => by
    have := (mem_ball.1 (hsub h')).trans_le (min_le_right _ _)
    exact lt_irrefl _ this
  have hsubH : halfDisk δ ⊆ H := fun _ hu => hu.1
  refine hval c w ρ β hcU hzc f hf τ hτ δ _ ⟨hδ, hf.diff.mono hsubH, hf.inj.mono hsubH, fun u hu => ?_, ?_⟩ ?_
  · rw [hW]
    have := hf.maps_ball hu.1
    exact ⟨hcU this.1, this.2⟩
  · intro t ht L hL hLc
    obtain ⟨t', ht', hlim'⟩ := flat_tendsto hG hGm ht
    filter_upwards [hlim'.eventually (hbc.2.2.2.2 t' ht' L hL hLc), self_mem_nhdsWithin] with u hu hu'
    rw [hfG u hu']; exact hu
  · intro t ht
    obtain ⟨t', ht', hlim'⟩ := flat_tendsto hG hGm ht
    have h1 := ((hlim t' ht').comp hlim').sub ((flat_arg hG ht).const_mul (chi k))
    have h2 := h1.sub_const (chi k * θ)
    rw [mul_zero, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [Function.comp_apply]
    rw [hfG u hu, hτG u hu]
    ring

end IGBlueprint.Lib.N31_5Fin
