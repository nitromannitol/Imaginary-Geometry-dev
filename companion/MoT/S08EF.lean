import MoT.S08ED
import MoT.S08EB
import MoT.S08EC

/-!
# Piece 8e, part F: limits of the chart on the walls and at the ends; the force

`Chart`: the chart `F` of the component in the current disk. `low_circle`, `low_tip` (and `up_`): the limits on the walls. `neg`: the closing
end is the point of the future arc at the closing time. `pos_eq`: the opening end is the force.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real NNReal

namespace MoT.S08E
open Anc7 Anc8 S08C S08D
open IGBlueprint.Lib.N29_6Fin (Bank Long face off exists_bank)

theorem Runs.exists_eq {x : ℝ → ℝ} {s s' : ℝ} (h : Runs x s s') (X : ℝ) : ∃ t ∈ Ioo s s', x t = X :=
  (h.onto ▸ mem_univ X : X ∈ x '' Ioo s s')

theorem Runs.atBot {x : ℝ → ℝ} {s s' : ℝ} (h : Runs x s s') : Tendsto x (𝓝[<] s') atBot := by
  refine tendsto_atBot.2 fun M => ?_
  obtain ⟨t, ht, rfl⟩ := Runs.exists_eq h M
  filter_upwards [Ioo_mem_nhdsLT ht.2] with τ hτ
  exact (h.anti ht ⟨ht.1.trans hτ.1, hτ.2⟩ hτ.1).le

/-- Boundary values converge to the value at the end `-∞`. -/
theorem iter_neg {F : ℂ → ℂ} {ζ : ℂ} (h : Tendsto F endNeg (𝓝 ζ)) {𝓛 : Filter ℝ} {X : ℝ → ℝ} (hX : Tendsto X 𝓛 atBot) {b : ℝ → ℂ}
    {y : ℝ} (hy : y = 0 ∨ y = π) (hb : ∀ᶠ τ in 𝓛, Tendsto F (edge (X τ) y) (𝓝 (b τ))) : Tendsto b 𝓛 (𝓝 ζ) := by
  refine (closed_nhds_basis ζ).tendsto_right_iff.2 fun N hN => ?_
  obtain ⟨M, hM⟩ := mem_endNeg.1 (h hN.1)
  filter_upwards [hb, hX.eventually_lt_atBot M] with τ h1 h2
  have := neBot_edge (X τ) hy
  refine hN.2.mem_of_tendsto h1 ?_
  have h3 : {z : ℂ | z.re < M} ∈ 𝓝 (((X τ : ℝ) : ℂ) + (y : ℝ) * Complex.I) :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simpa using h2)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h3, S_mem_edge _ _] with z a1 a2
  exact hM ⟨le_of_lt a1, a2⟩

/-- The chart of the component in the current disk. -/
structure Chart (a : PlaneRay) (Ψ : ℂ → ℂ) (v : ℝ) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F S
  inj : InjOn F S
  maps : MapsTo F S D
  val : ∀ z ∈ S, a.inv v (pt (F z)) = pt (E Ψ z)

/-- Every point of the circle is a point of a bank. -/
theorem exists_bank_point {e : PlaneRay} {t : ℝ} (hX : e.X t ∈ Ioo 0 (2 * π)) {P : ℂ} (hP : P ∈ IGBlueprint.circle) :
    ∃ s, ∃ x ∈ Icc (0 : ℝ) 1, P = cis (off e t s x - e.U t) := by
  obtain ⟨α, hα, he⟩ := N28_1Fin.exists_angle (-e.U t) hP
  have hcis : ∀ (s : Side) (x : ℝ), off e t s x = α + e.U t → P = cis (off e t s x - e.U t) := fun s x h => by
    rw [h, add_sub_cancel_right, he]
  rcases le_total (2 * π - e.X t) (α + e.U t) with h | h
  · refine ⟨.left, (α + e.U t - (2 * π - e.X t)) / e.X t, ⟨div_nonneg (by linarith) hX.1.le,
      (div_le_one hX.1).2 (by linarith [hα.2])⟩, hcis _ _ ?_⟩
    simp only [off, Side.select, ite_true, sub_zero]
    rw [div_mul_cancel₀ _ hX.1.ne']; ring
  · have h2 : 0 < 2 * π - e.X t := by linarith [hX.2]
    refine ⟨.right, (2 * π - e.X t - (α + e.U t)) / (2 * π - e.X t), ⟨div_nonneg (by linarith) h2.le,
      (div_le_one h2).2 (by linarith [hα.1])⟩, hcis _ _ ?_⟩
    simp only [off, Side.select, reduceCtorEq, ite_false]
    field_simp; ring

theorem cis_off_zero (e : PlaneRay) (t : ℝ) (s : Side) : cis (off e t s 0 - e.U t) = cis (e.v t) := by
  rw [show off e t s 0 - e.U t = -e.U t + (-e.X t) + 2 * π * (1 : ℤ) by unfold off; push_cast; ring, N28_1Fin.cis_add_turn,
    N29_6Fin.cis_add, ← N29_6Fin.cis_w, ← N29_6Fin.cis_add]
  rfl

/-! ### The half-plane coordinate -/

/-- The half-plane as a strip, inverse to `toH`. -/
def ofH (w : ℂ) : ℂ := π * Complex.I - Complex.log w

theorem ofH_re (w : ℂ) : (ofH w).re = -Real.log ‖w‖ := by
  rw [ofH, Complex.sub_re, Complex.log_re]; simp
theorem ofH_im (w : ℂ) : (ofH w).im = π - w.arg := by
  rw [ofH, Complex.sub_im, Complex.log_im]; simp

theorem ofH_mem {w : ℂ} (hw : w ∈ QuantumZipper.H) : ofH w ∈ S := by
  have h0 : 0 < w.im := hw
  have h1 : 0 < w.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h0.le) fun h => by
    have := (Complex.arg_eq_zero_iff.1 h.symm).2; exact h0.ne' this
  have h2 : w.arg < π := lt_of_le_of_ne (Complex.arg_le_pi w) fun h => h0.ne' (Complex.arg_eq_pi_iff.1 h).2
  rw [mem_S, ofH_im]; constructor <;> linarith

theorem toH_ofH {w : ℂ} (hw : w ≠ 0) : toH (ofH w) = w := by
  rw [toH, ofH, neg_sub, Complex.exp_sub, Complex.exp_log hw, Complex.exp_pi_mul_I]; ring

theorem ofH_toH {z : ℂ} (hz : z ∈ S) : ofH (toH z) = z := by
  have h0 := toH_mem hz
  exact toH_injOn (ofH_mem h0) hz (toH_ofH fun h => by rw [h] at h0; exact lt_irrefl _ (show (0 : ℝ) < 0 from h0))

theorem ofH_diff : DifferentiableOn ℂ ofH QuantumZipper.H := fun w hw =>
  ((differentiableAt_const _).sub (Complex.differentiableAt_log (Or.inr (ne_of_gt (show 0 < w.im from hw))))).differentiableWithinAt

theorem ofH_inj : InjOn ofH QuantumZipper.H := fun w hw w' hw' h => by
  have h0 : ∀ {u : ℂ}, u ∈ QuantumZipper.H → u ≠ 0 := fun hu h => by rw [h] at hu; exact lt_irrefl _ (show (0 : ℝ) < 0 from hu)
  rw [← toH_ofH (h0 hw), h, toH_ofH (h0 hw')]

theorem H_event (x : ℂ) : ∀ᶠ w in 𝓝[QuantumZipper.H] x, w ∈ QuantumZipper.H := self_mem_nhdsWithin

theorem tendsto_ofH_pos {x : ℝ} (hx : 0 < x) : Tendsto ofH (𝓝[QuantumZipper.H] (x : ℂ)) (edge (-Real.log x) π) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, (H_event _).mono fun w hw => ofH_mem hw⟩
  have h1 : ContinuousAt ofH (x : ℂ) := continuousAt_const.sub (Complex.differentiableAt_log (Or.inl (by simpa using hx))).continuousAt
  have h2 : ofH (x : ℂ) = ((-Real.log x : ℝ) : ℂ) + (π : ℝ) * Complex.I := by
    rw [ofH, ← Complex.ofReal_log hx.le]; push_cast; ring
  rw [← h2]; exact h1.tendsto.mono_left nhdsWithin_le_nhds

theorem tendsto_ofH_neg {x : ℝ} (hx : x < 0) : Tendsto ofH (𝓝[QuantumZipper.H] (x : ℂ)) (edge (-Real.log (-x)) 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, (H_event _).mono fun w hw => ofH_mem hw⟩
  have h1 := Complex.continuousWithinAt_log_of_re_neg_of_im_zero (z := (x : ℂ)) (by simpa using hx) (by simp)
  have h2 : ofH (x : ℂ) = ((-Real.log (-x) : ℝ) : ℂ) + (0 : ℝ) * Complex.I := by
    refine Complex.ext ?_ ?_
    · rw [ofH_re]; simp [abs_of_neg hx]
    · rw [ofH_im, Complex.arg_ofReal_of_neg hx]; simp
  rw [← h2]
  refine (tendsto_const_nhds.sub h1.tendsto).mono_left (nhdsWithin_mono _ fun w hw => ?_)
  exact le_of_lt (show 0 < w.im from hw)

theorem tendsto_ofH_zero : Tendsto ofH (𝓝[QuantumZipper.H] (0 : ℂ)) endPos := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ((H_event _).mono fun w hw => ofH_mem hw)⟩
  have h1 : Tendsto (fun w : ℂ => ‖w‖) (𝓝[QuantumZipper.H] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, (H_event _).mono fun w hw => norm_pos_iff.2 fun h => ?_⟩
    · simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    · rw [h] at hw; exact lt_irrefl _ (show (0 : ℝ) < 0 from hw)
  exact (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)).congr fun w => (ofH_re w).symm

instance neBot_H (x : ℝ) : (𝓝[QuantumZipper.H] (x : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]; show 0 ≤ (x : ℂ).im; simp

namespace Chart
variable {a : PlaneRay} {l : ℝ → ℂ} {s₀ u₀ s₁ u₁ : ℝ} {Ψ : ℂ → ℂ} {x₁ x₂ : ℝ → ℝ} {v : ℝ} {F : ℂ → ℂ}
  (B : Chart a Ψ v F) (C : Cut a l s₀ u₀ s₁ u₁ Ψ x₁ x₂ v)
include B C

/-! ### The limits -/

theorem lim_of {𝓛 : Filter ℂ} [𝓛.NeBot] (hl : ConnBasis 𝓛) (hS : S ∈ 𝓛) {p : ℂ} (h : Tendsto (E Ψ) 𝓛 (𝓝 p)) :
    ∃ ζ ∈ closedBall (0 : ℂ) 1, a.inv v (pt ζ) = pt p ∧ Tendsto F 𝓛 (𝓝 ζ) := by
  refine unique_cluster C.ext hl hS B.diff.continuousOn B.maps ?_
  have h1 : Tendsto (fun z => pt (E Ψ z)) 𝓛 (𝓝 (pt p)) := (OnePoint.continuous_coe.tendsto p).comp h
  exact h1.congr' (mem_of_superset hS fun z hz => (B.val z hz).symm)

theorem lim_circle {𝓛 : Filter ℂ} [𝓛.NeBot] (hl : ConnBasis 𝓛) (hS : S ∈ 𝓛) {r : ℝ} (hr : r ≤ v)
    (h : Tendsto (E Ψ) 𝓛 (𝓝 (a.η r))) : ∃ ζ ∈ IGBlueprint.circle, a.inv v (pt ζ) = pt (a.η r) ∧ Tendsto F 𝓛 (𝓝 ζ) := by
  obtain ⟨ζ, h1, h2, h3⟩ := B.lim_of C hl hS h
  refine ⟨ζ, mem_circle_of_value C.ext h1 fun h4 => ?_, h2, h3⟩
  rw [h2] at h4
  exact connectedComponentIn_subset _ _ h4 (mem_image_of_mem _ (N29_6Fin.mem_trace a hr))

theorem lim_tip {𝓛 : Filter ℂ} [𝓛.NeBot] (hl : ConnBasis 𝓛) (hS : S ∈ 𝓛) {τ : ℝ} (hτ : τ ∈ Ioo v (max s₁ u₁))
    (h : Tendsto (E Ψ) 𝓛 (𝓝 (a.η τ))) : Tendsto F 𝓛 (𝓝 ((a.inward v).tip (τ - v).toNNReal)) := by
  obtain ⟨ζ, h1, h2, h3⟩ := B.lim_of C hl hS h
  have h4 : ζ ∈ D := mem_D_of_value C.ext h1 (h2 ▸ C.eta_domain hτ)
  rwa [← inj_D C.ext h4 (C.tip_mem hτ) (h2.trans (C.inv_tip hτ.1.le).symm)]

theorem low_circle {s : ℝ} (hs : s ∈ Ioo s₀ s₁) (h : s ≤ v) :
    ∃ ζ ∈ IGBlueprint.circle, a.inv v (pt ζ) = pt (a.η s) ∧ Tendsto F (edge (x₁ s) 0) (𝓝 ζ) :=
  B.lim_circle C (connBasis_edge _ _) (S_mem_edge _ _) h (C.E_low hs)

theorem up_circle {u : ℝ} (hu : u ∈ Ioo u₀ u₁) (h : u ≤ v) :
    ∃ ζ ∈ IGBlueprint.circle, a.inv v (pt ζ) = pt (a.η u) ∧ Tendsto F (edge (x₂ u) π) (𝓝 ζ) :=
  B.lim_circle C (connBasis_edge _ _) (S_mem_edge _ _) h (C.E_up hu)

theorem low_tip {s : ℝ} (hs : s ∈ Ioo s₀ s₁) (h : v < s) : Tendsto F (edge (x₁ s) 0) (𝓝 ((a.inward v).tip (s - v).toNNReal)) :=
  B.lim_tip C (connBasis_edge _ _) (S_mem_edge _ _) ⟨h, hs.2.trans_le (le_max_left _ _)⟩ (C.E_low hs)

theorem up_tip {u : ℝ} (hu : u ∈ Ioo u₀ u₁) (h : v < u) : Tendsto F (edge (x₂ u) π) (𝓝 ((a.inward v).tip (u - v).toNNReal)) :=
  B.lim_tip C (connBasis_edge _ _) (S_mem_edge _ _) ⟨h, hu.2.trans_le (le_max_right _ _)⟩ (C.E_up hu)

/-- **The closing end.** -/
theorem neg : Tendsto F endNeg (𝓝 ((a.inward v).tip (max s₁ u₁ - v).toNNReal)) := by
  obtain ⟨ζ, -, -, h3⟩ := B.lim_of C connBasis_endNeg S_mem_endNeg C.E_neg
  have hc : Continuous (a.inward v).tip := (N28_1Fin.inward_allGen C.gen v).tip0
  have h4 : Tendsto (fun τ : ℝ => (a.inward v).tip (τ - v).toNNReal) (𝓝[<] (max s₁ u₁))
      (𝓝 ((a.inward v).tip (max s₁ u₁ - v).toNNReal)) :=
    ((hc.comp (continuous_real_toNNReal.comp (continuous_sub_right v))).tendsto _).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ τ in 𝓝[<] (max s₁ u₁), τ ∈ Ioo v (max s₁ u₁) := Ioo_mem_nhdsLT C.mem.2
  have h5 : Tendsto (fun τ : ℝ => (a.inward v).tip (τ - v).toNNReal) (𝓝[<] (max s₁ u₁)) (𝓝 ζ) := by
    rcases le_total s₁ u₁ with h | h
    · have he : max s₁ u₁ = u₁ := max_eq_right h
      rw [he] at hev ⊢
      refine iter_neg h3 (Runs.atBot C.ch.run₂) (Or.inr rfl) (hev.mono fun τ hτ => B.up_tip C ⟨?_, hτ.2⟩ hτ.1)
      exact (le_max_right _ _).trans_lt (C.mem.1.trans hτ.1)
    · have he : max s₁ u₁ = s₁ := max_eq_left h
      rw [he] at hev ⊢
      refine iter_neg h3 (Runs.atBot C.ch.run₁) (Or.inl rfl) (hev.mono fun τ hτ => B.low_tip C ⟨?_, hτ.2⟩ hτ.1)
      exact (le_max_left _ _).trans_lt (C.mem.1.trans hτ.1)
  rwa [tendsto_nhds_unique h4 h5]

omit B in
theorem start_lt : s₀ < v ∧ u₀ < v := ⟨(le_max_left _ _).trans_lt C.mem.1, (le_max_right _ _).trans_lt C.mem.1⟩

/-! ### Beyond the cut -/

omit B in
theorem cut_ge : (v < s₁ → x₁ v ≤ cutCoord x₁ x₂ s₁ u₁ v) ∧ (v < u₁ → x₂ v ≤ cutCoord x₁ x₂ s₁ u₁ v) := by
  unfold cutCoord upTo
  by_cases h1 : v < s₁ <;> by_cases h2 : v < u₁
  · simp only [h1, h2, ite_true, ← EReal.coe_strictMono.monotone.map_max, EReal.toReal_coe]
    exact ⟨fun _ => le_max_left _ _, fun _ => le_max_right _ _⟩
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd C.mem.2 (not_lt.2 (max_le (not_lt.1 h1) (not_lt.1 h2)))

omit B in
theorem beyond_low {X : ℝ} (hX : cutCoord x₁ x₂ s₁ u₁ v < X) : ∃ s ∈ Ioo s₀ s₁, s < v ∧ x₁ s = X := by
  obtain ⟨s, hs, rfl⟩ := Runs.exists_eq C.ch.run₁ X
  refine ⟨s, hs, ?_, rfl⟩
  by_contra! h
  have h1 := (cut_ge C).1 (h.trans_lt hs.2)
  have h2 := C.ch.run₁.anti.antitoneOn ⟨(start_lt C).1, h.trans_lt hs.2⟩ hs h
  linarith

omit B in
theorem beyond_up {X : ℝ} (hX : cutCoord x₁ x₂ s₁ u₁ v < X) : ∃ u ∈ Ioo u₀ u₁, u < v ∧ x₂ u = X := by
  obtain ⟨s, hs, rfl⟩ := Runs.exists_eq C.ch.run₂ X
  refine ⟨s, hs, ?_, rfl⟩
  by_contra! h
  have h1 := (cut_ge C).2 (h.trans_lt hs.2)
  have h2 := C.ch.run₂.anti.antitoneOn ⟨(start_lt C).2, h.trans_lt hs.2⟩ hs h
  linarith

/-- The limit at the opening end is on the circle. -/
theorem pos : ∃ P ∈ IGBlueprint.circle, a.inv v (pt P) = pt (a.η (max s₀ u₀)) ∧ Tendsto F endPos (𝓝 P) := by
  rw [← C.eta_start]
  exact B.lim_circle C connBasis_endPos S_mem_endPos (start_lt C).1.le C.E_pos

/-- The boundary value in the half-plane coordinate. -/
theorem bdry {x : ℝ} (hx : |x| < Real.exp (-cutCoord x₁ x₂ s₁ u₁ v)) :
    ∃ ζ ∈ IGBlueprint.circle, Tendsto (F ∘ ofH) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 ζ) ∧
      ((0 < x ∧ ∃ u ∈ Ioo u₀ u₁, u < v ∧ x₂ u = -Real.log |x| ∧ a.inv v (pt ζ) = pt (a.η u)) ∨
       (x < 0 ∧ ∃ s ∈ Ioo s₀ s₁, s < v ∧ x₁ s = -Real.log |x| ∧ a.inv v (pt ζ) = pt (a.η s)) ∨ x = 0) := by
  have hm : x ≠ 0 → cutCoord x₁ x₂ s₁ u₁ v < -Real.log |x| := fun h0 => by
    have := (Real.log_lt_iff_lt_exp (abs_pos.2 h0)).2 hx; linarith
  rcases lt_trichotomy x 0 with h0 | h0 | h0
  · obtain ⟨s, hs, hsv, he⟩ := beyond_low C (hm h0.ne)
    obtain ⟨ζ, h1, h2, h3⟩ := B.low_circle C hs hsv.le
    refine ⟨ζ, h1, ?_, Or.inr (Or.inl ⟨h0, s, hs, hsv, he, h2⟩)⟩
    rw [he, abs_of_neg h0] at h3
    exact h3.comp (tendsto_ofH_neg h0)
  · obtain ⟨P, h1, -, h3⟩ := B.pos C
    refine ⟨P, h1, ?_, Or.inr (Or.inr h0)⟩
    rw [h0, Complex.ofReal_zero]; exact h3.comp tendsto_ofH_zero
  · obtain ⟨u, hu, huv, he⟩ := beyond_up C (hm h0.ne')
    obtain ⟨ζ, h1, h2, h3⟩ := B.up_circle C hu huv.le
    refine ⟨ζ, h1, ?_, Or.inl ⟨h0, u, hu, huv, he, h2⟩⟩
    rw [he, abs_of_pos h0] at h3
    exact h3.comp (tendsto_ofH_pos h0)

omit C in
theorem K_diff : DifferentiableOn ℂ (F ∘ ofH) QuantumZipper.H := B.diff.comp ofH_diff fun _ hw => ofH_mem hw

omit C in
theorem K_maps : MapsTo (F ∘ ofH) QuantumZipper.H D := fun _ hw => B.maps (ofH_mem hw)

omit C in
theorem K_inj : InjOn (F ∘ ofH) QuantumZipper.H := B.inj.comp ofH_inj fun _ hw => ofH_mem hw

/-- The boundary function. -/
theorem lim_bdry {x : ℝ} (hx : |x| < Real.exp (-cutCoord x₁ x₂ s₁ u₁ v)) :
    limUnder (𝓝[QuantumZipper.H] (x : ℂ)) (F ∘ ofH) ∈ IGBlueprint.circle ∧
      Tendsto (F ∘ ofH) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (limUnder (𝓝[QuantumZipper.H] (x : ℂ)) (F ∘ ofH))) := by
  obtain ⟨ζ, h1, h2, -⟩ := B.bdry C hx
  rw [h2.limUnder_eq]; exact ⟨h1, h2⟩

/-- **Reflection** at each boundary point beyond the cut, the end `+∞` included. -/
theorem refl {p : ℝ} (hp : |p| < Real.exp (-cutCoord x₁ x₂ s₁ u₁ v)) :
    ∃ g ε, ε ≤ Real.exp (-cutCoord x₁ x₂ s₁ u₁ v) - |p| ∧
      Refl (F ∘ ofH) p (fun x => limUnder (𝓝[QuantumZipper.H] (x : ℂ)) (F ∘ ofH)) g ε :=
  exists_refl (sub_pos.2 hp) B.K_diff B.K_maps fun x hx => B.lim_bdry C (by
    have := abs_add_le (x - p) p; rw [sub_add_cancel] at this; linarith)

/-- **The opening end is the force.** -/
theorem pos_eq : Tendsto F endPos (𝓝 (cis (a.v v))) := by
  obtain ⟨P, hP, hPv, hlim⟩ := B.pos C
  suffices h : P = cis (a.v v) by rwa [← h]
  by_contra hne
  have h := C.good
  have hv₀v : max s₀ u₀ < v := C.mem.1
  have hX : a.X v ∈ Ioo 0 (2 * π) := N29_6Fin.fresh_X h fun u hu => C.fresh C.mem hu
  obtain ⟨sd, x, hx, hPx⟩ := exists_bank_point hX hP
  have hface : ∀ y, a.inv v (pt (cis (off a v sd y - a.U v))) = face a v sd y := fun y => rfl
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h0 => hne (by rw [hPx, ← h0, cis_off_zero])
  have hx1 : x < 1 := lt_of_le_of_ne hx.2 fun h1 => by
    have h2 := N29_6Fin.face_one h.gen v sd
    rw [← h1, ← hface, ← hPx, hPv] at h2
    exact C.fresh C.mem hv₀v (OnePoint.coe_injective h2)
  obtain ⟨T, hB⟩ := exists_bank h (N29_6Fin.long_of_mem hX sd)
  have hTx : a.η (T x) = a.η (max s₀ u₀) := by
    have h2 := hB.val x ⟨hx0, hx1⟩
    rw [← hface, ← hPx, hPv] at h2
    exact (OnePoint.coe_injective h2).symm
  have hTx' : T x = max s₀ u₀ := by
    rcases lt_trichotomy (T x) (max s₀ u₀) with h2 | h2 | h2
    · exact absurd hTx.symm (hB.last x ⟨hx0, hx1⟩ _ h2 hv₀v.le)
    · exact h2
    · exact absurd hTx.symm (C.fresh ⟨h2, (hB.le x ⟨hx0, hx1⟩).trans_lt C.mem.2⟩ h2)
  -- the earlier visit
  have hlast := pair_last C.ln C.cont C.exp C.cons.first
  simp only at hlast
  rw [max_comm, min_comm] at hlast
  have hb₀ := hlast.1
  have hloop : ∀ y ∈ Ioo (0 : ℝ) 1, min s₀ u₀ ≤ T y := fun y hy => N29_6Fin.after_loop h hv₀v.le hb₀.1 hb₀.2 hB hy
  have m1 : x / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have m2 : 3 * x / 4 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set t₁ := T (3 * x / 4) with ht₁
  have hbt : min s₀ u₀ < t₁ := (hloop _ m1).trans_lt (hB.mono m1 m2 (by linarith))
  -- small coordinates near the end
  set m := cutCoord x₁ x₂ s₁ u₁ v with hm
  obtain ⟨g, ε, hεm, R⟩ := B.refl C (p := 0) (by simpa using Real.exp_pos _)
  rw [abs_zero, sub_zero] at hεm
  set δ := min ε (min (Real.exp (-x₁ t₁)) (Real.exp (-x₂ t₁))) with hδ
  have hδ0 : 0 < δ := lt_min R.pos (lt_min (Real.exp_pos _) (Real.exp_pos _))
  obtain ⟨ρ, hρ, hcov⟩ := R.cover_circle hδ0 (min_le_left _ _)
  have hb0 : limUnder (𝓝[QuantumZipper.H] ((0 : ℝ) : ℂ)) (F ∘ ofH) = P := by
    refine Tendsto.limUnder_eq ?_
    rw [Complex.ofReal_zero]; exact hlim.comp tendsto_ofH_zero
  -- a point of the bank just before
  have hc : Continuous fun y => cis (off a v sd y - a.U v) := by unfold off cis; fun_prop
  have hnear : ∀ᶠ y in 𝓝[<] x, cis (off a v sd y - a.U v) ∈ ball P ρ := by
    have h1 : cis (off a v sd x - a.U v) ∈ ball P ρ := by rw [← hPx]; exact mem_ball_self hρ
    exact nhdsWithin_le_nhds (hc.continuousAt.eventually (isOpen_ball.mem_nhds h1))
  obtain ⟨y, hyb, hy⟩ := (hnear.and (Ioo_mem_nhdsLT (show 3 * x / 4 < x by linarith))).exists
  have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], hy.2.trans hx1⟩
  have a1 : t₁ < T y := hB.mono m2 hyI hy.1
  have a2 : T y < max s₀ u₀ := hTx' ▸ hB.mono hyI ⟨hx0, hx1⟩ hy.2
  obtain ⟨r, hr, hre⟩ := hcov _ (by rw [hb0]; exact hyb) (mem_sphere_zero_iff_norm.2 (ArcNonconstancy.norm_cis _))
  rw [sub_zero] at hr
  have hrm : |r| < Real.exp (-m) := hr.trans_le ((min_le_left _ _).trans hεm)
  obtain ⟨ζ, -, h2, h3⟩ := B.bdry C hrm
  have hζ : ζ = cis (off a v sd y - a.U v) := by rw [← hre]; exact h2.limUnder_eq.symm
  have hval : a.inv v (pt ζ) = pt (a.η (T y)) := by rw [hζ, hface]; exact hB.val y hyI
  -- the common end of both cases
  have fin : ∀ {q q₀ q₁ : ℝ} {X : ℝ → ℝ}, Runs X q₀ q₁ → q ∈ Ioo q₀ q₁ → q < v → (q₀ = min s₀ u₀ ∨ q₀ = max s₀ u₀) →
      X t₁ < X q → a.inv v (pt ζ) = pt (a.η q) → False := by
    intro q q₀ q₁ X hR hq hqv hq₀ hXq he
    have e1 : a.η q = a.η (T y) := OnePoint.coe_injective (he.symm.trans hval)
    have e2 : q ≤ T y := by
      by_contra! h4; exact hB.last y hyI q h4 hqv.le e1
    have e3 : q₀ = min s₀ u₀ := hq₀.resolve_right fun h4 => by
      rw [h4] at hq; linarith [hq.1]
    have e4 : q < t₁ := by
      by_contra! h4
      have h5 := hR.anti.antitoneOn ⟨e3 ▸ hbt, h4.trans_lt hq.2⟩ hq h4
      linarith
    have e5 := N29_6Fin.injOn_loop h hlast ⟨(e3 ▸ hq.1).le, e2.trans_lt a2⟩ ⟨(hbt.trans a1).le, a2⟩ e1
    linarith
  have hlogr : ∀ {c : ℝ}, r ≠ 0 → |r| < Real.exp (-c) → c < -Real.log |r| := fun {c} h0 h1 => by
    have := (Real.log_lt_iff_lt_exp (abs_pos.2 h0)).2 h1; linarith
  rcases h3 with ⟨h0, u, hu, huv, he, he'⟩ | ⟨h0, s, hs, hsv, he, he'⟩ | h0
  · refine fin C.ch.run₂ hu huv ?_ ?_ he'
    · rcases le_total s₀ u₀ with h4 | h4
      · exact Or.inr (max_eq_right h4).symm
      · exact Or.inl (min_eq_right h4).symm
    · rw [he]; exact hlogr h0.ne' (hr.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  · refine fin C.ch.run₁ hs hsv ?_ ?_ he'
    · rcases le_total s₀ u₀ with h4 | h4
      · exact Or.inl (min_eq_left h4).symm
      · exact Or.inr (max_eq_left h4).symm
    · rw [he]; exact hlogr h0.ne (hr.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  · have h4 : ζ = P := by rw [hζ, ← hre, h0]; exact hb0
    rw [h4, hPv] at hval
    exact hB.last y hyI _ a2 hv₀v.le (OnePoint.coe_injective hval)

end Chart

end MoT.S08E
