import MoT.S08BB
import MoT.S08BD

/-!
# Piece 8b, part E: reflection at a real point, and the limits of the moving strip

`exists_reflH`: a map of the half-plane into the half-plane with real limits near a real point extends to a conformal map there.
`Cut`: a strip chart and a time `v` of the excursion; the limits of `F = strip a ψ x v` at the sides and the ends of the strip.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Topology Metric Bornology IGBlueprint IGBlueprint.Lib
open QuantumZipper (Hbar fwdMap fwdMapInv fwdHull)
open scoped NNReal Real

namespace MoT.S08B
open Anc8 S08A S08E

/-- The conformal extension `G` of `K` to the disk of radius `ε` around the real point `p`. -/
structure ReflH (K : ℂ → ℂ) (p : ℝ) (b : ℝ → ℝ) (G : ℂ → ℂ) (ε : ℝ) : Prop where
  pos : 0 < ε
  diff : DifferentiableOn ℂ G (ball (p : ℂ) ε)
  inj : InjOn G (ball (p : ℂ) ε)
  upper : ∀ w ∈ ball (p : ℂ) ε, 0 < w.im → G w = K w
  real : ∀ x : ℝ, (x : ℂ) ∈ ball (p : ℂ) ε → G x = b x
  axis : ∀ w ∈ ball (p : ℂ) ε, w.im = 0 → (G w).im = 0
  above : ∀ w ∈ ball (p : ℂ) ε, 0 < (G w).im → 0 < w.im

theorem exists_reflH {K : ℂ → ℂ} {p r : ℝ} {b : ℝ → ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ K QuantumZipper.H)
    (hK : MapsTo K QuantumZipper.H QuantumZipper.H)
    (hb : ∀ x : ℝ, |x - p| < r → Tendsto K (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (b x : ℂ))) :
    ∃ G ε, ε ≤ r ∧ ReflH K p b G ε := by
  set H := QuantumZipper.H with hH
  have hcl : closure H = Hbar := InteractingSLE.closure_H
  have hreal : ∀ {z : ℂ}, z ∈ ball (p : ℂ) r → z.im = 0 → z = (z.re : ℂ) ∧ |z.re - p| < r := by
    intro z hz h0
    refine ⟨Complex.ext (by simp) (by simp [h0]), ?_⟩
    have h1 := (Complex.abs_re_le_norm (z - p)).trans_lt (by rwa [← dist_eq_norm])
    simpa using h1
  set K' := extendFrom H K with hK'
  have hKH : ∀ z ∈ H, K' z = K z := fun z hz => extendFrom_eq (subset_closure hz) ((hd.continuousOn z hz).tendsto)
  have hKx : ∀ x : ℝ, |x - p| < r → K' x = b x := fun x hx =>
    extendFrom_eq (by rw [hcl]; show 0 ≤ (x : ℂ).im; simp) (hb x hx)
  have hcont : ContinuousOn K' (Hbar ∩ ball (p : ℂ) r) := by
    refine continuousOn_extendFrom (by rw [hcl]; exact inter_subset_left) fun z hz => ?_
    rcases (show 0 ≤ z.im from hz.1).eq_or_lt with h0 | h0
    · obtain ⟨h1, h2⟩ := hreal hz.2 h0.symm
      rw [h1]; exact ⟨_, hb _ h2⟩
    · exact ⟨_, (hd.continuousOn z h0).tendsto⟩
  have hr0 : ∀ z ∈ ball (p : ℂ) r, z.im = 0 → (K' z).im = 0 := fun z hz h0 => by
    obtain ⟨h1, h2⟩ := hreal hz h0
    rw [h1, hKx _ h2]; simp
  have hp0 : ∀ z ∈ H ∩ ball (p : ℂ) r, 0 < (K' z).im := fun z hz => by rw [hKH z hz.1]; exact hK hz.1
  obtain ⟨G, hG, hGL, hsym, -, hder⟩ := QuantumZipper.FieldLawler.fl3Refl_real_pos hr
    ((hd.mono inter_subset_left).congr fun z hz => hKH z hz.1) hcont hr0 hp0
  have hpB : (p : ℂ) ∈ ball (p : ℂ) r := mem_ball_self hr
  obtain ⟨A, hA, hAi⟩ : ∃ A ∈ 𝓝 (p : ℂ), InjOn G A := by
    have h1 := (hG.analyticAt (isOpen_ball.mem_nhds hpB)).hasStrictDerivAt.hasStrictFDerivAt_equiv hder
    exact ⟨_, (h1.toOpenPartialHomeomorph G).open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source,
      (h1.toOpenPartialHomeomorph G).injOn⟩
  obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
  have e1 : ball (p : ℂ) (min ε r) ⊆ ball (p : ℂ) r := ball_subset_ball (min_le_right _ _)
  have e2 : ball (p : ℂ) (min ε r) ⊆ A := (ball_subset_ball (min_le_left _ _)).trans hεA
  have e3 : ∀ w ∈ ball (p : ℂ) r, w.im = 0 → (G w).im = 0 := fun w hw h0 => by rw [hGL ⟨h0.ge, hw⟩]; exact hr0 w hw h0
  refine ⟨G, min ε r, min_le_right _ _, lt_min hε hr, hG.mono e1, hAi.mono e2, fun w hw h0 => ?_, fun x hx => ?_, fun w hw h0 => e3 w (e1 hw) h0,
    fun w hw h1 => ?_⟩
  · exact (hGL ⟨le_of_lt h0, e1 hw⟩).trans (hKH w h0)
  · have h2 := (hreal (e1 hx) (Complex.ofReal_im x)).2
    rw [Complex.ofReal_re] at h2
    exact (hGL ⟨by show 0 ≤ (x : ℂ).im; simp, e1 hx⟩).trans (hKx x h2)
  · by_contra! h2
    rcases h2.eq_or_lt with h3 | h3
    · exact h1.ne' (e3 w (e1 hw) h3)
    · have h4 : (starRingEnd ℂ) w ∈ ball (p : ℂ) r := QuantumZipper.CA.conj_mem_ball_ofReal (e1 hw)
      have h5 : (starRingEnd ℂ) w ∈ H := by show 0 < ((starRingEnd ℂ) w).im; simpa using h3
      have h6 := hp0 _ ⟨h5, h4⟩
      have h7 : (starRingEnd ℂ) w ∈ Hbar := le_of_lt (show 0 < ((starRingEnd ℂ) w).im from h5)
      rw [← hGL ⟨h7, h4⟩, hsym w (e1 hw)] at h6
      simp at h6; linarith

/-- Boundary values converge to the value at the end `+∞`. -/
theorem iter_pos {F : ℂ → ℂ} {ζ : ℂ} (h : Tendsto F endPos (𝓝 ζ)) {b : ℝ → ℂ} (hb : ∀ r, Tendsto F (edge r π) (𝓝 (b r))) :
    Tendsto b atTop (𝓝 ζ) := by
  refine (closed_nhds_basis ζ).tendsto_right_iff.2 fun N hN => ?_
  obtain ⟨M, hM⟩ := mem_endPos.1 (h hN.1)
  filter_upwards [eventually_gt_atTop M] with r h2
  refine hN.2.mem_of_tendsto (hb r) ?_
  have h3 : {z : ℂ | M < z.re} ∈ 𝓝 ((r : ℂ) + (π : ℝ) * Complex.I) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using h2)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h3, S_mem_edge _ _] with z a1 a2
  exact hM ⟨le_of_lt a1, a2⟩

/-- A strip chart of an excursion and a time inside the excursion. -/
structure Cut (a : Stage) {T : ℝ≥0} (g : ArcGap a T) (ψ : ℂ → ℂ) (x y : ℝ → ℝ) (v : ℝ≥0) : Prop where
  ch : Chord a
  arc : ArcChart g ψ x y
  mem : v ∈ Ioo g.1.1 g.1.2

namespace Cut
variable {a : Stage} {T : ℝ≥0} {g : ArcGap a T} {ψ : ℂ → ℂ} {x y : ℝ → ℝ} {v : ℝ≥0} (C : Cut a g ψ x y v)
include C

theorem bij : BijOn ψ S g.inside := chart_bij C.ch g C.arc

/-- The component is in the domain of the centered map. -/
theorem out {z : ℂ} (hz : z ∈ S) : ψ (z + x v) ∈ QuantumZipper.H \ fwdHull a.realDriver v :=
  inside_out C.ch g C.mem.2 (C.bij.mapsTo (add_mem_S _ hz))

theorem diff : DifferentiableOn ℂ (strip a ψ x v) S :=
  (QuantumZipper.FwdHolo.differentiableOn_fwdMap (cW C.ch) v.coe_nonneg).comp
    (C.arc.conf.diff.comp (by fun_prop) fun z hz => add_mem_S _ hz) fun z hz => C.out hz

theorem inj : InjOn (strip a ψ x v) S := fun _ hz _ hw e =>
  add_right_cancel (C.arc.conf.inj (add_mem_S _ hz) (add_mem_S _ hw)
    (QuantumZipper.FwdHolo.injOn_fwdMap (cW C.ch) v.coe_nonneg (C.out hz) (C.out hw) e))

theorem maps : MapsTo (strip a ψ x v) S QuantumZipper.H := fun _ hz => centered_mem C.ch (C.out hz)

theorem cont' : ContinuousOn (fun z => ψ (z + x v)) S :=
  C.arc.conf.diff.continuousOn.comp (by fun_prop) fun _ hz => add_mem_S _ hz

theorem chart_H {l : Filter ℂ} (hl : S ∈ l) {c : ℂ} (hc : Tendsto (fun z => ψ (z + x v)) l (𝓝 c)) :
    Tendsto (fun z => ψ (z + x v)) l (𝓝[QuantumZipper.H] c) :=
  tendsto_nhdsWithin_iff.2 ⟨hc, mem_of_superset hl fun z hz => (C.out hz).1⟩

theorem psi_low {t : ℝ≥0} (ht : t ∈ Ioo g.1.1 g.1.2) : Tendsto (fun z => ψ (z + x v)) (edge (x t - x v) 0) (𝓝 (a.η t)) :=
  (C.arc.low t ht).comp (by simpa using tendsto_add_edge (x t - x v) 0 (x v))

theorem psi_up (r : ℝ) : Tendsto (fun z => ψ (z + x v)) (edge r π) (𝓝 (y (r + x v) : ℂ)) :=
  (C.arc.up (r + x v)).comp (tendsto_add_edge r π (x v))

theorem y_mem (r : ℝ) : y r ∈ Ioo g.p g.q := C.arc.onto ▸ mem_range_self r

/-- A point of the arc not yet drawn at the time `v`. -/
theorem low_ahead {t : ℝ≥0} (ht : t ∈ Ioo v g.1.2) : Tendsto (strip a ψ x v) (edge (x t - x v) 0) (𝓝 (ahead a v t)) := by
  have ht' : t ∈ Ioo g.1.1 g.1.2 := ⟨C.mem.1.trans ht.1, ht.2⟩
  exact (centered_at C.ch (eta_out C.ch ht.1 (eta_pos C.ch g ht'))).tendsto.comp (C.psi_low ht')

/-- A point of the arc drawn before the time `v` goes to the real line, off the tip and the force. -/
theorem low_real {t : ℝ≥0} (ht : t ∈ Ioo g.1.1 v) :
    ∃ s : ℝ, s ≠ 0 ∧ s ≠ forceAt a v ∧ Tendsto (strip a ψ x v) (edge (x t - x v) 0) (𝓝 (s : ℂ)) := by
  have ht' : t ∈ Ioo g.1.1 g.1.2 := ⟨ht.1, ht.2.trans C.mem.2⟩
  have hpos := eta_pos C.ch g ht'
  obtain ⟨ζ, hζ, h1, h2⟩ := lim_centered C.ch (v_pos C.ch g C.mem) (connBasis_edge _ _) (S_mem_edge _ _) C.cont' (fun z hz => C.out hz) (C.psi_low ht')
  have h3 : ζ.im = 0 := by
    by_contra hne
    have h4 := (back_mem C.ch (v := v) (z := ζ) (lt_of_le_of_ne hζ (Ne.symm hne))).1.2
    rw [h1, hull_eq C.ch] at h4
    exact h4 ⟨hpos, Or.inl (subset_closure ⟨t, ⟨bot_le, ht.2.le⟩, rfl⟩)⟩
  have h5 : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simp [h3])
  refine ⟨ζ.re, fun h6 => ?_, fun h6 => ?_, h5 ▸ h2⟩
  · rw [h5, h6, Complex.ofReal_zero, back_zero C.ch] at h1
    exact ht.2.ne' (C.ch.inj h1)
  · rw [h5, h6, back_force C.ch g C.mem] at h1
    rw [← h1, Complex.ofReal_im] at hpos
    exact lt_irrefl _ hpos

theorem up_real (r : ℝ) : Tendsto (strip a ψ x v) (edge r π) (𝓝 (flow a v (y (r + x v)) : ℂ)) :=
  (tendsto_real C.ch g C.mem (C.y_mem _).1).comp (C.chart_H (S_mem_edge _ _) (C.psi_up r))

/-- **The opening end is the force.** -/
theorem pos_force : Tendsto (strip a ψ x v) endPos (𝓝 (forceAt a v : ℂ)) := by
  have h0 : Tendsto (fun z => ψ (z + x v)) endPos (𝓝 (g.p : ℂ)) := C.arc.pos.comp (tendsto_add_pos _)
  obtain ⟨ζ, -, -, h2⟩ := lim_centered C.ch (v_pos C.ch g C.mem) connBasis_endPos S_mem_endPos C.cont' (fun z hz => C.out hz) h0
  have h3 : Tendsto (fun r => (flow a v (y (r + x v)) : ℂ)) atTop (𝓝 ζ) := iter_pos h2 C.up_real
  have hy : Tendsto (fun r => y (r + x v)) atTop (𝓝[>] g.p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun r => (C.y_mem _).1⟩
    have h4 := iter_pos C.arc.pos C.arc.up
    exact ((Complex.continuous_re.tendsto _).comp h4).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have h5 := (Complex.continuous_ofReal.tendsto _).comp ((tendsto_force C.ch g C.mem).comp hy)
  exact tendsto_nhds_unique h3 h5 ▸ h2

theorem neg_real : Tendsto (strip a ψ x v) endNeg (𝓝 (flow a v g.q : ℂ)) :=
  (tendsto_real C.ch g C.mem (gap_lt g C.ch)).comp (C.chart_H S_mem_endNeg (C.arc.neg.comp (tendsto_add_neg _)))

end Cut
end MoT.S08B
