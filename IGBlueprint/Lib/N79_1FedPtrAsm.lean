import IGBlueprint.Lib.N79_1FedRwfTop
import IGBlueprint.Lib.N79_1FedPtrPts

/-!
# `RawFlatS` of node 79.1: the assembly

The proofs of `N79_1FedRwf.line_given`, `door_good`, `fit_move`, `rawFlat_of_parts` with the side of the root. `line_givenS` also says which side the line has for the
sign of the angle; `door_goodS` turns the clause of `LinePartS` into `Door.Side`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedPtr

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedPsd IGBlueprint.Lib.N79_1FedRwd IGBlueprint.Lib.N79_1FedRwf
open IGBlueprint.Lib.N79_1FedPte (RawFlatS)
open IGBlueprint.AnnularCut (halfDisc)

attribute [-instance] curveTopology

/-- The good contacts, for any curve and field, with the side of the root. -/
def FitS (q : ℝ) (V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ) (v θ : ℝ) (d : Door) (L : Curve) (h : HField) (τ : ℝ) : Prop :=
  ∃ n : ℤ, V d.c d.ε ((turn n d).read (chi q) h) = v ∧ ∃ y : ℚ, d.Fine q v y ∧ d.Side id L τ (-θ) y ∧
    ∃ O ∈ 𝓝 (L.run τ), ∀ w ∈ O, w ∈ L.trace ↔ w ∈ (turn n d).trail q v y ((turn n d).read (chi q) h)

/-- **The line of angle 0 given the line of angle `θ`**, from node 5.3. -/
theorem line_givenS {q : ℝ} (hq : flowing q) {b : Steps} (hb : b.valid) (hc : Const b) {x θ : ℝ} (hθ : θ ≠ 0) (r0 : (b.word q x 0).ready) (r1 : (b.word q x θ).ready) :
    ∃ (s : Side) (β : ℝ), -2 < β ∧ 0 < -θ * s.opp.sign ∧ Conditional b.law (ln q b x θ) (fun h => (ln q b x 0 h, N79Transfer.shift q x 0 h)) (ReadsSecond q s (b.word q x 0) β) := by
  have hP := HalfDiscLine.prob_steps hb
  have l0 := legal_of_const hq.1 hb hc r0
  have l1 := legal_of_const hq.1 hb hc r1
  have hχ := N27_3K7.chi_pos hq
  have hlm := N5_3.lam_pos hq.1
  have p0 : PathOf q (b.word q x 0) b.law (N79Transfer.shift q x 0) (ln q b x 0) := N14_1.pathOf_graphPath hq.1 l0.1 (N79Transfer.field_law hq.1 hb x 0 r0).1
  have p1 : PathOf q (b.word q x θ) b.law (N79Transfer.shift q x θ) (ln q b x θ) := N14_1.pathOf_graphPath hq.1 l1.1 (N79Transfer.field_law hq.1 hb x θ r1).1
  have hh : ∀ y, y ∉ (b.word q x 0).marks → y ∉ (b.word q x θ).marks → (b.word q x θ).heights q y = (b.word q x 0).heights q y + θ * chi q := fun y h1 h2 => by
    rw [N5_2Fin.word_heights hq.1 hb _ _ h1, N5_2Fin.word_heights hq.1 hb _ _ h2]; ring
  rcases lt_or_gt_of_ne hθ with h | h
  · have hd : 0 < -(θ * chi q) := by nlinarith
    refine ⟨.left, -(θ * chi q) / lam q - 2, by linarith [div_pos hd hlm], by simp only [Side.opp, Side.sign]; linarith, ?_⟩
    refine (n5_3 b.law hP q (-(θ * chi q)) ⟨hq.1, hq.2.le⟩ hd _ _ l0 l1 (fun y hy => ?_) (fun e => absurd e hq.2.ne) (N79Transfer.shift q x 0) (ln q b x 0) (ln q b x θ) p0 ?_).2
    · rw [hh y (fun h => hy (.inl h)) fun h => hy (.inr h)]; ring
    · have : (fun ω => IGBlueprint.shift (N79Transfer.shift q x 0 ω) (-(-(θ * chi q)))) = N79Transfer.shift q x θ := funext fun ω => by rw [neg_neg, ← shift_angle]
      rw [this]; exact p1
  · have hd : 0 < θ * chi q := mul_pos h hχ
    refine ⟨.right, θ * chi q / lam q - 2, by linarith [div_pos hd hlm], by simp only [Side.opp, Side.sign]; linarith, ?_⟩
    have e : (fun ω => IGBlueprint.shift (N79Transfer.shift q x θ ω) (-(θ * chi q))) = N79Transfer.shift q x 0 := funext fun ω => by rw [shift_angle q x θ, shift_back]
    have := (n5_3 b.law hP q (θ * chi q) ⟨hq.1, hq.2.le⟩ hd _ _ l1 l0 (fun y hy => hh y (fun h => hy (.inr h)) fun h => hy (.inl h)) (fun e => absurd e hq.2.ne)
      (N79Transfer.shift q x θ) (ln q b x θ) (ln q b x 0) p1 (by rw [e]; exact p0)).1
    simpa only [congrFun e] using this

/-- **One door, given the wall line.** -/
theorem door_goodS (g1 : ChartPart) (g2 : BranchPart) (g3 : LinePartS) {q : ℝ} (hq : flowing q) {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} (hV : Reader V)
    {w : Word} (hw : w.legal) {s : Side} {β θ : ℝ} (hθ : 0 < -θ * s.opp.sign) (hβ : -2 < β) {c : Curve} (hc : N4_5I.Good c) {μ : Measure (Curve × HField)} (hμ : ReadsSecond q s w β c μ)
    (ha : ∀ᵐ k ∂μ, Apart k.1 c) {d : Door} {o ρ : ℝ} (hd : d.On (wallOf c o ρ) o ρ) :
    ∀ᵐ k ∂μ, ∀ τ ∈ Ioo (0:ℝ) 1, d.At id k.1 τ → FitS q V (shoreVal q s β) θ d k.1 k.2 τ := by
  obtain ⟨p, hp, Φ, a, hΦ, hreal, hΘ, n, hn⟩ := g1 c hc d o ρ hd
  have hpast : ∀ᵐ k ∂μ, Pasted c k.1 s := by
    by_cases hm : AEMeasurable Prod.fst μ
    · exact ae_of_ae_map hm hμ.1.2.1
    · exact absurd measurable_fst.aemeasurable hm
  by_cases hs : p.side = s
  swap
  · filter_upwards [hpast, ha] with k h1 h2 τ hτ h3
    exact absurd (g2 c k.1 s hc h1 h2 d o ρ hd p hp Φ a hΦ hreal hΘ τ hτ h3).1 hs
  obtain ⟨v, hv, ⟨hm, hlaw⟩, -⟩ := hμ.2.1 p hp hs
  have key := g3 q hq V hV v (word_legal hp hw hβ hv) (shoreVal q p.side β) d.c d.ε Φ a hΦ fun x hx => by
    refine ⟨fun h => ?_, fun h => word_height hv (hreal x hx) h⟩
    have := hreal x hx
    rw [h] at this
    simp [Side.ray] at this
  rw [← hlaw] at key
  filter_upwards [hpast, ha, ae_of_ae_map hm key] with k h1 h2 h3 τ hτ h4
  obtain ⟨-, x₁, hx₁, e1, ⟨σ, hσ, e2⟩, hO⟩ := g2 c k.1 s hc h1 h2 d o ρ hd p hp Φ a hΦ hreal hΘ τ hτ h4
  obtain ⟨h5, h6⟩ := h3
  simp only [hn q k.2] at h5 h6
  obtain ⟨y, hy, hr, hsd, htr, O₁, hO₁, h7⟩ := h6 σ hσ x₁ hx₁ e2
  rw [hs] at h5 hr htr h7
  have h0 : (0:ℝ) < d.ε := by exact_mod_cast hd.pos
  have hx₂ : ‖(x₁ : ℂ) + (d.c : ℝ)‖ < 2 * (d.ε : ℝ) := by rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; linarith
  obtain ⟨O₂, hO₂, h8⟩ := hO O₁ hO₁
  have hW : Φ ⁻¹' O₁ ∈ 𝓝 (x₁ : ℂ) := by
    refine (hΦ.diff.continuousOn.continuousAt ?_).preimage_mem_nhds hO₁
    exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds hx₂
  obtain ⟨O₃, hO₃, h9⟩ := door_near hd hx₁ hW
  have hside : d.Side id k.1 τ (-θ) y := fun ξ hξ e => by
    have hl : ∀ t : ℝ, |t + d.c| < d.ε → (t : ℂ) ∈ d.low := fun t ht => ⟨by simp, by
      show ‖(t : ℂ) + ((d.c : ℝ) : ℂ)‖ < _
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]; linarith⟩
    have h10 : ξ = x₁ := Complex.ofReal_injective (hd.inj (hl ξ hξ) (hl x₁ hx₁) (OnePoint.coe_injective (e.symm.trans e1)))
    have h11 : 0 < p.side.opp.sign * (Φ x₁).re := hreal x₁ (by linarith)
    rw [hs] at h11
    rw [h10]
    have h12 := mul_pos hθ (mul_pos h11 hsd)
    rcases s with _ | _ <;> simp only [Side.opp, Side.sign] at h12 hθ ⊢ <;> nlinarith [sq_nonneg (Φ x₁).re, mul_self_nonneg (Φ x₁).re]
  refine ⟨n, h5, y, ⟨hy, hr⟩, hside, O₂ ∩ O₃, inter_mem hO₂ (e1 ▸ hO₃), fun z hz => (h8 z hz.1).trans ?_⟩
  constructor
  · rintro ⟨ζ, k1, k2, k3, rfl⟩
    obtain ⟨ζ', k4, k5, k6, k7⟩ := (h7 _ k2).1 k3
    obtain rfl := hΦ.inj k1.2 k5 k7
    exact ⟨ζ, k1, k6, rfl⟩
  · rintro ⟨ζ, k1, k2, rfl⟩
    obtain ⟨ζ', ⟨k3, k4⟩, k5⟩ := htr k2
    obtain rfl : ζ' = ζ := OnePoint.coe_injective k5
    have k6 : Φ ζ' ∈ O₁ := h9 ζ' k3 k4 hz.2
    exact ⟨ζ', k1, k6, (h7 _ k6).2 ⟨ζ', k3, k1.2, k2, rfl⟩, rfl⟩

/-- **The good contacts go over.** -/
theorem fit_moveS {q v x θ : ℝ} {V : (c ε : ℚ) → Fld (halfDisc c ε) → ℝ} {d : Door} {K : Set ℂ} {o ρ : ℝ} (hd : d.On K o ρ) {L : Curve} {h : HField} {τ σ : ℝ}
    (hr : (L.map (translate (x : ℂ))).run τ = translate (x : ℂ) (L.run σ)) (H : FitS q V v θ (base d x) L (N79Transfer.shift q x 0 h) σ) :
    FitS q V v θ d (L.map (translate (x : ℂ))) h τ := by
  obtain ⟨n, h1, y, hy, hsd, O, hO, h2⟩ := H
  have e : (turn n (base d x)).read (chi q) (N79Transfer.shift q x 0 h) = (turn n d).read (chi q) h := read_base (on_turn hd n) x q h
  rw [e] at h1 h2
  have hside : d.Side id (L.map (translate (x : ℂ))) τ (-θ) y := fun ξ hξ e => hsd ξ hξ (tr_inj x (hr.symm.trans (e.trans (by
    show pt (d.Θ ξ) = pt (d.Θ ξ - x + x); rw [sub_add_cancel]))))
  refine ⟨n, h1, y, hy, hside, translate (-(x : ℂ)) ⁻¹' O, ?_, fun w hw => ?_⟩
  · refine (N30_2Trace.continuous_translate _).continuousAt.preimage_mem_nhds ?_
    rw [hr]
    have : translate (-(x : ℂ)) (translate (x : ℂ) (L.run σ)) = L.run σ := by
      induction L.run σ using OnePoint.rec with
      | infty => rfl
      | coe z => show pt (z + x + -x) = pt z; rw [add_neg_cancel_right]
    rwa [this]
  · have e1 : translate (x : ℂ) (translate (-(x : ℂ)) w) = w := by
      induction w using OnePoint.rec with
      | infty => rfl
      | coe z => show pt (z + -x + x) = pt z; rw [neg_add_cancel_right]
    rw [N6_3Fin.map_trace_of (tr_cont x)]
    have e2 : w ∈ translate (x : ℂ) '' L.trace ↔ translate (-(x : ℂ)) w ∈ L.trace := by
      conv_lhs => rw [← e1]
      exact (tr_inj x).mem_set_image
    rw [e2, h2 _ hw]
    refine exists_congr fun ζ => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← (tr_inj x).eq_iff, e1]
    refine Eq.congr_right ?_
    show pt (d.Θ ζ - x + x) = _; rw [sub_add_cancel]; rfl

/-- **`RawFlatS` from the five parts.** -/
theorem rawFlatS_of_parts (g1 : ChartPart) (g2 : BranchPart) (g3 : ArcPart) (g4 : LinePartS) (g5 : EventPartS) : RawFlatS := by
  intro q hq V hV b hb hc x θ hθ r0 r1 o ρ hρ D _
  have hP := HalfDiscLine.prob_steps hb
  have s2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have l1 := legal_of_const hq.1 hb hc r1
  have f0 : ∀ h, b.line q x 0 h = (ln q b x 0 h).map (translate (x : ℂ)) := (N79Transfer.field_law hq.1 hb x 0 r0).2
  have f1 : ∀ h, b.line q x θ h = (ln q b x θ h).map (translate (x : ℂ)) := (N79Transfer.field_law hq.1 hb x θ r1).2
  obtain ⟨s, β, hβ, hsθ, K, hG, hR⟩ := line_givenS hq hb hc hθ r0 r1
  have mM := ln_meas hq.1 b x θ
  have mL : Measurable fun h => (ln q b x 0 h, N79Transfer.shift q x 0 h) := (ln_meas hq.1 b x 0).prodMk (N79Transfer.measurable_shift q x 0)
  set g : Curve → ℕ → ℝ := fun c => code (wallOf (c.map (translate (x : ℂ))) o ρ) with hg
  have mg : Measurable g := (code_meas o ρ).comp (N17_2Chart.continuous_mapCurve (tr_cont x)).measurable
  have hX : MeasurableSet {z : (ℕ → ℝ) × (ℕ → ℝ) | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have hC : MeasurableSet {z : Curve × Curve | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  -- the wall line is good
  have hgood : ∀ᵐ c ∂b.law.map (ln q b x θ), N4_5I.Good c := by
    have p1 := N14_1.pathOf_graphPath hq.1 l1.1 (N79Transfer.field_law hq.1 hb x θ r1).1
    have e : b.law.map (ln q b x θ) = chordal q (b.word q x θ) := by
      rw [← N15_6.paired_fst hq.1 l1.1, ← p1.2, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable p1.1]; rfl
    rw [e]; exact N4_5I.C3a q _ ⟨hq.1, hq.2.le⟩ r1 l1
  -- no common arc, with the root at 0
  have hsimp : ∀ᵐ h ∂b.law, Apart (ln q b x 0 h) (ln q b x θ h) ∧ (ln q b x 0 h).Simple := by
    have h1 := ae_of_ae_map (N79Transfer.field_law hq.1 hb x 0 r0).1.1 (((N79Transfer.field_law hq.1 hb x 0 r0).1.2).symm ▸ N79_1PosSta.ae_graph hq r0)
    filter_upwards [g3 q hq b hb hc x θ hθ r0 r1, h1] with h h2 h3
    replace h3 : (ln q b x 0 h).Simple ∧ _ := h3
    refine ⟨fun u v hu huv hv => ?_, h3.1⟩
    obtain ⟨φ, hφ, hr⟩ := N62_7Fin.map_clock h3.1 (tr_cont x).continuousOn
    have hst : φ u < φ v := by
      refine lt_of_le_of_ne (hφ.mono ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩ huv.le) fun e => ?_
      have := h3.1 ⟨hu, huv.le.trans hv⟩ ⟨hu.trans huv.le, hv⟩ (tr_inj x ((hr u ⟨hu, huv.le.trans hv⟩).symm.trans (e ▸ hr v ⟨hu.trans huv.le, hv⟩)))
      exact huv.ne this
    obtain ⟨t, ht, hn⟩ := h2 (φ u) (φ v) (hφ.maps ⟨hu, huv.le.trans hv⟩).1 hst (hφ.maps ⟨hu.trans huv.le, hv⟩).2
    obtain ⟨σ, hσ, rfl⟩ := hφ.surj ⟨(hφ.maps ⟨hu, huv.le.trans hv⟩).1.trans ht.1.le, ht.2.le.trans (hφ.maps ⟨hu.trans huv.le, hv⟩).2⟩
    refine ⟨σ, ⟨lt_of_not_ge fun h => ht.1.not_ge (hφ.mono hσ ⟨hu, huv.le.trans hv⟩ h), lt_of_not_ge fun h => ht.2.not_ge (hφ.mono ⟨hu.trans huv.le, hv⟩ hσ h)⟩,
      fun h4 => hn ?_⟩
    rw [f0, f1, hr σ hσ, N6_3Fin.map_trace_of (tr_cont x)]
    exact ⟨_, h4, rfl⟩
  have key : ∀ᵐ c ∂b.law.map (ln q b x θ), ∀ᵐ h ∂condDistrib id (ln q b x θ) b.law c, ValueGoodS q V (shoreVal q s β) b x θ o ρ (D (g c)) h := by
    filter_upwards [hgood, hR, fibre_law mM mL hG, fibre_eq mM hC hsimp] with c k1 k2 k3 k4
    by_cases hd : (D (g c)).On (wallOf (c.map (translate (x : ℂ))) o ρ) o ρ
    swap
    · filter_upwards [k4] with h h1 h2
      rw [f1, h1.1] at h2; exact absurd h2 hd
    have h1 : ∀ᵐ k ∂K c, Apart k.1 c := by
      rw [← k3]
      refine AeFactor.ae_map_of_aemeasurable mL.aemeasurable ?_
      filter_upwards [k4] with h h1
      exact h1.1 ▸ h1.2.1
    have h2 := door_goodS g1 g2 g4 hq hV (legal_of_const hq.1 hb hc r0) hsθ hβ k1 k2 h1 (on_base hd)
    rw [← k3] at h2
    filter_upwards [ae_of_ae_map mL.aemeasurable h2, k4] with h h3 h4 h5 τ hτ h6
    rw [f0] at h6 ⊢
    obtain ⟨σ, hσ, h7, h8⟩ := at_base h4.2.2 hτ h6
    exact fit_moveS hd h8 (h3 σ hσ h7)
  have W := Wallwise.of_fine (S := fun κ h => ValueGoodS q V (shoreVal q s β) b x θ o ρ (D κ) h) mM mg (fun κ μ _ => g5 q hq V hV _ b hb x θ o ρ (D κ) μ) key hX
  have e : (fun h => g (ln q b x θ h)) = fun h => code (wallOf (b.line q x θ h) o ρ) := funext fun h => by rw [f1]
  rw [e] at W
  exact ⟨W.1, W.2.mono fun κ h => h.mono fun ω h1 => h1.turn⟩

end IGBlueprint.Lib.N79_1FedPtr
