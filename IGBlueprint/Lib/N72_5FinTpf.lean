import IGBlueprint.Lib.N72_5FinTpe

/-!
# Node 72.5, `TipStep`: the law of the landing beyond the outermost mark

`land_law`: almost surely, whenever the path comes at `T` to the last mark or beyond it (seen from a pole on the free arc): at the mark only for a sum
`≤ crit K`; beyond the mark only for a sum `> crit K`, and then not in a given null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N72_2Fin.Fo
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N61_2Fin (Par Over exists_par rotH)

/-- One side of the coordinate, in signed form. -/
structure SPar (b : CircleWord) (e : ℝ) (s : Side) (φ : ℝ → ℝ) : Prop where
  exi : ∀ ψ ∈ Ioo 0 (2 * π), s.sign * ψ < s.sign * e → ∃ x, 0 < s.sign * x ∧ φ x = ψ
  rng : ∀ x, 0 < s.sign * x → φ x ∈ Ioo 0 (2 * π) ∧ s.sign * φ x < s.sign * e
  lt : ∀ x y, 0 < s.sign * x → 0 < s.sign * y → s.sign * x < s.sign * y → s.sign * φ x < s.sign * φ y
  site : ∀ x, 0 < s.sign * x → (x ∈ (opb b e).word.sites s ↔ ∃ i, b.gap i = φ x)
  cum : ∀ x, 0 < s.sign * x → (opb b e).word.cum s |x| = ∑ i, if s.sign * b.gap i ≤ s.sign * φ x then b.ρ i else 0

theorem spar {b : CircleWord} (hb : b.legal) (hw : b.w = 0) {e : ℝ} (he : e ∈ Ioo 0 (2 * π)) (hm : ∀ i, cis (b.v i) ≠ cis e) :
    ∃ φ, Par (chS (opb b e)) 0 e φ ∧ ∀ s, SPar b e s φ := by
  obtain ⟨φ, hφ, hr, hl⟩ := par_word hb hw he hm
  refine ⟨φ, hφ, fun s => ?_⟩
  cases s with
  | right =>
    refine ⟨fun ψ h1 h2 => ?_, fun x hx => ?_, fun x y hx hy h => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;> simp only [Side.sign, one_mul] at *
    · obtain ⟨x, h3, h4⟩ := hφ.spos ψ ⟨h1.1, h2⟩
      exact ⟨x, h3, h4⟩
    · have h := hφ.pos x hx
      exact ⟨⟨h.1, h.2.trans he.2⟩, h.2⟩
    · exact hφ.mpos hx hy h
    · exact (hr x hx).1
    · exact (hr x hx).2
  | left =>
    refine ⟨fun ψ h1 h2 => ?_, fun x hx => ?_, fun x y hx hy h => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
      simp only [Side.sign, neg_mul, one_mul, neg_lt_neg_iff, Left.neg_pos_iff, neg_le_neg_iff] at *
    · obtain ⟨x, h3, h4⟩ := hφ.sneg ψ ⟨h2, h1.2⟩
      exact ⟨x, h3, h4⟩
    · have h := hφ.neg x hx
      exact ⟨⟨he.1.trans h.1, h.2⟩, h.1⟩
    · exact hφ.mneg hy hx h
    · exact (hl x hx).1
    · exact (hl x hx).2

theorem over_of {A : Curve} {s : Side} {e ψ η : ℝ} (hf : A.finish = cpt ψ) (hψ : ψ ∈ Ioo 0 (2 * π)) (h1 : s.sign * ψ < s.sign * e)
    (h2 : s.sign * η < s.sign * ψ) (h3 : ∀ φ ∈ Ioo 0 (2 * π), s.sign * φ < s.sign * e → cpt φ ∈ A.run '' Ico 0 1 → s.sign * φ ≤ s.sign * η)
    (he : e ∈ Ioo 0 (2 * π)) : Over A 0 e ∅ := by
  refine ⟨ψ, by rwa [zero_add], ?_⟩
  cases s with
  | right =>
    simp only [Side.sign, one_mul] at *
    exact Or.inl ⟨⟨hψ.1, h1⟩, ⟨η, h2, fun φ hφ h => h3 φ ⟨hφ.1, hφ.2.trans he.2⟩ hφ.2 (by rwa [zero_add] at h)⟩, fun z hz => absurd hz (notMem_empty z)⟩
  | left =>
    simp only [Side.sign, neg_mul, one_mul, neg_lt_neg_iff, neg_le_neg_iff] at *
    exact Or.inr ⟨⟨h1, hψ.2⟩, ⟨η, h2, fun φ hφ h => h3 φ ⟨he.1.trans hφ.1, hφ.2⟩ hφ.1 (by rwa [zero_add] at h)⟩, fun z hz => absurd hz (notMem_empty z)⟩

theorem not_mark {w : Word} {s : Side} {x : ℝ} (hx : 0 < s.sign * x) (h : x ∉ w.sites s) (hw : w.legal) : x ∉ w.marks := by
  intro h1
  rcases h1 with h1 | ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [h1, mul_zero] at hx; exact lt_irrefl _ hx
  · cases s with
    | left => exact h ⟨_, by rw [← hi]; exact List.get_mem w.left i⟩
    | right =>
      have := hw.1.2.1 i
      simp only [Side.sign, one_mul] at hx
      rw [← hi] at hx
      exact absurd hx (not_lt.2 this)
  · cases s with
    | right => exact h ⟨_, by rw [← hi]; exact List.get_mem w.right i⟩
    | left =>
      have := hw.1.2.2.2 i
      simp only [Side.sign, neg_mul, one_mul] at hx
      rw [← hi] at hx
      linarith

/-- The landing, read on the chord. -/
theorem land_chord {K : ℝ} {b : CircleWord} {e : ℝ} (he : e ∈ Ioo 0 (2 * π)) {φ : ℝ → ℝ} (hP : Par (chS (opb b e)) 0 e φ) {s : Side}
    (hS : SPar b e s φ) (hle : (opb b e).word.legal) {N : Set Sph} {Z : Set ℝ} (hZ : Dense Z) {C : Curve}
    (hC : Cho K (opb b e).word {x | chS (opb b e) (realPt x) ∈ N} Z C) (h0 : C.start = pt 0) (hH : C.trace ⊆ closure half) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {A : Curve} (hA : A = (C.part 0 τ).map (chS (opb b e))) {m ψ : ℝ} (hm : ∃ i, b.gap i = m) (hl : ∀ i, s.sign * b.gap i ≤ s.sign * m)
    (hf : A.finish = cpt ψ) (hψ : ψ ∈ Ioo 0 (2 * π)) (h1 : s.sign * ψ < s.sign * e) (hge : s.sign * m ≤ s.sign * ψ) :
    (m = ψ → b.total ≤ crit K) ∧ (∀ η, m ≠ ψ → s.sign * η < s.sign * ψ →
      (∀ φ ∈ Ioo 0 (2 * π), s.sign * φ < s.sign * e → cpt φ ∈ A.run '' Ico 0 1 → s.sign * φ ≤ s.sign * η) → crit K < b.total ∧ cpt ψ ∉ N) := by
  have hcs : (C.part 0 τ).trace ⊆ C.trace := N17_3Fin.part_sub C ⟨le_rfl, zero_le_one⟩ hτ hτ.1
  have hcH := hcs.trans hH
  have hinj : ∀ x y : ℝ, chS (opb b e) (realPt x) = chS (opb b e) (realPt y) → x = y := fun x y h =>
    Complex.ofReal_injective (OnePoint.coe_injective (hP.inj (N9_8.realPt_mem_closure_half x) (N9_8.realPt_mem_closure_half y) h))
  have hF : ∀ x, 0 < s.sign * x → chS (opb b e) (realPt x) = cpt (φ x) := fun x hx => by
    have := hP.eq x (by rintro rfl; rw [mul_zero] at hx; exact lt_irrefl _ hx)
    rwa [zero_add] at this
  have hsum : ∀ x, 0 < s.sign * x → s.sign * m ≤ s.sign * φ x → (opb b e).word.cum s |x| = b.total := fun x hx h => by
    rw [hS.cum x hx]
    exact Finset.sum_congr rfl fun i _ => ite_eq_left ((hl i).trans h)
  obtain ⟨x, hx, hxψ⟩ := hS.exi ψ hψ h1
  constructor
  · intro hmψ
    by_contra hcon
    refine hC.heavy s x ((hS.site x hx).2 (by rw [hxψ, ← hmψ]; exact hm)) hx (by rw [hsum x hx (by rw [hxψ]; exact hge)]; exact not_le.1 hcon) (hcs ?_)
    obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen (hP.cts.mono hcH) (hP.inj.mono hcH)
    have h2 : A.finish ∈ A.trace := N47_2Fin.run_mem A ⟨zero_le_one, le_rfl⟩
    rw [hA, hσ.trace] at h2
    obtain ⟨y, hy, hy'⟩ := h2
    rw [← hA, hf, ← hxψ, ← hF x hx] at hy'
    rwa [← hP.inj (hcH hy) (N9_8.realPt_mem_closure_half x) hy']
  · intro η hmψ h2 h3
    have hO := over_of hf hψ h1 h2 h3 he
    rw [hA, ← N1_1.part_zero_one ((C.part 0 τ).map _)] at hO
    obtain ⟨s', t, x', ⟨ht, k1, k2, y, hy, k3⟩, k4, -⟩ := N61_2Fin.skip_back hcH ⟨zero_le_one, le_rfl⟩ hP hO
    rw [N1_1.part_zero_one, ← hA, hf, ← hxψ, ← hF x hx] at k4
    obtain rfl := hinj _ _ k4
    have htI : t ∈ unitInterval := ⟨ht.1.le, ht.2⟩
    have hss : s' = s := by
      have k2' : 0 < s'.sign * x' := k2
      cases s <;> cases s' <;> simp only [Side.sign, neg_mul, one_mul] at hx k2' ⊢ <;> linarith
    subst hss
    rw [N1_1.part_run C hτ htI] at k1
    have hτ0 : 0 < τ := by
      refine lt_of_le_of_ne hτ.1 fun h => ?_
      rw [← h, zero_mul] at k1
      have h5 : pt 0 = realPt x' := h0.symm.trans k1
      have h6 : (0 : ℂ) = (x' : ℂ) := OnePoint.coe_injective h5
      have h7 : x' = 0 := by simpa using h6.symm
      rw [h7, mul_zero] at hx
      exact lt_irrefl _ hx
    have hsk : ∀ z : ℝ, realPt z ∈ C.run '' Ico 0 (τ * t) → s'.sign * z ≤ y := by
      rintro z ⟨v, hv, hvz⟩
      refine k3 z ⟨v / τ, ⟨div_nonneg hv.1 hτ.1, by rw [div_lt_iff₀ hτ0, mul_comm]; exact hv.2⟩, ?_⟩
      have h6 : v / τ ≤ 1 := by rw [div_le_one hτ0]; exact hv.2.le.trans (mul_le_of_le_one_right hτ.1 ht.2)
      rw [N1_1.part_run C hτ ⟨div_nonneg hv.1 hτ.1, h6⟩, mul_div_cancel₀ _ hτ0.ne', hvz]
    have htt : τ * t ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hτ0 ht.1, (mul_le_of_le_one_right hτ.1 ht.2).trans hτ.2⟩
    have hlt : s'.sign * m < s'.sign * ψ := lt_of_le_of_ne hge fun h => hmψ (by cases s' <;> simpa [Side.sign] using h)
    obtain ⟨i, hi⟩ := hm
    have hns : x' ∉ (opb b e).word.sites s' := fun h => by
      obtain ⟨j, hj⟩ := (hS.site x' hx).1 h
      have := hl j
      rw [hj, hxψ] at this
      exact absurd hlt (not_lt.2 this)
    refine ⟨?_, fun h => hC.jump s' (τ * t) x' ⟨htt, k1, k2, y, hy, hsk⟩ (not_mark hx hns hle) ?_⟩
    · by_contra hcon
      obtain ⟨xm, hxm, hφm⟩ : ∃ xm, 0 ≤ s'.sign * xm ∧ s'.sign * xm < s'.sign * x' ∧ ∀ x₁, 0 < s'.sign * x₁ → s'.sign * xm < s'.sign * x₁ → s'.sign * m < s'.sign * φ x₁ := by
        by_cases hm0 : m ∈ Ioo 0 (2 * π)
        · obtain ⟨xm, a1, a2⟩ := hS.exi m hm0 (hlt.trans h1)
          refine ⟨xm, a1.le, ?_, fun x₁ a3 a4 => by have := hS.lt _ _ a1 a3 a4; rwa [a2] at this⟩
          by_contra h7
          rcases (not_lt.1 h7).lt_or_eq with h8 | h8
          · have := hS.lt _ _ hx a1 h8
            rw [a2, hxψ] at this; exact lt_asymm hlt this
          · have h9 : x' = xm := by cases s' <;> simpa [Side.sign] using h8
            rw [h9, a2] at hxψ; exact hmψ hxψ
        · refine ⟨0, by rw [mul_zero], by rwa [mul_zero], fun x₁ a3 _ => ?_⟩
          have a4 := (hS.rng x₁ a3).1
          have a5 : m ≤ 0 ∨ 2 * π ≤ m := by
            by_contra h7; push Not at h7; exact hm0 h7
          have a6 := hψ
          cases s' <;> simp only [Side.sign, neg_mul, one_mul, neg_lt_neg_iff] at hlt ⊢ <;> rcases a5 with a5 | a5 <;> linarith [a4.1, a4.2, a6.1, a6.2]
      have hB : max y (s'.sign * xm) < s'.sign * x' := max_lt hy hφm.1
      obtain ⟨z, hz, hz1⟩ : ∃ z ∈ Z, max y (s'.sign * xm) < s'.sign * z ∧ s'.sign * z < s'.sign * x' := by
        have hc : Continuous fun z : ℝ => s'.sign * z := continuous_const.mul continuous_id
        have ho : IsOpen {z : ℝ | max y (s'.sign * xm) < s'.sign * z ∧ s'.sign * z < s'.sign * x'} :=
          (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
        have hne : {z : ℝ | max y (s'.sign * xm) < s'.sign * z ∧ s'.sign * z < s'.sign * x'}.Nonempty := by
          obtain ⟨u, hu1, hu2⟩ := exists_between hB
          have hq : s'.sign * (s'.sign * u) = u := by cases s' <;> simp [Side.sign]
          exact ⟨s'.sign * u, by rw [mem_ofPred_eq, hq]; exact ⟨hu1, hu2⟩⟩
        obtain ⟨z, a, b⟩ := hZ.inter_open_nonempty _ ho hne
        exact ⟨z, b, a⟩
      have hz0 : 0 < s'.sign * z := (hxm.trans (le_max_right _ _)).trans_lt hz1.1
      have hmz := hφm.2 z hz0 ((le_max_right _ _).trans_lt hz1.1)
      have hvis := hC.light s' z hz hz0 (fun x₂ hx₂ => ?_) (by rw [hsum z hz0 hmz.le]; exact not_lt.1 hcon)
      · obtain ⟨t', ht', hr'⟩ := hC.order s' x' z (τ * t) hz0 hz1.2 ⟨htt.1.le, htt.2⟩ k1 hvis
        exact absurd (hsk z ⟨t', ht', hr'⟩) (not_le.2 ((le_max_left _ _).trans_lt hz1.1))
      · by_cases h2p : 0 < s'.sign * x₂
        · obtain ⟨j, hj⟩ := (hS.site x₂ h2p).1 hx₂
          have h7 := hl j
          rw [hj] at h7
          by_contra h8
          rcases (not_lt.1 h8).lt_or_eq with h9 | h9
          · exact absurd ((hmz.trans (hS.lt _ _ hz0 h2p h9))) (not_lt.2 h7)
          · have h10 : z = x₂ := by cases s' <;> simpa [Side.sign] using h9
            rw [h10] at hmz; exact absurd hmz (not_lt.2 h7)
        · exact (not_lt.1 h2p).trans_lt hz0
    · show chS (opb b e) (realPt x') ∈ N
      rw [hF x' hx, hxψ]; exact h

theorem cis_gap {b : CircleWord} (hw : b.w = 0) (i : b.Idx) : cis (b.v i) = cis (b.gap i) := by
  unfold CircleWord.gap CircleWord.offset
  rw [hw, sub_zero]
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-b.turns i, ?_⟩
  push_cast; ring

/-- A pole of a dense set beyond the angles `ψ` and close to `g`. -/
theorem near_pole {Q : Set ℝ} (hQ : Dense Q) {s : Side} {g ψ : ℝ} (h : s.sign * ψ < s.sign * g) {A : Set ℝ} (hA : A ∈ 𝓝 g) :
    ∃ e ∈ Q, e ∈ A ∧ s.sign * ψ < s.sign * e ∧ s.sign * e < s.sign * g := by
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1 hA
  cases s with
  | right =>
    simp only [Side.sign, one_mul] at *
    obtain ⟨e, he, h1, h2⟩ := hQ.exists_between (max_lt h (by linarith : g - δ < g))
    refine ⟨e, he, hd ?_, (le_max_left _ _).trans_lt h1, h2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [(le_max_right ψ (g - δ)).trans_lt h1]
  | left =>
    simp only [Side.sign, neg_mul, one_mul, neg_lt_neg_iff] at *
    obtain ⟨e, he, h1, h2⟩ := hQ.exists_between (lt_min h (by linarith : g < g + δ))
    refine ⟨e, he, hd ?_, h2.trans_le (min_le_left _ _), h1⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [h2.trans_le (min_le_right ψ (g + δ))]

/-- **The law of the landing.** -/
theorem land_law {K μ : ℝ} (hK : 4 < K) {b : CircleWord} (hb : b.legal) (hw : b.w = 0) {N : Set Sph} (hN : circleNull N) :
    ∀ᵐ r ∂radial K μ b, Whole r → ∀ (T : ℝ≥0) (s : Side) (g m ψ : ℝ), 0 < T → g ∈ Ioo 0 (2 * π) → cis g ∈ closure (r.dom T) \ r.trace T →
      FarM b s g m → Lands r s g m ψ T → (m = ψ → b.total ≤ crit K) ∧ (m ≠ ψ → crit K < b.total ∧ cpt ψ ∉ N) := by
  obtain ⟨Q, hQ, hQd⟩ := TopologicalSpace.exists_countable_dense ℝ
  have hall : ∀ᵐ r ∂radial K μ b, ∀ e ∈ Q, e ∈ Ioo 0 (2 * π) ∧ (∀ i, cis (b.v i) ≠ cis e) → (opb b e).word.legal ∧ (Whole r → ∀ T,
      cis e ∈ closure (r.dom T) \ r.trace T → ∃ C : Curve, ∃ τ ∈ Icc (0 : ℝ) 1, C.start = pt 0 ∧ C.finish = pole ∧ C.trace ⊆ closure half ∧
        Cho K (opb b e).word {x | chS (opb b e) (realPt x) ∈ N} Q C ∧ r.arc T = (C.part 0 τ).map (chS (opb b e))) := by
    refine (ae_ball_iff hQ).2 fun e _ => ?_
    by_cases h : e ∈ Ioo 0 (2 * π) ∧ ∀ i, cis (b.v i) ≠ cis e
    · have hle : (opb b e).word.legal := word_legal (show 0 < (opb b e).z.im from ze_im h.1) (by rw [opb_pole hw]; exact h.2) hb
      filter_upwards [(chord_of (by linarith) hb hw h.1 h.2 (ae_cho hK hle (null_chart hw h.1 hN) hQ)).2] with r hr _
      exact ⟨hle, hr⟩
    · exact ae_of_all _ fun r h' => absurd h' h
  filter_upwards [hall] with r hr hW T s g m ψ hT hg hfree hF hL
  have hη : ∃ η, (m ≠ ψ → s.sign * η < s.sign * ψ ∧ ∀ v < T, ∀ φ ∈ Ioo 0 (2 * π), s.sign * φ < s.sign * g → r.tip v = cis φ → s.sign * φ ≤ s.sign * η) := by
    by_cases h : m = ψ
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨η, h1⟩ := hL.fresh h
      exact ⟨η, fun _ => h1⟩
  obtain ⟨η, hη⟩ := hη
  obtain ⟨e, heQ, ⟨he0, he⟩, h1, h2⟩ := near_pole hQd hL.lt (inter_mem (isOpen_Ioo.mem_nhds hg) (w_arc hW hfree))
  have hm : ∀ i, cis (b.v i) ≠ cis e := fun i h => by
    have h3 := hF.last i
    have h4 : s.sign * b.gap i < s.sign * e := h3.trans_lt (hL.ge.trans_lt h1)
    rw [cis_gap hw] at h
    have h5 := hb.1.2 i
    unfold cis at h
    rw [Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨n, hn⟩ := h
    have h6 : b.gap i = e + n * (2 * π) := by
      have h7 : ((b.gap i : ℝ) : ℂ) * Complex.I = ((e + n * (2 * π) : ℝ) : ℂ) * Complex.I := by rw [hn]; push_cast; ring
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h7)
    have hpi := Real.pi_pos
    have h8 : n = 0 := by
      have a1 : (n : ℝ) < 1 := by by_contra h9; nlinarith [h5.2, he0.1, not_lt.1 h9]
      have a2 : (-1 : ℝ) < n := by by_contra h9; nlinarith [h5.1, he0.2, not_lt.1 h9]
      have a3 : n < 1 := by exact_mod_cast a1
      have a4 : -1 < n := by exact_mod_cast a2
      omega
    rw [h8, Int.cast_zero, zero_mul, add_zero] at h6
    rw [h6] at h4; exact lt_irrefl _ h4
  obtain ⟨hle, h3⟩ := hr e heQ ⟨he0, hm⟩
  obtain ⟨C, τ, hτ, c1, -, c2, c3, c4⟩ := h3 hW T he
  obtain ⟨φ, hP, hS⟩ := spar hb hw he0 hm
  have hf : (r.arc T).finish = cpt ψ := by rw [hW.arc_finish, hL.tip]; rfl
  obtain ⟨d1, d2⟩ := land_chord he0 hP (hS s) hle hQd c3 c1 c2 hτ c4 hF.mem hF.last hf hL.mem h1 hL.ge
  refine ⟨d1, fun h => d2 η h (hη h).1 fun χ hχ h4 h5 => ?_⟩
  obtain ⟨v, hv, h6⟩ := N61_2Fin.run_before hW hT h5
  exact (hη h).2 v hv χ hχ (h4.trans h2) (OnePoint.coe_injective h6).symm

end IGBlueprint.Lib.N72_5Fin
