import IGBlueprint.Lib.N67_1FinTop
import IGBlueprint.Lib.N67_1FinDefs
import IGBlueprint.Lib.N27_1Q9
import IGBlueprint.Lib.N59_1FinFlw
import IGBlueprint.Lib.N9_5FinCpl
import IGBlueprint.Lib.N25_2Pin

/-!
# Node 67.1: the turn at a common landing

`turnStep`: the step `TurnStep`. The three cases are `same_turn`, `opp_turn`, and `opp_turn` with the two planes exchanged (`swap_field`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N59_2Fin (isOpen_uh)
open IGBlueprint.Lib.N33_1Fin (exchange_pt)
open QuantumZipper (Hbar)

variable {A B S S' : Curve} {a b c t v y r r' ρ k : ℝ} {gA gB : HField}

/-- **The exchange of the two planes.** -/
theorem swap_field (hy : y ≠ 0) {c : ℝ}
    (hg : gA = shift (coordField hWin (fun ζ => -ζ⁻¹) (fun ζ => -2 * Complex.arg (y * ζ)) (chi k) gB) c) :
    gB = shift (coordField hWin (fun ζ => -ζ⁻¹) (fun ζ => -2 * Complex.arg (((-y⁻¹ : ℝ) : ℂ) * ζ)) (chi k) gA) (-c) := by
  have hy' : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy)
  have h1 : coordField hWin (fun ζ => -ζ⁻¹) (fun ζ => -2 * Complex.arg (((-y⁻¹ : ℝ) : ℂ) * ζ)) (chi k)
      (coordField hWin (fun ζ => -ζ⁻¹) (fun ζ => -2 * Complex.arg (y * ζ)) (chi k) gB) = gB := by
    have h2 := N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hWin) (chi k) (f := fun ζ => -ζ⁻¹) (a := fun ζ => -2 * Complex.arg (y * ζ))
      (g := fun ζ => -ζ⁻¹) (b := fun ζ => -2 * Complex.arg (((-y⁻¹ : ℝ) : ℂ) * ζ)) (j := fun z => z) (c := fun _ => 0)
      inv_diff inv_inj inv_up (arg_cont hy) inv_diff inv_inj inv_up (arg_cont hy') (fun z _ => by
        show -(-z⁻¹)⁻¹ = z
        rw [inv_neg, neg_neg, inv_inv]) (fun z hz => by
        have hz0 := h_ne (show z ∈ H from hz)
        have h3 : (y : ℂ) * -z⁻¹ = (((-y⁻¹ : ℝ) : ℂ) * z)⁻¹ := by
          have := Complex.ofReal_ne_zero.2 hy
          push_cast; field_simp
        have h4 := arg_slit hy' (show z ∈ H from hz)
        show -2 * Complex.arg ((y : ℂ) * -z⁻¹) + -2 * Complex.arg (((-y⁻¹ : ℝ) : ℂ) * z) = 0
        rw [h3, Complex.arg_inv, ite_eq_right (Complex.slitPlane_arg_ne_pi h4)]; ring) gB
    rw [h2]
    have h5 : coordField hWin (fun z => z) (fun _ => 0) (chi k) gB = pullAdd hWin (fun z => z) (fun _ => 0) gB := by
      unfold coordField; congr 1; funext z; ring
    rw [h5]; exact N27_1Q9.pull_id gB
  have h6 : coordField hWin (fun ζ => -ζ⁻¹) (fun ζ => -2 * Complex.arg (((-y⁻¹ : ℝ) : ℂ) * ζ)) (chi k) gA = shift gB c := by
    rw [hg]
    refine (N21_2.pullAdd_shift_window inv_diff inv_inj inv_up (continuousOn_const.mul (arg_cont hy')) _ _).trans ?_
    congr 1
  rw [h6, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]

/-- A common piece up to the exchange is cut at a time of the first curve. -/
theorem cut_ex (hA : A.Simple) (hB : B.Simple) (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ 1) (hb : 0 ≤ b) (hbv : b < v) (hv : v ≤ 1)
    (h : A.part a t = (B.part b v).map exchange) (hc : c ∈ Ico a t) : ∃ d ∈ Ico b v, A.part c t = (B.part d v).map exchange := by
  obtain ⟨κ, hκ⟩ := exists_xch hB
  have hB' := ex_simple hB
  have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨hb, hbv.le.trans hv⟩
  have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hb.trans hbv.le, hv⟩
  have h' : A.part a t = (B.map exchange).part (κ b) (κ v) := h.trans (hκ.part hB hb hbv hv).symm
  have hbv' := hκ.mono hb1 hv1 hbv
  obtain ⟨d', hd', -, h4, -⟩ := arc_cut hB' hA (hκ.mem hb1).1 hbv' (hκ.mem hv1).2 ha hat ht h'.symm hc
  obtain ⟨d, hd, rfl⟩ := Param.surj hκ (t := d') ⟨(hκ.mem hb1).1.trans hd'.1, hd'.2.le.trans (hκ.mem hv1).2⟩
  have hd2 : d < v := (hκ.mono.lt_iff_lt hd hv1).1 hd'.2
  exact ⟨d, ⟨(hκ.mono.le_iff_le hb1 hd).1 hd'.1, hd2⟩, h4.symm.trans (hκ.part hB hd.1 hd2 hv)⟩

theorem ex_half {x : Sph} (h : x ∈ half) : exchange x ∈ half := by
  obtain ⟨z, hz, rfl⟩ := h
  rw [exchange_pt (h_ne hz)]; exact ⟨_, inv_up hz, rfl⟩

theorem ex_real (hy : y ≠ 0) : exchange (realPt y) = realPt (-y⁻¹) := by
  show exchange (pt y) = pt _
  rw [exchange_pt (Complex.ofReal_ne_zero.2 hy)]; push_cast; rfl

/-- A closed set which misses the image of `y`. -/
theorem far_ex {X : Set Sph} (hX : IsClosed X) (hy : exchange (realPt y) ∉ X) : ∀ᶠ z in 𝓝 (y : ℂ), exchange (pt z) ∉ X :=
  ((ex_cont.comp OnePoint.continuous_coe).tendsto (y : ℂ)).eventually (hX.isOpen_compl.mem_nhds hy)

/-- **The turn step.** -/
theorem turnStep : TurnStep := by
  intro k gA gB n r r' S S' A B σ τ t v y hk hA hAs hB hBs ht hv hy hy0 hS hS' hr hr' hm hL hlA hlB hg
  have hχ : chi k ≠ 0 := (N27_3K7.chi_pos hk).ne'
  -- a common piece in the half-plane
  obtain ⟨a₁, ha₁, b₁, hb₁, h₁⟩ := hm
  obtain ⟨a₂, ha₂, hop₂⟩ := hL
  set a := max a₁ a₂ with ha'
  have ha : a ∈ Ico (0 : ℝ) t := ⟨ha₁.1.trans (le_max_left _ _), max_lt ha₁.2 ha₂.2⟩
  obtain ⟨b, hb, h⟩ := cut_ex hA hB ha₁.1 ha₁.2 ht.2.le hb₁.1 hb₁.2 hv.2.le h₁ (c := a) ⟨le_max_left _ _, ha.2⟩
  replace hb : b ∈ Ico (0 : ℝ) v := ⟨hb₁.1.trans hb.1, hb.2⟩
  have hop : ∀ s ∈ Ioo a t, A.run s ∈ half := fun s hs => hop₂ (by
    rw [arc_open hA ha₂.1 ha₂.2 ht.2.le]; exact mem_image_of_mem _ ⟨(le_max_right _ _).trans_lt hs.1, hs.2⟩)
  have hopA : (A.part a t).openTrace ⊆ half := by
    rw [arc_open hA ha.1 ha.2 ht.2.le]; rintro _ ⟨s, hs, rfl⟩; exact hop s hs
  obtain ⟨-, -, harc, harc'⟩ := arc_ex hA hB ha.1 ha.2 ht.2.le hb.1 hb.2 hv.2.le h
  obtain ⟨hyB, -, -⟩ := image_fin hA hB ha.1 ha.2 ht.2.le hb.1 hb.2 hv.2.le h hop hy hy0
  have hopB' : ∀ s ∈ Ioo b v, B.run s ∈ half := fun s hs => by
    obtain ⟨s₁, h1, h2⟩ := harc' s hs
    have h3 := ex_half (hop s₁ h1)
    rwa [h2, N3_2.exchange_exchange] at h3
  have hopB : (B.part b v).openTrace ⊆ half := by
    rw [arc_open hB hb.1 hb.2 hv.2.le]; rintro _ ⟨s, hs, rfl⟩; exact hopB' s hs
  obtain ⟨fA, θA, tA, cA⟩ := hlA a ha hopA
  obtain ⟨fB, θB, tB, cB⟩ := hlB b hb hopB
  -- the disc
  have hcl : ∀ (X : Curve) (w : ℝ), IsClosed (X.run '' Icc 0 w) := fun X w =>
    (isCompact_Icc.image (N17_2Window.continuous_run X)).isClosed
  have hnot : ∀ {X : Curve} {c d : ℝ}, X.Simple → 0 ≤ c → c < d → d ≤ 1 → X.run d ∉ X.run '' Icc 0 c := fun {X c d} hX hc hcd hd => by
    rintro ⟨s, hs, h1⟩
    have := hX ⟨hs.1, hs.2.trans (hcd.le.trans hd)⟩ ⟨hc.trans hcd.le, hd⟩ h1
    linarith [hs.2]
  have disc : ∀ {X X₁ S₁ S₂ : Curve} {c d s w y₁ ρ₁ ρ₂ : ℝ} {σ₁ σ₂ : Side}, X.Simple → X₁.Simple → c ∈ Ico (0 : ℝ) s → s ≤ 1 → d ∈ Ico (0 : ℝ) w → w ≤ 1 →
      X.run s = realPt y₁ → X₁.run w = realPt (-y₁⁻¹) → y₁ ≠ 0 → realPt y₁ ∉ S₁.trace → realPt (-y₁⁻¹) ∉ S₂.trace → 0 < σ₁.sign * (y₁ - ρ₁) →
      0 < σ₂.sign * (-y₁⁻¹ - ρ₂) → ∃ ρ > 0, ρ < |y₁| ∧
        (∀ z ∈ ball (y₁ : ℂ) ρ, (pt z ∉ S₁.trace ∧ pt z ∉ X.run '' Icc 0 c) ∧ exchange (pt z) ∉ S₂.trace ∧ exchange (pt z) ∉ X₁.run '' Icc 0 d) ∧
        ∀ w : ℝ, (w : ℂ) ∈ ball (y₁ : ℂ) ρ → 0 < σ₁.sign * (w - ρ₁) ∧ 0 < σ₂.sign * (-w⁻¹ - ρ₂) := by
    intro X X₁ S₁ S₂ c d s w y₁ ρ₁ ρ₂ σ₁ σ₂ hX hX₁ hc hs hd hw h1 h2 h0 h3 h4 h5 h6
    have e1 := far_of (N4_1.isCompact_trace S₁).isClosed h3
    have e2 := far_of (hcl X c) (h1 ▸ hnot hX hc.1 hc.2 hs)
    have e3 := far_ex (N4_1.isCompact_trace S₂).isClosed (by rwa [ex_real h0])
    have e4 := far_ex (y := y₁) (hcl X₁ d) (by rw [ex_real h0, ← h2]; exact hnot hX₁ hd.1 hd.2 hw)
    have e5 : ∀ᶠ z : ℂ in 𝓝 (y₁ : ℂ), 0 < σ₁.sign * (z.re - ρ₁) ∧ 0 < σ₂.sign * (-z.re⁻¹ - ρ₂) := by
      have c1 : ContinuousAt (fun z : ℂ => σ₁.sign * (z.re - ρ₁)) (y₁ : ℂ) := (continuous_const.mul (Complex.continuous_re.sub continuous_const)).continuousAt
      have c2 : ContinuousAt (fun z : ℂ => σ₂.sign * (-z.re⁻¹ - ρ₂)) (y₁ : ℂ) :=
        continuousAt_const.mul (((Complex.continuous_re.continuousAt.inv₀ (by rwa [Complex.ofReal_re])).neg).sub continuousAt_const)
      exact (c1.eventually (lt_mem_nhds h5)).and (c2.eventually (lt_mem_nhds h6))
    obtain ⟨ρ, hρ, hb'⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and (e3.and (e4.and e5))))
    refine ⟨min ρ (|y₁| / 2), lt_min hρ (by positivity), (min_le_right _ _).trans_lt (by have := abs_pos.2 h0; linarith), fun z hz => ?_, fun w hw => ?_⟩
    · obtain ⟨g1, g2, g3, g4, -⟩ := hb' z (ball_subset_ball (min_le_left _ _) hz)
      exact ⟨⟨g1, g2⟩, g3, g4⟩
    · obtain ⟨-, -, -, -, g5⟩ := hb' _ (ball_subset_ball (min_le_left _ _) hw)
      rwa [Complex.ofReal_re] at g5
  have hy0' : -y⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hy0)
  have hinv : -(-y⁻¹)⁻¹ = y := by rw [inv_neg, neg_neg, inv_inv]
  by_cases hστ : σ = τ
  · subst hστ
    obtain ⟨ρ, hρ, hρy, hfar, hside⟩ := disc hA hB ha ht.2.le hb hv.2.le hy hyB hy0 hS hS' hr hr'
    have hn := same_turn hχ hA hB ht.2.le hv.2.le ha hb h hop hy hρ hρy hfar hside tA cA tB cB hg
    rw [hn]; push_cast; ring
  · cases σ <;> cases τ
    · exact absurd rfl hστ
    · obtain ⟨ρ, hρ, hρy, hfar, hside⟩ := disc hA hB ha ht.2.le hb hv.2.le hy hyB hy0 hS hS' hr hr'
      have hn := opp_turn hχ hA hB ht.2.le hv.2.le ha hb h hop hy hρ hρy hfar (fun w hw => (hside w hw).1) tA cA tB cB hg
      rw [hn]; simp only [Side.sign]; push_cast; ring
    · have h' : B.part b v = (A.part a t).map exchange := by rw [h, N9_5Fin.exch_exch]
      obtain ⟨ρ, hρ, hρy, hfar, hside⟩ := disc (σ₁ := .left) (σ₂ := .right) hB hA hb hv.2.le ha ht.2.le hyB (by rw [hinv]; exact hy) hy0' hS'
        (by rwa [hinv]) hr' (by rwa [hinv])
      have hg' := swap_field hy0 hg
      have hn := opp_turn (n := -n) hχ hB hA hv.2.le ht.2.le hb ha h' hopB' hyB hρ hρy hfar (fun w hw => (hside w hw).1) tB cB
        (by rw [hinv]; exact tA) cA (by rw [hg']; congr 1; push_cast; ring)
      have hn' : n = -1 := by omega
      rw [hn']; simp only [Side.sign]; push_cast; ring
    · exact absurd rfl hστ

end IGBlueprint.Lib.N67_1Fin
