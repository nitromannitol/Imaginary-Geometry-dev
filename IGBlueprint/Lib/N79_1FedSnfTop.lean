import IGBlueprint.Lib.N79_1FedSnfFre
import IGBlueprint.Lib.N79_1FedSnfZer
import IGBlueprint.Lib.N79_1FedSnfCrv
import IGBlueprint.Lib.N79_1FedConTop
import IGBlueprint.Lib.N79_1MkfFin

/-!
# Second line of node 79.1: `fore_edge`

`fore_edge` is the statement of the other group (`79.1/SecondLine.lean`). `fore_clause`: its clause at the start and at each contact at which the path is at a new point of the circle,
for all parameters. `fore_edge_of_total`: the statement for `avoid p.q ≤ p.ρ`. For `p.ρ < avoid p.q` the second line can come back to its own contacts after a turn around the
annulus (so `MarkFree` is false there); `LateFore` is the clause at these contacts, and `fore_edge` is the statement from it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnf

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1FedSnd (RefLineAt EdgeAtS MarkFree)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- The clause of `fore_edge` at the time `t`. -/
def ForeClause (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (A : Curve) (t : ℝ) : Prop :=
  ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
    ((t = 0 ∧ a = 0 ∧ y = I.force) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
    ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p true)).ready ∧ t < b ∧ b < 1 ∧
    (A.part a b).subarc (I.edgeLine p true c ε y h)

/-- The lifted path is on the real line only at points which are no earlier tip, up to whole turns. -/
def NoReturn (r : Radial) : Prop := ∀ u₁ u : ℝ≥0, u < u₁ → (radialCoverTip r.W u₁).im = 0 →
  Complex.exp (Complex.I * radialCoverTip r.W u) ≠ Complex.exp (Complex.I * radialCoverTip r.W u₁)

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {r : Radial} {A G : Curve} {h : Fld I.window}

/-- **From a contact of a curve to the contact of a piece of it.** -/
theorem clause_piece {t σ ρ : ℝ}
    (hσ : ∀ a' b' : ℝ, 0 ≤ a' → a' < σ → σ < b' → b' ≤ 1 → ∃ a₁ b₁ : ℝ, 0 ≤ a₁ ∧ a₁ < t ∧ t < b₁ ∧ b₁ ≤ 1 ∧ (A.part a₁ b₁).subarc (G.part a' b'))
    (hσ0 : σ ≠ 0) (hc : EdgeAtS true p I h G σ ρ) : EdgeAtS true p I h A t ρ := by
  obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  obtain ⟨a0, a1, hy⟩ := h5.resolve_left fun h => hσ0 h.1
  obtain ⟨a₁, b₁, c0, c1, c2, c3, c4⟩ := hσ a b a0.le a1 h7 h8.le
  refine ⟨c, ε, y, (a₁ + t) / 2, (t + b₁) / 2, h1, h2, h3, h4, Or.inr ⟨by linarith, by linarith, hy⟩, h6, by linarith, by linarith, ?_⟩
  exact N63_1Fin.subarc_trans (N63_1Fin.subarc_trans (N79_1Pos.part_subarc A (by linarith) (by linarith) (by linarith) (by linarith)) c4) h9

/-- The same at the start. -/
theorem clause_zero {b₀ ρ : ℝ} (hb₀ : b₀ ∈ Ioo (0:ℝ) 1) (hA : A = G.part 0 b₀) (hc : EdgeAtS true p I h G 0 ρ) : EdgeAtS true p I h A 0 ρ := by
  obtain ⟨c, ε, y, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hc
  obtain ⟨-, ha, hy⟩ := h5.resolve_right fun h => absurd h.1 (not_lt.2 h.2.1.le)
  subst ha
  have h0 : b₀ * b ≤ b := mul_le_of_le_one_left h7.le hb₀.2.le
  refine ⟨c, ε, y, 0, b, h1, h2, h3, h4, Or.inl ⟨rfl, rfl, hy⟩, h6, h7, h8, ?_⟩
  rw [hA, N47_3Fin.part_part0 G ⟨hb₀.1.le, hb₀.2.le⟩ ⟨h7.le, h8.le⟩]
  exact N63_1Fin.subarc_trans (N79_1Pos.part_subarc G le_rfl (mul_nonneg hb₀.1.le h7.le) h0 h7) h9

/-- The clause without the bound of the half disc. -/
theorem clause_of {t ρ : ℝ} (hc : EdgeAtS true p I h A t ρ) : ForeClause p I h A t := by
  obtain ⟨c, ε, y, a, b, h1, h2, -, h4⟩ := hc
  exact ⟨c, ε, y, a, b, h1, h2, h4⟩

/-- **The clause in small half discs at the start and at the fresh contacts**, for all parameters; and at all contacts of a path without return. -/
theorem fore_small (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) {x x' ρ : ℝ} (hx : x ∈ Ioo 0 I.modulus) (hxx : x < x') (hxm : x' < I.modulus) (hρ : 0 < ρ)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p + p.d) L) :
    ∀ᵐ y ∂L (foreWord p I), ∀ A : Curve, RefPath I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I x') h = toCollar p I x' (shift y.2 (-p.d)) →
      ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base → (t = 0 ∨ Fresh A t ∨ NoReturn y.1) → EdgeAtS true p I h A t ρ := by
  have hx' : x' ∈ Ioo 0 I.modulus := ⟨hx.1.trans hxx, hxm⟩
  set r₁ : ℝ := min ρ x' with hr₁
  have hr0 : 0 < r₁ := lt_min hρ hx'.1
  obtain ⟨α, hαc, hanti, hper, -, -, -, ⟨-, -, -, -, hα⟩, -⟩ := ref_data hI ht
  obtain ⟨G, hG, hGl⟩ := fore_line hp hI hs ht hx'
  obtain ⟨κ, hκ, hcn⟩ := cap_near'
  set κ₀ : ℝ := min (1/80) (κ / 62) with hκ₀
  have hκ0 : 0 < κ₀ := lt_min (by norm_num) (by positivity)
  have h80 : κ₀ ≤ 1/80 := min_le_left _ _
  have h61 : 61 * κ₀ < κ := by have := min_le_right (1/80) (κ / 62); rw [← hκ₀] at this; linarith
  have hall : ∀ᵐ y ∂L (foreWord p I), ∀ s d : ℚ≥0, 0 < d → (2 * d : ℝ) ≤ κ₀^2 → y ∈ Sev p I r₁ κ₀ α G s d := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun d => ?_
    by_cases h : 0 < d ∧ (2 * d : ℝ) ≤ κ₀^2
    · exact (sev_ae N79_1FedCon.contactStep hp hI hs ht hL hr0 hG hGl hαc hα hcn hκ0 h80 h61 h.1 h.2).mono fun y hy _ _ => hy
    · exact Eventually.of_forall fun y h3 h4 => absurd ⟨h3, h4⟩ h
  filter_upwards [hall, zev_ae hp hI hs ht hL hr0 hG hGl hcn hκ0 h80 h61, nice_ae hp hI hs ht hL hGl] with y hy hz hN A hR h hh t htt hb hf
  obtain ⟨τ, Pt, hP⟩ := RefPath.rp hR
  obtain ⟨b₀, hb₀, hAe⟩ := extend hI ht hN.rn.gen hP hxx hN.line
  have hGs := hN.line.1
  rcases htt.1.eq_or_lt with h0 | h0
  · subst h0
    exact clause_zero hb₀ hAe (edge_zero hp hI hs ht hx' (min_le_right _ _) (min_le_left _ _) hGs hh hz)
  have hAs : A.Simple := by rw [hAe]; exact N4_5B.simple_part hGs le_rfl hb₀.1 hb₀.2.le
  have hAG : (A.part 0 1).subarc (G y.1) := by
    rw [N1_1.part_zero_one, hAe]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, b₀, ⟨hb₀.1.le, hb₀.2.le⟩, rfl⟩
  obtain ⟨σ, hσ, hrun, hback⟩ := N79_1Pos.time_in hAs hGs le_rfl h0 htt.2 le_rfl hAG
  -- the radial time of the contact
  obtain ⟨φ, hφ⟩ := hP.clock
  have hmt : t ∈ unitInterval := ⟨h0.le, htt.2.le⟩
  have hu := hφ ⟨t, hmt⟩
  set u₁ : ℝ≥0 := (φ ⟨t, hmt⟩ : ℝ).toNNReal * τ with hu₁
  have huτ : u₁ ≤ τ := (hP.mul_le (φ ⟨t, hmt⟩).2).2
  have hre : (Pt u₁).re = 0 := base_re (I := I) (hu ▸ hb)
  have hT := edge_val hN.rn.gen hN.rn.cont hN.rn.exp hα hP huτ hre
  have hu0 : 0 < u₁ := by
    rw [pos_iff_ne_zero]; intro e
    have e1 := hφ ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    rw [N46_1.iso_zero, Real.toNNReal_zero, zero_mul, ← e] at e1
    exact h0.ne (hAs ⟨le_rfl, zero_le_one⟩ hmt (e1.trans hu.symm))
  have hoff : ∀ u < u₁, Complex.exp (Complex.I * radialCoverTip y.1.W u) ≠ Complex.exp (Complex.I * radialCoverTip y.1.W u₁) := by
    rcases hf with hf | hf | hf
    · exact absurd hf h0.ne'
    · exact fun u hu' => fresh_off hI ht hN.rn hAs hP hanti hper hα hmt hf huτ hu hre hu'
    · exact fun u hu' => hf u₁ u hu' (by rw [hT]; exact Complex.ofReal_im _)
  have hT' : radialCoverTip y.1.W u₁ = α (hgt G y σ) := by
    rw [hT]; unfold hgt; rw [hrun]
    have : A.run t = pt (Pt u₁) := hu
    rw [this]; rfl
  obtain ⟨s, d, d1, d2, d3, d4⟩ := near_at hN.rn hκ0 hu0 hσ (hrun ▸ hb) hT' hoff
  obtain ⟨c, ε, z, a, b, k1, k2, k3, k4, k5, k6⟩ := hy s d d1 d2 d3 σ d4
  exact clause_piece hback hσ.1.ne' (edge_at hp hI hs ht hx' (min_le_right _ _) (min_le_left _ _) hGs hh k1 k2 k3 k4 k5 k6)

/-- **The clause of `fore_edge` at the start and at the fresh contacts**, for all parameters; and at all contacts of a path without return. -/
theorem fore_clause (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p + p.d) L) :
    ∀ᵐ y ∂L (foreWord p I), ∀ A : Curve, RefPath I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (shift y.2 (-p.d)) →
      ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base → (t = 0 ∨ Fresh A t ∨ NoReturn y.1) → ForeClause p I h A t := by
  have hmid : x < mid I x ∧ mid I x < I.modulus := by unfold mid; constructor <;> linarith [hx.2]
  exact (fore_small p I hp hI hs ht hx hmid.1 hmid.2 one_pos L hL).mono fun y hy A hA h hh t htt hb hf => clause_of (hy A hA h hh t htt hb hf)

/-- A path whose contacts are in one open turn does not return. -/
theorem noReturn_of {w v : ℝ} (hv : v ∈ Ioo (w - 2 * π) w) (hA : AllGen r.W) (hi : Function.Injective (radialCoverTip r.W)) (h0 : r.W 0 = v)
    (hw : ∀ t : ℝ≥0, 0 < t → (radialCoverTip r.W t).im = 0 → (radialCoverTip r.W t).re ∈ Ioo (w - 2 * π) w) : NoReturn r := by
  have hw' : ∀ t : ℝ≥0, (radialCoverTip r.W t).im = 0 → (radialCoverTip r.W t).re ∈ Ioo (w - 2 * π) w := fun t ht => by
    rcases (zero_le : (0 : ℝ≥0) ≤ t).eq_or_lt with e | e
    · rw [← e, N23_1.radialCoverTip_zero hA.cont (hA.gen0 0), h0, Complex.ofReal_re]; exact hv
    · exact hw t e ht
  intro u₁ u hu h1 e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have h2 : radialCoverTip r.W u = radialCoverTip r.W u₁ + ((n * (2 * π) : ℝ) : ℂ) := by
    refine mul_left_cancel₀ Complex.I_ne_zero (hn.trans ?_); push_cast; ring
  have h3 : (radialCoverTip r.W u).im = 0 := by rw [h2, Complex.add_im, h1, Complex.ofReal_im, add_zero]
  have a1 := hw' u h3
  have a2 := hw' u₁ h1
  rw [h2, Complex.add_re, Complex.ofReal_re] at a1
  have hpi := Real.two_pi_pos
  have b1 : (n : ℝ) < 1 := by by_contra hc; nlinarith [a1.2, a2.1]
  have b2 : (-1 : ℝ) < n := by by_contra hc; nlinarith [a1.1, a2.2]
  have b3 : n < 1 := by exact_mod_cast b1
  have b4 : -1 < n := by exact_mod_cast b2
  have b5 : n = 0 := by omega
  rw [b5] at h2
  exact hu.ne (hi (by rw [h2]; simp))

/-- **`fore_edge` for a path whose contacts are in one open turn.** -/
theorem fore_edge_of_window (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p + p.d) L)
    (hw : ∀ᵐ r ∂radial p.q 0 (foreWord p I), ∀ t : ℝ≥0, 0 < t → (radialCoverTip r.W t).im = 0 →
      (radialCoverTip r.W t).re ∈ Ioo ((refRay I).w I.time - 2 * π) ((refRay I).w I.time)) :
    ∀ᵐ y ∂L (foreWord p I), ∀ A : Curve, RefPath I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (shift y.2 (-p.d)) →
      ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base → ForeClause p I h A t := by
  have hg := gap_mem' hI hs ht
  have h1 : ∀ᵐ y ∂L (foreWord p I), ∀ t : ℝ≥0, 0 < t → (radialCoverTip y.1.W t).im = 0 →
      (radialCoverTip y.1.W t).re ∈ Ioo ((refRay I).w I.time - 2 * π) ((refRay I).w I.time) := by
    refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (p := fun r : Radial => ∀ t : ℝ≥0, 0 < t → (radialCoverTip r.W t).im = 0 →
      (radialCoverTip r.W t).re ∈ Ioo ((refRay I).w I.time - 2 * π) ((refRay I).w I.time)) ?_
    rw [(hL.2 _ (fore_legal hp hI hs ht).1).1.1, zero_div]; exact hw
  filter_upwards [fore_clause p I hp hI hs ht x hx L hL, ae_rs hp hI hs ht hL, h1] with y hy hr hw' A hA h hh t htt hb
  exact hy A hA h hh t htt hb (Or.inr (Or.inr (noReturn_of ⟨by linarith [hg.2], by linarith [hg.1]⟩ hr.gen hr.inj hr.zero hw')))

/-- **`fore_edge` for `avoid p.q ≤ p.ρ`.** -/
theorem fore_edge_of_total (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (hρ : avoid p.q ≤ p.ρ) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p + p.d) L) :
    ∀ᵐ y ∂L (foreWord p I), ∀ A : Curve, RefPath I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (shift y.2 (-p.d)) →
      ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base → ForeClause p I h A t := by
  obtain ⟨hr, hl⟩ := N79_1FedSnd.weights_gt p hp
  exact fore_edge_of_window p I hp hI hs ht x hx L hL (N79_1Mkf.window_of_total hp.1 hr hl (by unfold PairParameters.ρ at hρ; linarith)
    (Ioo_subset_Icc_self (gap_mem' hI hs ht)))

/-- **Open part: the contacts to which the second line comes back.** Only for `p.ρ < avoid p.q`. -/
def LateFore : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → TipRead I → p.ρ < avoid p.q →
  ∀ x ∈ Ioo 0 I.modulus, ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p + p.d) L →
    ∀ᵐ y ∂L (foreWord p I), ∀ A : Curve, A.start = I.start true → RefPath I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (shift y.2 (-p.d)) →
      ∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.base → ¬ Fresh A t → ForeClause p I h A t

/-- **`fore_edge`**, in the words of the other group, from `LateFore`. -/
theorem fore_edge (hLate : LateFore) (p : PairParameters) (I : AnnularCut) (hp : p.good) (hI : I.marked)
    (hs : I.separated) (ht : TipRead I) (x : ℝ) (hx : x ∈ Ioo 0 I.modulus)
    (L : CircleWord → Measure DiskPair) (hL : IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p + p.d) L) :
    ∀ᵐ y ∂L (foreWord p I), ∀ A : Curve, A.start = I.start true → RefPath I x y.1 A → ∀ h : Fld I.window,
      restrictField (collar I (mid I x)) h = toCollar p I (mid I x) (shift y.2 (-p.d)) →
      ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base →
      ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
        ((t = 0 ∧ a = 0 ∧ y = I.force) ∨ (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
        ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p true)).ready ∧ t < b ∧ b < 1 ∧
        (A.part a b).subarc (I.edgeLine p true c ε y h) := by
  rcases le_or_gt (avoid p.q) p.ρ with hρ | hρ
  · exact (fore_edge_of_total p I hp hI hs ht hρ x hx L hL).mono fun y hy A _ hA => hy A hA
  · filter_upwards [fore_clause p I hp hI hs ht x hx L hL, hLate p I hp hI hs ht hρ x hx L hL] with y h1 h2 A hAs hA h hh t htt hb
    by_cases hf : Fresh A t
    · exact h1 A hA h hh t htt hb (Or.inr (Or.inl hf))
    · rcases htt.1.eq_or_lt with h0 | h0
      · exact h1 A hA h hh t htt hb (Or.inl h0.symm)
      · exact h2 A hAs hA h hh t ⟨h0, htt.2⟩ hb hf

end IGBlueprint.Lib.N79_1FedSnf
