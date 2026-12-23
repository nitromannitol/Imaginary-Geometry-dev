import IGBlueprint.Lib.N72_7FinFnrGlu
import IGBlueprint.Lib.N61_2FinBas

/-!
# Node 72.7, `GlueStep`: the end of the proof

`exists_lan`: landings of rational levels after a given time before the visit of the foot. `glueStep`: the choice of the constants. The gap of the mark at the visit `S` of the foot
gives the size `1 / (n + 1)` of the starts; it stays the same for the landings close to `S`, and so does the radius `ρ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep coverStep_near)
open IGBlueprint.Lib.N72_3Fin (Fit T Good)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_4Fin (fut Fut)
open QuantumZipper (H Hbar)

/-- **Landings just before the foot.** -/
theorem exists_lan {r : Radial} (hA : AllGen r.W) {S t₁ : ℝ≥0} {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 0) (hS : cv r S = q) (hS1 : ∀ t < S, cv r t ≠ q)
    (hl : ∀ (t : ℝ≥0) (y : ℝ), cv r t = y → q ≤ y) (h1 : t₁ < S) : ∃ s : ℚ, (s : ℝ) ∈ Ioo (-1 : ℝ) 0 ∧ ∃ τ, Lan r s τ ∧ t₁ < τ ∧ τ ≤ S := by
  have hc := cv_cont hA
  have hre : ∀ {z : ℂ}, z.im = 0 → z = (z.re : ℂ) := fun {z} h => Complex.ext (by simp) (by simp [h])
  have hC : IsCompact (Icc 0 t₁ ∩ {t | (cv r t).im = 0}) := isCompact_Icc.inter_right (isClosed_eq (Complex.continuous_im.comp hc) continuous_const)
  have h0 : (0 : ℝ≥0) ∈ Icc 0 t₁ ∩ {t | (cv r t).im = 0} := ⟨⟨le_rfl, bot_le⟩, by show (cv r 0).im = 0; rw [cv_zero hA]; rfl⟩
  obtain ⟨a, ha, hmin⟩ := hC.exists_isMinOn ⟨0, h0⟩ (Complex.continuous_re.comp hc).continuousOn
  have hmin' : ∀ t ≤ t₁, (cv r t).im = 0 → (cv r a).re ≤ (cv r t).re := fun t ht h => hmin ⟨⟨bot_le, ht⟩, h⟩
  have ha0 : (cv r a).im = 0 := ha.2
  have hqa : q < (cv r a).re := lt_of_le_of_ne (hl a _ (hre ha0)) fun h => hS1 a (ha.1.2.trans_lt h1) (by rw [hre ha0, ← h])
  have ha1 : (cv r a).re ≤ 0 := by have := hmin' 0 bot_le h0.2; rwa [cv_zero hA, Complex.zero_re] at this
  obtain ⟨s, s1, s2⟩ := exists_rat_btwn hqa
  refine ⟨s, ⟨hq.1.trans s1, s2.trans_le ha1⟩, ?_⟩
  set E : Set ℝ≥0 := {t | (cv r t).im = 0 ∧ (cv r t).re ≤ s} with hE
  have hEc : IsClosed E := (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter (isClosed_le (Complex.continuous_re.comp hc) continuous_const)
  have hSE : S ∈ E := ⟨by rw [hS, Complex.ofReal_im], by rw [hS, Complex.ofReal_re]; exact s1.le⟩
  have hτ := hEc.csInf_mem ⟨S, hSE⟩ (OrderBot.bddBelow E)
  refine ⟨sInf E, ⟨⟨_, hτ.2, hre hτ.1⟩, fun t' ht' y hy => ?_⟩, ?_, csInf_le (OrderBot.bddBelow E) hSE⟩
  · by_contra hn
    exact notMem_of_lt_csInf ht' (OrderBot.bddBelow E) ⟨by rw [hy, Complex.ofReal_im], by rw [hy, Complex.ofReal_re]; exact not_lt.1 hn⟩
  · by_contra hn
    have := hmin' _ (not_lt.1 hn) hτ.1
    linarith [hτ.2]

/-- The path after a time close to `S` stays near its start until after `S`. -/
theorem rest_small {r : Radial} (hA : AllGen r.W) (S : ℝ≥0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ lam > 0, ∀ τ ≤ S, (S : ℝ) - τ < lam → ∀ v : ℝ≥0, (v : ℝ) ≤ S - τ + lam → ‖cv (r.rest τ) v‖ < ρ := by
  have hft := ft_pos
  set ε := fullTurn * ρ / 4 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨δa, hδa, k1⟩ := coverStep_near hA (S + 1) hε0
  obtain ⟨δb, hδb, k2⟩ := Metric.continuousAt_iff.1 (hA.cont.continuousAt (x := S)) ε hε0
  set lam := min (min δa δb) 1 / 3 with hlam
  have hlam0 : 0 < lam := div_pos (lt_min (lt_min hδa hδb) (one_pos)) (by norm_num)
  have la : 3 * lam ≤ δa := by have := (min_le_left (min δa δb) 1).trans (min_le_left _ _); linarith
  have lb : 3 * lam ≤ δb := by have := (min_le_left (min δa δb) 1).trans (min_le_right _ _); linarith
  have l1 : 3 * lam ≤ 1 := by have := min_le_right (min δa δb) 1; linarith
  refine ⟨lam, hlam0, fun τ hτS hτ2 v hv' => ?_⟩
  have hv0 := v.coe_nonneg
  have hτS' : (τ : ℝ) ≤ S := NNReal.coe_le_coe.2 hτS
  have q1 := k1 τ (τ + v) le_self_add (by rw [← NNReal.coe_le_coe]; push_cast; linarith) (by push_cast; linarith) (r.W (τ + v)) (by simp)
  have q2 : |r.W (τ + v) - r.W S| < ε := k2 (x := τ + v) (by
    rw [NNReal.dist_eq, abs_lt]; push_cast; constructor <;> linarith)
  have q3 : |r.W τ - r.W S| < ε := k2 (x := τ) (by
    rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith)
  have q4 : fullTurn * ‖cv (r.rest τ) v‖ < fullTurn * ρ := by
    have e1 : fullTurn * ‖cv (r.rest τ) v‖ = ‖(fullTurn : ℂ) * cv (r.rest τ) v‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hft]
    have e2 : (fullTurn : ℂ) * cv (r.rest τ) v = (coverStep r.W τ (τ + v) (r.W (τ + v)) - r.W (τ + v)) + (((r.W (τ + v) - r.W S) - (r.W τ - r.W S) : ℝ) : ℂ) := by
      rw [cv_rest]; push_cast; ring
    have e3 := abs_sub (r.W (τ + v) - r.W S) (r.W τ - r.W S)
    rw [e1, e2]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith
  exact lt_of_mul_lt_mul_left q4 hft.le

/-- The picture is small. -/
theorem near_small {p : ConeProfile} {u : DiskPair} {τ : ℝ≥0} {δ δ₁ ρ b η f x : ℝ} {g : HField} {m : SphereMap} {e : ℂ → ℝ} {V : Window} {O : Region} {κ : ℝ} {N : Set Sph}
    (hF : Flank u.1 τ x) (hb : b < 1 - x) (hn2 : δ < δ₁ / fullTurn) (n1 : ball (f : ℂ) η ⊆ OnePoint.some ⁻¹' N) (hstart : Start p δ ρ (aft p u τ) g m e V O κ)
    (sm : (∃ ν : ℝ → ℝ, MonotoneOn ν (Icc (u.1.W τ - fullTurn * b) (u.1.W τ)) ∧ ∀ θ ∈ Icc (u.1.W τ - fullTurn * b) (u.1.W τ), radialCoverInv u.1.W τ θ = ν θ) →
      ∀ z : ℂ, 0 ≤ z.im → ‖z - u.1.W τ‖ ≤ δ₁ → ‖radialCoverInv u.1.W τ z - ((u.1.W 0 + fullTurn * f : ℝ) : ℂ)‖ ≤ fullTurn * (η / 2)) (hη : 0 < η) :
    cmp u τ m '' closure half ⊆ N := by
  have hft := ft_pos
  obtain ⟨ν, w1, w2⟩ := hF.line
  have hmem : ∀ θ ∈ Icc (u.1.W τ - fullTurn * b) (u.1.W τ), (θ - u.1.W τ) / fullTurn ∈ Ioc (x - 1) 0 := fun θ hθ => by
    constructor
    · rw [lt_div_iff₀ hft]; nlinarith [hθ.1]
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith [hθ.2]) hft.le
  have hsmall := sm ⟨fun θ => u.1.W 0 + fullTurn * ν ((θ - u.1.W τ) / fullTurn), fun a ha b hb hab => by
      have := w1.monotoneOn (hmem a ha) (hmem b hb) (div_le_div_of_nonneg_right (by linarith) hft.le)
      dsimp only; nlinarith, fun θ hθ => by
      have h1 := (w2 _ (hmem θ hθ)).1
      rw [show realPt ((θ - u.1.W τ) / fullTurn) = pt (((θ - u.1.W τ) / fullTurn : ℝ) : ℂ) from rfl, Et_pt] at h1
      have h2 := OnePoint.coe_injective h1
      rw [div_eq_iff ft_ne, sub_eq_iff_eq_add] at h2
      unfold N72_3Fin.Lap.em at h2
      rw [show (u.1.W τ : ℂ) + 2 * π * (((θ - u.1.W τ) / fullTurn : ℝ) : ℂ) = θ by
        have := ft_ne; push_cast; rw [show (2 * π : ℂ) = fullTurn by unfold fullTurn; push_cast; rfl]; field_simp; ring] at h2
      rw [h2]; push_cast; ring⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨c, c1, c2, c3⟩ := hstart.pt_of hz
  show Et u.1 τ (m z) ∈ N
  rw [c1, Et_pt]
  refine n1 ?_
  rw [mem_ball, dist_eq_norm]
  have h2π : (2 * π : ℂ) = fullTurn := by unfold fullTurn; push_cast; rfl
  have h3 := hsmall (u.1.W τ + 2 * π * c) (N72_3Fin.Lap.em_nonneg c2) (by
    rw [add_sub_cancel_left, h2π, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hft]
    have h4 := (c3.trans hn2).le
    rw [le_div_iff₀ hft] at h4; linarith)
  have h5 : (N72_3Fin.Lap.em u.1.W τ c - u.1.W 0) / fullTurn - f = (radialCoverInv u.1.W τ (u.1.W τ + 2 * π * c) - ((u.1.W 0 + fullTurn * f : ℝ) : ℂ)) / fullTurn := by
    have := ft_ne
    unfold N72_3Fin.Lap.em; push_cast; field_simp; ring
  rw [h5, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hft, div_lt_iff₀ hft]
  nlinarith

/-- **From the starts at the landings to the picture at the foot.** -/
theorem glue_core {p : ConeProfile} (hK : 0 < p.K) {𝒢 : Set HField} {u : DiskPair} (hA : AllGen u.1.W) (hw : N47_2Fin.Whole u.1) {d : ConeCollision} (hd : Fut p u d)
    (hgap : Continuous u.1.oneGap) (hFl : ∀ s ∈ Ioo (-1 : ℝ) 0, ∀ t, Lan u.1 s t → Flank u.1 t (u.1.oneGap t / fullTurn))
    (hSt : ∀ n : ℕ, ∃ ρ > 0, ∀ s : ℚ, (s : ℝ) ∈ Ioo (-1 : ℝ) 0 → ∀ t, Lan u.1 s t → u.1.oneGap t ∈ Icc (1 / ((n : ℝ) + 1)) (2 * π - 1 / ((n : ℝ) + 1)) →
      Starts p 𝒢 (1 / ((n : ℝ) + 1)) ρ (aft p u t)) {N : Set Sph} (hN : N ∈ 𝓝 (realPt d.foot)) :
    ∃ g ∈ 𝒢, ∃ (φ : SphereMap) (e : ℂ → ℝ) (V : Window) (O : Region) (q v₀ v₁ σ₀ σ₁ : ℝ), Spot p (u.1.W 0) d g φ e V O q v₀ v₁ σ₀ σ₁ ∧ φ '' closure half ⊆ N := by
  have hft := ft_pos
  have hft1 : 1 < fullTurn := by unfold fullTurn; linarith [Real.pi_gt_three]
  have hroot := N72_4Fin.root_u hd
  obtain ⟨hq, ⟨t', ht'⟩, hreal⟩ := N72_3Fin.Roo.rf_of_root hw hA hroot
  have hl : ∀ (t : ℝ≥0) (y : ℝ), cv u.1 t = y → d.foot ≤ y := fun t y h => (hreal t y h).1
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := root_clock hw hA hroot
  have hc := cv_cont hA
  -- the visit of the foot
  set E : Set ℝ≥0 := {t | cv u.1 t = d.foot} with hE
  have hEc : IsClosed E := isClosed_eq hc continuous_const
  set S := sInf E with hSd
  have hS : cv u.1 S = d.foot := hEc.csInf_mem ⟨t', ht'⟩ (OrderBot.bddBelow E)
  have hSf : ∀ t < S, cv u.1 t ≠ d.foot := fun t ht h => notMem_of_lt_csInf ht (OrderBot.bddBelow E) h
  have hS0 : 0 < S := pos_iff_ne_zero.2 fun h => by
    rw [h, cv_zero hA] at hS
    exact hq.2.ne' (by exact_mod_cast hS)
  have hLS : Lan u.1 d.foot S := ⟨⟨_, le_rfl, hS⟩, fun t ht y hy => lt_of_le_of_ne (hl t y hy) fun h => hSf t ht (by rw [hy, h])⟩
  have hFS := hFl _ hq S hLS
  have hS1 : ∀ t, cv u.1 t = d.foot → t = S := fun t ht => by
    rcases lt_trichotomy t S with h | h | h
    · exact absurd ht (hSf t h)
    · exact h
    · exact absurd (ht.trans hS.symm) (hFS.once (fun t' y hy => by rw [hS, Complex.ofReal_re]; exact hl t' y hy) t h)
  -- the gap near the foot
  set xS := u.1.oneGap S / fullTurn with hxS
  set b := min xS (1 - xS) / 2 with hb
  have hb0 : 0 < b := half_pos (lt_min hFS.gap.1 (sub_pos.2 hFS.gap.2))
  have hb1 : 2 * b ≤ xS := by have := min_le_left xS (1 - xS); linarith
  have hb2 : 2 * b ≤ 1 - xS := by have := min_le_right xS (1 - xS); linarith
  obtain ⟨δg, hδg, g1⟩ := Metric.continuousAt_iff.1 ((hgap.div_const fullTurn).continuousAt (x := S)) b hb0
  -- the neighbourhood of the foot
  obtain ⟨η, hη, n1⟩ := Metric.mem_nhds_iff.1 (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (show N ∈ 𝓝 (pt (d.foot : ℂ)) from hN))
  obtain ⟨δ₁, hδ₁, t₀, ht₀, sm⟩ := small_at hA (S := S) (q := u.1.W 0 + fullTurn * d.foot) (by rw [tip_cv, hS]; push_cast; ring) (by nlinarith [hq.2])
    (fun t ht h => hSf t ht (by rw [tip_cv] at h; push_cast at h; exact mul_left_cancel₀ ft_ne (add_left_cancel h)))
    (fun t ht h => by
      rw [tip_cv] at h
      have h9 : cv u.1 t = ((d.foot - 1 : ℝ) : ℂ) := by
        refine mul_left_cancel₀ ft_ne (add_left_cancel (h.trans ?_))
        rw [show (2 * π : ℝ) = fullTurn from rfl]; push_cast; ring
      linarith [hl t _ h9]) (c := fullTurn * b) (by positivity) (η := fullTurn * (η / 2)) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hb0 (div_pos hδ₁ hft))
  have hn1 := hn.trans_le (min_le_left _ _)
  have hn2 := hn.trans_le (min_le_right _ _)
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨ρ, hρ, hst⟩ := hSt n
  -- the times
  obtain ⟨lam₀, hlam₀, hrest⟩ := rest_small hA S hρ
  set lam := min lam₀ δg with hlam
  have hlam0 : 0 < lam := lt_min hlam₀ hδg
  have la : lam ≤ lam₀ := min_le_left _ _
  have lg : lam ≤ δg := min_le_right _ _
  -- what holds at each landing close to `S`
  have hloc : ∀ τ : ℝ≥0, τ ≤ S → (S : ℝ) - τ < lam → |u.1.oneGap τ / fullTurn - xS| < b := fun τ h1 h2 => by
    have := g1 (x := τ) (by
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h1))]; linarith)
    exact this
  have hsize : ∀ τ : ℝ≥0, τ ≤ S → (S : ℝ) - τ < lam → u.1.oneGap τ ∈ Icc (1 / ((n : ℝ) + 1)) (2 * π - 1 / ((n : ℝ) + 1)) ∧ b < u.1.oneGap τ / fullTurn ∧ b < 1 - u.1.oneGap τ / fullTurn := fun τ h1 h2 => by
    have h3 := abs_lt.1 (hloc τ h1 h2)
    have h4 : b < u.1.oneGap τ / fullTurn := by linarith
    have h5 : b < 1 - u.1.oneGap τ / fullTurn := by linarith
    have h6 : fullTurn * (u.1.oneGap τ / fullTurn) = u.1.oneGap τ := mul_div_cancel₀ _ hft.ne'
    refine ⟨⟨by nlinarith, ?_⟩, h4, h5⟩
    show _ ≤ fullTurn - _
    nlinarith
  obtain ⟨s, hs, τ, hτL, hτ1, hτS⟩ := exists_lan hA hq hS hSf hl (t₁ := max t₀ (S - ⟨lam, hlam0.le⟩)) (max_lt ht₀ (tsub_lt_self hS0 (show (0 : ℝ) < lam from hlam0)))
  have hτ0 : t₀ < τ := (le_max_left _ _).trans_lt hτ1
  have hτ2 : (S : ℝ) - τ < lam := by
    have : (S : ℝ) < (τ : ℝ) + lam := NNReal.coe_lt_coe.2 (tsub_lt_iff_right' ((le_max_right _ _).trans_lt hτ1))
    linarith
  obtain ⟨z1, z2, z3⟩ := hsize τ hτS hτ2
  have hF := hFl s hs τ hτL
  obtain ⟨g, hg, m, e, V, O, κ, hstart⟩ := hst s hs τ hτL z1
  have hτlt : τ < S := by
    refine lt_of_le_of_ne hτS fun h => ?_
    rw [h] at hF hstart z3
    obtain ⟨t, y, h1, h2⟩ := beyond hA hF (by linarith) hρ hstart hS
    exact (hl t y h1).not_gt h2
  -- the picture
  set a₁ : ℝ≥0 := (S - τ) + ⟨lam, hlam0.le⟩ with ha₁
  have ea₁ : (a₁ : ℝ) = S - τ + lam := by show ((S - τ : ℝ≥0) : ℝ) + lam = _; rw [NNReal.coe_sub hτS]
  have ha : S < τ + a₁ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, ea₁]; linarith
  have hsm : ∀ v ≤ a₁, ‖cv (u.1.rest τ) v‖ < ρ := fun v hv => hrest τ hτS (by linarith) v (by
    have := NNReal.coe_le_coe.2 hv
    rw [ea₁] at this; linarith)
  obtain ⟨e', q, v₀, v₁, σ₀, σ₁, hsp⟩ := spot_at hK hA hd.field b1 b2 b3 b4 b5 hd.finish hτlt hS hS1 hl hq.2 hF (by linarith [min_le_left xS (1 - xS)]) (by linarith) (by linarith) hstart ha hsm
  refine ⟨g, hg, cmp u τ m, e', V, O, q, v₀, v₁, σ₀, σ₁, hsp, near_small hF z3 hn2 n1 hstart (sm τ ⟨hτ0, hτlt⟩) hη⟩

/-- **`GlueStep`.** -/
theorem glueStep : GlueStep := fun p hp _ x hG _ hd hgap hFl hSt _ hN =>
  glue_core (by linarith [hp.1.1]) (N28_1Fin.allGen_shift hG.sound.gen (N72_3Fin.collisionTime p x))
    (N61_2Fin.whole_rest ⟨hG.sound.life, hG.sound.valid, hG.sound.zero, hG.sound.cont⟩ hG.sound.gen (N72_3Fin.collisionTime p x)) hd hgap hFl hSt hN

end IGBlueprint.Lib.N72_7Fin.Fnr
