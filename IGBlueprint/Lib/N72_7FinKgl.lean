import IGBlueprint.Lib.N72_7FinKglGlu
import IGBlueprint.Lib.N72_7FinFnrGls

/-!
# Node 72.7: `GlueP`

`first_real`: before the visit `S` of `f = 1 + foot` all visited real points are `< f`. For the first landing at or beyond `f` is in `(0, 1)` by `FlankAt`, and no real value is in
`(f, 1]`. `glueP`: the choice of the constants. The free line has one length `l` for all landings, so the size of the starts does not depend on the gap of the mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kgl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadSew
open IGBlueprint.Lib.N23_1 (radialCoverTip radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_3Fin.Roo (cv)
open IGBlueprint.Lib.N72_4Fin (fut Fut)
open IGBlueprint.Lib.N72_7Fin.Fnr hiding cmp_line beyond spot_at near_small glue_core
open IGBlueprint.Lib.N72_7Fin.Fkr (FlankAt Flanks LanP StartAt StartsAt SpotP GlueP)
open QuantumZipper (H Hbar)

theorem real_of {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])

/-- The first landing at or beyond a level which is reached at the time `S`. -/
theorem first_lan {r : Radial} (hA : AllGen r.W) {S : ℝ≥0} {s y : ℝ} (hS : cv r S = y) (hy : s ≤ y) : ∃ τ ≤ S, LanP r s τ := by
  have hc := cv_cont hA
  set E : Set ℝ≥0 := {t | (cv r t).im = 0 ∧ s ≤ (cv r t).re} with hE
  have hEc : IsClosed E := (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter (isClosed_le continuous_const (Complex.continuous_re.comp hc))
  have hSE : S ∈ E := ⟨by rw [hS, Complex.ofReal_im], by rw [hS, Complex.ofReal_re]; exact hy⟩
  have hτ := hEc.csInf_mem ⟨S, hSE⟩ (OrderBot.bddBelow E)
  refine ⟨sInf E, csInf_le (OrderBot.bddBelow E) hSE, ⟨_, hτ.2, real_of hτ.1⟩, fun t' ht' y hy => ?_⟩
  by_contra hn
  exact notMem_of_lt_csInf ht' (OrderBot.bddBelow E) ⟨by rw [hy, Complex.ofReal_im], by rw [hy, Complex.ofReal_re]; exact not_lt.1 hn⟩

/-- A landing with a free line is in `(0, 1)`. -/
theorem lan_mem {r : Radial} (hA : AllGen r.W) {t : ℝ≥0} {l y : ℝ} (hl : 0 < l) (hF : FlankAt r t l) (h : cv r t = y) : y ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨ν, -, n2⟩ := hF.line
  obtain ⟨h1, h2⟩ := n2 0 ⟨le_rfl, hl⟩
  have h3 := em_cv hA t 0
  rw [cv_zero (N28_1Fin.allGen_shift hA t), add_zero, h] at h3
  rw [show realPt 0 = pt 0 by show pt _ = _; rw [Complex.ofReal_zero], h3] at h1
  have h4 : y = ν 0 := by have := OnePoint.coe_injective h1; exact_mod_cast this
  rw [h4]; exact h2

/-- **Before the visit of `f` all visited real points are `< f`.** -/
theorem first_real {r : Radial} (hA : AllGen r.W) {S : ℝ≥0} {f l : ℝ} (hl : 0 < l) (hS : cv r S = f) (hS1 : ∀ t, cv r t = f → t = S)
    (hreal : ∀ (t : ℝ≥0) (y : ℝ), cv r t = y → y ∈ Icc (0 : ℝ) 1 → y ≤ f) (hF : ∀ t, LanP r f t → FlankAt r t l) : ∀ t < S, ∀ y : ℝ, cv r t = y → y < f := by
  obtain ⟨τ, -, hτ⟩ := first_lan hA hS le_rfl
  obtain ⟨y, y1, y2⟩ := hτ.1
  have h1 := lan_mem hA hl (hF τ hτ) y2
  have h2 : y = f := le_antisymm (hreal τ y y2 ⟨h1.1.le, h1.2.le⟩) y1
  have h3 : τ = S := hS1 τ (by rw [y2, h2])
  rw [← h3]; exact hτ.2

/-- **Landings just before the visit of `f`.** -/
theorem exists_lanP {r : Radial} (hA : AllGen r.W) {S t₁ : ℝ≥0} {f : ℝ} (hS : cv r S = f) (hb : ∀ t < S, ∀ y : ℝ, cv r t = y → y < f) (h1 : t₁ < S) :
    ∃ s : ℚ, (s : ℝ) ∈ Ioc 0 f ∧ ∃ τ, LanP r s τ ∧ t₁ < τ ∧ τ ≤ S := by
  have hc := cv_cont hA
  have hC : IsCompact (Icc 0 t₁ ∩ {t | (cv r t).im = 0}) := isCompact_Icc.inter_right (isClosed_eq (Complex.continuous_im.comp hc) continuous_const)
  have h0 : (0 : ℝ≥0) ∈ Icc 0 t₁ ∩ {t | (cv r t).im = 0} := ⟨⟨le_rfl, bot_le⟩, by show (cv r 0).im = 0; rw [cv_zero hA]; rfl⟩
  obtain ⟨a, ha, hmax⟩ := hC.exists_isMaxOn ⟨0, h0⟩ (Complex.continuous_re.comp hc).continuousOn
  have hmax' : ∀ t ≤ t₁, (cv r t).im = 0 → (cv r t).re ≤ (cv r a).re := fun t ht h => hmax ⟨⟨bot_le, ht⟩, h⟩
  have hfa : (cv r a).re < f := hb a (ha.1.2.trans_lt h1) _ (real_of ha.2)
  have ha1 : 0 ≤ (cv r a).re := by have := hmax' 0 bot_le h0.2; rwa [cv_zero hA, Complex.zero_re] at this
  obtain ⟨s, s1, s2⟩ := exists_rat_btwn hfa
  obtain ⟨τ, hτS, hτ⟩ := first_lan hA hS s2.le
  refine ⟨s, ⟨ha1.trans_lt s1, s2.le⟩, τ, hτ, ?_, hτS⟩
  by_contra hn
  obtain ⟨y, y1, y2⟩ := hτ.1
  have := hmax' _ (not_lt.1 hn) (by rw [y2, Complex.ofReal_im])
  rw [y2, Complex.ofReal_re] at this
  linarith

/-- The picture is small. -/
theorem near_small {p : ConeProfile} {u : DiskPair} {τ : ℝ≥0} {δ δ₁ ρ b η f l : ℝ} {g : HField} {m : SphereMap} {e : ℂ → ℝ} {V : Window} {O : Region} {κ : ℝ} {N : Set Sph}
    (hF : FlankAt u.1 τ l) (hb : b < l) (hn2 : δ < δ₁ / fullTurn) (n1 : ball (f : ℂ) η ⊆ OnePoint.some ⁻¹' N) (hstart : StartAt p δ ρ (aft p u τ) g m e V O κ)
    (sm : (∃ ν : ℝ → ℝ, MonotoneOn ν (Icc (u.1.W τ) (u.1.W τ + fullTurn * b)) ∧ ∀ θ ∈ Icc (u.1.W τ) (u.1.W τ + fullTurn * b), radialCoverInv u.1.W τ θ = ν θ) →
      ∀ z : ℂ, 0 ≤ z.im → ‖z - u.1.W τ‖ ≤ δ₁ → ‖radialCoverInv u.1.W τ z - ((u.1.W 0 + fullTurn * f : ℝ) : ℂ)‖ ≤ fullTurn * (η / 2)) (hη : 0 < η) :
    cmp u τ m '' closure half ⊆ N := by
  have hft := ft_pos
  obtain ⟨ν, w1, w2⟩ := hF.line
  have hmem : ∀ θ ∈ Icc (u.1.W τ) (u.1.W τ + fullTurn * b), (θ - u.1.W τ) / fullTurn ∈ Ico 0 l := fun θ hθ => by
    constructor
    · exact div_nonneg (by linarith [hθ.1]) hft.le
    · rw [div_lt_iff₀ hft]; nlinarith [hθ.2]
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
  obtain ⟨c, c1, c2, c3⟩ := pt_of hstart hz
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

/-- **From the starts at the landings to the picture**, for one pair. -/
theorem glue_core {p : ConeProfile} (hK : 0 < p.K) {𝒢 : Set HField} {u : DiskPair} (hA : AllGen u.1.W) (hw : N47_2Fin.Whole u.1) {d : ConeCollision} (hd : Fut p u d)
    (hFl : Flanks u.1 d.foot)
    (hSt : ∀ n : ℕ, ∃ ρ > 0, ∀ s : ℚ, (s : ℝ) ∈ Ioc 0 (1 + d.foot) → ∀ t, LanP u.1 s t → StartsAt p 𝒢 (1 / ((n : ℝ) + 1)) ρ (aft p u t))
    {N : Set Sph} (hN : N ∈ 𝓝 (realPt (1 + d.foot))) :
    ∃ g ∈ 𝒢, ∃ (φ : SphereMap) (e : ℂ → ℝ) (V : Window) (O : Region) (Q v₀ v₁ σ₀ σ₁ : ℝ), SpotP p (u.1.W 0) d g φ e V O Q v₀ v₁ σ₀ σ₁ ∧ φ '' closure half ⊆ N := by
  have hft := ft_pos
  have hroot := N72_4Fin.root_u hd
  obtain ⟨hq, -, hreal'⟩ := N72_3Fin.Roo.rf_of_root hw hA hroot
  obtain ⟨β, b1, b2, b3, b4, b5⟩ := root_clock hw hA hroot
  have hc := cv_cont hA
  obtain ⟨⟨S, hS, hS1⟩, l, hl0, hF⟩ := hFl
  set f : ℝ := 1 + d.foot with hf
  have hf0 : 0 < f := by linarith [hq.1]
  have hf1 : f < 1 := by linarith [hq.2]
  have hS : cv u.1 S = (f : ℂ) := hS
  have hS1 : ∀ t, cv u.1 t = (f : ℂ) → t = S := hS1
  have hreal : ∀ (t : ℝ≥0) (y : ℝ), cv u.1 t = y → y ∈ Icc (0 : ℝ) 1 → y ≤ f := fun t y h => (hreal' t y h).2
  have hb := first_real hA hl0 hS hS1 hreal (hF f ⟨hf0, le_rfl⟩)
  have hS0 : 0 < S := pos_iff_ne_zero.2 fun h => by
    rw [h, cv_zero hA] at hS
    exact hf0.ne (by exact_mod_cast hS)
  -- the neighbourhood
  obtain ⟨η, hη, n1⟩ := Metric.mem_nhds_iff.1 (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (show N ∈ 𝓝 (pt (f : ℂ)) from hN))
  obtain ⟨δ₁, hδ₁, t₀, ht₀, sm⟩ := small_right hA (S := S) (q := u.1.W 0 + fullTurn * f) (by rw [tip_cv, hS]; push_cast; ring) (by nlinarith)
    (fun t ht h => ht.ne (hS1 t (by rw [tip_cv] at h; push_cast at h; exact mul_left_cancel₀ ft_ne (add_left_cancel h))))
    (fun t ht h => by
      rw [tip_cv] at h
      have h9 : cv u.1 t = ((f + 1 : ℝ) : ℂ) := by
        refine mul_left_cancel₀ ft_ne (add_left_cancel (h.trans ?_))
        rw [show (2 * π : ℝ) = fullTurn from rfl]; push_cast; ring
      linarith [hb t ht _ h9]) (c := fullTurn * (l / 2)) (by positivity) (η := fullTurn * (η / 2)) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (lt_min hl0 (show (0 : ℝ) < 1 / 2 by norm_num)) (div_pos hδ₁ hft))
  have hn1 := hn.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hn3 := hn.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hn2 := hn.trans_le (min_le_right _ _)
  obtain ⟨ρ, hρ, hst⟩ := hSt n
  -- the times
  obtain ⟨lam₀, hlam₀, hrest⟩ := rest_small hA S hρ
  obtain ⟨lam₁, hlam₁, hclose⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := S)) (min f (1 - f)) (lt_min hf0 (by linarith))
  set lam := min lam₀ (lam₁ / 2) with hlam
  have hlam0 : 0 < lam := lt_min hlam₀ (half_pos hlam₁)
  have la : lam ≤ lam₀ := min_le_left _ _
  have lb : lam ≤ lam₁ / 2 := min_le_right _ _
  obtain ⟨s, hs, τ, hτL, hτ1, hτS⟩ := exists_lanP hA hS hb (t₁ := max t₀ (S - ⟨lam, hlam0.le⟩)) (max_lt ht₀ (tsub_lt_self hS0 (show (0 : ℝ) < lam from hlam0)))
  have hτ0 : t₀ < τ := (le_max_left _ _).trans_lt hτ1
  have hτ2 : (S : ℝ) - τ < lam := by
    have : (S : ℝ) < (τ : ℝ) + lam := NNReal.coe_lt_coe.2 (tsub_lt_iff_right' ((le_max_right _ _).trans_lt hτ1))
    linarith
  have hFτ := hF s hs τ hτL
  obtain ⟨g, hg, m, e, V, O, κ, hstart⟩ := hst s hs τ hτL
  have hτlt : τ < S := by
    refine lt_of_le_of_ne hτS fun h => ?_
    rw [h] at hFτ hstart
    obtain ⟨t, y, h1, h2, h3⟩ := beyond hA hFτ hl0 hn1.le hρ hstart hS
    exact (hreal t y h1 ⟨by linarith, h3.le⟩).not_gt h2
  -- the picture
  set a₁ : ℝ≥0 := (S - τ) + ⟨lam, hlam0.le⟩ with ha₁
  have ea₁ : (a₁ : ℝ) = S - τ + lam := by show ((S - τ : ℝ≥0) : ℝ) + lam = _; rw [NNReal.coe_sub hτS]
  have ha : S < τ + a₁ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_add, ea₁]; linarith
  have hsm : ∀ v ≤ a₁, ‖cv (u.1.rest τ) v‖ < ρ := fun v hv => hrest τ hτS (by linarith) v (by
    have := NNReal.coe_le_coe.2 hv
    rw [ea₁] at this; linarith)
  have hlast : ∀ v ≤ a₁, ∀ y : ℝ, cv u.1 (τ + v) = y → y ≤ f := fun v hv y hy => by
    rcases lt_or_ge (τ + v) S with h | h
    · exact (hb _ h y hy).le
    have h1 := NNReal.coe_le_coe.2 hv
    have h2 := NNReal.coe_le_coe.2 h
    rw [ea₁] at h1
    have h3 := hclose (x := τ + v) (by rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 h2)]; push_cast; linarith)
    rw [hy, hS, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
    have h4 := abs_lt.1 h3
    exact hreal _ y hy ⟨by linarith [min_le_left f (1 - f)], by linarith [min_le_right f (1 - f)]⟩
  obtain ⟨e', Q, v₀, v₁, σ₀, σ₁, hsp⟩ := spot_at hK hA hd.field b1 b2 b3 b4 b5 hd.finish hτlt hf.symm hf0 hS hS1 hb hlast hFτ hl0 hn3.le hn1.le hstart ha hsm
  exact ⟨g, hg, cmp u τ m, e', V, O, Q, v₀, v₁, σ₀, σ₁, hsp, near_small hFτ (half_lt_self hl0) hn2 n1 hstart (sm τ ⟨hτ0, hτlt⟩) hη⟩

/-- **`GlueP`.** -/
theorem glueP : GlueP := fun p hp _ x hG _ hd hFl hSt _ hN =>
  glue_core (by linarith [hp.1.1]) (N28_1Fin.allGen_shift hG.sound.gen (N72_3Fin.collisionTime p x))
    (N61_2Fin.whole_rest ⟨hG.sound.life, hG.sound.valid, hG.sound.zero, hG.sound.cont⟩ hG.sound.gen (N72_3Fin.collisionTime p x)) hd hFl hSt hN

end IGBlueprint.Lib.N72_7Fin.Kgl
