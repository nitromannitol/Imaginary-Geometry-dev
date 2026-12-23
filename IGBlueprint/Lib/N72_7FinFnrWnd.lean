import IGBlueprint.Lib.N72_7FinFnrLoc
import IGBlueprint.Lib.N72_7FinFnrBnk
import IGBlueprint.Lib.N72_7FinFnrDefs
import IGBlueprint.Lib.N72_5FinSec

/-!
# Node 72.7, `NearStep`: the clause `wind`

`wind_of`: with the argument of the chart from the two real logarithms (`N72_7FinFnrFld.pass_eq`: the one of the height of the bare word), the bank turns by `-π` against the chart
on the lap. Not random. The bank comes from its start, which is infinity in turns, down the wall to the foot, and runs on the lap to the left (`lap_turn`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fnr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (T Good real_cl)
open IGBlueprint.Lib.N72_5Fin (SecantLift chord_sec)
open IGBlueprint.Lib.N72_7Fin.Fot (oc)
open QuantumZipper (H Hbar)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : ConeCollision} {φ : SphereMap} {e : ℂ → ℝ} {q : ℝ}

theorem ex_cl {z : ℂ} (hz : 0 ≤ z.im) : exchange (pt z) ∈ closure half := N3_2.mapsTo_exchange (N4_5.pt_mem_closure_half hz)

theorem ex_up {z : ℂ} (hz : z ∈ H) : exchange (pt z) = pt (-z⁻¹) ∧ -z⁻¹ ∈ H := by
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
  refine ⟨N33_1Fin.exchange_pt h0, ?_⟩
  show 0 < (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.2 h0)

/-- The chart in its outward coordinate, on the open half-plane. -/
theorem zeta_up (hsub : φ '' half ⊆ half) {z : ℂ} (hz : z ∈ H) : φ (exchange (pt z)) = pt (localCoord (φ ∘ exchange) z) ∧ localCoord (φ ∘ exchange) z ∈ H := by
  have h1 : exchange (pt z) ∈ half := by rw [(ex_up hz).1]; exact ⟨_, (ex_up hz).2, rfl⟩
  obtain ⟨w, hw, e1⟩ := hsub ⟨_, h1, rfl⟩
  have h2 : localCoord (φ ∘ exchange) z = w := by show value (φ (exchange (pt z))) = w; rw [← e1]; rfl
  rw [h2]; exact ⟨e1.symm, hw⟩

theorem zeta_diff (hext : Extended φ half (φ '' half)) (hsub : φ '' half ⊆ half) : DifferentiableOn ℂ (localCoord (φ ∘ exchange)) H := fun z hz => by
  obtain ⟨h1, h2⟩ := ex_up hz
  have h3 : φ (pt (-z⁻¹)) ≠ pole := by rw [← h1, (zeta_up hsub hz).1]; exact OnePoint.coe_ne_infty _
  have h4 := hext.1.2.2.2.2 (-z⁻¹) ⟨_, h2, rfl⟩ h3
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hz)
  have h5 : DifferentiableAt ℂ (localCoord φ ∘ fun z : ℂ => -z⁻¹) z := h4.comp z (differentiableAt_inv hz0).neg
  refine (h5.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [N59_2Fin.isOpen_uh.mem_nhds hz] with w hw
  show value (φ (exchange (pt w))) = value (φ (pt (-w⁻¹)))
  rw [(ex_up hw).1]

theorem zeta_inj (hinj : InjOn φ (closure half)) {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (h : φ (exchange (pt z)) = φ (exchange (pt w))) : z = w :=
  OnePoint.coe_injective (N7_1C.exchange_injective (hinj (ex_cl hz) (ex_cl hw) h))

/-- The chart near the foot, in the outward coordinate. -/
theorem spot_flt (hext : Extended φ half (φ '' half)) (hinj : InjOn φ (closure half)) (hsub : φ '' half ⊆ half) (hq : q < 0)
    (hline : ∃ ε > 0, ∀ y ∈ Icc (q - ε) (q + ε), φ (realPt y) ∈ realPt '' Ioo (-1) 0) (hturn : Lift H (localCoord (φ ∘ exchange)) e)
    (hflat : Tendsto e (𝓝[H] ((-q⁻¹ : ℝ) : ℂ)) (𝓝 0)) :
    ∃ ρ : ℝ, Flt (localCoord (φ ∘ exchange)) e (-q⁻¹) ρ ∧ (∀ z ∈ Bl (-q⁻¹) ρ, φ (exchange (pt z)) = pt (localCoord (φ ∘ exchange) z)) ∧
      ∀ y : ℝ, |y - -q⁻¹| < ρ → ∃ r ∈ Ioo (-1 : ℝ) 0, localCoord (φ ∘ exchange) y = r := by
  obtain ⟨ε, hε, hl⟩ := hline
  set c := -q⁻¹ with hc
  have hc0 : 0 < c := by rw [hc]; exact neg_pos.2 (inv_lt_zero.2 hq)
  have hcq : -c⁻¹ = q := by rw [hc, inv_neg, neg_neg, inv_inv]
  have hFc : ContinuousOn (fun z : ℂ => φ (exchange (pt z))) {z | 0 ≤ z.im} :=
    hext.2.comp (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe).continuousOn fun z hz => ex_cl hz
  have hcm : (c : ℂ) ∈ {z : ℂ | 0 ≤ z.im} := by simp
  have hexr : ∀ y : ℝ, y ≠ 0 → exchange (pt (y : ℂ)) = realPt (-y⁻¹) := fun y hy => by
    rw [N33_1Fin.exchange_pt (by exact_mod_cast hy)]; show pt _ = pt _; push_cast; rfl
  have hφc : φ (exchange (pt (c : ℂ))) ≠ pole := by
    rw [hexr c hc0.ne', hcq]
    obtain ⟨r, -, e1⟩ := hl q ⟨by linarith, by linarith⟩
    rw [← e1]; exact OnePoint.coe_ne_infty _
  have h1 : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (c : ℂ), φ (exchange (pt z)) ≠ pole := (hFc _ hcm).eventually (isOpen_ne.mem_nhds hφc)
  obtain ⟨δ₁, hδ₁, k1⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have h2 : ∀ᶠ y : ℝ in 𝓝 c, -y⁻¹ ∈ Icc (q - ε) (q + ε) := by
    have h3 : ContinuousAt (fun y : ℝ => -y⁻¹) c := (continuousAt_inv₀ hc0.ne').neg
    refine h3.eventually (Icc_mem_nhds ?_ ?_) <;> dsimp only <;> rw [hcq] <;> linarith
  obtain ⟨δ₂, hδ₂, k2⟩ := Metric.eventually_nhds_iff.1 h2
  set ρ := min (min δ₁ δ₂) c with hρ
  have b1 : ρ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have b2 : ρ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hrep : ∀ z ∈ Bl c ρ, φ (exchange (pt z)) = pt (localCoord (φ ∘ exchange) z) := fun z hz => by
    have h3 : φ (exchange (pt z)) ≠ pole := k1 ⟨by rw [mem_ball, dist_eq_norm]; exact hz.2.trans_le b1, hz.1⟩
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h3
    have h4 : localCoord (φ ∘ exchange) z = w := by show value (φ (exchange (pt z))) = w; rw [← hw]; rfl
    rw [h4]; exact hw.symm
  have hreal : ∀ y : ℝ, |y - c| < ρ → ∃ r ∈ Ioo (-1 : ℝ) 0, localCoord (φ ∘ exchange) y = r := fun y hy => by
    have hy0 : y ≠ 0 := fun h => by
      rw [h, zero_sub, abs_neg, abs_of_pos hc0] at hy; exact absurd hy (not_lt.2 (min_le_right _ _))
    obtain ⟨r, hr, e1⟩ := hl _ (k2 (by rw [Real.dist_eq]; exact hy.trans_le b2))
    refine ⟨r, hr, ?_⟩
    show value (φ (exchange (pt (y : ℂ)))) = r
    rw [hexr y hy0, ← e1]; rfl
  refine ⟨ρ, ⟨lt_min (lt_min hδ₁ hδ₂) hc0, fun z hz => ?_, zeta_diff hext hsub, fun z hz w hw h => ?_, fun z hz => (zeta_up hsub hz).2, fun z hz => ?_, hturn, fun y hy => ?_, hflat⟩, hrep, hreal⟩
  · have h3 : ContinuousAt value (φ (exchange (pt z))) := N59_2Fin.continuousAt_value' (by rw [hrep z hz]; exact OnePoint.coe_ne_infty _)
    exact ContinuousAt.comp_continuousWithinAt (f := fun z : ℂ => φ (exchange (pt z))) h3 ((hFc z hz.1).mono fun w hw => hw.1)
  · exact zeta_inj hinj hz.1 hw.1 (by rw [hrep z hz, hrep w hw, h])
  · have h3 : φ (exchange (pt z)) ∈ closure half := by
      exact closure_mono hsub (hext.2.image_closure ⟨_, ex_cl hz.1, rfl⟩)
    rw [hrep z hz] at h3
    obtain ⟨w, hw, e1⟩ := N72_3Fin.Lap.cl_im h3 (OnePoint.coe_ne_infty _)
    rw [OnePoint.coe_injective e1]; exact hw
  · obtain ⟨r, -, e1⟩ := hreal y hy
    rw [e1]; exact Complex.ofReal_im r

/-- **The turn of the bank on the lap.** -/
theorem wind_of (hg : Good p x.1) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hext : Extended φ half (φ '' half))
    (hinj : InjOn φ (closure half)) (hsub : φ '' half ⊆ half) (hq : q < 0) (hfoot : φ (realPt q) = realPt d.foot)
    (hline : ∃ ε > 0, ∀ y ∈ Icc (q - ε) (q + ε), φ (realPt y) ∈ realPt '' Ioo (-1) 0) (hturn : Lift H (localCoord (φ ∘ exchange)) e)
    (hflat : Tendsto e (𝓝[H] ((-q⁻¹ : ℝ) : ℂ)) (𝓝 0)) {a : ℂ → ℝ}
    (ha : ∀ z ∈ H, a z = 2 * (Fm x.1.W (T p x.1) (localCoord (φ ∘ exchange) z)).arg + mm x.1.W (T p x.1) (localCoord (φ ∘ exchange) z) + e z) :
    ∃ α, SecantLift (banks p x .right) α ∧ ∃ ρ > 0, ∃ A : ℂ × ℂ → ℝ, (∀ z ∈ H, A (z, z) = a z) ∧
      (let B := {z : ℂ | 0 ≤ z.im ∧ ‖z - (-q⁻¹ : ℝ)‖ < ρ}
       let Δ := {z : ℂ × ℂ | z.1 ∈ B ∧ z.2 ∈ B ∧ (z.1 ≠ z.2 ∨ 0 < z.1.im)}
       ContinuousOn A Δ ∧ ∀ z ∈ Δ, z.1 ≠ z.2 → ArgOf (A z) ((localCoord (oc d φ) z.2 - localCoord (oc d φ) z.1) / (z.2 - z.1))) ∧
      ∀ y₁ y₂ : ℝ, y₂ < y₁ → y₁ ≤ -q⁻¹ → -q⁻¹ - ρ < y₂ → ∀ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t₂ ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t₁ = oc d φ (realPt y₁) →
        (banks p x .right).run t₂ = oc d φ (realPt y₂) → α t₁ t₂ = A (y₁, y₂) - π := by
  have g := hg.sound.gen
  obtain ⟨M, m1, m2, m3, m4⟩ := exists_tw (T := T p x.1) g (em_injb hg hd.rcd)
  obtain ⟨ρ₀, hF, hrep, hreal⟩ := spot_flt hext hinj hsub hq hline hturn hflat
  set ζ := localCoord (φ ∘ exchange) with hζ
  set c := -q⁻¹ with hc
  have hc0 : 0 < c := by rw [hc]; exact neg_pos.2 (inv_lt_zero.2 hq)
  have hcB : (c : ℂ) ∈ Bl c ρ₀ := ⟨by simp, by simpa using hF.pos⟩
  have hζc : ζ c = (d.foot : ℂ) := by
    have h1 : exchange (pt (c : ℂ)) = realPt q := by
      rw [N33_1Fin.exchange_pt (by exact_mod_cast hc0.ne')]
      show pt _ = pt _
      congr 1; rw [hc]; push_cast; rw [inv_neg, neg_neg, inv_inv]
    show value (φ (exchange (pt (c : ℂ)))) = _
    rw [h1, hfoot]; rfl
  obtain ⟨-, -, -, -, -, -, -, -, g8, -⟩ := hd.glu
  have h0 : N72_3Fin.Lap.em x.1.W (T p x.1) (ζ c) ≠ 0 := by
    rw [hζc]
    refine em_nz_of hg hd.rcd (by simp) fun h => ?_
    have h' : d.embed (realPt d.foot) = pole := h
    rw [h', cone_pole] at g8; exact one_disc g8
  have hG : ∀ z ∈ Bl c ρ₀, localCoord (oc d φ) z = Fm x.1.W (T p x.1) (ζ z) := fun z hz => by
    show value (d.embed (φ (exchange (pt z)))) = _
    rw [hrep z hz]; exact emb_val hg hd.rcd (hF.cl hz)
  obtain ⟨r, hr, A, a1, a2, a3, a4, a5⟩ := exists_A g m1 m2 m3 hF h0 hG ha
  set B := banks p x .right with hBd
  have hBs : B.Simple := (hs.2.2.1.1.1 .right).1
  obtain ⟨b1, b2⟩ := bank_ends hs .right
  obtain ⟨α, hα, -⟩ := chord_sec (R := B) hBs ⟨b1, b2, fun y hy => hs.2.2.1.2.2.1 (Or.inr (N57_2Fin.rim_of hy))⟩
  refine ⟨α, hα, r, hr.1, A, a1, ⟨a2, a3⟩, fun y₁ y₂ h12 h1c h2r t₁ ht₁ t₂ ht₂ e₁ e₂ => ?_⟩
  -- the two points of the lap
  have w1 : |y₁ - c| < r := by rw [abs_lt]; constructor <;> linarith [hr.1]
  have w2 : |y₂ - c| < r := by rw [abs_lt]; constructor <;> linarith [hr.1]
  obtain ⟨r₁, hr₁, z1⟩ := hreal y₁ (w1.trans_le hr.2)
  obtain ⟨r₂, hr₂, z2⟩ := hreal y₂ (w2.trans_le hr.2)
  obtain ⟨q1, q2⟩ := a5 y₁ y₂ w1 w2 h12
  rw [z1, z2, Complex.ofReal_re, Complex.ofReal_re] at q2
  have hyB : ∀ y : ℝ, |y - c| < r → (y : ℂ) ∈ Bl c ρ₀ := fun y hy => ⟨by simp, by rw [← Complex.ofReal_sub, Complex.norm_real]; exact hy.trans_le hr.2⟩
  have q3 : r₁ ≤ d.foot := by
    rcases h1c.lt_or_eq with h | h
    · have := (a5 c y₁ (by simpa using hr.1) w1 h).2
      rw [hζc, z1, Complex.ofReal_re, Complex.ofReal_re] at this; exact this.le
    · have : (r₁ : ℂ) = d.foot := by rw [← z1, h, hζc]
      exact (Complex.ofReal_injective this).le
  have e₁' : B.run t₁ = d.embed (realPt r₁) := by
    rw [e₁]; show d.embed (φ (exchange (pt (y₁ : ℂ)))) = _
    rw [hrep _ (hyB y₁ w1), z1]; rfl
  have e₂' : B.run t₂ = d.embed (realPt r₂) := by
    rw [e₂]; show d.embed (φ (exchange (pt (y₂ : ℂ)))) = _
    rw [hrep _ (hyB y₂ w2), z2]; rfl
  -- their times
  obtain ⟨t₀, ht₀, tₑ, htₑ, s1, s2, s3⟩ := bank_split hg hs hd
  have hEc : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h.2
  have hEi := N72_6Fin.emb_inj hg hd.rcd
  have hfo : d.foot ∈ Ioo (-1 : ℝ) 0 := hd.root.foot
  set F : ℝ → Sph := fun u => d.embed (realPt (d.foot + u * (-1 - d.foot))) with hFd
  have hFc : ContinuousOn F (Icc 0 1) :=
    hEc.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun u : ℝ => d.foot + u * (-1 - d.foot)))).continuousOn fun u _ => real_cl _
  have hn : -1 - d.foot ≠ 0 := by linarith [hfo.1]
  have hFi : InjOn F (Icc 0 1) := fun u _ v _ h => by
    have h3 : d.foot + u * (-1 - d.foot) = d.foot + v * (-1 - d.foot) := Complex.ofReal_injective (OnePoint.coe_injective (hEi (real_cl _) (real_cl _) h))
    exact mul_right_cancel₀ hn (add_left_cancel h3)
  have hFr : ∀ r : ℝ, F ((r - d.foot) / (-1 - d.foot)) = d.embed (realPt r) := fun r => by
    show d.embed (realPt _) = _; congr 2; rw [div_mul_cancel₀ _ hn]; ring
  have hneg : -1 - d.foot < 0 := by linarith [hfo.1]
  have hu : ∀ r : ℝ, -1 < r → r ≤ d.foot → (r - d.foot) / (-1 - d.foot) ∈ Icc (0 : ℝ) 1 := fun r h3 h4 =>
    ⟨div_nonneg_of_nonpos (by linarith) hneg.le, (div_le_one_of_neg hneg).2 (by linarith)⟩
  obtain ⟨o1, o2, o3⟩ := lap_order hBs ht₀.1.le htₑ.1 htₑ.2 hFc hFi s3 (hu r₁ hr₁.1 q3) (hu r₂ hr₂.1 (q2.le.trans q3)) ((div_lt_div_right_of_neg hneg).2 (by linarith))
    ⟨ht₁.1.le, ht₁.2.le⟩ ⟨ht₂.1.le, ht₂.2.le⟩ (e₁'.trans (hFr r₁).symm) (e₂'.trans (hFr r₂).symm)
  -- the bank in turns
  have hin : ∀ s ∈ Icc (0 : ℝ) t₂, B.run s ∈ d.embed '' closure half := fun s hs' => by
    rcases le_total s t₀ with h | h
    · have h3 : B.run s ∈ (B.part 0 t₀).trace := by rw [N60_4Fin.part_tr _ le_rfl ht₀.1.le ht₀.2.le]; exact ⟨s, ⟨hs'.1, h⟩, rfl⟩
      have hW : (d.walls .right).trace ⊆ closure half := (hd.root.walls .right).2.2.1.trans hd.root.sub
      rw [s2, map_tr (hEc.mono hW)] at h3
      exact image_mono hW h3
    · have h3 : B.run s ∈ (B.part t₀ tₑ).trace := by rw [N60_4Fin.part_tr _ ht₀.1.le htₑ.1 htₑ.2]; exact ⟨s, ⟨h, hs'.2.trans o3⟩, rfl⟩
      rw [s3] at h3
      obtain ⟨φ', hφ'⟩ := N62_7Fin.exists_clocked hFc
      rw [show (Curve.ofFun F).trace = _ from hφ'.trace] at h3
      obtain ⟨u, -, h4⟩ := h3
      exact ⟨_, real_cl _, h4⟩
  set P : ℝ → Sph := fun s => InverseOn d.embed (closure half) (B.run s) with hPd
  have hP : ∀ s ∈ Icc (0 : ℝ) t₂, P s ∈ closure half ∧ d.embed (P s) = B.run s := fun s hs' => N14_1.inverseOn_spec (hin s hs')
  have hPc : ContinuousOn P (Icc 0 t₂) :=
    (N14_1.continuousOn_inverseOn isClosed_closure.isCompact hEc hEi).comp (N60_4Fin.run_cont B).continuousOn hin
  have hEp : d.embed pole = pt 0 := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1
  have hI : ∀ s ∈ Icc (0 : ℝ) t₂, s ∈ unitInterval := fun s hs' => ⟨hs'.1, hs'.2.trans ht₂.2.le⟩
  have hP0 : P 0 = pole := hEi (hP 0 ⟨le_rfl, ht₂.1.le⟩).1 N17_2Chart.pole_mem (by rw [(hP 0 ⟨le_rfl, ht₂.1.le⟩).2, hEp]; exact b1)
  have hPp : ∀ s ∈ Ioo (0 : ℝ) t₂, P s ≠ pole := fun s hs' h => by
    have h3 := (hP s ⟨hs'.1.le, hs'.2.le⟩).2
    rw [h, hEp] at h3
    exact hs'.1.ne (hBs ⟨le_rfl, zero_le_one⟩ (hI s ⟨hs'.1.le, hs'.2.le⟩) (b1.trans h3))
  set γ : ℝ → ℂ := fun s => value (P s) with hγ
  have hγP : ∀ s ∈ Ioo (0 : ℝ) t₂, P s = pt (γ s) ∧ 0 ≤ (γ s).im := fun s hs' => by
    obtain ⟨w, hw, h3⟩ := N72_3Fin.Lap.cl_im (hP s ⟨hs'.1.le, hs'.2.le⟩).1 (hPp s hs')
    have h4 : γ s = w := by show value (P s) = w; rw [h3]; rfl
    rw [h4]; exact ⟨h3, hw⟩
  have hγB : ∀ s ∈ Ioo (0 : ℝ) t₂, d.embed (pt (γ s)) = B.run s := fun s hs' => by rw [← (hγP s hs').1]; exact (hP s ⟨hs'.1.le, hs'.2.le⟩).2
  have hval : ∀ s ∈ Ioo (0 : ℝ) t₂, value (B.run s) = Fm x.1.W (T p x.1) (γ s) := fun s hs' => by rw [← hγB s hs']; exact emb_val hg hd.rcd (hγP s hs').2
  have hv2 : value (B.run t₂) = Fm x.1.W (T p x.1) r₂ := by rw [e₂']; exact emb_val hg hd.rcd (by simp)
  have hnp : ∀ s ∈ Ico (0 : ℝ) 1, B.run s ≠ pole := fun s hs' h => hs'.2.ne (hBs ⟨hs'.1, hs'.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans b2.symm))
  have hy2 : N72_3Fin.Lap.em x.1.W (T p x.1) (r₂ : ℂ) ≠ 0 := em_nz_of hg hd.rcd (by simp) fun h => hnp t₂ ⟨ht₂.1.le, ht₂.2⟩ (e₂'.trans h)
  have hdom : ∀ s ∈ Ico (0 : ℝ) t₂, (s, t₂) ∈ secantDomain (Ico (0 : ℝ) 1) := fun s hs' => ⟨⟨hs'.1, hs'.2.trans ht₂.2⟩, ⟨ht₂.1.le, ht₂.2⟩, hs'.2⟩
  have hinf : Tendsto γ (𝓝[>] 0) (cocompact ℂ) := by
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
    have h3 : Tendsto P (𝓝[>] 0) (𝓝 pole) := by
      have h4 := hPc 0 ⟨le_rfl, ht₂.1.le⟩
      rw [ContinuousWithinAt, hP0] at h4
      exact h4.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT ht₂.1) Ioo_subset_Icc_self))
    refine h3.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht₂.1] with s hs' using (hγP s hs').1
  have fin := lap_turn (T := T p x.1) g m1 m2 m4 (y := r₂) (t := t₂) hy2 (γ := γ)
    (fun s hs' => (N59_2Fin.continuousAt_value' (hPp s hs')).comp_continuousWithinAt ((hPc s ⟨hs'.1.le, hs'.2.le⟩).mono Ioo_subset_Icc_self))
    (fun s hs' => ⟨(hγP s hs').2, fun h => hs'.2.ne (hBs (hI s ⟨hs'.1.le, hs'.2.le⟩) ⟨ht₂.1.le, ht₂.2.le⟩ (by rw [← hγB s hs', h, e₂']; rfl)),
      em_nz_of hg hd.rcd (hγP s hs').2 fun h => hnp s ⟨hs'.1.le, hs'.2.trans ht₂.2⟩ ((hγB s hs').symm.trans h)⟩) hinf (α := fun s => α s t₂)
    (hα.1.1.comp (f := fun s : ℝ => (s, t₂)) (by fun_prop) hdom)
    (fun s hs' => by have := hα.1.2 _ (hdom s ⟨hs'.1.le, hs'.2⟩); dsimp only at this; rwa [hval s hs', hv2] at this)
    (hα.2.1 b1 t₂ ht₂)
    (by
      have := hα.1.2 _ (hdom 0 ⟨le_rfl, ht₂.1⟩); dsimp only at this
      rwa [hv2, show B.run 0 = pt 0 from b1, show value (pt 0) = 0 from rfl, sub_zero] at this)
    t₁ ⟨ht₁.1, o2⟩ r₁ (by
      show value (P t₁) = _
      have h3 : P t₁ = realPt r₁ := by show InverseOn _ _ (B.run t₁) = _; rw [e₁']; exact N6_4Fin.inverseOn_eq hEi (real_cl _)
      rw [h3]; rfl) q2
  rw [fin, q1, z1, z2]

end IGBlueprint.Lib.N72_7Fin.Fnr
