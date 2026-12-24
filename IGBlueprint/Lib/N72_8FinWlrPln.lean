import IGBlueprint.Lib.N72_8FinWlrLez
import IGBlueprint.Lib.N72_8FinRraFrs
import IGBlueprint.Lib.N72_4FinRfs

/-!
# Node 72.8, `WallRide`: the walls of the plane are led by strands at every time

`line_lez`: a conic line of the plane from the origin, for any good seed. A fresh visit is `Rra.fresh_sheet`. A visit which is not fresh is a contact of two different sheets of the
SAME line, so a gate pair sees it (`N72_4Fin.contact_box`), and both gate lines are good. `walls_lez`: the two walls `wa`, `wc` of the source.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Wlr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_4Fin (srcP src_facts flipP flip_typical contact_box)
open IGBlueprint.Lib.N55_1Fin (wa wc)
open Rra

variable {p : Seed} {C : Set Sample}

/-- **A conic line is led by a strand at every time.** -/
theorem line_lez (hp : p.good) (hq : p.q < 4) (hC : Carrier p.q C) {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray} (F : N54_2Fin.Frame p Φ S) (α : ℝ) :
    ∀ᵐ h ∂N28_4Fin.plaw p, ∀ s : ℝ, ∃ bN : Fin 2 × ℤ, Complex.exp ((sheets p α (S α h) 0).pos s) ∈ points (sheetWin bN.1) ∧
      Lez C p.q ((sheetAt bN.1 bN.2).field (sheetWin bN.1) p h) (fun r => Complex.exp ((sheets p α (S α h) 0).pos r)) s := by
  have hk : flowing p.q := ⟨hp.1, hq⟩
  have hg := N54_2Fin.frame_pair hp F α α
  have hP := IGBlueprint.Lib.N28_4Fin.isProb_plaw hp
  have hT : Typical p.q fun g => LineGood C p.q g ∩ LineGood C p.q (flipP g) := fun g hg =>
    (typical_lineGood hk hC g hg).and (flip_typical (typical_lineGood hk hC) g hg)
  have hF := ae_all_iff.2 fun bN : Fin 2 × ℤ => fresh_sheet hk hC hP (onSheet_conic hp hg 0 bN.1 bN.2)
  filter_upwards [hF, N72_4Fin.ae_sheet hp hq hg, contact_box hp hq hg _ hT, N28_4Fin.Rk.ae_isLine' hp hq hg] with h h1 h2 h3 h4 s
  set a := sheets p α (S α h) 0 with ha
  have hL : IsLine a := h4 0 α 0
  obtain ⟨bN, k1, k2, k3, -⟩ := h2 0 0 s s rfl
  have hA : ∀ m : ℤ, ((sheets p α (S α h) m).project 0).pos = fun r => Complex.exp (a.pos r) := fun m => funext fun r => by
    show Complex.exp (deck m _) + 0 = Complex.exp (deck 0 _)
    rw [add_zero, exp_deck, exp_deck]
  have hd : ∀ (m : ℤ) (r : ℝ), (sheets p α (S α h) m).pos r = deck m (a.pos r) := fun m r => by
    show deck m _ = deck m (deck 0 _); rw [N72_3Fin.Roo.dz]
  by_cases hf : (a.project 0).fresh s
  · have h5 := h1 bN 0 s
    simp only [show (sheetAt bN.1 bN.2).z = 0 from rfl, fromRay_plane] at h5
    refine ⟨bN, ?_, (lez_of_led (h5 hf k2 k3)).congr (hA 0)⟩
    have h6 : (a.project 0).pos s ∈ points (sheetWin bN.1) := k2
    rwa [show (a.project 0).pos s = _ from congrFun (hA 0) s] at h6
  · -- an earlier visit on another sheet
    have hcont : Continuous (a.project 0).pos := by rw [hA 0]; exact Complex.continuous_exp.comp hL.2.1
    have hzero : Tendsto (a.project 0).pos atBot (𝓝 0) := by
      rw [hA 0]; exact Complex.tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.2 hL.2.2.2.1)
    have hne : (a.project 0).pos s ≠ 0 := by rw [hA 0]; exact Complex.exp_ne_zero _
    have h6 := (not_congr (fresh_iff_first_visit (a := a.project 0) hL.1 hcont hzero hne k1.1)).1 hf
    push Not at h6
    obtain ⟨t, hts, h7⟩ := h6
    rw [hA 0] at h7
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h7
    have hn' : a.pos t = deck n (a.pos s) := by rw [hn]; unfold deck fullTurn; push_cast; ring
    have hr : 0 < p.r := N21_2.seed_r_pos hp
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [N72_3Fin.Roo.dz] at hn'
      exact hts.ne (hL.2.2.1 hn')
    rcases lt_or_gt_of_ne hn0 with h0 | h0
    · obtain ⟨bM, m1, -, m3⟩ := h3 n 0 (by
        have : (n : ℝ) * p.r < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast h0) hr
        show α * p.σ + n * p.r < α * p.σ + ((0 : ℤ) : ℝ) * p.r
        push_cast; linarith) s t (by
          show (sheets p α (S α h) n).pos s = a.pos t
          rw [hd, hn'])
      obtain ⟨-, g, G, Q, t₀, t₁, s₀, s₁, τ, σ, -, -, b1, -, -, b2, b3, -, -, -, -, -, b4, b5, -, -, b6⟩ := m3 1 one_pos
      refine ⟨bM, ?_, (lez_of_rail (g := flipP g) b1.2 b2 b3 b6 ⟨b4, b5⟩).congr (hA n)⟩
      have h8 : ((sheets p α (S α h) n).project 0).pos s ∈ points (sheetWin bM.1) := m1
      rwa [hA n] at h8
    · obtain ⟨bM, m1, -, m3⟩ := h3 0 n (by
        have : 0 < (n : ℝ) * p.r := mul_pos (by exact_mod_cast h0) hr
        show α * p.σ + ((0 : ℤ) : ℝ) * p.r < α * p.σ + n * p.r
        push_cast; linarith) t s (by
          exact hn'.trans (hd n s).symm)
      obtain ⟨-, g, G, Q, t₀, t₁, s₀, s₁, τ, σ, -, -, b1, -, -, b2, b3, -, b4, b5, -, -, -, -, -, b6, -⟩ := m3 1 one_pos
      refine ⟨bM, ?_, (lez_of_rail (g := g) b1.1 b2 b3 b6 ⟨b4, b5⟩).congr (hA n)⟩
      have h8 : ((sheets p α (S α h) 0).project 0).pos t ∈ points (sheetWin bM.1) := m1
      rw [hA 0] at h8
      have h9 : Complex.exp (a.pos t) = Complex.exp (a.pos s) := h7
      rw [← h9]; exact h8

/-- **The walls of the source are led by strands at all times.** -/
theorem walls_lez {p : ConeProfile} (hp : Fit p) (hC : Carrier (dual p.K) C) : ∀ᵐ x ∂wpField (srcP p).r, ∀ (σ : Side) (s : ℝ), ∃ bN : Fin 2 × ℤ,
    Complex.exp ((σ.select (wc (srcP p) x.rep) (wa (srcP p) x.rep)).pos s) ∈ points (sheetWin bN.1) ∧
      Lez C (dual p.K) ((sheetAt bN.1 bN.2).field (sheetWin bN.1) (srcP p) x.rep) (fun r => Complex.exp ((σ.select (wc (srcP p) x.rep) (wa (srcP p) x.rep)).pos r)) s := by
  obtain ⟨-, -, -, hs, -⟩ := src_facts hp
  have hg := hs.2.2.1
  have hk := N40_2Rep.sector_q_lt hs
  obtain ⟨Φ, S, F, hW⟩ := N54_3Fin.walls_step hg hk
  filter_upwards [N40_3Fin.of_plaw hg (line_lez hg hk hC F (3*π/2)), N40_3Fin.of_plaw hg (line_lez hg hk hC F (π/2)), hW] with x h1 h2 ⟨e1, e2⟩ σ s
  have hwa : (wa (srcP p) x.rep).pos = (sheets (srcP p) (π/2) (S (π/2) x.rep) 0).pos := by rw [e1]; rfl
  have hwc : (wc (srcP p) x.rep).pos = (sheets (srcP p) (3*π/2) (S (3*π/2) x.rep) 0).pos := by rw [e2]; rfl
  cases σ
  · show ∃ bN : Fin 2 × ℤ, Complex.exp ((wc (srcP p) x.rep).pos s) ∈ _ ∧ Lez _ _ _ (fun r => Complex.exp ((wc (srcP p) x.rep).pos r)) s
    rw [hwc]; exact h1 s
  · show ∃ bN : Fin 2 × ℤ, Complex.exp ((wa (srcP p) x.rep).pos s) ∈ _ ∧ Lez _ _ _ (fun r => Complex.exp ((wa (srcP p) x.rep).pos r)) s
    rw [hwa]; exact h2 s

end IGBlueprint.Lib.N72_8Fin.Wlr
