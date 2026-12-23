import IGBlueprint.Lib.N72_4FinDet
import IGBlueprint.Lib.N72_4FinTrn
import IGBlueprint.Lib.N72_3FinRooRay

/-!
# Node 72.4, `SeenStep`: the ray and the walls of one field

`rf_ae`: the first step of 72.3 (`Roo.rayStep`) with the walls `wa`, `wc` of the field. `ctp_ae`: the contacts of these walls and their sheets are seen.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit hK0)
open IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N55_1Fin
open IGBlueprint.Lib.N48_4Fin (strip crd)

/-- What the field gives of one ray and the two walls. -/
def Rfs (K ρ : ℝ) (a c : Passage) (e : PlaneRay) : Prop := ∃ (T : Set Lens) (j : ℤ), Sf (ρ = crit K) a c T (e.logInward j) ∧
  (K < 8 → ∀ x : ℝ, ∃ y < x, a.pos y ∈ range c.pos) ∧ N56_4Fin.Dr (e.logInward j) (fun s => -e.U s + j*fullTurn) ∧
  (e.logInward j).separator (fun s => -e.U s + j*fullTurn) (fun s => -e.V s + j*fullTurn)

/-- The strip path is the reciprocal of the ray (45.1, 46.3 and 53.4). -/
theorem inw_of (hS : StripLaw) {K : ℝ} {p : Seed} (hp : p.sector K) : inwardGraph K p (conicalPath K p) := by
  rcases lt_or_ge K 8 with h | h
  · rw [N56_4Fin.conical_low ⟨hp.1, h⟩]; exact hS.2 K p ⟨hp.1, h⟩ hp
  · rw [show conicalPath K p = highStrip K p from funext fun g => ite_eq_right (not_lt.2 h)]; exact hS.1 K p h hp

theorem rf_ae (hS : StripLaw) {K ρ μ : ℝ} (hK : 4 < K) (hr : crit K ≤ ρ) (hav : ρ < avoid K) (hp : (counterSource K ρ μ).sector K) :
    ∀ᵐ x ∂wpField (counterSource K ρ μ).r, Rfs K ρ (wa (counterSource K ρ μ) x.rep) (wc (counterSource K ρ μ) x.rep)
      (planeVersion ((counterSource K ρ μ).exteriorSeed K) (exteriorCoordinate (counterSource K ρ μ) K x)) := by
  have hl := N55_1Fin.lam_pos hK
  have hK0 : 0 < K := by linarith
  have hρ : 0 < ρ + 2 := by unfold crit at hr; linarith
  have hin := inw_of hS hp
  set p := counterSource K ρ μ with hpd
  have hq : p.q = dual K := rfl
  have hpr : p.r = (ρ + 2) * lam K := par_r hK
  have hhalf : period p.q / 2 = (crit K + 2) * lam K := by rw [hq, period_dual hK]; unfold crit; ring
  obtain ⟨hqg, -, -, -, -, -, -, -, hae, -⟩ := hin
  have m1 : ∀ᵐ x ∂wpField p.r, ρ ≠ crit K → ∀ l : Lens, l.occupied p (sectorWalls p x.rep) → l.scaled → ∀ x' : ℝ, x' ≠ 0 →
      ∀ z ∈ Qk 1 (wa p x.rep) (wc p x.rep) ∪ Ql 1 (wa p x.rep) (wc p x.rep), l.chart (realPt x') = packed z → (crd K p x.rep l).visits (realPt (-x'⁻¹)) ≤ 1 := by
    by_cases he : ρ = crit K
    · exact ae_of_all _ fun x h => absurd he h
    · have h1 : period p.q / 2 < ((1:ℤ):ℝ) * p.r := by
        rw [hhalf, hpr, Int.cast_one, one_mul]
        exact mul_lt_mul_of_pos_right (by linarith [lt_of_le_of_ne hr (Ne.symm he)]) hl
      exact (missk_rep hp h1).mono fun x h _ => h
  have m2 := missk_rep (k := 2) hp (by
    rw [hhalf, hpr]; push_cast
    nlinarith [mul_pos hρ hl, mul_le_mul_of_nonneg_right (show crit K + 2 ≤ ρ + 2 by linarith) hl.le])
  filter_upwards [sec_ae hp, N55_1Fin.viewStep K p hp, own_ae hp, m1, m2, N53_2Fin.base_ae hp, hae]
    with x G ⟨V, _⟩ hO b1 b2 hC ⟨⟨j, c1, c2, c3, c4, c5⟩, _⟩
  set e := planeVersion (p.exteriorSeed K) (exteriorCoordinate p K x)
  have hs : strip (e.logInward j).L = conicalPath K p x.rep := (N48_4Fin.packed_strip e j).symm.trans c1
  obtain ⟨T, hT, L, P⟩ := lens_path hp G hO c2 hs
  have hsame : ρ = crit K → (wc p x.rep).pos = deck 1 ∘ (wa p x.rep).pos := fun h => hC.same (by rw [hhalf, hpr, h])
  refine ⟨T, j, sf_of c2 hs V L P (fun h l hl => b1 h l (hT l hl).1 (hT l hl).2) (fun _ l hl => b2 l (hT l hl).1 (hT l hl).2) hsame ?_, fun h8 => ?_,
    ⟨c2, c3, c4⟩, c5⟩
  · have h1 : p.r < 2 * lam p.q := by
      rw [hpr, hq, show lam (dual K) = K / 4 * lam K by
        rw [lam_dual hK]; field_simp]
      unfold avoid at hav; nlinarith
    obtain ⟨s, -, t, -, h2⟩ := hC.far h1 0
    exact ⟨_, ⟨s, rfl⟩, t, h2.symm⟩
  · exact far_ends G.two.str (G.two.shape.2.2.2.2.2.2 h8).1.1

/-- **The contacts of the walls are seen.** -/
theorem ctp_ae {p : ConeProfile} (hp : Fit p) (T : GatePair → Set HField) (hT : Typical (dual p.K) T) :
    ∀ᵐ x ∂wpField (srcP p).r, Ctp (srcP p) T x.rep (wa (srcP p) x.rep) (wc (srcP p) x.rep) (gap p) := by
  obtain ⟨-, -, -, hs, hr⟩ := src_facts hp
  have hg := hs.2.2.1
  have hk := N40_2Rep.sector_q_lt hs
  set pp := srcP p with hpp
  obtain ⟨Φ, S, F, hW⟩ := N54_3Fin.walls_step hg hk
  have := IGBlueprint.Lib.N28_4Fin.isProb_plaw hg
  have hσ : pp.σ = chi (dual p.K) := rfl
  have ha : p.a₀ = π * chi (dual p.K) := by unfold ConeProfile.a₀ period; ring
  filter_upwards [N40_3Fin.of_plaw hg (contact_box hg hk (N54_2Fin.frame_pair hg F (3*π/2) (π/2)) T hT),
    N40_3Fin.of_plaw hg (contact_box hg hk (N54_2Fin.frame_pair hg F (π/2) (π/2)) T hT), hW] with x h1 h2 ⟨e1, e2⟩ σ j hj hgp s t hst
  have hwa : (wa pp x.rep).pos = (sheets pp (π/2) (S (π/2) x.rep) 0).pos := by rw [e1]; rfl
  have hwc : (wc pp x.rep).pos = (sheets pp (3*π/2) (S (3*π/2) x.rep) 0).pos := by rw [e2]; rfl
  have hd : ∀ (m : ℤ) (t : ℝ), (sheets pp (π/2) (S (π/2) x.rep) m).pos t = deck m ((wa pp x.rep).pos t) := fun m t => by
    rw [hwa]; show deck m _ = deck m (deck 0 _); rw [N72_3Fin.Roo.dz]
  have hexp : ∀ (n : ℤ) (z : ℂ), Complex.exp (deck n z) = Complex.exp z := fun n z => by
    unfold deck; rw [Complex.exp_add]
    have : Complex.exp ((fullTurn * n : ℝ) * Complex.I) = 1 := Complex.exp_eq_one_iff.2 ⟨n, by unfold fullTurn; push_cast; ring⟩
    first
      | rw [this, mul_one]
      | (push_cast at this ⊢; rw [this, mul_one])
  cases σ
  · have hgp' : 0 < j * p.r - p.a₀ := hgp
    obtain ⟨bN, -, -, h3⟩ := h1 0 j (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_natCast]
      rw [hσ, hr]; rw [ha] at hgp'; linarith) s t (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hd, ← hwc]; exact hst)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3
    refine ⟨bN, (sheets pp (π/2) (S (π/2) x.rep) j).project 0, (sheets pp (3*π/2) (S (3*π/2) x.rep) 0).project 0, fun r => ?_, fun r => ?_, fun δ hδ => ?_⟩
    rotate_left 2
    · have h4 := h3 δ hδ
      have h5 : (sheets pp (3*π/2) (S (3*π/2) x.rep) 0).offset - (sheets pp (π/2) (S (π/2) x.rep) j).offset = gap p .left j := by
        show -(3*π/2) * pp.σ - ((0:ℤ):ℝ) * pp.r - (-(π/2) * pp.σ - ((j:ℤ):ℝ) * pp.r) = j * p.r - p.a₀
        rw [hσ, hr, ha]; push_cast; ring
      rw [h5] at h4
      exact h4
    · show Complex.exp _ + 0 = _
      rw [add_zero, hd, hexp]
    · show Complex.exp _ + 0 = _
      rw [add_zero, ← hwc]; rfl
  · have hgp' : 0 < j * p.r - 0 := hgp
    obtain ⟨bN, -, -, h3⟩ := h2 0 j (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_natCast]
      rw [hr]; linarith) s t (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hd, hd, N72_3Fin.Roo.dz]; exact hst)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3
    refine ⟨bN, (sheets pp (π/2) (S (π/2) x.rep) j).project 0, (sheets pp (π/2) (S (π/2) x.rep) 0).project 0, fun r => ?_, fun r => ?_, fun δ hδ => ?_⟩
    rotate_left 2
    · have h4 := h3 δ hδ
      have h5 : (sheets pp (π/2) (S (π/2) x.rep) 0).offset - (sheets pp (π/2) (S (π/2) x.rep) j).offset = gap p .right j := by
        show -(π/2) * pp.σ - ((0:ℤ):ℝ) * pp.r - (-(π/2) * pp.σ - ((j:ℤ):ℝ) * pp.r) = j * p.r - 0
        rw [hr]; push_cast; ring
      rw [h5] at h4
      exact h4
    · show Complex.exp _ + 0 = _
      rw [add_zero, hd, hexp]
    · show Complex.exp _ + 0 = _
      rw [add_zero, ← hwa]; rfl

end IGBlueprint.Lib.N72_4Fin
