import IGBlueprint.Lib.N65_1FinArmLcl
import IGBlueprint.Lib.N65_1FinArmHgt
import IGBlueprint.Lib.N65_1FinArmFsx

/-!
# Node 65.1, `ArmStep`: the contacts of a bank at a good fusion

`Rdy`: what is used about a fusion and the arrival of one bank; every clause holds almost surely.
`Rdy.cnt`: the contact in the coordinates of a chord, with the image `y₀ ≠ 0`, and earlier contacts next to it.
`Rdy.acc`: the point `y₀` is a limit, from the side before it, of points which go to the line in the outer chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_1Fin.ArmS

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_4Fin (arr)
open IGBlueprint.Lib.N63_3Fin (nmap nrun nwrd nlyr Rep Str)
open IGBlueprint.Lib.N65_3Fin (yr)

/-- The heights which occur. -/
def hn (K : ℝ) (σ : Side) (n : ℕ) : ℝ := σ.sign * (lam (dual K) - n * (period (dual K) / 2))

/-- **What is used about the bank `t` of the fusion `d`.** -/
structure Rdy (U : Set (Word × (Curve × HField))) (d : Fusion) (t : Side) : Prop where
  known : N64_4Fin.Known d.K (Fusion.side d) t (farr d t) (intrinsic d t)
  str : ∃ S₀, ∀ j ≤ (farr d t).turns, ∃ X, Str (dual d.K) S₀ (nwrd (farr d t) j) (nlyr (farr d t) j) (nrun (farr d t) j) X
  evt : ∀ (σ : Side) (n j : ℕ) (x₁ q p₀ p p' r : ℚ) (m : ℚ × ℚ × ℚ) (α β : ℚ), |hn d.K σ n| < lam (dual d.K) → (0:ℝ) ≤ p₀ → (p₀:ℝ) ≤ p → (p:ℝ) < p' → (p':ℝ) < 1 →
    Evt d.K U (Fusion.side d) t j (hn d.K σ n) x₁ r q p₀ p p' (entry d m α β) (rootSigned d.K 0 (Fusion.unsigned d))
  mis0 : ∀ (j : ℕ) (x₁ r M a b : ℚ), (0:ℝ) < r → (0:ℝ) < a → (a:ℝ) ≤ b → (b:ℝ) < 1 → Mis (nmap (farr d t) j) (yr (farr d t) j) 0 x₁ r M a b
  misg : ∀ (j : ℕ) (σ : Side) (M' : ℕ) (α β : ℚ) (x₁ r M a b : ℚ), (0:ℝ) < r → (0:ℝ) < a → (a:ℝ) ≤ b → (b:ℝ) < 1 →
    Mis (nmap (farr d t) j) (yr (farr d t) j) (ge (outChart d) σ M' α β) x₁ r M a b
  fst : ∀ (j : ℕ) (q : Side) (y : ℚ), (0:ℝ) < y → ∀ y' ∈ Shr d, Fst (nmap (farr d t) j) (yr (farr d t) j) q y ≠ realPt y'
  tip : ∀ y' ∈ Shr d, (farr d t).stem.finish ≠ realPt y'

variable {U : Set (Word × (Curve × HField))} {d : Fusion} {t : Side}

theorem Rdy.rep (H : Rdy U d t) : Rep (farr d t) := by
  obtain ⟨S₀, h⟩ := H.str
  refine ⟨H.known.slit, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩ <;> obtain ⟨X, hX⟩ := h j hj
  · have h1 := hX.good.start; rw [hX.path] at h1
    show (nrun _ j).start = _
    rw [h1]; simp [realPt]
  · exact N63_3Fin.str_fin hX
  · rw [← hX.path]; exact hX.good.upper

theorem Rdy.arm (H : Rdy U d t) {j : ℕ} (hj : j ≤ (farr d t).turns) : N64_4Fin.Arm (nrun (farr d t) j) := by
  obtain ⟨S₀, h⟩ := H.str
  obtain ⟨X, hX⟩ := h j hj
  have R := H.rep
  have h1 : (nrun (farr d t) j).run 1 = pole := R.one j hj
  have hinj := hX.good.inj
  have hfin := hX.good.finite
  rw [hX.path] at hinj hfin
  refine ⟨fun x hx y hy e => ?_, ?_, h1, R.sub j hj⟩
  · rcases hx.2.eq_or_lt with h2 | h2 <;> rcases hy.2.eq_or_lt with h3 | h3
    · rw [h2, h3]
    · rw [h2, h1] at e; exact absurd e.symm (hfin y ⟨hy.1, h3⟩)
    · rw [h3, h1] at e; exact absurd e (hfin x ⟨hx.1, h2⟩)
    · exact hinj ⟨hx.1, h2⟩ ⟨hy.1, h3⟩ e
  · show (nrun _ j).run 0 = _
    rw [R.zero j hj]; simp [realPt]

/-- The contact in the coordinates of a chord. -/
structure Spot (d : Fusion) (t : Side) (T v y₀ : ℝ) (Λ : ℂ → ℂ) (Θ : ℝ → ℝ) (κ : ℕ → ℝ → ℝ) (j : ℕ) (τ x₀ R : ℝ) (ψ : ℝ → ℝ) : Prop where
  time : Theta (farr d t) (intrinsic d t) Λ Θ κ
  cnt : Cnt (farr d t) Θ T v j τ x₀ y₀
  loc : Lcl (farr d t) j x₀ y₀ R ψ
  ne : y₀ ≠ 0
  ray : 0 < (Fusion.side d).opp.sign * x₀

/-- The projection from the seed `i`. -/
theorem seed_cov (d : Fusion) (t : Side) : coverOut (-(farr d t).z⁻¹) = coverOut Complex.I := by
  show coverOut (-(-Complex.I⁻¹)⁻¹) = _
  rw [N64_4Fin.seedI, N64_4Fin.seedI]

theorem Rdy.spot (H : Rdy U d t) {T v y₀ : ℝ} (hT : T ∈ Ioo (0:ℝ) 1) (hv : (intrinsic d t).run T = realPt v) (hv0 : v ≠ 0) (hl : 0 < (Fusion.side d).sign * coverLap v)
    (hy : coverOut Complex.I (realPt v) = realPt y₀) (hS : y₀ ∈ Shr d) : ∃ Λ Θ κ j τ x₀ R ψ, Spot d t T v y₀ Λ Θ κ j τ x₀ R ψ := by
  have h := H.known
  obtain ⟨T', hT'⟩ := h.lift
  obtain ⟨Λ, g1, g2, g3, g4, g5, g6⟩ := N64_4Fin.exists_angle h.slit hT'
  have A : N64_4Fin.Ang (farr d t) Λ := ⟨g1, g2, g3, g4, g5, g6⟩
  have R := H.rep
  obtain ⟨Θ, κ, TT⟩ := exists_theta h A R
  have hcov : coverOut (-(farr d t).z⁻¹) ((intrinsic d t).run T) = realPt y₀ := by rw [seed_cov, hv]; exact hy
  have hx : coverOut (-(farr d t).z⁻¹) ((intrinsic d t).run T) ≠ realPt (farr d t).x := fun e =>
    H.tip y₀ hS (h.slit.finish.trans (e.symm.trans hcov))
  obtain ⟨j, τ, x₀, y₁, C, e⟩ := exists_cnt h A R TT hT hv hv0 hx
  have ey : y₁ = y₀ := inj_real (e.symm.trans hcov)
  subst ey
  obtain ⟨r, ψ, L⟩ := C.lcl h.slit
  have e1 : yr (farr d t) j = nrun (farr d t) j := ite_eq_left C.hj
  refine ⟨Λ, Θ, κ, j, τ, x₀, r, ψ, TT, C, L, ?_, (C.place h hl).1⟩
  have h0 := mis_use (R.sub j C.hj) (N63_3Fin.nmap_cont h.slit j) C.hτ C.run L.pos (fun x hx => ⟨_, L.real x hx⟩) C.img (ξ := 0)
    (fun x₁ r M a b h1 h2 h3 h4 => by rw [← e1]; exact H.mis0 j x₁ r M a b h1 h2 h3 h4)
  exact h0.symm

variable {T v y₀ : ℝ} {Λ : ℂ → ℂ} {Θ : ℝ → ℝ} {κ : ℕ → ℝ → ℝ} {j : ℕ} {τ x₀ R : ℝ} {ψ : ℝ → ℝ}

/-- **Earlier contacts at a good fusion.** -/
theorem Rdy.prev (H : Rdy U d t) (P : Spot d t T v y₀ Λ Θ κ j τ x₀ R ψ) (hS : y₀ ∈ Shr d) {θ δ : ℝ} (h0 : 0 ≤ θ) (hθ : θ < τ) (hδ : 0 < δ) (hδR : δ ≤ R) :
    ∃ τ' ∈ Ioo θ τ, ∃ x', (nrun (farr d t) j).run τ' = realPt x' ∧ |x' - x₀| < δ ∧ 0 < (Fusion.side d).sign * (ψ x' - y₀) := by
  have e1 : yr (farr d t) j = nrun (farr d t) j := ite_eq_left P.cnt.hj
  obtain ⟨τ', h1, x', h2, h3, h4⟩ := prev_hit (Ψ := nmap (farr d t) j) (H.arm P.cnt.hj) P.cnt.hτ P.cnt.run P.ray (fun y hy => by
    rw [P.cnt.img, ← e1]; exact H.fst j _ y hy y₀ hS) h0 hθ hδ
  refine ⟨τ', h1, x', h2, h3, ?_⟩
  have m0 : x₀ ∈ {x | |x - x₀| < R} := by show |x₀ - x₀| < R; simpa using P.loc.pos
  have m1 : x' ∈ {x | |x - x₀| < R} := h3.trans_le hδR
  have h5 := P.loc.at0
  cases hs : Fusion.side d <;> rw [hs] at h4 <;> simp only [Side.sign, Side.opp] at h4 ⊢
  · have := P.loc.mono m1 m0 (by linarith); rw [h5] at this; linarith
  · have := P.loc.mono m0 m1 (by linarith); rw [h5] at this; linarith

/-- **The point `y₀` is a limit of points which go to the line.** -/
theorem Rdy.acc (H : Rdy U d t) (P : Spot d t T v y₀ Λ Θ κ j τ x₀ R ψ) (hS : y₀ ∈ Shr d) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ Prior d y₀ ε, outChart d (realPt y) ∈ range realPt := by
  by_contra hcon
  push Not at hcon
  have h := H.known
  have e1 : yr (farr d t) j = nrun (farr d t) j := ite_eq_left P.cnt.hj
  obtain ⟨w, hw⟩ := hS
  obtain ⟨M, hM⟩ := exists_nat_gt |w|
  have hM' : outChart d (realPt y₀) ∈ realPt '' Icc (-(M:ℝ)) M := ⟨w, ⟨(abs_lt.1 hM).1.le, (abs_lt.1 hM).2.le⟩, hw⟩
  obtain ⟨α, hα1, hα2⟩ := exists_rat_btwn (show y₀ - ε < y₀ by linarith)
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn (show y₀ < y₀ + ε by linarith)
  set F : Set ℝ := {y | y ∈ Icc (α:ℝ) β ∧ outChart d (realPt y) ∈ realPt '' Icc (-(M:ℝ)) M} with hF
  have hmem : y₀ ∈ F := ⟨⟨hα2.le, hβ1.le⟩, hM'⟩
  have hside : ∀ y ∈ F, (Fusion.side d).sign * (y - y₀) ≤ 0 := fun y hy => by
    by_contra hc
    obtain ⟨w', -, hw'⟩ := hy.2
    exact hcon y ⟨not_le.1 hc, by rw [abs_sub_lt_iff]; constructor <;> linarith [hy.1.1, hy.1.2]⟩ ⟨w', hw'⟩
  have hge : ge (outChart d) (Fusion.side d) M α β = y₀ := by
    show (Fusion.side d).select (sInf F) (sSup F) = y₀
    cases hs : Fusion.side d <;> rw [hs] at hside <;> simp only [Side.sign] at hside
    · exact IsLeast.csInf_eq ⟨hmem, fun y hy => by have := hside y hy; linarith⟩
    · exact IsGreatest.csSup_eq ⟨hmem, fun y hy => by have := hside y hy; linarith⟩
  exact mis_use (H.rep.sub j P.cnt.hj) (N63_3Fin.nmap_cont h.slit j) P.cnt.hτ P.cnt.run P.loc.pos (fun x hx => ⟨_, P.loc.real x hx⟩) P.cnt.img
    (ξ := ge (outChart d) (Fusion.side d) M α β) (fun x₁ r M' a b h1 h2 h3 h4 => by rw [← e1]; exact H.misg j _ M α β x₁ r M' a b h1 h2 h3 h4) hge

end IGBlueprint.Lib.N65_1Fin.ArmS
