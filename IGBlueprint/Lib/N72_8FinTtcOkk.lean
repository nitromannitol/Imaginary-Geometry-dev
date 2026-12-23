import IGBlueprint.Lib.N72_8FinTtcCrc
import IGBlueprint.Lib.N72_6FinCelBnk
import IGBlueprint.Lib.N59_2FinCovA

/-!
# Node 72.8, `TurnCone`: the data from the hypotheses

`ok_of`: a stage at a cut (`CutStageT`), with tests below `tameW` and `cutTest E`, gives data `Dat` with `Dat.Ok`; the rest of the strand is a sample of `E`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_8Fin IGBlueprint.Lib.N72_8Fin.Tsn
open IGBlueprint.Lib.N72_3Fin (Fit T Good)
open IGBlueprint.Lib.N72_5Fin (WalkTests Full)

/-- A point of the open half-plane and a point of the line are not over one point. -/
theorem cone_sep {v : ℂ} (hv : v ∈ H) {c : ℝ} (hc : c ≠ 0) : coneProjection (pt v) ≠ coneProjection (realPt c) := fun e => by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  rw [N72_6Fin.cone_pt (ne0 hv), show realPt c = pt (c : ℂ) from rfl, N72_6Fin.cone_pt hc'] at e
  have h1 := congrArg norm (OnePoint.coe_injective e)
  rw [Complex.norm_exp, Complex.norm_exp] at h1
  have h2 := Real.exp_injective h1
  rw [N59_2Fin.coverTurn_re, N59_2Fin.coverTurn_re, Complex.ofReal_im, zero_div] at h2
  linarith [div_pos (show 0 < v.im from hv) (Complex.normSq_pos.2 (ne0 hv))]

theorem ok_of {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {s : Side} {X : Curve} {t : ℝ} {w : Word} {e : ℕ → ℝ} {g : HField} {Y : Stage}
    {R : Receiver} {q : ℝ} {W : Window} {l r : ℝ} {σ ν : ℝ → ℝ} {E : Set StS} (hp : Fit p) (hEn : ∀ w X h, (w, (X, h)) ∈ E → Ttl.Nice (dual p.K) w X h)
    (hS1 : ∀ b u, S b u ⊆ tameW (dual p.K) b u) (hS2 : ∀ b u, S b u ⊆ cutTest E (dual p.K) b u) (hg : Good p x.1) (hd : d.record p x) (ho : (d.old .right).Simple)
    (hl : ∃ z : ℝ, X.run t = realPt z ∧ z ≠ 0) (hE : (w, (Y, g)) ∈ E) (hc : CutStageT p S x d s X t ⟨w, e, g, Y⟩ R q W l r σ ν) :
    ∃ U f a b O V G A lB rB q₀ w₀ v s₀ s₁ Z α w₁ X₁ h κ, (w₁, (X₁, h)) ∈ E ∧
      Dat.Ok ⟨p, S, x, d, s, X, t, w, e, g, Y, R, q, W, l, r, σ, ν, U, f, a, b, O, V, G, A, lB, rB, q₀, w₀, v, s₀, s₁, Z, α, w₁, X₁, h, κ⟩ := by
  have hfin : (d.old .right).finish = pole := ((N72_5Fin.rec_old hg hd).1.1.1 .right).2.2.trans hg.old_lift.start
  have hz : ∀ o ∈ Ioo (0 : ℝ) 1, (d.old .right).run o ≠ pt 0 ∧ (d.old .right).run o ≠ pole := fun o ho' =>
    ⟨N72_7Fin.old_ne hg hd .right ⟨o, Ioo_subset_Icc_self ho', rfl⟩, fun e1 => ho'.2.ne (ho (Ioo_subset_Icc_self ho') ⟨zero_le_one, le_rfl⟩ (e1.trans hfin.symm))⟩
  have hroot := hc.root
  have h0b : (0 : ℝ) ∈ R.base := by
    have h1 := hc.ctr; have h2 := hc.rad
    unfold Receiver.base; rw [h1]; constructor <;> linarith
  have hold := hc.old 0 h0b
  obtain ⟨lB, hlB, rB, hrB, hA, U, f, a, b, u, O, V, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, n, hn, hθ, hK, c, hc', q₀, hq₀, w₀, hw₀,
    k1, k2, k3, k4, v, hv, k5, k6, j, s₀, hs₀, s₁, hs₁, j1, j2⟩ := hc.cutT
  obtain ⟨t1, t2⟩ := hS1 b u h13
  have v0 : 0 ≤ q₀ := hc'.1.trans hq₀.1
  have v1 : v < 1 := hv.2.trans_le hw₀.2
  have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨v0.trans hv.1.le, v1.le⟩
  have hvO : (Outward.result (dual p.K) b u G).state.past.run v ∈ O := k2 (by
    rw [N15_1.trace_part _ v0 (hv.1.trans hv.2).le hw₀.2]; exact ⟨v, Ioo_subset_Icc_self hv, rfl⟩)
  have hν := hc.oldi h0b
  have hcut : (Outward.result (dual p.K) b u G).state.past.run v ∈ half := by
    by_contra hn'
    obtain ⟨y, hy⟩ := line_of (t1 ⟨v, hv01, rfl⟩) hn' (t2 v ⟨hv01.1, v1⟩)
    have b1 := h10 y (by rw [← hy]; exact hvO)
    rw [← hy, k5, N1_2.isRegion_half.1.frontier_eq] at b1
    obtain ⟨y', hy'⟩ := line_of b1.1 b1.2 (hz _ hν).2
    obtain ⟨z, hz', ez⟩ := hroot
    refine cone_sep hz' (c := y') (fun e0 => (hz _ hν).1 (by rw [hy', e0]; show pt ((0 : ℝ) : ℂ) = pt 0; rw [Complex.ofReal_zero])) ?_
    rw [ez, ← hy']; exact hold
  obtain ⟨Z, α, w₁, X₁, h, κ, m1, m2⟩ := hS2 b u h13 n hn _ hθ c hc' k1 v ⟨hq₀.1.trans_lt hv.1, v1⟩ hcut k6 j s₀ ⟨hs₀.1, hs₀.2.trans_lt hv.1⟩ s₁ ⟨hv.2.trans_le hs₁.1, hs₁.2⟩ j1 j2
  exact ⟨U, f, a, b, O, V, G, (Outward.result (dual p.K) b u G).state.past, lB, rB, q₀, w₀, v, s₀, s₁, Z, α, w₁, X₁, h, κ, m1, {
    fit := hp, st := hc.toCutStage, stay := hc.stay, sl := hc.sl, nice := hEn _ _ _ hE, nice₁ := hEn _ _ _ m1, simB := ho, zerB := hz, land := hl, chart := h1, sub := h2, inj := h3
    lift := h4, hts := h8, mks := h9, bdr := h10, opn := h11, win := h12, fldV := h14, tr := t1, fin := t2, inside := hK, hlB := hlB.1, hlr := hlB.2.trans hrB.1, hrB := hrB.2
    base := hA, hq₀ := v0, hqv := hv.1, hvw := hv.2, hw₀ := hw₀.2, hs₀ := hs₀, hs₁ := hs₁, trO := k2, map := k3, at_ := k5, cut := hcut, rest := m2 }⟩

end IGBlueprint.Lib.N72_8Fin.Ttc
