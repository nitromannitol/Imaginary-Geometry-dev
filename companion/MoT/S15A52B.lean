import IGBlueprint.Lib.N19_4FinRim
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N60_3FinWor
import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N80_4FinChn
import MoT.S03S2A
import MoT.S13C0

/-!
# 15.A52, part B: the left sector does not see the field near `1`

In the chart `1 - x/z` the point `1` is the old point `∞`; there the field has a strong logarithmic singularity, and nothing is known about its
length. But `1` lies on the right of the arm.

* `left_off`: a chord which does not visit `1` has a ball about `1` which meets no piece on the left of the chord.
* `sector_congr`: a function which vanishes on all pieces on the left can be added to the field without changing the left sector.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped Real

namespace MoT.S15A52

variable {γ : ℝ} {c : Curve} {p : Piece}

/-- The walls of the left sector. -/
abbrev lw (c : Curve) : Side → Curve := walls 0 fun _ : Fin 1 => c

theorem lw_left (c : Curve) : lw c .left = rayCurve .left := by simp [lw, walls, Side.select]
theorem lw_right (c : Curve) : lw c .right = c := by simp [lw, walls, Side.select]

theorem run_in (c : Curve) (t : ℝ) : c.run t ∈ c.trace := by
  by_cases h : t ∈ unitInterval
  · exact ⟨t, h, rfl⟩
  · by_cases h0 : t < 0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp only [Curve.run, dite_eq_right h, ite_eq_left h0]
      rw [dite_eq_left (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)]; rfl
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      simp only [Curve.run, dite_eq_right h, ite_eq_right h0]
      rw [dite_eq_left (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩)]; rfl

theorem ray_miss : realPt 1 ∉ (rayCurve .left).trace := by
  rintro ⟨t, ht, e⟩
  obtain ⟨ψ, hψ, h⟩ := Lib.N29_7Fin.run_ofFun (Lib.N14_1.continuousOn_rayFun .left) (S13C0.rayFun_inj .left)
  rw [S13C0.rayCurve_ofFun] at e
  have h1 : (Curve.ofFun (Lib.N14_1.rayFun .left)).run t = realPt 1 := e
  rw [h t ht] at h1
  have h2 := hψ.maps ht
  unfold Lib.N14_1.rayFun at h1
  split_ifs at h1 with h3
  · have h4 : Side.left.sign * ψ t / (1 - ψ t) = 1 := Complex.ofReal_injective (OnePoint.coe_injective h1)
    have h5 : Side.left.sign * ψ t / (1 - ψ t) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by simp only [Side.sign]; linarith [h2.1]) (by linarith)
    linarith
  · exact OnePoint.infty_ne_coe _ h1

/-- All boundary values of the chart of a piece lie on the walls. -/
theorem chart_mem (hp : IsPiece half (lw c) p) {y : Sph} (hy : y ∈ closure half) :
    p.F y ∈ p.U ∪ ((lw c .left).trace ∪ (lw c .right).trace) := by
  have hw : ∀ (s : Side) (t : ℝ), (lw c s).run t ∈ (lw c .left).trace ∪ (lw c .right).trace := fun s t => by
    cases s
    · exact Or.inl (run_in _ t)
    · exact Or.inr (run_in _ t)
  induction y using OnePoint.rec with
  | infty => right; exact ((hp.2 .left).1.2.2 : p.F OnePoint.infty = _) ▸ hw _ _
  | coe z =>
    have hz : 0 ≤ z.im := Lib.N27_4Fin.closure_half_im' hy
    rcases hz.eq_or_lt with h0 | h0
    · right
      have e : (z : Sph) = realPt z.re := congrArg pt (Complex.ext (by simp) (by simpa using h0.symm))
      rw [e]
      rcases lt_trichotomy z.re 0 with h | h | h
      · have := (hp.2 .left).2.2.2.2.2.2.2 (-z.re) (by linarith)
        rw [show Side.left.sign * -z.re = z.re by simp [Side.sign]] at this
        rw [this]; exact hw _ _
      · rw [h, show realPt 0 = pt 0 by simp [realPt], (hp.2 .left).1.2.1]; exact hw _ _
      · have := (hp.2 .right).2.2.2.2.2.2.2 z.re h
        rw [show Side.right.sign * z.re = z.re by simp [Side.sign]] at this
        rw [this]; exact hw _ _
    · exact Or.inl ((hp.2 .left).1.1.1.2.2.1.mapsTo ⟨z, h0, rfl⟩)

/-- **Near a point off the chord on the right ray there is no piece of the left sector.** -/
theorem left_off (h1 : realPt 1 ∉ c.trace) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, IsPiece half (lw c) p → ∀ z : ℂ, ‖z - 1‖ < ε → pt z ∉ p.U := by
  set K : Set Sph := (lw c .left).trace ∪ (lw c .right).trace with hK
  have hKc : IsClosed K := (Lib.N9_8.isClosed_trace _).union (Lib.N9_8.isClosed_trace _)
  have h1K : realPt 1 ∉ K := by
    rintro (h | h)
    · rw [lw_left] at h; exact ray_miss h
    · rw [lw_right] at h; exact h1 h
  have hO : IsOpen (pt ⁻¹' Kᶜ) := hKc.isOpen_compl.preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO (1 : ℂ) (by simpa [realPt] using h1K)
  refine ⟨ε, hε, fun p hp z hz hzU => ?_⟩
  set D : Set ℂ := Metric.ball 1 ε ∩ {w : ℂ | 0 < w.im} with hD
  have hcv : Convex ℝ D := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  have hDs : pt '' D ⊆ half \ K := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw.2, rfl⟩, hb hw.1⟩
  obtain ⟨y, -, hU⟩ := hp.1
  have hz' : pt z ∈ half \ K := connectedComponentIn_subset _ _ (hU ▸ hzU)
  have hzD : z ∈ D := by
    obtain ⟨w, hw, e⟩ := hz'.1
    obtain rfl := OnePoint.coe_injective e
    exact ⟨by rwa [mem_ball_iff_norm], hw⟩
  have hDU : pt '' D ⊆ p.U := by
    have e : p.U = connectedComponentIn (half \ K) (pt z) := by
      rw [hU]; exact connectedComponentIn_eq (hU ▸ hzU)
    rw [e]
    exact (hcv.isPreconnected.image pt OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn ⟨z, hzD, rfl⟩ hDs
  have hcl : realPt 1 ∈ closure (pt '' D) := by
    refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨1, ?_, by show pt 1 = pt ((1 : ℝ) : ℂ); rw [Complex.ofReal_one]⟩
    refine Metric.mem_closure_iff.2 fun δ hδ => ?_
    set t := min (ε / 2) (δ / 2)
    have ht : 0 < t := by positivity
    have hn : ‖(1 : ℂ) + t * Complex.I - 1‖ = t := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    refine ⟨1 + t * Complex.I, ⟨?_, by simpa using ht⟩, ?_⟩
    · rw [mem_ball_iff_norm, hn]; exact (min_le_left _ _).trans_lt (by linarith)
    · rw [dist_comm, dist_eq_norm, hn]; exact (min_le_right _ _).trans_lt (by linarith)
  have hC : IsClosed (p.F '' closure half) :=
    (isClosed_closure.isCompact.image_of_continuousOn (hp.2 .left).1.1.2).isClosed
  have hsub : pt '' D ⊆ p.F '' closure half := hDU.trans fun u hu => by
    obtain ⟨v, hv, rfl⟩ := (hp.2 .left).1.1.1.2.2.1.surjOn hu
    exact ⟨v, subset_closure hv, rfl⟩
  obtain ⟨v, hv, e⟩ := hC.closure_subset_iff.2 hsub hcl
  rcases chart_mem hp hv with h | h
  · rw [e] at h
    have h2 : realPt 1 ∈ half := (connectedComponentIn_subset _ _ (hU ▸ h)).1
    obtain ⟨w, hw, e'⟩ := h2
    have e2 : w = ((1 : ℝ) : ℂ) := OnePoint.coe_injective e'
    have hw' : 0 < w.im := hw
    rw [e2] at hw'; simp at hw'
  · rw [e] at h; exact h1K h

/-- The chart of a piece, on the plane. -/
theorem piece_conf (hp : IsPiece half (lw c) p) :
    Conf (localCoord p.F) hWin hWin ∧ ∀ z ∈ points hWin, pt (localCoord p.F z) ∈ p.U := by
  obtain ⟨y, -, hU⟩ := hp.1
  have hsub : p.U ⊆ half := hU ▸ (connectedComponentIn_subset _ _).trans sdiff_subset
  have hpole : pole ∉ p.U := fun h => by
    obtain ⟨w, -, e⟩ := hsub h; exact OnePoint.coe_ne_infty _ e
  obtain ⟨h1, h2, h3⟩ := S13C0.chart_fin (hp.2 .left).1 hpole
  refine ⟨⟨h2, h3.injOn, fun z hz => ?_⟩, fun z hz => h3.mapsTo hz⟩
  obtain ⟨w, hw, e⟩ := hsub (h3.mapsTo hz)
  rw [← OnePoint.coe_injective e]; exact hw

/-- A function which vanishes on the piece does not change the field of the piece. -/
theorem chg_same (hp : IsPiece half (lw c) p) (h : HField) {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin)) (h0 : ∀ z, pt z ∈ p.U → u z = 0) :
    chg γ hWin (localCoord p.F) (h + regular hWin u) = chg γ hWin (localCoord p.F) h := by
  obtain ⟨h1, h2⟩ := piece_conf hp
  rw [S03S2.chg_add γ h1 h hu, S03S2.reg_congr (g := fun _ => 0) fun z hz => h0 _ (h2 z hz)]
  refine S03S2.fext fun φ => ?_
  rw [S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont continuousOn_const)]
  simp

/-- The half-plane with one chord, as a chain. -/
abbrev one (h : HField) (c : Curve) : RawChain (Dec hWin 1) := RawChain.single (h, fun _ => c)

theorem of_same {h h' : HField} (H : ∀ p, IsPiece half (lw c) p → chg γ hWin (localCoord p.F) h' = chg γ hWin (localCoord p.F) h) {d : CutData}
    (hd : d.Of γ half (walls 0) (one h c)) : d.Of γ half (walls 0) (one h' c) := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  have hs : ∀ (g g' : HField) i, (one g c i).map Prod.fst = (one g' c i).map Prod.fst := fun g g' i => by
    by_cases hi : i = 0 <;> simp [one, RawChain.single, hi]
  refine ⟨fun m l' g hm => ?_, h2, fun i l k e hi q hq => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨l, k, e, he, hq, hg⟩ := h1 m l' g hm
    obtain ⟨hi, e'⟩ := S13C0.single_eq he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    refine ⟨0, h', fun _ => c, by simp [one, RawChain.single, hi], hq, ?_⟩
    rw [hg]; exact (H _ hq).symm
  · obtain ⟨hi', e'⟩ := S13C0.single_eq hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exact h3 i 0 h (fun _ => c) (by simp [one, RawChain.single, hi']) q hq
  · have hl : ∀ i, lab (one h' c) i = lab (one h c) i := fun i => by unfold lab; rw [hs h' h i]
    rw [hl, hl]; exact h4 m m' hm hm'

/-- **Fields which agree in the charts of all pieces on the left have the same left sector.** -/
theorem sector_same (hs : c.Simple) (ho : ∀ s, S13C0.Outwards c s) {h h' : HField}
    (H : ∀ p, IsPiece half (lw c) p → chg γ hWin (localCoord p.F) h' = chg γ hWin (localCoord p.F) h) :
    sector γ 0 (one h' c) = sector γ 0 (one h c) := by
  have hg : ∀ (g : HField) j l k (e : Fin 1 → Curve), one g c j = some (l, k, e) → S13C0.GoodWalls (walls 0 e) := fun g j l k e he => by
    obtain ⟨-, e'⟩ := S13C0.single_eq he
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    exact S13C0.goodWalls_chord (c := fun _ => c) hs ho _
  obtain ⟨⟨d, hd⟩, h1⟩ := S13C0.sector_chain (γ := γ) (S13C0.labelled_single (h, fun _ : Fin 1 => c)) 0 (hg h)
  obtain ⟨-, h2⟩ := S13C0.sector_chain (γ := γ) (S13C0.labelled_single (h', fun _ : Fin 1 => c)) 0 (hg h')
  exact (h2 d (of_same H hd)).trans (h1 d hd).symm

/-- **A function which vanishes on the pieces on the left does not change the left sector.** -/
theorem sector_congr (hs : c.Simple) (ho : ∀ s, S13C0.Outwards c s) (h : HField) {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin))
    (h0 : ∀ p, IsPiece half (lw c) p → ∀ z, pt z ∈ p.U → u z = 0) :
    sector γ 0 (one (h + regular hWin u) c) = sector γ 0 (one h c) :=
  sector_same hs ho fun p hp => chg_same hp h hu (h0 p hp)

end MoT.S15A52
