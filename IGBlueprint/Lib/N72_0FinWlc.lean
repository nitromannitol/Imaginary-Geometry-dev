import IGBlueprint.Lib.N72_0FinWlb

/-!
# Node 72.0: the banks of the rest of a path between two walls: the comparison

`walls_side`: near the target the right bank is what the chart `E` takes to the lower wall, the left bank what it takes to the upper wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Wls

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N57_2Fin (Is rim_of of_rim disk_open)
open IGBlueprint.Lib.N47_2Fin (pre_of_ordered free_dense prec_iff run_mem contact_of rim_trace)
open IGBlueprint.Lib.N72_3Fin.Roo (Hc H_sub closed_Hc)
open IGBlueprint.Lib.N72_3Fin.Lap (cha cha_diff cha_inj cha_mem cha_tend cu)

variable {a c : Passage} {d : InwardLift} {τ : ℝ} {E : ℂ → ℂ} {y : ℝ≥0 → ℂ} {P : Set ℂ} {X : Curve} {κ : ℝ≥0 → ℝ} {Z : BankPair}

theorem wl_two {p : ℂ} (h : p ∈ Wl a c) (s : Side) : p ∈ range (wal s a c).pos ∨ p ∈ range (wal s.opp a c).pos := by
  cases s; exacts [h.symm, h]

theorem wal_line (S : N48_4Fin.Str a c) (s : Side) : N29_1.ProperLine (wal s a c).pos := by cases s; exacts [S.lc, S.la]

/-- Off the contacts a bank is not on the wrong wall. -/
theorem side_free (hE : Ey d τ E y P) (S : Sl a c d) (h : Crv X y κ) (hZ : Is Z X) {B : ℝ} (hlow : ∀ M, ∃ R, ∀ z ∈ Hc, R < z.im → (E z).re < M)
    (hB : ∀ z ∈ H, B < z.im → (gp z ∈ Z.rim ↔ E z ∈ Wl a c)) (s : Side) {z : ℂ} (hz : z ∈ H) (hzB : B < z.im)
    (hm : gp z ∈ (Z s).trace) (hn : gp z ∉ Z.contacts) : E z ∈ range (wal s a c).pos := by
  by_contra hcon
  have hO := hZ.ord
  have hP := pre_of_ordered hO
  obtain ⟨C, ⟨hC, hzC⟩, -⟩ := hO.2.2.2.1 s _ ⟨hm, hn⟩
  obtain ⟨-, -, -, f, hf⟩ := id hC
  have hU := hZ.disk C hC
  have hft := hf.2 s
  rw [← hft] at hzC
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, e₁⟩ := hzC
  obtain ⟨β, hβ, hβI, hβr⟩ := N72_3Fin.Lap.bank_par hO hC hf s
  -- the chart of the disk, seen in the logarithmic plane
  let g : Sph → ℂ := gc
  let Φ : ℂ → ℂ := fun w => E (g (f (pt w)))
  have hgw : ∀ w ∈ H, g (f (pt w)) ∈ H ∧ f (pt w) ∈ C.U := fun w hw => by
    have h1 := cha_mem hf.1 hU hw
    exact ⟨gp_half.1 (by rw [gp_gc (N72_3Fin.Lap.half_ne (hU h1))]; exact hU h1), h1⟩
  have hgd : DifferentiableOn ℂ (fun w => g (f (pt w))) H := (cha_diff hf.1 hU).div_const _
  have hgi : InjOn (fun w => g (f (pt w))) H := fun w hw w' hw' e => cha_inj hf.1 hU hw hw' (by
    have := congrArg (fun z : ℂ => z * (fullTurn : ℂ)) e
    have h2 : N59_2Fin.wc (f (pt w)) = N59_2Fin.wc (f (pt w')) := by simpa [g, gc, div_mul_cancel₀ _ ft_ne] using this
    exact h2)
  have hΦd : DifferentiableOn ℂ Φ H := hE.hol.comp hgd fun w hw => (hgw w hw).1
  have hΦi : InjOn Φ H := fun w hw w' hw' e => hgi hw hw' (hE.inj _ (hgw w hw).1 _ (hE.sub (hgw w' hw').1) e)
  have hΦm : MapsTo Φ H (a.gapRegion c) := by
    have ho : IsOpen (Φ '' H) := SmallGammaGeodesics.CC.isOpen_image_conf QuantumZipper.isOpen_H hΦd hΦi
    refine mapsTo_iff_image_subset.2 (inner_gap S.str ho ?_)
    rintro _ ⟨w, hw, rfl⟩
    by_contra h1
    refine out_fill hE hlow S h (hgw w hw).1 h1 ?_
    rw [gp_gc (N72_3Fin.Lap.half_ne (hU (hgw w hw).2)), ← hZ.fill]
    exact Or.inl (mem_iUnion₂.2 ⟨C, hC, (hgw w hw).2⟩)
  -- the boundary values
  have hfc : Continuous fun x : ℝ => f (realPt x) :=
    hf.1.1.1.2.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun x => N9_8.realPt_mem_closure_half x
  have hx0 : f (realPt x₁) ≠ pt 0 := by rw [e₁]; exact gp_ne z
  have hgz : g (f (realPt x₁)) = z := by show gc _ = z; rw [e₁, gc_gp]
  have hgc : ContinuousAt (fun x : ℝ => g (f (realPt x))) x₁ :=
    ((gc_cont _ hx0).continuousAt (isOpen_compl_singleton.mem_nhds hx0)).comp (f := fun x : ℝ => f (realPt x)) hfc.continuousAt
  have hEz : ContinuousAt E z := (hE.hol.continuousOn z hz).continuousAt (QuantumZipper.isOpen_H.mem_nhds hz)
  have hnear : ∀ᶠ x : ℝ in 𝓝 x₁, x ∈ s.ray ∧ f (realPt x) ≠ pt 0 ∧ g (f (realPt x)) ∈ H ∧ B < (g (f (realPt x))).im ∧
      E (g (f (realPt x))) ∉ range (wal s a c).pos := by
    have h1 : s.ray ∈ 𝓝 x₁ := (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx₁
    have h2 : ∀ᶠ x : ℝ in 𝓝 x₁, f (realPt x) ≠ pt 0 := hfc.continuousAt.eventually_ne hx0
    have h3 : ∀ᶠ w in 𝓝 z, w ∈ H ∧ B < w.im ∧ E w ∉ range (wal s a c).pos := by
      filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz, (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hzB,
        hEz.preimage_mem_nhds ((line_closed (wal_line S.str s)).isOpen_compl.mem_nhds hcon)] with w h1 h2 h3 using ⟨h1, h2, h3⟩
    have h4 : Tendsto (fun x : ℝ => g (f (realPt x))) (𝓝 x₁) (𝓝 z) := by have := hgc.tendsto; rwa [hgz] at this
    filter_upwards [h1, h2, h4.eventually h3] with x a1 a2 a3 using ⟨a1, a2, a3.1, a3.2.1, a3.2.2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  have hJ : ∀ x ∈ Ioo (x₁ - δ) (x₁ + δ), x ∈ s.ray ∧ f (realPt x) ≠ pt 0 ∧ g (f (realPt x)) ∈ H ∧ B < (g (f (realPt x))).im ∧
      E (g (f (realPt x))) ∉ range (wal s a c).pos := fun x hx => hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hmem : ∀ x ∈ s.ray, f (realPt x) ∈ (Z s).trace := fun x hx =>
    N47_2Fin.across_sub hC (N47_2Fin.open_sub _ (by rw [← hft]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩))
  have hq : ∀ x ∈ Ioo (x₁ - δ) (x₁ + δ), ∃ q, E (g (f (realPt x))) = (wal s.opp a c).pos q := fun x hx => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hJ x hx
    have h6 := (hB _ h3 h4).1 (by show gp (gc _) ∈ _; rw [gp_gc h2]; exact rim_of (hmem x h1))
    obtain ⟨q, e⟩ := (wl_two h6 s).resolve_left h5
    exact ⟨q, e.symm⟩
  choose! q hq using hq
  have hor := orient S.str hΦd hΦi hΦm (s := s.opp) (L := x₁ - δ) (R := x₁ + δ) (q := q) (fun x hx => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hJ x hx
    rw [← hq x hx]
    have h6 : Tendsto (fun w : ℂ => g (f (pt w))) (𝓝[H] (x : ℂ)) (𝓝 (g (f (realPt x)))) := (cha_tend hf.1 x h2).div_const _
    exact ((hE.hol.continuousOn _ h3).continuousAt (QuantumZipper.isOpen_H.mem_nhds h3)).tendsto.comp h6) (fun x hx => by
    rw [← hq x hx]
    have := (hJ x hx).2.2.2.2
    cases s; exacts [fun h => this h.2, fun h => this h.1])
  -- two points in the order of the disk
  obtain ⟨u, v, hu, hv, huv, hsg⟩ : ∃ u v : ℝ, u ∈ Ioo (x₁ - δ) (x₁ + δ) ∧ v ∈ Ioo (x₁ - δ) (x₁ + δ) ∧ s.sign * u < s.sign * v ∧ q v < q u := by
    have h1 : x₁ ∈ Ioo (x₁ - δ) (x₁ + δ) := ⟨by linarith, by linarith⟩
    have h2 : x₁ + δ / 2 ∈ Ioo (x₁ - δ) (x₁ + δ) := ⟨by linarith, by linarith⟩
    have h3 := hor _ h1 _ h2 (by linarith)
    cases s
    · exact ⟨_, _, h2, h1, by simp [Side.sign]; linarith, by simp [Side.sign, Side.opp] at h3; linarith⟩
    · exact ⟨_, _, h1, h2, by simp [Side.sign]; linarith, by simp [Side.sign, Side.opp] at h3; linarith⟩
  have hsq : ∀ x : ℝ, s.sign * (s.sign * x) = x := fun x => by rw [← mul_assoc, N72_3Fin.Lap.sgn_sq, one_mul]
  obtain ⟨a1, a2, a3, -, -⟩ := hJ u hu
  obtain ⟨b1, b2, b3, -, -⟩ := hJ v hv
  have h1 := hβ (show s.sign * u ∈ Ioi 0 from a1) (show s.sign * v ∈ Ioi 0 from b1) huv
  have r1 := hβr _ (show s.sign * u > 0 from a1)
  have r2 := hβr _ (show s.sign * v > 0 from b1)
  rw [hsq] at r1 r2
  have h2 : (Z s).precedes (f (realPt u)) (f (realPt v)) := by
    rw [r1, r2]
    exact (prec_iff (hO.1 s).1 (hβI _ a1) (hβI _ b1)).2 h1.le
  have h3 := ((hP.back s).2 _ (hmem u a1) _ (hmem v b1)).1 h2
  have h4 := first_wall hE S h s.opp a3 (hq u hu) (hq v hv) hsg (by
    show gp (gc _) ∈ _; rw [gp_gc b2]; exact rim_trace hP (rim_of (hmem v b1)))
  have h5 : gp (g (f (realPt u))) = f (realPt u) := gp_gc a2
  have h6 : gp (g (f (realPt v))) = f (realPt v) := gp_gc b2
  rw [h5, h6] at h4
  exact absurd h3.2.2 (not_le.2 h4)

/-- **Near the target the banks are what the chart takes to the walls.** -/
theorem walls_side (hE : Ey d τ E y P) (S : Sl a c d) (h : Crv X y κ) (hZ : Is Z X) (hlow : ∀ M, ∃ R, ∀ z ∈ Hc, R < z.im → (E z).re < M) :
    ∃ B, ∀ z ∈ H, B < z.im → ∀ s, (gp z ∈ (Z s).trace ↔ E z ∈ range (wal s a c).pos) := by
  obtain ⟨B, hB⟩ := rim_iff hE S h hlow hZ
  have hP := pre_of_ordered hZ.ord
  let O₁ : Set ℂ := {w | w ∈ H ∧ B < w.im}
  have hO₁ : IsOpen O₁ := (show IsOpen H from QuantumZipper.isOpen_H).inter (isOpen_lt continuous_const Complex.continuous_im)
  have h1 : ∀ z ∈ H, B < z.im → ∀ s, gp z ∈ (Z s).trace → E z ∈ range (wal s a c).pos := by
    intro z hz hzB s hm
    by_contra hcon
    have hEz : ContinuousAt E z := (hE.hol.continuousOn z hz).continuousAt (QuantumZipper.isOpen_H.mem_nhds hz)
    obtain ⟨O, hO, hOo, hzO⟩ := _root_.mem_nhds_iff.1 (hEz.preimage_mem_nhds ((line_closed (wal_line S.str s)).isOpen_compl.mem_nhds hcon))
    obtain ⟨_, ⟨w, ⟨hw1, hw2⟩, rfl⟩, hw3, hw4⟩ := _root_.mem_closure_iff.1 (free_dense hP hm) _ (gp_open _ (hOo.inter hO₁)) ⟨z, ⟨hzO, hz, hzB⟩, rfl⟩
    exact hO hw1 (side_free hE S h hZ hlow hB s hw2.1 hw2.2 hw3 hw4)
  refine ⟨B, fun z hz hzB s => ⟨h1 z hz hzB s, ?_⟩⟩
  rintro ⟨x₀, e⟩
  by_contra hcon
  have hcl : IsClosed (Z s).trace := N9_8.isClosed_trace _
  let O : Set ℂ := O₁ ∩ gp ⁻¹' (Z s).traceᶜ
  have hO : IsOpen O := hO₁.inter (hcl.isOpen_compl.preimage gp_cont)
  have hEO : IsOpen (E '' O) := ex_open hE hO fun w hw => hw.1.1
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hEO.preimage (wal_line S.str s).cont) x₀ (by
    show (wal s a c).pos x₀ ∈ E '' O; rw [e]; exact ⟨z, ⟨⟨hz, hzB⟩, hcon⟩, rfl⟩)
  have hnd : ∀ u v : ℝ, u < v → ¬ (wal s a c).pos '' Icc u v ⊆ range (wal s.opp a c).pos := by
    cases s; exacts [S.str.nc, S.str.na]
  obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := not_subset.1 (hnd x₀ (x₀ + δ / 2) (by linarith))
  obtain ⟨w, ⟨hw1, hw2⟩, e'⟩ := hb (show x ∈ ball x₀ δ by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have h2 : E w ∈ Wl a c := by
    rw [e']; cases s; exacts [Or.inr ⟨x, rfl⟩, Or.inl ⟨x, rfl⟩]
  obtain ⟨s', hs'⟩ := of_rim ((hB w hw1.1 hw1.2).2 h2)
  by_cases hss : s' = s
  · exact hw2 (hss ▸ hs')
  · have : s' = s.opp := by cases s <;> cases s' <;> first | rfl | exact absurd rfl hss
    exact hx' (by rw [← e', ← this]; exact h1 w hw1.1 hw1.2 s' hs')

end IGBlueprint.Lib.N72_0Fin.Wls
