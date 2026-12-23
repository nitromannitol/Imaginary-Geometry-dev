import IGBlueprint.Lib.N72_8FinLjpVis
import IGBlueprint.Lib.N72_8FinRebDefs
import IGBlueprint.Lib.N37_4FinBnkCutLat

/-!
# Node 72.8, `CutPick`: a rational ball gives a cut

`exists_ball`: rational closed balls. `piece_clk`: the clock between the walk and the old side. `cut_exists`: a clear walk along the curve `y ↦ E y` (a piece of the lap, run to the
left) has two rational closed balls such that the first point of the walk in the second one, after its first point in the first one, is the first point of the lap after a rational
`b` in the image of the second ball.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljp

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (WalkTests)

/-- The closed ball with rational centre and radius. -/
def qb (i : ℚ × ℚ × ℚ) : Set ℂ := closedBall ((i.1 : ℂ) + (i.2.1 : ℂ) * Complex.I) i.2.2

theorem exists_ball {G : Set ℂ} (hG : IsOpen G) {z : ℂ} (hz : z ∈ G) : ∃ i, z ∈ qb i ∧ qb i ⊆ G := by
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hG z hz
  obtain ⟨ρ, h1, h2⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
  obtain ⟨m, m1, m2⟩ := exists_rat_btwn (show z.re - δ / 8 < z.re + δ / 8 by linarith)
  obtain ⟨e, e1, e2⟩ := exists_rat_btwn (show z.im - δ / 8 < z.im + δ / 8 by linarith)
  have h3 : dist z ((m : ℂ) + (e : ℂ) * Complex.I) ≤ δ / 4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have a1 : |(z - ((m : ℂ) + (e : ℂ) * Complex.I)).re| ≤ δ / 8 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_le]; constructor <;> linarith
    have a2 : |(z - ((m : ℂ) + (e : ℂ) * Complex.I)).im| ≤ δ / 8 := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im]
      rw [abs_le]; constructor <;> linarith
    linarith
  refine ⟨(m, e, ρ), mem_closedBall.2 (h3.trans h1.le), fun y hy => h ?_⟩
  have h4 : dist y ((m : ℂ) + (e : ℂ) * Complex.I) ≤ ρ := mem_closedBall.1 hy
  rw [mem_ball]
  have h5 := dist_triangle y ((m : ℂ) + (e : ℂ) * Complex.I) z
  rw [dist_comm ((m : ℂ) + (e : ℂ) * Complex.I) z] at h5; linarith

/-- **The clock between a piece of a simple curve and its image.** -/
theorem piece_clk {R B : Curve} {f : SphereMap} (hB : B.Simple) (hR : R.Simple) (hfc : ContinuousOn f R.trace) (hfi : InjOn f R.trace) {q w l r : ℝ}
    (hq : 0 ≤ q) (hqw : q ≤ w) (hw : w ≤ 1) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (e : (R.part q w).map f = B.part l r) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Icc q w) ∧ StrictMonoOn ψ (Icc q w) ∧ ψ q = l ∧ ψ w = r ∧ ∀ s ∈ Icc q w, B.run (ψ s) = f (R.run s) := by
  have hsub : (R.part q w).trace ⊆ R.trace := N30_1Subparts.trace_part_subset hq hqw hw
  obtain ⟨m0, m1, m2⟩ := N7_4Fin.map_facts' (hfc.mono hsub)
  have e0 : f (R.run q) = B.run l := by
    rw [← N60_4Fin.part_start R q w, ← N60_4Fin.part_start B l r, ← e]; exact m0.symm
  have e1 : f (R.run w) = B.run r := by
    rw [← N60_4Fin.part_finish R q w, ← N60_4Fin.part_finish B l r, ← e]; exact m1.symm
  have e2 : ∀ s ∈ Icc q w, f (R.run s) ∈ B.run '' Icc l r := fun s hs => by
    rw [← N15_1.trace_part B hl hlr hr, ← e, m2, N15_1.trace_part R hq hqw hw]
    exact mem_image_of_mem _ (mem_image_of_mem _ hs)
  have hI : Icc l r ⊆ Icc 0 1 := Icc_subset_Icc hl hr
  have hJ : Icc q w ⊆ Icc 0 1 := Icc_subset_Icc hq hw
  have cB : ContinuousOn B.run (Icc 0 1) := (N17_2Window.continuous_run B).continuousOn
  set J := Function.invFunOn B.run (Icc 0 1) with hJd
  have cJ : ContinuousOn J (B.run '' Icc 0 1) := N66_1Fin.cont_inv isCompact_Icc cB hB
  have J2 : ∀ s ∈ Icc (0 : ℝ) 1, J (B.run s) = s := fun s hs =>
    hB (Function.invFunOn_mem (mem_image_of_mem _ hs)) hs (Function.invFunOn_eq (mem_image_of_mem _ hs))
  have h1 : ContinuousOn (fun s => J (f (R.run s))) (Icc q w) :=
    cJ.comp (hfc.comp (N17_2Window.continuous_run R).continuousOn fun s hs => ⟨s, hJ hs, rfl⟩) fun s hs => image_mono hI (e2 s hs)
  have h2 : ∀ s ∈ Icc q w, B.run (J (f (R.run s))) = f (R.run s) := fun s hs => Function.invFunOn_eq (image_mono hI (e2 s hs))
  have h3 : InjOn (fun s => J (f (R.run s))) (Icc q w) := fun s hs s' hs' h =>
    hR (hJ hs) (hJ hs') (hfi ⟨s, hJ hs, rfl⟩ ⟨s', hJ hs', rfl⟩ (by rw [← h2 s hs, ← h2 s' hs']; exact congrArg B.run h))
  have a0 : J (f (R.run q)) = l := by rw [e0]; exact J2 l ⟨hl, hlr.trans hr⟩
  have a1 : J (f (R.run w)) = r := by rw [e1]; exact J2 r ⟨hl.trans hlr, hr⟩
  exact ⟨_, h1, h1.strictMonoOn_of_injOn_Icc hqw (by show J (f (R.run q)) ≤ J (f (R.run w)); rw [a0, a1]; exact hlr) h3, a0, a1, h2⟩

/-- The first time after `o₀` in a closed set. -/
theorem first_after {γ : ℝ → ℂ} {a u : ℝ} (hc : ContinuousOn γ (Icc a u)) {K : Set ℂ} (hK : IsClosed K) (hau : a ≤ u) (hu : γ u ∈ K) :
    ∃ v ∈ Icc a u, γ v ∈ K ∧ ∀ o ∈ Icc a u, γ o ∈ K → v ≤ o := by
  have h1 : IsCompact (Icc a u ∩ γ ⁻¹' K) := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc hK) inter_subset_left
  obtain ⟨v, hv, h2⟩ := h1.exists_isLeast ⟨u, ⟨hau, le_rfl⟩, hu⟩
  exact ⟨v, hv.1, hv.2, fun o ho h => h2 ⟨ho, h⟩⟩

/-- **A cut of a piece of the lap.** -/
theorem cut_exists {F : Set SphereMap} {p : ConeProfile} {S : WalkTests} {x : DiskPair} {B : Curve} {E : ℝ → Sph} {ν : ℝ → ℝ} {y₀ y₁ : ℝ} (hy : y₀ < y₁)
    (hB : B.Simple) (hν : ContinuousOn ν (Icc y₀ y₁)) (hν' : StrictAntiOn ν (Icc y₀ y₁)) (hE : ∀ y ∈ Icc y₀ y₁, E y = B.run (ν y)) (hh : ∀ y ∈ Icc y₀ y₁, E y ∈ half)
    (h0 : 0 < ν y₁) (h1 : ν y₀ < 1) (hV : VClear F p S x (Side.right.θ+π) B (ν y₁) (ν y₀)) :
    ∃ f ∈ F, ∃ (i : ℚ × ℚ × ℚ) (b : ℚ), (b : ℝ) ∈ Ioo y₀ y₁ ∧ IsCompact ((fun z => coneProjection (f (pt z))) '' qb i) ∧ ∃ ζ ∈ Ioo y₀ (b : ℝ),
      IsGreatest {y : ℝ | y ≤ b ∧ coneProjection (E y) ∈ (fun z => coneProjection (f (pt z))) '' qb i} ζ ∧ CutTime p S x B (ν ζ) := by
  have m0 : y₀ ∈ Icc y₀ y₁ := ⟨le_rfl, hy.le⟩
  have m1 : y₁ ∈ Icc y₀ y₁ := ⟨hy.le, le_rfl⟩
  have hlr : ν y₁ < ν y₀ := hν' m0 m1 hy
  obtain ⟨U, f, a, bb, u, O, V, G, ⟨hfF, hfc, hfi, hRs, hRc, hRf⟩, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, n, p15, p16, c, p17, q, hq, w, hw, p18, p19, p20, p21⟩ := hV
  set R := (Outward.result (dual p.K) bb u G).state.past with hRd
  have hq0 : 0 ≤ q := p17.1.trans hq.1
  obtain ⟨ψ, k1, k2, k3, k4, k5⟩ := piece_clk hB hRs (hfc.mono hRc) (hfi.mono hRc) hq0 hw.1 hw.2 h0.le hlr.le h1.le p20
  have hqI : q ∈ Icc q w := ⟨le_rfl, hw.1⟩
  have hwI : w ∈ Icc q w := ⟨hw.1, le_rfl⟩
  have hqw : q < w := hw.1.lt_of_ne fun e => by rw [← e, k3] at k4; exact hlr.ne k4
  -- times of the walk for points of the lap
  have tm : ∀ y ∈ Icc y₀ y₁, ∃ s ∈ Icc q w, ψ s = ν y := fun y hy' => by
    have := intermediate_value_Icc hw.1 k1
    rw [k3, k4] at this
    exact this ⟨hν'.antitoneOn hy' m1 hy'.2, hν'.antitoneOn m0 hy' hy'.1⟩
  have pl : ∀ s ∈ Icc q w, ∃ y ∈ Icc y₀ y₁, ν y = ψ s := fun s hs => by
    have := intermediate_value_Icc' hy.le hν
    exact this ⟨by rw [← k3]; exact k2.monotoneOn hqI hs hs.1, by rw [← k4]; exact k2.monotoneOn hs hwI hs.2⟩
  have hUo : f '' half = U := p1.1.1.2.2.1.image_eq
  -- the walk is in the open half-plane on the piece
  have hin : ∀ s ∈ Ico q w, ∃ z ∈ QuantumZipper.H, R.run s = pt z := fun s hs => by
    have hsI : s ∈ Icc q w := ⟨hs.1, hs.2.le⟩
    have hs1 : s ∈ unitInterval := ⟨hq0.trans hs.1, hs.2.le.trans hw.2⟩
    have hR1 : R.run s ∈ closure half := hRc ⟨s, hs1, rfl⟩
    have hp : R.run s ≠ pole := fun e => (hs.2.trans_le hw.2).ne (hRs hs1 ⟨zero_le_one, le_rfl⟩ (e.trans hRf.symm))
    obtain ⟨z, hz, e⟩ := N72_3Fin.Lap.cl_im hR1 hp
    refine ⟨z, ?_, e⟩
    rcases hz.eq_or_lt with hz0 | hz0
    · exfalso
      have e1 : R.run s = realPt z.re := e.trans (congrArg pt (Complex.ext rfl hz0.symm))
      have h2 : R.run s ∈ O := p19 (by rw [N15_1.trace_part R hq0 hw.1 hw.2]; exact ⟨s, hsI, rfl⟩)
      rw [e1] at h2
      have h3 := p10 _ h2
      rw [← e1, ← k5 s hsI] at h3
      obtain ⟨y, hy', e2⟩ := pl s hsI
      rw [← e2, ← hE y hy'] at h3
      rw [frontier, N1_2.isRegion_half.1.interior_eq] at h3
      exact h3.2 (hh y hy')
    · exact hz0
  set γ : ℝ → ℂ := fun s => value (R.run s) with hγ
  have hγp : ∀ s ∈ Ico q w, γ s ∈ QuantumZipper.H ∧ R.run s = pt (γ s) := fun s hs => by
    obtain ⟨z, hz, e⟩ := hin s hs
    have : γ s = z := by show value (R.run s) = z; rw [e]; rfl
    rw [this]; exact ⟨hz, e⟩
  have hnp : ∀ s ∈ Ico (0 : ℝ) 1, R.run s ≠ pole := fun s hs e => hs.2.ne (hRs ⟨hs.1, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hRf.symm))
  have hγc : ∀ {a' b' : ℝ}, 0 ≤ a' → b' < 1 → ContinuousOn γ (Icc a' b') := fun ha hb =>
    N37_4Fin.value_cont (N17_2Window.continuous_run R).continuousOn fun s hs => hnp s ⟨ha.trans hs.1, hs.2.trans_lt hb⟩
  -- balls
  have ball : ∀ s ∈ Ioo q w, ∀ o < s, 0 ≤ o → ∃ i, γ s ∈ qb i ∧ qb i ⊆ QuantumZipper.H ∧ ∀ o' ∈ Icc 0 o, γ o' ∉ qb i := fun s hs o ho ho0 => by
    have hs1 : s < 1 := hs.2.trans_le hw.2
    have hcl : IsClosed (γ '' Icc 0 o) := (isCompact_Icc.image_of_continuousOn (hγc le_rfl (ho.trans hs1))).isClosed
    have hHo : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
    have hsp := hγp s ⟨hs.1.le, hs.2⟩
    obtain ⟨i, i1, i2⟩ := exists_ball (hHo.inter hcl.isOpen_compl) (z := γ s) ⟨hsp.1, by
      rintro ⟨o', ho', e⟩
      have hop := hnp o' ⟨ho'.1, ho'.2.trans_lt (ho.trans hs1)⟩
      have e1 : R.run o' = R.run s := by rw [← N37_4Fin.pt_value hop, hsp.2]; exact congrArg pt e
      exact (ho'.2.trans_lt ho).ne (hRs ⟨ho'.1, (ho'.2.trans_lt (ho.trans hs1)).le⟩ ⟨hq0.trans hs.1.le, hs1.le⟩ e1)⟩
    exact ⟨i, i1, i2.trans inter_subset_left, fun o' ho' h => (i2 h).2 ⟨o', ho', rfl⟩⟩
  -- three points of the lap
  obtain ⟨b, hb0, hb1⟩ := exists_rat_btwn hy
  have mb : (b : ℝ) ∈ Icc y₀ y₁ := ⟨hb0.le, hb1.le⟩
  obtain ⟨a₁, ha1, ha1'⟩ := exists_between hb1
  obtain ⟨a₂, ha2, ha2'⟩ := exists_between hb0
  have n1 : a₁ ∈ Icc y₀ y₁ := ⟨(hb0.trans ha1).le, ha1'.le⟩
  have n2 : a₂ ∈ Icc y₀ y₁ := ⟨ha2.le, (ha2'.trans hb1).le⟩
  obtain ⟨u₁, u1, e1⟩ := tm a₁ n1
  obtain ⟨ub, u2, e2⟩ := tm b mb
  obtain ⟨u₂, u3, e3⟩ := tm a₂ n2
  have l0 : q < u₁ := (k2.lt_iff_lt hqI u1).1 (by rw [k3, e1]; exact hν' n1 m1 ha1')
  have l1 : u₁ < ub := (k2.lt_iff_lt u1 u2).1 (by rw [e1, e2]; exact hν' mb n1 ha1)
  have l2 : ub < u₂ := (k2.lt_iff_lt u2 u3).1 (by rw [e2, e3]; exact hν' n2 mb ha2')
  have l3 : u₂ < w := (k2.lt_iff_lt u3 hwI).1 (by rw [k4, e3]; exact hν' m0 n2 ha2)
  have hu21 : u₂ < 1 := l3.trans_le hw.2
  have hu10 : 0 ≤ u₁ := hq0.trans l0.le
  obtain ⟨i₀, i1, i2, i3⟩ := ball u₁ ⟨l0, l1.trans (l2.trans l3)⟩ q l0 hq0
  obtain ⟨i, j1, j2, j3⟩ := ball u₂ ⟨l0.trans (l1.trans l2), l3⟩ ub l2 (hu10.trans l1.le)
  obtain ⟨o₀, o1, o2, o3⟩ := first_after (hγc le_rfl (l1.trans (l2.trans hu21))) (isClosed_closedBall : IsClosed (qb i₀)) hu10 i1
  obtain ⟨v, v1, v2, v3⟩ := first_after (hγc o1.1 hu21) (isClosed_closedBall : IsClosed (qb i)) (o1.2.trans (l1.trans l2).le) j1
  have hvb : ub < v := not_le.1 fun h => j3 v ⟨o1.1.trans v1.1, h⟩ v2
  have hvI : v ∈ Icc q w := ⟨(l0.trans (l1.trans hvb)).le, v1.2.trans l3.le⟩
  have hvI' : v ∈ Ico q w := ⟨hvI.1, v1.2.trans_lt l3⟩
  have neg : ∀ {o : ℝ}, o < 0 → γ o = γ 0 := fun {o} ho => by
    show value (R.run o) = value (R.run 0)
    have : R.run o = R.run 0 := by
      unfold Curve.run
      rw [dite_eq_right (fun h : o ∈ unitInterval => absurd h.1 (not_le.2 ho)), ite_eq_left ho, dite_eq_left (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)]
      rfl
    rw [this]
  have L0 : IsLeast {o : ℝ | value (R.run o) ∈ qb i₀} o₀ := ⟨o2, fun o (ho : γ o ∈ qb i₀) => by
    rcases lt_or_ge o 0 with h | h
    · rw [neg h] at ho; exact (i3 0 ⟨le_rfl, hq0⟩ ho).elim
    · by_contra hlt
      exact hlt (o3 o ⟨h, (not_le.1 hlt).le.trans o1.2⟩ ho)⟩
  have L1 : IsLeast {o : ℝ | o₀ ≤ o ∧ value (R.run o) ∈ qb i} v := ⟨⟨v1.1, v2⟩, fun o ho => by
    by_contra hlt
    exact hlt (v3 o ⟨ho.1, (not_le.1 hlt).le.trans v1.2⟩ ho.2)⟩
  -- the point of the lap
  obtain ⟨ζ, z1, z2⟩ := pl v hvI
  have hζb : ζ < b := not_le.1 fun h => absurd (hν'.antitoneOn mb z1 h) (not_le.2 (by rw [z2, ← e2]; exact k2 u2 hvI hvb))
  have hζ0 : y₀ < ζ := not_le.1 fun h => absurd (hν'.antitoneOn z1 m0 h) (not_le.2 (by rw [z2, ← k4]; exact k2 hvI hwI hvI'.2))
  have hEv : ∀ s ∈ Ico q w, ∀ y ∈ Icc y₀ y₁, ν y = ψ s → E y = f (pt (γ s)) := fun s hs y hy' e => by
    rw [hE y hy', e, k5 s ⟨hs.1, hs.2.le⟩, (hγp s hs).2]
  have hKc : IsCompact ((fun z => coneProjection (f (pt z))) '' qb i) := by
    refine (isCompact_closedBall _ _ : IsCompact (qb i)).image_of_continuousOn (N72_7Fin.cone_cont.comp (hfc.comp OnePoint.continuous_coe.continuousOn fun z hz =>
      N4_5.pt_mem_closure_half (le_of_lt (j2 hz))) fun z hz e => ?_)
    have h2 : f (pt z) ∈ half := p2 (by rw [← hUo]; exact mem_image_of_mem _ ⟨z, j2 hz, rfl⟩)
    rw [show f (pt z) = pt 0 from e] at h2
    exact lt_irrefl (0 : ℝ) (by simpa using N72_3Fin.Lap.half_im.1 h2)
  refine ⟨f, hfF, i, b, ⟨hb0, hb1⟩, hKc, ζ, ⟨hζ0, hζb⟩, ⟨⟨hζb.le, γ v, v2, by rw [hEv v hvI' ζ z1 z2]⟩, ?_⟩, ?_⟩
  · rintro y ⟨hyb, z, hz, e⟩
    by_contra hlt
    rw [not_le] at hlt
    have hyI : y ∈ Icc y₀ y₁ := ⟨(hζ0.trans hlt).le, hyb.trans hb1.le⟩
    obtain ⟨s, s1, s2⟩ := tm y hyI
    have s3 : s < v := (k2.lt_iff_lt s1 hvI).1 (by rw [s2, ← z2]; exact hν' z1 hyI hlt)
    have s4 : ub ≤ s := (k2.le_iff_le u2 s1).1 (by rw [s2, e2]; exact hν'.antitoneOn hyI mb hyb)
    have hsI : s ∈ Ico q w := ⟨s1.1, s3.trans hvI'.2⟩
    have e4 : coneProjection (f (pt z)) = coneProjection (f (pt (γ s))) := by rw [← hEv s hsI y hyI s2.symm]; exact e
    have g1 : (pt z : Sph) ∈ half := ⟨z, j2 hz, rfl⟩
    have g2 : (pt (γ s) : Sph) ∈ half := ⟨_, (hγp s hsI).1, rfl⟩
    have e5 := p3 (by rw [← hUo]; exact mem_image_of_mem _ g1) (by rw [← hUo]; exact mem_image_of_mem _ g2) e4
    have e6 : z = γ s := OnePoint.coe_injective (hfi (subset_closure g1) (subset_closure g2) e5)
    exact absurd (L1.2 ⟨o1.2.trans (l1.le.trans s4), show γ s ∈ qb i from e6 ▸ hz⟩) (not_le.2 s3)
  · refine ⟨ν y₁, ⟨h0, hν' z1 m1 (hζb.trans hb1)⟩, ν y₀, ⟨hν' m0 z1 hζ0, h1⟩, U, f, a, bb, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, n, p15, p16,
      c, p17, q, hq, w, hw, p18, p19, p20, p21, v, ⟨l0.trans (l1.trans hvb), hvI'.2⟩, ?_, i₀.1, i₀.2.1, i₀.2.2, i.1, i.2.1, i.2.2, o₀, L0, L1⟩
    rw [z2]; exact (k5 v hvI).symm

end IGBlueprint.Lib.N72_8Fin.Ljp
