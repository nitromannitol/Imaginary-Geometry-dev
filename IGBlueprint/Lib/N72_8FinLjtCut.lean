import IGBlueprint.Lib.N72_8FinLjsCut
import IGBlueprint.Lib.N72_8FinTsnRp2
import IGBlueprint.Lib.N72_8FinLjtTop

/-!
# Node 72.8, `LandJoinT`: one walk through a landing, and all its cuts

ADAPTED COPY of `Ljs.cut_existsR`. The walk belongs to a point `yc` of the lap which is not over the open disc. Then come a half disc at `yc` which the walk leaves free
(`off_near`), and after it the cuts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open Ljp (qb piece_clk)
open Ljs (WClear withOne)

/-- **A walk through a boundary point of the lap, and its cuts.** -/
theorem cut_existsT {F : Set SphereMap} {p : ConeProfile} {S : WalkTests} {x : DiskPair} {B : Curve} {E' : SphereMap} {ν : ℝ → ℝ} {a₀ b₀ yc : ℝ} (hyc : yc ∈ Ioo a₀ b₀)
    (hB : B.Simple) (hνo : ContinuousOn ν (Icc a₀ b₀)) (hνo' : StrictAntiOn ν (Icc a₀ b₀)) (hEo : ∀ y ∈ Icc a₀ b₀, E' (realPt y) = B.run (ν y))
    (hEc : ContinuousOn E' (closure half)) (hEi : InjOn E' (closure half)) (hEh : MapsTo E' half half) (hn : E' (realPt yc) ∉ half)
    (hdn : ∀ y y', a₀ ≤ y → y < y' → y' ≤ b₀ → ∃ z ∈ Ioo y y', E' (realPt z) ∈ half)
    (h0 : 0 < ν b₀) (h1 : ν a₀ < 1) (hV : WClear F p (withOne (dual p.K) S) x (Side.right.θ+π) B (ν b₀) (ν a₀)) :
    ∃ f ∈ F, ∃ r > 0, a₀ < yc - r ∧ yc + r < b₀ ∧ ∀ y₀ y₁ : ℝ, a₀ < y₀ → y₀ < y₁ → y₁ < b₀ → (∀ y ∈ Icc y₀ y₁, E' (realPt y) ∈ half) →
      ∃ (i : ℚ × ℚ × ℚ) (b : ℚ), (b : ℝ) ∈ Ioo y₀ y₁ ∧ IsCompact ((fun z => coneProjection (f (pt z))) '' qb i) ∧ ∃ ζ ∈ Ioo y₀ (b : ℝ),
      IsGreatest {y : ℝ | y ≤ b ∧ coneProjection (E' (realPt y)) ∈ (fun z => coneProjection (f (pt z))) '' qb i} ζ ∧
      CutTimeT p S x B (ν ζ) (Ioo (ν b₀) (ν a₀)) {z | ∃ u : ℂ, 0 < u.im ∧ ‖u - yc‖ < r ∧ coneProjection z = coneProjection (E' (pt u))} := by
  set E : ℝ → Sph := fun y => E' (realPt y) with hEd
  have hEo : ∀ y ∈ Icc a₀ b₀, E y = B.run (ν y) := hEo
  have habo : a₀ < b₀ := hyc.1.trans hyc.2
  have nA : a₀ ∈ Icc a₀ b₀ := ⟨le_rfl, habo.le⟩
  have nB : b₀ ∈ Icc a₀ b₀ := ⟨habo.le, le_rfl⟩
  have hlr : ν b₀ < ν a₀ := hνo' nA nB habo
  obtain ⟨U, f, a, bb, u, O, V, G, ⟨hfF, hfc, hfi, hRs, hRc, hRf⟩, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, n, p15, p16, ⟨θ', s', pz⟩, c, p17, q, hq, w, hwo, p18, p19, p20, p21⟩ := hV
  set R := (Outward.result (dual p.K) bb u G).state.past with hRd
  have hqo : 0 ≤ q := p17.1.trans hq.1
  obtain ⟨ψ, c1, c2, c3, c4, c5⟩ := piece_clk hB hRs (hfc.mono hRc) (hfi.mono hRc) hqo hwo.1 hwo.2 h0.le hlr.le h1.le p20
  have oq : q ∈ Icc q w := ⟨le_rfl, hwo.1⟩
  have ow : w ∈ Icc q w := ⟨hwo.1, le_rfl⟩
  have hqw₀ : q < w := hwo.1.lt_of_ne fun e => by rw [← e, c3] at c4; exact hlr.ne c4
  have hO' : ∀ s ∈ Icc q w, R.run s ∈ O := fun s hs => p19 (by rw [N15_1.trace_part R hqo hwo.1 hwo.2]; exact ⟨s, hs, rfl⟩)
  have tmo : ∀ y ∈ Icc a₀ b₀, ∃ s ∈ Icc q w, ψ s = ν y := fun y hy' => by
    have := intermediate_value_Icc hwo.1 c1
    rw [c3, c4] at this
    exact this ⟨hνo'.antitoneOn hy' nB hy'.2, hνo'.antitoneOn nA hy' hy'.1⟩
  have plo : ∀ s ∈ Icc q w, ∃ y ∈ Icc a₀ b₀, ν y = ψ s := fun s hs => by
    have := intermediate_value_Icc' nA.2 hνo
    exact this ⟨by rw [← c3]; exact c2.monotoneOn oq hs hs.1, by rw [← c4]; exact c2.monotoneOn hs ow hs.2⟩
  -- one strand
  obtain ⟨j, s₀, hs₀, s₁, hs₁, g1, g2⟩ := p13.2 (u.take n) θ' s' pz c p17 p18 q w hq.1 hqw₀ hwo.2 fun q' w' h2 h3 h4 => by
    have hq' : q' ∈ Icc q w := ⟨h2, h3.le.trans h4⟩
    have hw' : w' ∈ Icc q w := ⟨h2.trans h3.le, h4⟩
    obtain ⟨y, my, ey⟩ := plo q' hq'
    obtain ⟨y', my', ey'⟩ := plo w' hw'
    have hyy : y' < y := (hνo'.lt_iff_gt my my').1 (by rw [ey, ey']; exact c2 hq' hw' h3)
    obtain ⟨z, hz, hz'⟩ := hdn y' y my'.1 hyy my.2
    have mz : z ∈ Icc a₀ b₀ := ⟨my'.1.trans hz.1.le, hz.2.le.trans my.2⟩
    obtain ⟨o, mo, eo⟩ := tmo z mz
    refine ⟨o, ⟨(c2.lt_iff_lt hq' mo).1 (by rw [eo, ← ey]; exact hνo' mz my hz.2), (c2.lt_iff_lt mo hw').1 (by rw [eo, ← ey']; exact hνo' my' mz hz.1)⟩, ?_⟩
    rintro ⟨r, hr⟩
    have h5 := hO' o mo
    have hr : realPt r = R.run o := hr
    rw [← hr] at h5
    have h6 := p10 _ h5
    rw [hr, ← c5 o mo, eo, ← hEo z mz, frontier, N1_2.isRegion_half.1.interior_eq] at h6
    exact h6.2 hz'
  -- the free half disc at the landing
  obtain ⟨vc, mvc, evc⟩ := tmo yc (Ioo_subset_Icc_self hyc)
  have lvc : vc ∈ Ioo q w := ⟨(c2.lt_iff_lt oq mvc).1 (by rw [c3, evc]; exact hνo' (Ioo_subset_Icc_self hyc) nB hyc.2),
    (c2.lt_iff_lt mvc ow).1 (by rw [c4, evc]; exact hνo' nA (Ioo_subset_Icc_self hyc) hyc.1)⟩
  have hfc' : f (R.run vc) = E' (realPt yc) := by rw [← c5 vc mvc, evc]; exact (hEo yc (Ioo_subset_Icc_self hyc)).symm
  have hoff := off_near p1.1.1 p2 hfc hfi p11 (fun y hy h => by
    have h2 := p10 y hy
    rw [frontier, N1_2.isRegion_half.1.interior_eq] at h2; exact h2.2 h) hRs hRc hRf hqo lvc hwo.2 (hO' vc mvc) (by rw [hfc']; exact hn)
  rw [hfc'] at hoff
  obtain ⟨r₀, hr₀, hfree⟩ := half_ball hEc hEh yc hoff
  obtain ⟨r, hr, r1, r2, r3⟩ : ∃ r > 0, r ≤ r₀ ∧ a₀ < yc - r ∧ yc + r < b₀ := by
    refine ⟨min r₀ (min ((yc - a₀) / 2) ((b₀ - yc) / 2)), lt_min hr₀ (lt_min (by linarith [hyc.1]) (by linarith [hyc.2])), min_le_left _ _, ?_, ?_⟩
    · linarith [(min_le_right r₀ (min ((yc - a₀) / 2) ((b₀ - yc) / 2))).trans (min_le_left _ _), hyc.1]
    · linarith [(min_le_right r₀ (min ((yc - a₀) / 2) ((b₀ - yc) / 2))).trans (min_le_right _ _), hyc.2]
  have hin' : ∀ z ∈ {z | ∃ u : ℂ, 0 < u.im ∧ ‖u - yc‖ < r ∧ coneProjection z = coneProjection (E' (pt u))}, ∃ y ∈ O ∩ half, y ∉ R.trace ∧ coneProjection (f y) = coneProjection z := by
    rintro z ⟨u, u1, u2, u3⟩
    obtain ⟨y, hy, e, h2⟩ := hfree u u1 (u2.trans_le r1)
    refine ⟨y, hy, ?_, by rw [e, u3]⟩
    rintro ⟨o, ho, e2⟩
    by_cases hoI : o ∈ Icc q w
    · obtain ⟨y', my', ey'⟩ := plo o hoI
      have h3 : E' (realPt y') = E' (pt u) := by rw [← e, ← e2, ← c5 o hoI, ← ey']; exact hEo y' my'
      have h4 : ((y' : ℝ) : ℂ) = u := OnePoint.coe_injective (hEi (N9_8.realPt_mem_closure_half y') (N4_5.pt_mem_closure_half u1.le) h3)
      rw [← h4, Complex.ofReal_im] at u1; exact lt_irrefl _ u1
    · exact h2 o ho hoI e2
  refine ⟨f, hfF, r, hr, r2, r3, fun y₀ y₁ ha hy hb hh => ?_⟩
  have hII : Icc y₀ y₁ ⊆ Icc a₀ b₀ := Icc_subset_Icc ha.le hb.le
  have m0 : y₀ ∈ Icc y₀ y₁ := ⟨le_rfl, hy.le⟩
  have m1 : y₁ ∈ Icc y₀ y₁ := ⟨hy.le, le_rfl⟩
  have hν : ContinuousOn ν (Icc y₀ y₁) := hνo.mono hII
  have hν' : StrictAntiOn ν (Icc y₀ y₁) := hνo'.mono hII
  have hE : ∀ y ∈ Icc y₀ y₁, E y = B.run (ν y) := fun y h => hEo y (hII h)
  -- the part over the disc
  obtain ⟨q₁, mq, eq₁⟩ := tmo y₁ (hII m1)
  obtain ⟨w₁, mw, ew₁⟩ := tmo y₀ (hII m0)
  have lq : q < q₁ := (c2.lt_iff_lt oq mq).1 (by rw [c3, eq₁]; exact hνo' (hII m1) nB hb)
  have lw : w₁ < w := (c2.lt_iff_lt mw ow).1 (by rw [c4, ew₁]; exact hνo' nA (hII m0) ha)
  have hqw : q₁ < w₁ := (c2.lt_iff_lt mq mw).1 (by rw [eq₁, ew₁]; exact hν' m0 m1 hy)
  have hJJ : Icc q₁ w₁ ⊆ Icc q w := Icc_subset_Icc lq.le lw.le
  have k1 := c1.mono hJJ
  have k2 := c2.mono hJJ
  have k3 : ψ q₁ = ν y₁ := eq₁
  have k4 : ψ w₁ = ν y₀ := ew₁
  have k5 : ∀ s ∈ Icc q₁ w₁, B.run (ψ s) = f (R.run s) := fun s hs => c5 s (hJJ hs)
  have hO : ∀ s ∈ Icc q₁ w₁, R.run s ∈ O := fun s hs => hO' s (hJJ hs)
  have hq0 : 0 ≤ q₁ := hqo.trans lq.le
  have hw : q₁ ≤ w₁ ∧ w₁ ≤ 1 := ⟨hqw.le, lw.le.trans hwo.2⟩
  have hqI : q₁ ∈ Icc q₁ w₁ := ⟨le_rfl, hw.1⟩
  have hwI : w₁ ∈ Icc q₁ w₁ := ⟨hw.1, le_rfl⟩
  have tm : ∀ y ∈ Icc y₀ y₁, ∃ s ∈ Icc q₁ w₁, ψ s = ν y := fun y hy' => by
    have := intermediate_value_Icc hw.1 k1
    rw [k3, k4] at this
    exact this ⟨hν'.antitoneOn hy' m1 hy'.2, hν'.antitoneOn m0 hy' hy'.1⟩
  have pl : ∀ s ∈ Icc q₁ w₁, ∃ y ∈ Icc y₀ y₁, ν y = ψ s := fun s hs => by
    have := intermediate_value_Icc' hy.le hν
    exact this ⟨by rw [← k3]; exact k2.monotoneOn hqI hs hs.1, by rw [← k4]; exact k2.monotoneOn hs hwI hs.2⟩
  have hUo : f '' half = U := p1.1.1.2.2.1.image_eq
  -- the walk is in the open half-plane on the piece
  have hin : ∀ s ∈ Ico q₁ w₁, ∃ z ∈ QuantumZipper.H, R.run s = pt z := fun s hs => by
    have hsI : s ∈ Icc q₁ w₁ := ⟨hs.1, hs.2.le⟩
    have hs1 : s ∈ unitInterval := ⟨hq0.trans hs.1, hs.2.le.trans hw.2⟩
    have hR1 : R.run s ∈ closure half := hRc ⟨s, hs1, rfl⟩
    have hp : R.run s ≠ pole := fun e => (hs.2.trans_le hw.2).ne (hRs hs1 ⟨zero_le_one, le_rfl⟩ (e.trans hRf.symm))
    obtain ⟨z, hz, e⟩ := N72_3Fin.Lap.cl_im hR1 hp
    refine ⟨z, ?_, e⟩
    rcases hz.eq_or_lt with hz0 | hz0
    · exfalso
      have e1 : R.run s = realPt z.re := e.trans (congrArg pt (Complex.ext rfl hz0.symm))
      have h2 : R.run s ∈ O := hO s hsI
      rw [e1] at h2
      have h3 := p10 _ h2
      rw [← e1, ← k5 s hsI] at h3
      obtain ⟨y, hy', e2⟩ := pl s hsI
      rw [← e2, ← hE y hy'] at h3
      rw [frontier, N1_2.isRegion_half.1.interior_eq] at h3
      exact h3.2 (hh y hy')
    · exact hz0
  set γ : ℝ → ℂ := fun s => value (R.run s) with hγ
  have hγp : ∀ s ∈ Ico q₁ w₁, γ s ∈ QuantumZipper.H ∧ R.run s = pt (γ s) := fun s hs => by
    obtain ⟨z, hz, e⟩ := hin s hs
    have : γ s = z := by show value (R.run s) = z; rw [e]; rfl
    rw [this]; exact ⟨hz, e⟩
  have hnp : ∀ s ∈ Ico (0 : ℝ) 1, R.run s ≠ pole := fun s hs e => hs.2.ne (hRs ⟨hs.1, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hRf.symm))
  have hγc : ∀ {a' b' : ℝ}, 0 ≤ a' → b' < 1 → ContinuousOn γ (Icc a' b') := fun ha hb =>
    N37_4Fin.value_cont (N17_2Window.continuous_run R).continuousOn fun s hs => hnp s ⟨ha.trans hs.1, hs.2.trans_lt hb⟩
  -- balls
  have ball : ∀ s ∈ Ioo q₁ w₁, ∀ o < s, 0 ≤ o → ∃ i, γ s ∈ qb i ∧ qb i ⊆ QuantumZipper.H ∧ ∀ o' ∈ Icc 0 o, γ o' ∉ qb i := fun s hs o ho ho0 => by
    have hs1 : s < 1 := hs.2.trans_le hw.2
    have hcl : IsClosed (γ '' Icc 0 o) := (isCompact_Icc.image_of_continuousOn (hγc le_rfl (ho.trans hs1))).isClosed
    have hHo : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
    have hsp := hγp s ⟨hs.1.le, hs.2⟩
    obtain ⟨i, i1, i2⟩ := Ljp.exists_ball (hHo.inter hcl.isOpen_compl) (z := γ s) ⟨hsp.1, by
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
  have l0 : q₁ < u₁ := (k2.lt_iff_lt hqI u1).1 (by rw [k3, e1]; exact hν' n1 m1 ha1')
  have l1 : u₁ < ub := (k2.lt_iff_lt u1 u2).1 (by rw [e1, e2]; exact hν' mb n1 ha1)
  have l2 : ub < u₂ := (k2.lt_iff_lt u2 u3).1 (by rw [e2, e3]; exact hν' n2 mb ha2')
  have l3 : u₂ < w₁ := (k2.lt_iff_lt u3 hwI).1 (by rw [k4, e3]; exact hν' m0 n2 ha2)
  have hu21 : u₂ < 1 := l3.trans_le hw.2
  have hu10 : 0 ≤ u₁ := hq0.trans l0.le
  obtain ⟨i₀, i1, i2, i3⟩ := ball u₁ ⟨l0, l1.trans (l2.trans l3)⟩ q₁ l0 hq0
  obtain ⟨i, j1, j2, j3⟩ := ball u₂ ⟨l0.trans (l1.trans l2), l3⟩ ub l2 (hu10.trans l1.le)
  obtain ⟨o₀, o1, o2, o3⟩ := Ljp.first_after (hγc le_rfl (l1.trans (l2.trans hu21))) (isClosed_closedBall : IsClosed (qb i₀)) hu10 i1
  obtain ⟨v, v1, v2, v3⟩ := Ljp.first_after (hγc o1.1 hu21) (isClosed_closedBall : IsClosed (qb i)) (o1.2.trans (l1.trans l2).le) j1
  have hvb : ub < v := not_le.1 fun h => j3 v ⟨o1.1.trans v1.1, h⟩ v2
  have hvI : v ∈ Icc q₁ w₁ := ⟨(l0.trans (l1.trans hvb)).le, v1.2.trans l3.le⟩
  have hvI' : v ∈ Ico q₁ w₁ := ⟨hvI.1, v1.2.trans_lt l3⟩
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
  have hEv : ∀ s ∈ Ico q₁ w₁, ∀ y ∈ Icc y₀ y₁, ν y = ψ s → E y = f (pt (γ s)) := fun s hs y hy' e => by
    rw [hE y hy', e, k5 s ⟨hs.1, hs.2.le⟩, (hγp s hs).2]
  have hKc : IsCompact ((fun z => coneProjection (f (pt z))) '' qb i) := by
    refine (isCompact_closedBall _ _ : IsCompact (qb i)).image_of_continuousOn (N72_7Fin.cone_cont.comp (hfc.comp OnePoint.continuous_coe.continuousOn fun z hz =>
      N4_5.pt_mem_closure_half (le_of_lt (j2 hz))) fun z hz e => ?_)
    have h2 : f (pt z) ∈ half := p2 (by rw [← hUo]; exact mem_image_of_mem _ ⟨z, j2 hz, rfl⟩)
    rw [show f (pt z) = pt 0 from e] at h2
    exact lt_irrefl (0 : ℝ) (by simpa using N72_3Fin.Lap.half_im.1 h2)
  refine ⟨i, b, ⟨hb0, hb1⟩, hKc, ζ, ⟨hζ0, hζb⟩, ⟨⟨hζb.le, γ v, v2, congrArg coneProjection (hEv v hvI' ζ z1 z2).symm⟩, ?_⟩, ?_⟩
  · rintro y ⟨hyb, z, hz, e⟩
    by_contra hlt
    rw [not_le] at hlt
    have hyI : y ∈ Icc y₀ y₁ := ⟨(hζ0.trans hlt).le, hyb.trans hb1.le⟩
    obtain ⟨s, s1, s2⟩ := tm y hyI
    have s3 : s < v := (k2.lt_iff_lt s1 hvI).1 (by rw [s2, ← z2]; exact hν' z1 hyI hlt)
    have s4 : ub ≤ s := (k2.le_iff_le u2 s1).1 (by rw [s2, e2]; exact hν'.antitoneOn hyI mb hyb)
    have hsI : s ∈ Ico q₁ w₁ := ⟨s1.1, s3.trans hvI'.2⟩
    have e4 : coneProjection (f (pt z)) = coneProjection (f (pt (γ s))) := by rw [← hEv s hsI y hyI s2.symm]; exact e
    have g1 : (pt z : Sph) ∈ half := ⟨z, j2 hz, rfl⟩
    have g2 : (pt (γ s) : Sph) ∈ half := ⟨_, (hγp s hsI).1, rfl⟩
    have e5 := p3 (by rw [← hUo]; exact mem_image_of_mem _ g1) (by rw [← hUo]; exact mem_image_of_mem _ g2) e4
    have e6 : z = γ s := OnePoint.coe_injective (hfi (subset_closure g1) (subset_closure g2) e5)
    exact absurd (L1.2 ⟨o1.2.trans (l1.le.trans s4), show γ s ∈ qb i from e6 ▸ hz⟩) (not_le.2 s3)
  · have mz := hII z1
    refine ⟨ν b₀, ⟨h0, hνo' mz nB ((hζb.trans hb1).trans hb)⟩, ν a₀, ⟨hνo' nA mz (ha.trans hζ0), h1⟩, Subset.rfl, U, f, a, bb, u, O, V, G, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10,
      p11, p12, p13.1, p14, n, p15, p16, hin', c, p17, q, hq, w, hwo, p18, p19, p20, p21, v, ⟨lq.trans_le hvI.1, hvI'.2.trans lw⟩, ?_, ⟨i₀.1, i₀.2.1, i₀.2.2, i.1, i.2.1, i.2.2, o₀, L0, L1⟩,
      j, s₀, hs₀, s₁, hs₁, g1, g2⟩
    rw [z2]; exact (k5 v hvI).symm

end IGBlueprint.Lib.N72_8Fin.Ljt
