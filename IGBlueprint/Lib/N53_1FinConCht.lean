import IGBlueprint.Lib.N53_1FinGenVis
import IGBlueprint.Lib.N53_1FinArm
import IGBlueprint.Lib.N42_4FinBak
import IGBlueprint.Lib.N29_12FinFlow

/-!
# Node 53.1: the chart of a cell near a point of its wall

`cht l`: the chart of the cell `l` into the plane. It is continuous on the closed half-plane and injective inside (`cht_cont`, `cht_inj`). `cht_nwl`: near a real point
it carries the line to the wall of that side. `fld_near`: near a real point the field of the cell is the field of the plane in this chart, for a field of the plane which
fits the cone there; the period goes into the argument of the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH)
open IGBlueprint.Lib.N29_12Fin (Lab Fits)
open IGBlueprint.Lib.N28_4Fin (sd)
open IGBlueprint.Lib.N29_11Fin (sd_r)
open IGBlueprint.Lib.N63_3Fin (Nwl)

variable {p : Seed} {d : Walls} {l : Lens} {K : ℝ}

/-- The chart of the cell into the plane. -/
def cht (l : Lens) : SphereMap := expPacked ∘ l.chart

theorem cht_pt (hL : LiftOK l) {z : ℂ} (hz : z ∈ closure H \ {0}) : cht l (pt z) = pt (Complex.exp (l.liftMap z)) := by
  show expPacked (l.chart (pt z)) = _
  rw [hL.chart z hz, N34_5FinPrj.expPacked_pk]

theorem cht_coord (hL : LiftOK l) {z : ℂ} (hz : z ∈ closure H \ {0}) : localCoord (cht l) z = l.project z := by
  show value (cht l (pt z)) = _
  rw [cht_pt hL hz]; rfl

theorem H_cl {z : ℂ} (hz : z ∈ H) : z ∈ closure H \ {0} := ⟨subset_closure hz, fun h => N43_5Fin.ne_zero_of_H hz h⟩

theorem line_cst {a : Passage} (ha : ProperLine a.pos) {q : Sph} (h : q ∈ a.packedLine.trace) : q ∈ Cst := by
  obtain ⟨s, hs, rfl⟩ := packed_point ha h
  rcases Icc_cases hs with rfl | rfl | h1
  · exact ⟨_, .inr (.inr lineArc_zero), rfl⟩
  · exact ⟨_, .inr (.inl lineArc_one), rfl⟩
  · exact ⟨_, .inl (lineArc_mem h1), rfl⟩

theorem cht_maps (G : N42_4Fin.Gd p d) (hl : l.occupied p d) : MapsTo l.chart (closure half) Cst := fun x hx => by
  have hw := hl.1.2.2.1
  rcases N5_2Fin.closure_half_cases hx with rfl | ⟨z, hz, rfl⟩
  · exact line_cst G.two.lo hw.2.1
  · by_cases h0 : z = 0
    · subst h0; exact line_cst G.two.lo hw.1
    · rw [(G.lift hl).chart z ⟨mem_clH.2 hz, h0⟩]; exact packed_mem _

theorem cht_cont (G : N42_4Fin.Gd p d) (hl : l.occupied p d) : ContinuousOn (cht l) (closure half) := exp_cont.comp hl.1.1.2.2.1 (cht_maps G hl)

/-- A point of the band is over no point of the walls. -/
theorem gap_out {f g : ℝ → ℂ} (T : N40_4Fin.Two f g) {w : ℂ} (hw : w ∈ Gap f g) (t : ℝ) : Complex.exp w ≠ Complex.exp (f t) ∧ Complex.exp w ≠ Complex.exp (g t) := by
  have hf : Below f (deck 1 ∘ f) := T.le.trans T.next
  have h1 : Below (deck 1 ∘ f) (deck 1 ∘ g) := N40_4Fin.below_shift T.lo T.up T.le 1
  have hg : Below g (deck 1 ∘ g) := T.next.trans h1
  have hdd : ∀ h : ℝ → ℂ, deck 1 ∘ (deck (-1) ∘ h) = h := fun h => funext fun r => N48_4Fin.deck_neg' 1 (h r)
  have hdl : ∀ h : ℝ → ℂ, deck (-1) ∘ (deck 1 ∘ h) = h := fun h => funext fun r => by
    have := N48_4Fin.deck_neg' (-1) (h r); rwa [neg_neg] at this
  have pg := N29_2.properLine_deck T.up (-1)
  have hg' : Below (deck (-1) ∘ g) (deck 1 ∘ (deck (-1) ∘ g)) := by
    rw [hdd]
    have := N40_4Fin.below_shift T.up (N29_2.properLine_deck T.up 1) hg (-1)
    rwa [hdl] at this
  have hgf : Below (deck (-1) ∘ g) f := by
    have := N40_4Fin.below_shift T.up (N29_2.properLine_deck T.lo 1) T.next (-1)
    rwa [hdl] at this
  have a1 := (bijOn_gap T.lo hf).mapsTo (show w ∈ Gap f (deck 1 ∘ f) from ⟨hw.1, T.next.1 hw.2⟩)
  have a2 := (bijOn_gap pg hg').mapsTo (show w ∈ Gap (deck (-1) ∘ g) (deck 1 ∘ (deck (-1) ∘ g)) from ⟨hgf.2 hw.1, by rw [hdd]; exact hw.2⟩)
  refine ⟨fun h => a1 (.inr ⟨_, ⟨t, rfl⟩, h.symm⟩), fun h => a2 (.inr ⟨_, ⟨t, rfl⟩, ?_⟩)⟩
  rw [h]; exact exp_deck (-1) (g t)

/-- The wall of the side `s`: the lower one is on the right, the upper one on the left. -/
def wlin (p : Seed) (d : Walls) (s : Side) : ℝ → ℂ := s.select (wallLines p d).2.pos (wallLines p d).1.pos

theorem wlin_line (G : N42_4Fin.Gd p d) (s : Side) : ProperLine (wlin p d s) := by
  cases s
  exacts [G.two.up, G.two.lo]

/-- The clock of the wall on the line. -/
theorem wall_clk (G : N42_4Fin.Gd p d) (hl : l.occupied p d) (s : Side) : ∃ τ : ℝ → ℝ, ContinuousOn τ s.ray ∧ StrictMonoOn (fun y => s.sign * τ y) s.ray ∧
    ∀ y ∈ s.ray, l.liftMap (y : ℝ) = wlin p d s (τ y) := by
  obtain ⟨-, τ, σ, W⟩ := N29_7Fin.exists_walls G.two.lo G.two.up hl.1.1 hl.1.2.2
  cases s
  · have e : Side.left.ray = Iio 0 := by ext y; simp [Side.ray, Side.sign]
    refine ⟨σ, e ▸ W.lc, fun x hx y hy h => ?_, fun y hy => W.left y (by rwa [e] at hy)⟩
    rw [e] at hx hy
    have := W.la hx hy h
    simp only [Side.sign]; linarith
  · have e : Side.right.ray = Ioi 0 := by ext y; simp [Side.ray, Side.sign]
    refine ⟨τ, e ▸ W.rc, fun x hx y hy h => ?_, fun y hy => W.right y (by rwa [e] at hy)⟩
    rw [e] at hx hy
    have := W.rm hx hy h
    simp only [Side.sign]; linarith

theorem ray_open (s : Side) : IsOpen s.ray := isOpen_lt continuous_const (continuous_const.mul continuous_id)

theorem ray_cl {s : Side} {y : ℝ} (h : y ∈ s.ray) : (y : ℂ) ∈ closure H \ {0} := by
  refine ⟨mem_clH.2 (by simp), fun h0 => ?_⟩
  have h1 : y = 0 := by simpa using h0
  rw [h1] at h
  simp [Side.ray] at h

/-- **The line near a real point is carried to the wall.** -/
theorem cht_nwl (G : N42_4Fin.Gd p d) (hl : l.occupied p d) {s : Side} {y₀ : ℝ} (hy : y₀ ∈ s.ray) : ∃ τ₀, l.liftMap (y₀ : ℝ) = wlin p d s τ₀ ∧
    ∀ {a : Passage} {v : ℝ}, N28_4Fin.Germ (fun r => Complex.exp (wlin p d s r)) a.pos τ₀ v → ∃ ρ δ, ρ y₀ = v ∧ Nwl (cht l) y₀ s a ρ δ := by
  have hL := G.lift hl
  obtain ⟨τ, h1, h2, h3⟩ := wall_clk G hl s
  refine ⟨τ y₀, h3 y₀ hy, ?_⟩
  rintro a v ⟨ε, hε, κ, hκ, hF⟩
  have hN : s.ray ∈ 𝓝 y₀ := (ray_open s).mem_nhds hy
  have h4 : ∀ᶠ y in 𝓝 y₀, y ∈ s.ray ∧ τ y ∈ Icc (τ y₀ - ε) (τ y₀ + ε) :=
    Filter.Eventually.and hN (h1.continuousAt hN (Icc_mem_nhds (by linarith) (by linarith)))
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff_ball.1 h4
  rw [Real.ball_eq_Ioo] at h5
  refine ⟨κ ∘ τ, δ, hκ, hδ, hF.cont.comp (h1.mono fun y hy => (h5 y hy).1) fun y hy => (h5 y hy).2, fun x hx y hw hxy => ?_, fun y hy => ?_, ?_⟩
  · have h6 := h2 (h5 x hx).1 (h5 y hw).1 hxy
    cases s <;> simp only [Side.sign, Function.comp_apply] at h6 ⊢
    · have := hF.mono (h5 y hw).2 (h5 x hx).2 (by linarith); linarith
    · have := hF.mono (h5 x hx).2 (h5 y hw).2 (by linarith); linarith
  · rw [show realPt y = pt ((y : ℝ) : ℂ) from rfl, cht_pt hL (ray_cl (h5 y hy).1), h3 y (h5 y hy).1]
    exact congrArg pt (hF.pos _ (h5 y hy).2).symm
  · rintro _ ⟨z, hz, rfl⟩ y hy h
    rw [show realPt y = pt ((y : ℝ) : ℂ) from rfl, cht_pt hL (ray_cl (h5 y hy).1), cht_pt hL (H_cl hz), h3 y (h5 y hy).1] at h
    have h6 : l.liftMap z ∈ Gap (wallLines p d).1.pos (wallLines p d).2.pos := by
      obtain ⟨q, -, hq⟩ := hl.1.2.1
      exact connectedComponentIn_subset _ _ (hq ▸ hL.maps hz)
    have h7 := gap_out G.two h6 (τ y)
    cases s
    exacts [h7.2 (OnePoint.coe_injective h), h7.1 (OnePoint.coe_injective h)]

theorem cht_inj (G : N42_4Fin.Gd p d) (hl : l.occupied p d) : InjOn l.project H := fun z hz w hw h => by
  have hL := G.lift hl
  obtain ⟨q, -, hq⟩ := hl.1.2.1
  have hm : ∀ u ∈ H, l.liftMap u ∈ Gap (wallLines p d).1.pos (wallLines p d).2.pos := fun u hu => connectedComponentIn_subset _ _ (hq ▸ hL.maps hu)
  exact hL.inj (H_cl hz) (H_cl hw) (G.inj (hm z hz) (hm w hw) h)

theorem cht_diff (hv : l.valid) : DifferentiableOn ℂ l.project H := (N34_5FinDsk.lift_conf hv).1.cexp

/-- The argument of the chart. -/
def chg (l : Lens) (c : ℝ) (z : ℂ) : ℝ := l.argument z + (l.liftMap z).im + c

theorem chg_lift (hv : l.valid) (m : ℤ) : IGBlueprint.Lift H l.project (chg l (2 * π * m)) := by
  obtain ⟨h1, h2⟩ := N34_5FinDsk.arg_lens hv
  have hd := (N34_5FinDsk.lift_conf hv).1
  refine ⟨(h1.add (Complex.continuous_im.comp_continuousOn hd.continuousOn)).add continuousOn_const, fun z hz => ?_⟩
  have h3 : deriv l.project z = Complex.exp (l.liftMap z) * deriv l.liftMap z :=
    ((hd z hz).differentiableAt (N29_7Fin.H_open.mem_nhds hz)).hasDerivAt.cexp.deriv
  have h4 : ArgOf ((l.liftMap z).im + 2 * π * m) (Complex.exp (l.liftMap z)) := by
    have h5 := N27_3Fin.argOf_add_turn (N29_1.argOf_exp_im (l.liftMap z)) m
    rwa [show (l.liftMap z).im + m * fullTurn = (l.liftMap z).im + 2 * π * m by unfold fullTurn; ring] at h5
  rw [h3]
  have := N27_3Fin.argOf_mul h4 (h2 z hz)
  rwa [show chg l (2 * π * m) z = (l.liftMap z).im + 2 * π * m + l.argument z by unfold chg; ring]

/-- **The field of the cell near a real point.** -/
theorem fld_near (hk : flowing p.q) (hL : LiftOK l) (hv : l.valid) (hi : InjOn l.project H) {L : Lab} (hLo : L.ok ⊤) {g g' : PlaneField} (hf : Fits p.q p g L g') {x : ℂ} (hx : x ∈ closure H \ {0})
    (hxw : Complex.exp (l.liftMap x) ∈ points L.win) (hlog : L.sh.log (Complex.exp (l.liftMap x)) = l.liftMap x) (c : ℝ) :
    ∃ m : ℤ, ∃ η > 0, ∀ V : Window, points V ⊆ H ∩ ball x η →
      restrictField V (shift (l.field p 0 g) c) = coordField V (localCoord (cht l)) (chg l (2 * π * m)) (chi p.q) (shift g' c) := by
  obtain ⟨j, hj⟩ := hf
  have hd := cht_diff hv
  have hcm := (hL.cont x hx)
  -- the logarithm of the disk near the point
  have hpr : ContinuousWithinAt l.project (closure H \ {0}) x := Complex.continuous_exp.continuousAt.comp_continuousWithinAt hcm
  have h1 : ∀ᶠ z in 𝓝[closure H \ {0}] x, l.project z ∈ points L.win := hpr (L.win.isOpen.mem_nhds hxw)
  have hlc : ContinuousAt L.sh.log (l.project x) := (hLo.over.1 _ hxw).continuousWithinAt.continuousAt (L.win.isOpen.mem_nhds hxw)
  have h2 : ContinuousWithinAt (fun z => L.sh.log (l.project z) - l.liftMap z) (closure H \ {0}) x := (hlc.comp_continuousWithinAt hpr).sub hcm
  have h3 : ∀ᶠ z in 𝓝[closure H \ {0}] x, ‖L.sh.log (l.project z) - l.liftMap z‖ < 2 * π := by
    have h4 : Tendsto (fun z => ‖L.sh.log (l.project z) - l.liftMap z‖) (𝓝[closure H \ {0}] x) (𝓝 0) := by
      have := h2.norm
      rwa [ContinuousWithinAt, show L.sh.log (l.project x) - l.liftMap x = 0 from sub_eq_zero.2 hlog, norm_zero] at this
    exact h4.eventually_lt_const (by positivity)
  obtain ⟨η, hη, h5⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h3)
  have h6 : ∀ z ∈ H ∩ ball x η, l.project z ∈ points L.win ∧ L.sh.log (l.project z) = l.liftMap z := fun z hz => by
    obtain ⟨a1, a2⟩ := h5 ⟨hz.2, H_cl hz.1⟩
    refine ⟨a1, ?_⟩
    have a3 : Complex.exp (L.sh.log (l.project z)) = Complex.exp (l.liftMap z) := by
      rw [hLo.over.2 _ a1]; exact sub_zero _
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 a3
    have a4 : L.sh.log (l.project z) - l.liftMap z = n * (2 * π * Complex.I) := by rw [hn]; ring
    rw [a4, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos] at a2
    have a5 : |(n : ℝ)| < 1 := by
      by_contra h
      have := mul_le_mul_of_nonneg_right (not_lt.1 h) Real.two_pi_pos.le
      linarith
    have a6 : n = 0 := by
      have : |n| < 1 := by exact_mod_cast a5
      exact Int.abs_lt_one_iff.1 this
    rw [hn, a6]; simp
  refine ⟨j, η, hη, fun V hV => ?_⟩
  have hVH : points V ⊆ H := hV.trans inter_subset_left
  have hdV := hd.mono hVH
  have hiV := hi.mono hVH
  have hmV : MapsTo l.project (points V) (points L.win) := fun z hz => (h6 z (hV hz)).1
  have hmT : MapsTo l.project (points V) (points (⊤ : Window)) := fun _ _ => by rw [N29_1.points_top]; trivial
  have hcor := N48_1Fin.corr_cont hv p
  have hchg := (chg_lift hv j).1.mono hVH
  have hL1 : L.win ≤ ⊤ := hLo.le
  have e1 : restrictField V (l.field p 0 g) = pullAdd V l.project (fun z => 0 * p.σ - (p.A + p.σ) * (l.liftMap z).im - p.b * (l.liftMap z).re - p.σ * l.argument z) g :=
    N21_2.restrictField_pullAdd hVH hd hi (fun _ _ => by rw [N29_1.points_top]; trivial) hcor g
  have e2 : coordField V (localCoord (cht l)) (chg l (2 * π * j)) (chi p.q) (shift g' c) = coordField V l.project (chg l (2 * π * j)) (chi p.q) (shift g' c) :=
    N14_1.pullAdd_congrOn (fun z hz => cht_coord hL (H_cl (hVH hz))) (fun _ _ => rfl) _
  have hic : ContinuousOn (L.sh.insertion p) (points L.win) := N28_2Fin.continuousOn_insertion hLo.over p
  have e3 : L.sh.field L.win p g = pullAdd L.win (fun z => z) (L.sh.insertion p) g := N27_5Fin.add_regular hL1 hic g
  rw [N21_2.restrict_shift hVH, e1, e2, coord_sh hdV hiV hmT hchg]
  congr 1
  unfold coordField
  have hmc : ContinuousOn (fun z => -chi p.q * chg l (2 * π * j) z) (points V) := continuousOn_const.mul hchg
  rw [← N25_6Fin.pullAdd_restr hdV hiV hmV hL1 hmc g', hj, e3, N21_2.pullAdd_shift_window hdV hiV hmV hmc,
    N4_6FieldCompose.pullAdd_comp (f := fun z => z) differentiableOn_id (injOn_id _) (fun z hz => hL1 hz) hic hdV hiV hmV hmc g]
  symm
  have h7 := PlaneTurn.pullAdd_shift (U := ⊤) (V := V) hdV hiV hmT (hcor.mono hVH) 0 (2 * π * j * chi p.q)
    (g' := fun z => L.sh.insertion p (l.project z) + -chi p.q * chg l (2 * π * j) z) (fun z hz => by
      show -p.A * (L.sh.log (l.project z)).im - p.b * (L.sh.log (l.project z)).re + _ = _
      rw [(h6 z (hV hz)).2]
      unfold chg
      show _ = 0 * chi p.q - (p.A + chi p.q) * _ - _ - chi p.q * _ - _
      ring) g
  rw [N25_2Pin.shift_zero] at h7
  show shift (pullAdd V l.project _ g) _ = _
  rw [h7, N21_2.shift_shift_window, sd_r hk, show 0 - 2 * π * j * chi p.q + j * (2 * π * chi p.q) = 0 by ring, N25_2Pin.shift_zero]

end IGBlueprint.Lib.N53_1Fin
