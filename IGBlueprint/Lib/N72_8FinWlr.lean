import IGBlueprint.Lib.N72_8FinWlrPln
import IGBlueprint.Lib.N72_8FinWlrCor
import IGBlueprint.Lib.N72_8FinSlrAsm

/-!
# Node 72.8: `WallRide`

`frd_sheet`: near a point over the half-plane the field in turns is the field of a sheet of the plane in the map `z ↦ exp (Φ z)`, up to a constant. `walls_ride`: so a wall which comes
from a line led by strands rides. `wallRide_of`: **`WallRide` from the law of the strip path.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin

namespace Wlr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (sheetWin sheetAt sheetAt_over)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N72_3Fin (Fit hK0 Root)
open IGBlueprint.Lib.N72_4Fin (Frd srcP crc dfl)
open IGBlueprint.Lib.N55_1Fin (wa wc)
open IGBlueprint.Lib.N36_2Fin.Rad (rot)
open Slr (WRides)

variable {p : ConeProfile} {C : Set Sample}

/-- The argument of the derivative of `exp ∘ Φ`. -/
theorem lift_cexp {Φ : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hΦ : DifferentiableOn ℂ Φ V) {α : ℂ → ℝ} (hα : Lift V Φ α) :
    Lift V (fun z => Complex.exp (Φ z)) fun z => (Φ z).im + α z := by
  refine ⟨(Complex.continuous_im.comp_continuousOn hΦ.continuousOn).add hα.1, fun z hz => ?_⟩
  have h := ((hΦ.differentiableAt (hV.mem_nhds hz)).hasDerivAt.cexp).deriv
  rw [h]
  refine N72_4Fin.arg_mul ⟨Complex.exp_ne_zero _, ?_⟩ (hα.2 z hz)
  rw [Complex.norm_exp, Complex.ofReal_exp]
  unfold cis
  rw [← Complex.exp_add]; congr 1
  apply Complex.ext <;> simp

/-- **The field in turns near a point over the half-plane**, from the field of a sheet. -/
theorem frd_sheet {f : PlaneField} {Φ : ℂ → ℂ} {θ : ℝ} {g : DiskField} (hd : DifferentiableOn ℂ Φ H) (hi : InjOn Φ H) (hF : Frd p (srcP p) f Φ θ g)
    {z : ℂ} (hz : z ∈ H) {bN : Fin 2 × ℤ} (hb : Complex.exp (Φ z) ∈ points (sheetWin bN.1)) :
    ∃ r ∈ Ioo (0 : ℝ) (1/2), ball z r ⊆ H ∧ InjOn (fun w => Complex.exp (Φ w)) (ball z r) ∧ MapsTo (fun w => Complex.exp (Φ w)) (ball z r) (points (sheetWin bN.1)) ∧
      ∃ β : ℂ → ℝ, Lift (ball z r) (fun w => Complex.exp (Φ w)) β ∧ ∀ s : Side, ∃ c : ℝ,
        dfl p θ g s (win (ball z r)) = shift (coordField (win (ball z r)) (fun w => Complex.exp (Φ w)) β (chi (dual p.K)) ((sheetAt bN.1 bN.2).field (sheetWin bN.1) (srcP p) f)) c := by
  have hVo : ∀ r, points (win (ball z r)) = ball z r := fun r => Rid.ball_pts z r
  have c1 : ContinuousAt Φ z := (hd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds hz)).continuousAt
  have e1 : ∀ᶠ w in 𝓝 z, w ∈ H ∧ Φ w ∈ ball (Φ z) 1 ∧ Complex.exp (Φ w) ∈ points (sheetWin bN.1) :=
    Filter.Eventually.and (show ∀ᶠ w in 𝓝 z, w ∈ H from QuantumZipper.isOpen_H.mem_nhds hz) ((c1.eventually (ball_mem_nhds _ one_pos)).and
      (c1.cexp.eventually ((sheetWin bN.1).isOpen.mem_nhds hb)))
  obtain ⟨r₁, hr₁, e2⟩ := Metric.eventually_nhds_iff_ball.1 e1
  set r := min r₁ (1/4) with hr
  have hr0 : 0 < r := lt_min hr₁ (by norm_num)
  have hr2 : r < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  have e3 : ∀ w ∈ ball z r, w ∈ H ∧ Φ w ∈ ball (Φ z) 1 ∧ Complex.exp (Φ w) ∈ points (sheetWin bN.1) := fun w hw => e2 w (ball_subset_ball (min_le_left _ _) hw)
  have hBH : ball z r ⊆ H := fun w hw => (e3 w hw).1
  have hdB := hd.mono hBH
  have hinj : InjOn (fun w => Complex.exp (Φ w)) (ball z r) := by
    intro w hw w' hw' h
    refine hi (hBH hw) (hBH hw') ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have h1 : dist (Φ w) (Φ w') < 1 + 1 := (dist_triangle_right _ _ (Φ z)).trans_lt (add_lt_add (e3 w hw).2.1 (e3 w' hw').2.1)
    have h2 : dist (Φ w) (Φ w') = |(n : ℝ)| * (2 * π) := by
      rw [dist_eq_norm, hn, add_sub_cancel_left, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_intCast, Complex.norm_ofNat,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    have h3 : n = 0 := by
      by_contra h0
      have h4 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      nlinarith [Real.pi_gt_three]
    rw [hn, h3]; simp
  have hmap : MapsTo (fun w => Complex.exp (Φ w)) (ball z r) (points (sheetWin bN.1)) := fun w hw => (e3 w hw).2.2
  obtain ⟨α₀, l1, l2⟩ := hF (win (ball z r)) (by rw [hVo]; exact hBH) (by rw [hVo]; exact Slr.crc_inj_any _ hr2) (by rw [hVo]; exact (convex_ball _ _).isPreconnected)
  rw [hVo] at l1
  have l3 := lift_cexp isOpen_ball hdB l1
  obtain ⟨c', hc'⟩ := N72_4Fin.sheet_turn (V := win (ball z r)) (by rw [hVo]; exact (convex_ball _ _).isPreconnected) (sheetAt_over bN.1 bN.2) rfl
    (by rw [hVo]; exact hdB.continuousOn) (by rw [hVo]; exact hmap)
  refine ⟨r, ⟨hr0, hr2⟩, hBH, hinj, hmap, _, l3, fun s => ?_⟩
  obtain ⟨c, l4⟩ := l2 s
  have hE : DifferentiableOn ℂ (fun w => Complex.exp (Φ w)) (points (win (ball z r))) := by rw [hVo]; exact hdB.cexp
  have hE' : InjOn (fun w => Complex.exp (Φ w)) (points (win (ball z r))) := by rw [hVo]; exact hinj
  have hE'' : MapsTo (fun w => Complex.exp (Φ w)) (points (win (ball z r))) (points (sheetWin bN.1)) := by rw [hVo]; exact hmap
  have hlog : ContinuousOn (sheetAt bN.1 bN.2).log (points (sheetWin bN.1)) := (sheetAt_over bN.1 bN.2).1.continuousOn
  have hins : ContinuousOn ((sheetAt bN.1 bN.2).insertion (srcP p)) (points (sheetWin bN.1)) :=
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hlog)).sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hlog))
  have hb1 : ContinuousOn (fun w => -chi (dual p.K) * ((Φ w).im + α₀ w)) (points (win (ball z r))) := by rw [hVo]; exact continuousOn_const.mul l3.1
  have hG : ContinuousOn (fun w => -chi (srcP p).q * α₀ w - (chi (srcP p).q + (srcP p).A) * (Φ w).im - (srcP p).b * (Φ w).re) (points (win (ball z r))) := by
    rw [hVo]
    exact ((continuousOn_const.mul l1.1).sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hdB.continuousOn))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hdB.continuousOn))
  set κ := -(srcP p).A * c'.im - (srcP p).b * c'.re with hκ
  have m1 : coordField (win (ball z r)) (fun w => Complex.exp (Φ w)) (fun w => (Φ w).im + α₀ w) (chi (dual p.K)) ((sheetAt bN.1 bN.2).field (sheetWin bN.1) (srcP p) f) =
      shift (pullAdd (win (ball z r)) (fun w => Complex.exp (Φ w)) (fun w => -chi (srcP p).q * α₀ w - (chi (srcP p).q + (srcP p).A) * (Φ w).im - (srcP p).b * (Φ w).re) f) κ := by
    refine (N72_4Fin.pull_reg (h := f) le_top hE hE' hE'' hb1 hins).trans ?_
    have h := N21_2Fin.pullAdd_shift (U := ⊤) hE hE' (fun _ _ => trivial) hG 0 (-κ) (g' := fun w => (fun w => -chi (dual p.K) * ((Φ w).im + α₀ w)) w +
        (sheetAt bN.1 bN.2).insertion (srcP p) (Complex.exp (Φ w))) (fun w hw => by
      show -chi (dual p.K) * ((Φ w).im + α₀ w) + (-(srcP p).A * ((sheetAt bN.1 bN.2).log (Complex.exp (Φ w))).im - (srcP p).b * ((sheetAt bN.1 bN.2).log (Complex.exp (Φ w))).re) = _
      rw [hc' w hw, Complex.add_im, Complex.add_re, hκ]
      show _ = -chi (dual p.K) * α₀ w - (chi (dual p.K) + (srcP p).A) * (Φ w).im - (srcP p).b * (Φ w).re - _
      ring) f
    rw [N25_2Pin.shift_zero, zero_sub, neg_neg] at h
    exact h
  refine ⟨c - κ, ?_⟩
  rw [m1, l4, N21_2Fin.shift_shift]
  congr 1; ring

/-- The clause on the walls does not see a turn and a constant (`Slr.wrides_turn` for any constant). -/
theorem wq_turn (hp : Fit p) (r r' : Radial) (g : DiskField) (θ d : ℝ) (hA' : AllGen r.W) (hl' : Tendsto r.tip atTop (𝓝 0)) (hW : r'.W = fun t => θ + r.W t)
    (h : Slr.Wq p C r.W g) : Slr.Wq p C r'.W (rot (-θ) d g) := by
  intro _ _ Y Z q V hR s t ht z hz e
  have hR' := N72_3Fin.Roo.root_turn (r := Lst.bar r.W) (s := Lst.bar r'.W) (b := θ) hA' hl' hW hR
  obtain ⟨ρ, hρ, h1, θ', h2⟩ := h hA' hl' Y Z q V hR' s t ht z hz e
  refine ⟨ρ, hρ, h1, ?_⟩
  have hi : InjOn (crc (r.W 0)) (points (win (ball z ρ))) := by rw [Rid.ball_pts]; exact Slr.crc_inj_any _ hρ.2
  refine ⟨θ' + ((chi (dual p.K) + p.circular.strength p.K) * θ + d) / chi (dual p.K), Slr.rides_shift (Slr.chi_ne hp) ?_⟩
  have e0 : r'.W 0 = r.W 0 + θ := by rw [hW]; exact add_comm _ _
  rw [e0, Slr.dfl_turn p (r.W 0) θ _ g s (by rw [Rid.ball_pts]; exact h1) hi, N21_2Fin.shift_shift,
    show -(chi (dual p.K) + p.circular.strength p.K) * θ - d + ((chi (dual p.K) + p.circular.strength p.K) * θ + d) = 0 by ring, N21_2Fin.shift_zero]
  exact h2

/-- **The walls which come from lines led by strands ride.** -/
theorem walls_ride (hp : Fit p) {f : PlaneField} {u : DiskPair} (hD : Wdt p f u) (hL : ∀ (σ : Side) (s : ℝ), ∃ bN : Fin 2 × ℤ,
    Complex.exp ((σ.select (wc (srcP p) f) (wa (srcP p) f)).pos s) ∈ points (sheetWin bN.1) ∧
      Lez C (dual p.K) ((sheetAt bN.1 bN.2).field (sheetWin bN.1) (srcP p) f) (fun r => Complex.exp ((σ.select (wc (srcP p) f) (wa (srcP p) f)).pos r)) s) :
    Slr.Wq p C u.1.W u.2 := by
  intro hA hl Y Z q V hR s t ht z hz e
  have hR' : Root p.K (p.r = p.a₀) u.1 Y Z q V := N72_3Fin.Roo.root_turn (r := u.1) (s := Lst.bar u.1.W) (b := 0) hA hl (funext fun t => (zero_add _).symm) hR
  obtain ⟨Φ, d1, d2, d3, d4⟩ := hD Y Z q V hR'
  obtain ⟨ω, w1, w2, w3⟩ := d4 s
  have hz' : ∀ {v : ℝ} {z' : ℂ}, v ∈ Ioo (0 : ℝ) 1 → (Z s).run v = pt z' → Φ z' = (s.select (wc (srcP p) f) (wa (srcP p) f)).pos (ω v) := fun {v z'} hv h => by
    obtain ⟨y, -, a1, a2⟩ := w3 v hv
    rw [← a2, OnePoint.coe_injective (h.symm.trans a1)]
  obtain ⟨bN, b1, b2⟩ := hL s (ω t)
  obtain ⟨r, hr, h1, h2, h3, β, h4, h5⟩ := frd_sheet d1 d2 d3 hz (bN := bN) (by rw [hz' ht e]; exact b1)
  obtain ⟨c, h6⟩ := h5 s
  refine ⟨r, hr, h1, ?_⟩
  -- a short piece of the wall in the disc
  have hc : ContinuousAt (fun v => value ((Z s).run v)) t := by
    refine ContinuousAt.comp (g := value) ?_ (N17_2Window.continuous_run (Z s)).continuousAt
    rw [e]; exact OnePoint.continuousAt_coe.2 continuousAt_id
  have e1 : ∀ᶠ v in 𝓝 t, value ((Z s).run v) ∈ ball z r ∧ v ∈ Ioo (0 : ℝ) 1 := by
    refine (hc.eventually (isOpen_ball.mem_nhds ?_)).and (Ioo_mem_nhds ht.1 ht.2)
    show value ((Z s).run t) ∈ ball z r
    rw [e]; exact mem_ball_self hr.1
  obtain ⟨δ, hδ, e2⟩ := Metric.eventually_nhds_iff_ball.1 e1
  have e3 : ∀ v ∈ Icc (t - δ / 2) (t + δ / 2), value ((Z s).run v) ∈ ball z r ∧ v ∈ Ioo (0 : ℝ) 1 := fun v hv =>
    e2 v (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)
  have hI : Icc (t - δ / 2) (t + δ / 2) ⊆ Ioo 0 1 := fun v hv => (e3 v hv).2
  refine rides_of_lez (Slr.chi_ne hp) (by rw [Rid.ball_pts]; exact h1) ht (b2.pull (V := win (ball z r)) (F := fun w => Complex.exp (Φ w)) (β := β) (c₂ := c)
    (by rw [Rid.ball_pts]; exact (d1.mono h1).cexp) (by rw [Rid.ball_pts]; exact h2) (by rw [Rid.ball_pts]; exact h3) (by rw [Rid.ball_pts]; exact h4) h6 (half_pos hδ)
    (w1.mono hI) (w2.mono hI) fun v hv => ?_)
  obtain ⟨a1, a2⟩ := e3 v hv
  refine ⟨by rw [Rid.ball_pts]; exact a1, ?_⟩
  show Complex.exp (Φ (value ((Z s).run v))) = _
  rw [hz' a2 (Rra.eq_pt_of_value (h1 a1) rfl)]


end Wlr

open IGBlueprint IGBlueprint.Lib

/-- **`WallRide`**, from the law of the strip path. It holds for every start `w`; the text asks for `w = 0`. -/
theorem wallRide_of (hS : N72_3Fin.Roo.StripLaw) : Slr.WallRide := by
  intro p hp C hC
  exact Wlr.one_of_plane hS hp (Q := fun u => Slr.Wq p C u.1.W u.2) (fun r r' g θ d => Wlr.wq_turn hp r r' g θ d)
    ((Wlr.walls_lez hp hC).mono fun _ hx _ _ hD => Wlr.walls_ride hp hD hx) 0

end IGBlueprint.Lib.N72_8Fin
