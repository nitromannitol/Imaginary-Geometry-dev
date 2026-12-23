import IGBlueprint.Lib.N46_3FinRdXLbk
import IGBlueprint.Lib.N46_3FinRdXLin

/-!
# Node 46.3, `ReadStep`: the offset of an arm is absolute

`off_const`: the offset of the heights is the same along the arm. **`off_line`**: if the arm runs in the end along the line of the origin ray of the angle
`θ`, then the offset is `- θ σ`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N53_1Fin
open IGBlueprint.Lib.N29_7Fin (exists_walls)
open IGBlueprint.Lib.N62_8Fin (SideChart base half_base half_mono bankHeight)
open IGBlueprint.Lib.N66_1Fin (reoff reoff_chart Sided)

variable {p : Seed} {T : PlaneField} {θ t₀ : ℝ} {a c b : Passage} {σ : ℝ → ℝ}

/-- **The offset is constant along the arm.** -/
theorem off_const {v P : ℝ} (h : ∀ t > 0, ∃ n : ℤ, ∀ᶠ r in 𝓝 t, Lbk p T (reoff b (v + n * P)) r ∧ Sided univ b r) :
    ∃ n : ℤ, ∀ t > 0, Lbk p T (reoff b (v + n * P)) t := by
  obtain ⟨n, hn⟩ := h 1 one_pos
  refine ⟨n, ?_⟩
  set S : Set ℝ := {t | Lbk p T (reoff b (v + n * P)) t} with hS
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs, hs'⟩ := hcon
  have key : ∀ t > 0, t ∈ interior S ∨ t ∈ interior Sᶜ := fun t ht => by
    obtain ⟨m, hm⟩ := h t ht
    by_cases e : v + m * P = v + n * P
    · left
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [hm] with r hr
      show Lbk p T _ r
      rw [← e]; exact hr.1
    · right
      rw [mem_interior_iff_mem_nhds]
      filter_upwards [hm] with r hr
      exact fun h' => e (hr.1.off_eq h' hr.2)
  obtain ⟨r, -, h1, h2⟩ := (isPreconnected_Ioi (a := (0 : ℝ))) (interior S) (interior Sᶜ) isOpen_interior isOpen_interior (fun t ht => key t ht)
    ⟨1, mem_Ioi.2 one_pos, mem_interior_iff_mem_nhds.2 (hn.mono fun r hr => hr.1)⟩ ⟨s, hs, (key s hs).resolve_left fun h => hs' (interior_subset h)⟩
  exact (interior_subset h2) (interior_subset h1)

/-- The secants of the arm are principal far out. -/
def Nrm (b : Passage) : Prop := ∀ s > 0, ∀ᶠ r in atTop, b.arg s r = (b.pos r - b.pos s).arg

/-- The secants of the arm on the line are those of the line. -/
theorem line_arg (ha : N40_4Fin.LineP a) (Tb : Tl b.pos a.pos t₀ σ) (h0 : 0 < t₀) (hb : liftedSecants (Ioi 0) b.pos b.arg) (hn : Nrm b)
    {s s' : ℝ} (hs : t₀ ≤ s) (hss : s < s') : b.arg s s' = a.arg (σ s) (σ s') := by
  let D : Set (ℝ × ℝ) := {q | t₀ ≤ q.1 ∧ q.1 < q.2}
  have hD : Convex ℝ D := by
    rintro x ⟨a1, a2⟩ y ⟨b1, b2⟩ m n hm hn hmn
    simp only [D, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    constructor
    · have : t₀ = m * t₀ + n * t₀ := by rw [← add_mul, hmn, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left a1 hm, mul_le_mul_of_nonneg_left b1 hn]
    · rcases hm.eq_or_lt with rfl | hm
      · obtain rfl : n = 1 := by linarith
        simpa using b2
      · nlinarith [mul_lt_mul_of_pos_left a2 hm, mul_le_mul_of_nonneg_left b2.le hn]
  obtain ⟨⟨h1, h2⟩, -⟩ := N29_1.logSecants_spec ha.line
  have hm : ∀ q ∈ D, (σ q.1, σ q.2) ∈ secantDomain univ := fun q hq => ⟨mem_univ _, mem_univ _, Tb.mono hq.1 (hq.1.trans hq.2.le) hq.2⟩
  have hm' : ∀ q ∈ D, q ∈ secantDomain (Ioi 0) := fun q hq => ⟨h0.trans_le hq.1, h0.trans_le (hq.1.trans hq.2.le), hq.2⟩
  have c1 : ContinuousOn (fun q : ℝ × ℝ => a.arg (σ q.1) (σ q.2)) D := by
    rw [ha.arg]
    exact h1.comp (f := fun q : ℝ × ℝ => (σ q.1, σ q.2)) ((Tb.cont.comp continuousOn_fst fun q hq => hq.1).prodMk
        (Tb.cont.comp continuousOn_snd fun q hq => hq.1.trans hq.2.le)) hm
  have c2 : ∀ q ∈ D, ArgOf (a.arg (σ q.1) (σ q.2)) (b.pos q.2 - b.pos q.1) := fun q hq => by
    rw [ha.arg, Tb.eq _ hq.1, Tb.eq _ (hq.1.trans hq.2.le)]; exact h2 _ (hm q hq)
  have c3 : ∀ᶠ r in atTop, a.arg (σ t₀) (σ r) = (b.pos r - b.pos t₀).arg := by
    filter_upwards [Tb.top.eventually (late_right ha.line (σ t₀)), eventually_ge_atTop t₀] with r h3 h4
    rw [ha.arg, secant_principal ha.line h3, Tb.eq r h4, Tb.eq t₀ le_rfl]
  obtain ⟨r, e1, e2, e3⟩ := (c3.and ((hn t₀ h0).and (eventually_gt_atTop t₀))).exists
  have h4 : b.arg s s' - a.arg (σ s) (σ s') = b.arg t₀ r - a.arg (σ t₀) (σ r) :=
    N29_1.connected_turn_constant (d := fun q : ℝ × ℝ => b.arg q.1 q.2 - a.arg (σ q.1) (σ q.2)) hD.isPreconnected ((hb.1.mono hm').sub c1)
      (fun q hq => N27_3Fin.argOf_diff (hb.2 q (hm' q hq)) (c2 q hq)) (show (s, s') ∈ D from ⟨hs, hss⟩) (show (t₀, r) ∈ D from ⟨le_rfl, e3⟩)
  rw [e1, e2, sub_self] at h4
  exact sub_eq_zero.1 h4

/-- **The offset of an arm which ends on a line.** -/
theorem off_line (H : Gl p T θ a c) (Tb : Tl b.pos a.pos t₀ σ) (h0 : 0 < t₀) (hI : Ioi 0 ⊆ b.I) (hcb : Continuous b.pos)
    (hb : liftedSecants (Ioi 0) b.pos b.arg) (hn : Nrm b) (hL : ∀ t > 0, Lbk p T b t) : b.offset = -θ * p.σ := by
  obtain ⟨s, hs, r, Φ, L, α, ρ, S, hρ, l, y₀, G, R, hrR, e1, e2, U⟩ := line_chart H Tb (fun x hx => hI (h0.trans_le hx)) hcb
  have hr := S.pos
  have hv := U.inc.1
  obtain ⟨hOK, -⟩ := exists_walls (l := l) H.la.line H.lc.line hv U.inc.2.2
  obtain ⟨r₀, a1, a2, hre, a4⟩ := bv_pull (H.bv l U.inc e1 e2) U.pos U.seen.gm
  obtain ⟨r', hr', -, hval⟩ := hL s (h0.trans hs) .left r Φ L α ρ S
  -- the working radius
  set q := min r' (r₀ / 4) with hq
  have q0 : 0 < q := lt_min hr'.1 (by linarith)
  have qr : q ≤ r := (min_le_left _ _).trans hr'.2
  have q4 : 4 * q ≤ r₀ := by linarith [min_le_right r' (r₀ / 4)]
  have qr₀ : q ≤ r₀ := by linarith
  have V : Seen l Φ y₀ G q := U.seen.mono q0 (by linarith)
  have hre' : ∀ z ∈ ball (0 : ℂ) q, 0 < (deriv G z).re := fun z hz => hre z (ball_subset_ball qr₀ hz)
  have hQ : halfDisk q ⊆ halfDisk r := half_mono qr
  have hHb : Hd q ⊆ base r := fun z hz => ⟨hz.2, (mem_ball_zero_iff.1 hz.1).trans_le qr⟩
  -- the two secant arguments differ by a constant
  have hne : ∀ x ∈ Prs q, x.1 ≠ x.2 := fun x hx h => (h ▸ hx.2.2).false
  have cL : ContinuousOn (fun x : ℂ × ℂ => L x.1 x.2 - Sc l y₀ G x) (Prs q) :=
    (S.pair.1.mono fun x hx => ⟨hHb hx.1, hHb hx.2.1, hne x hx⟩).sub (V.sc_cont hv hre')
  have cT := fun x (hx : x ∈ Prs q) => N27_3Fin.argOf_diff (S.pair.2 _ (hHb hx.1) _ (hHb hx.2.1) (hne x hx)).1 (V.sc_arg hv hre' hx)
  have x0 : |(0 : ℝ)| < q := by simpa using q0
  have x1 : |q / 2| < q := by rw [abs_of_pos (half_pos q0)]; linarith
  have hp : (((0 : ℝ) : ℂ), ((q / 2 : ℝ) : ℂ)) ∈ Prs q := ⟨hd_real x0, hd_real x1, by simpa using q0⟩
  set κ := L ((0 : ℝ) : ℂ) ((q / 2 : ℝ) : ℂ) - Sc l y₀ G (((0 : ℝ) : ℂ), ((q / 2 : ℝ) : ℂ)) with hκ
  have k1 : ∀ x ∈ Prs q, L x.1 x.2 = Sc l y₀ G x + κ := fun x hx => by
    have := N29_1.connected_turn_constant (prs_convex q).isPreconnected cL cT hx hp
    dsimp only at this; rw [hκ]; linarith
  have k2 : ∀ z ∈ halfDisk q, α z = Nm l y₀ G z + κ := fun z hz => by
    have hzε : ∀ᶠ ε : ℝ in 𝓝[>] 0, z + (ε : ℂ) ∈ halfDisk q := by
      have h4 : ContinuousAt (fun ε : ℝ => z + (ε : ℂ)) 0 := by fun_prop
      exact nhdsWithin_le_nhds (h4.eventually ((hdo q).mem_nhds (by simpa using hz)))
    have t1 : Tendsto (fun ε : ℝ => z + (ε : ℂ)) (𝓝[>] 0) (𝓝[≠] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun ε : ℝ => z + (ε : ℂ) := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have : (0 : ℝ) < ε := hε
        simp [this.ne']
    refine tendsto_nhds_unique ((S.diag z (hQ hz)).comp t1) (((V.sc_lim hv hre' hz).add_const κ).congr' ?_)
    filter_upwards [hzε, self_mem_nhdsWithin] with ε h4 h5
    exact (k1 _ ⟨hd_sub hz, hd_sub h4, by have : (0 : ℝ) < ε := h5; simpa using this⟩).symm
  -- the value from the heights
  have x2 : (0 : ℝ) ∈ Ioo (-q) q := ⟨by linarith, q0⟩
  have x3 : q / 2 ∈ Ioo (-q) q := ⟨by linarith, by linarith⟩
  have v1 := hval q ⟨q0, min_le_left _ _⟩ 0 x2 (q / 2) x3 (by linarith)
  have hin : ∀ y ∈ Ioo (-q) q, y ∈ Ioo (-r) r := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hlt : ρ 0 < ρ (q / 2) := by
    have := S.mono (hin _ x2) (hin _ x3) (by linarith)
    simpa [Side.opp, Side.sign] using this
  have hF : ∀ y ∈ Ioo (-q) q, Φ (y : ℝ) = a.pos (σ (ρ y)) := fun y hy => by rw [(S.mem y (hin y hy)).2, Tb.eq _ (hρ y (hin y hy))]
  have h5 : bankHeight p.q b .left L ρ 0 (q / 2) = -lam p.q + b.offset - p.σ * κ := by
    have t1 := (Up.turn_eq H e1 ⟨U.inc, V, U.pos⟩ x0 x1 (hF _ x2) (hF _ x3) (Tb.mono (hρ _ (hin _ x2)) (hρ _ (hin _ x3)) hlt))
    have t2 := line_arg H.la Tb h0 hb hn (hρ _ (hin _ x2)) hlt
    have t3 := k1 _ hp
    have t4 : Sc l y₀ G (((0 : ℝ) : ℂ), ((q / 2 : ℝ) : ℂ)) = b.arg (ρ 0) (ρ (q / 2)) := by
      unfold Sc
      dsimp only
      have w1 := quot_pos V.gm.diff hre' (hd_real x0).1 (hd_real x1).1 (hne _ hp)
      have g1 : ∀ {x : ℝ}, |x| < q → G x = ((G x).re : ℂ) := fun {x} h => Complex.ext (by simp) (by simpa using (V.gm.real x h).1)
      have w2 : ((G ((q / 2 : ℝ) : ℂ) - G ((0 : ℝ) : ℂ)) / (((q / 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ))).arg = 0 := by
        rw [g1 x0, g1 x1] at w1 ⊢
        have w3 : (((G ((q / 2 : ℝ) : ℂ)).re : ℂ) - ((G ((0 : ℝ) : ℂ)).re : ℂ)) / (((q / 2 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)) =
            ((((G ((q / 2 : ℝ) : ℂ)).re - (G ((0 : ℝ) : ℂ)).re) / (q / 2 - 0) : ℝ) : ℂ) := by push_cast; rfl
        rw [w3] at w1 ⊢
        rw [Complex.ofReal_re] at w1
        exact Complex.arg_ofReal_of_nonneg w1.le
      rw [w2, t1, t2, add_zero]
    dsimp only at t3
    unfold bankHeight
    rw [min_eq_left hlt.le, max_eq_right hlt.le, t3, t4]
    simp only [Side.sign, Side.select, ite_true]
    show _ + p.σ * _ = _
    ring
  -- the value from the lens
  have hc : ContinuousOn (fun z => -p.σ * (deriv G z).arg - p.σ * κ) (ball 0 r₀) := by
    refine (continuousOn_const.mul fun z hz => ?_).sub continuousOn_const
    exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := deriv G) (Complex.continuousAt_arg (Or.inl (hre z hz)))
      (((U.seen.gm.diff.deriv isOpen_ball).continuousOn.mono (ball_subset_ball a2)) z hz)
  have v2 := a4 q q0 q4 _ hc (-p.σ * κ) fun x hx => by
    have h2 := (U.seen.gm.real x (hx.trans_le a2)).2
    have h3 : (deriv G x).arg = 0 := by
      rw [Complex.arg_eq_zero_iff]; exact ⟨h2.2.le, h2.1⟩
    rw [h3]; ring
  have hpq : points (hCap q) = halfDisk q := N62_8Fin.cap_pts q
  have hsr : halfDisk q ⊆ ball (0 : ℂ) r₀ := fun z hz => ball_subset_ball qr₀ hz.2
  have e3 : pullAdd (hCap q) (fun z => (y₀ : ℂ) + G z) (fun z => -p.σ * (deriv G z).arg - p.σ * κ) (l.field p 0 T) = lf p T q α Φ := by
    have hd : DifferentiableOn ℂ l.project (points hWin) := (N34_5FinDsk.lift_conf hv).1.cexp
    unfold Lens.field
    rw [N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := hCap q) hd (Up.project_inj H U.inc) (fun _ _ => mem_univ _) (N48_1Fin.corr_cont hv p)
      ((V.gm.diff.mono (by rw [hpq]; exact fun z hz => hz.2)).const_add _) (fun z hz w hw h => V.gm.inj (hpq ▸ hz : z ∈ halfDisk q).2 (hpq ▸ hw : w ∈ halfDisk q).2 (add_left_cancel h))
      (fun z hz => V.up (hpq ▸ hz)) (hc.mono (by rw [hpq]; exact hsr))]
    unfold lf
    refine N14_1.pullAdd_congrOn (fun z hz => ?_) (fun z hz => ?_) T
    · show Complex.exp (l.liftMap ((y₀ : ℂ) + G z)) = Complex.exp (Φ z)
      rw [V.eq z (hd_sub (hpq ▸ hz))]
    · unfold Et
      rw [V.eq z (hd_sub (hpq ▸ hz)), k2 z (hpq ▸ hz)]
      unfold Nm; ring
  rw [e3] at v2
  rw [h5] at v1
  have := N59_2Fin.boundaryValue_unique isOpen_Ioo ⟨0, x2⟩ v1 v2
  linarith

end IGBlueprint.Lib.N46_3Fin.RdX
