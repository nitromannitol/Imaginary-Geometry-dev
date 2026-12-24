import IGBlueprint.Lib.N78_MyfCel
import IGBlueprint.Lib.N78_MyfWrd
import IGBlueprint.Lib.N78_MueFit
import IGBlueprint.Lib.N78_MuePoc
import IGBlueprint.Lib.N79_1RulRaiTop

/-!
# Node 78.1, `HeldSideStep`: the sides of the held path

`heldSide`: the mean of a pair, read from one of its paths, has on both sides of this path the heights of a flow line. Used of the shared parts: `UniqStep`, `RecStep`,
`CoverStep` (inside `Shared.frame`) and `FlowWallStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Myf

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mue IGBlueprint.Lib.N78_Mhd
open IGBlueprint.Lib.N79_1RulHld (Arm pt_emb)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (inv inv_spec)
open IGBlueprint.Lib.N79_1Rul (rail Fits nearest IsFirst railHeight RailAt)
open IGBlueprint.Lib.N79_1Rul.Rai (copy rail_eq Bank Fit height_eq)

variable {p : PairParameters} {I : AnnularCut} {X : DirectedPair} {D : Chamber} {r : ℝ}

theorem half_pre (hr : 0 < r) : IsPreconnected (halfDisk r) ∧ (halfDisk r).Nonempty := by
  refine ⟨((convex_halfSpace_im_gt 0).inter (convex_ball 0 r)).isPreconnected, ⟨((r / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩⟩
  · show 0 < (((r / 2 : ℝ) : ℂ) * Complex.I).im
    simpa using hr
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith

theorem ord_pr (o : I.ordered X) (j : Bool) : I.ordered (if (!j) then (pr X j, pr X (!j)) else (pr X (!j), pr X j)) := by cases j <;> exact o

theorem bank_pr (hb : Bare X) (j : Bool) : NoBank (pr X j) := by have := bare_iff.1 hb; cases j; exacts [this.1, this.2]

section
variable {j : Bool} {e : Side} {f : ℂ → ℂ} {a : ℂ → ℝ} {k : ℤ} {τ : ℂ → ℝ} {ρ : ℝ} {ψ : ℂ → ℂ}

/-- On the segment the reading runs along the lift on the ray. -/
theorem on_rail (ft : ∀ x ∈ Icc (-r) r, ∃ s ∈ Ioo (0 : ℝ) 1, f (x : ℝ) = value ((pr X j).run s)) (C : Core I D (!j) e r f a k τ ρ ψ) {x : ℝ}
    (hx : x ∈ Icc (-ρ) ρ) : ∃ s ∈ Ioo (0 : ℝ) 1, deck k (f (x : ℝ)) = rail I (pr X j) (!j) e.opp s := by
  obtain ⟨s, hs, h⟩ := ft x (Icc_subset_Icc (by linarith [C.le]) C.le hx)
  refine ⟨s, hs, ?_⟩
  rw [h, ← Arm.ext_mid (Ioo_subset_Icc_self hs), rail_eq, C.shift]; rfl

theorem place_zero (C : Core I D (!j) e r f a k τ ρ ψ) : ψ 0 = ((ψ 0).re : ℂ) ∧ (ψ 0).re ∈ e.opp.ray := by
  have h0 : (0 : ℝ) ∈ Icc (-ρ) ρ := ⟨by linarith [C.up.pos], C.up.pos.le⟩
  have h1 := C.up.at_real h0
  have h2 := C.ray 0 h0
  simp only [Complex.ofReal_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- Near the place of 0 the wall runs along the held path. -/
theorem rail_at (hI : I.marked) (o : I.ordered X) (ft : ∀ x ∈ Icc (-r) r, ∃ s ∈ Ioo (0 : ℝ) 1, f (x : ℝ) = value ((pr X j).run s))
    (C : Core I D (!j) e r f a k τ ρ ψ) : RailAt I (pr X j) (!j) D e.opp (ψ 0).re := by
  obtain ⟨M', Y, P⟩ : ∃ M' Y, Arm (pr X j) M' I.modulus Y := by
    obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o; cases j; exacts [⟨_, _, R.one⟩, ⟨_, _, R.two⟩]
  have h1 : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝 (ψ 0).re) (𝓝 (ψ 0)) := by
    have := Complex.continuous_ofReal.tendsto (ψ 0).re
    rwa [← (place_zero C).1] at this
  filter_upwards [h1.eventually C.up.onto] with y hy
  obtain ⟨x, hx, ex⟩ := hy.2 (by simp)
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨s, hs, h2⟩ := on_rail ft C hx'
  have h3 : D.chart (realPt y) = pt (rail I (pr X j) (!j) e.opp s) := by
    show D.chart (pt (y : ℂ)) = _
    rw [← ex, C.read _ (real_cl C.up.pos hx'), h2]
  refine ⟨?_, s, hs, h3⟩
  rw [h3]
  rintro ⟨z, hz, ez⟩
  have h4 : z = deck (copy (!j) e.opp) (ext (pr X j) s) := by rw [pt_emb.injective ez, rail_eq]; rfl
  have h5 : z.re = (ext (pr X j) s).re := by rw [h4]; simp [deck]
  exact (P.re_lt hs.2).ne (h5.symm.trans hz)

/-- **The mean in the chart tends to the height of the word.** -/
theorem inner_lim (hF : FlowWallStep) (hp : p.good) (hI : I.marked) (o : I.ordered X)
    (ft : ∀ x ∈ Icc (-r) r, ∃ s ∈ Ioo (0 : ℝ) 1, f (x : ℝ) = value ((pr X j).run s)) (hroom : MapsTo f (halfDisk r) (room I X))
    (C : Core I D (!j) e r f a k τ ρ ψ) {v : Word} (hv : v.ordered) (hb : (ψ 0).re ∉ v.breaks) :
    Tendsto (fun z => inner p I (pr X j) (!j) (pr X (!j)) D v (ψ z)) (𝓝[H] (0 : ℂ)) (𝓝 (v.heights p.q (ψ 0).re)) := by
  obtain ⟨z0, z1⟩ := place_zero C
  have ht := C.up.tends
  rw [z0] at ht
  refine Tendsto.comp (g := inner p I (pr X j) (!j) (pr X (!j)) D v) ?_ ht
  by_cases h : D ∈ I.disks (pr X j) (!j) ∧ ((pr X (!j)).openTrace ∩ D.U).Nonempty
  · rw [inner_in h]
    obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o
    refine hF p.q hp.1 v hv _ (cell_side hI (ord_pr o j) h.1).1 _ (ray_ne z1) ?_ hb
    rw [← z0]
    refine cell_avoid (e₀ := e.opp) hI (ord_pr o j) h.1 C.up C.read (fun z hz => ?_) fun x hx => ?_
    · have h1 := R.mem_room.1 (deck_room (hroom (N79_1Rul.Rai.half_mono C.le hz)) k)
      cases j
      · have := h1.2.2 0; rwa [dk0] at this
      · have := h1.2.1 0; rwa [dk0] at this
    · obtain ⟨s, -, h2⟩ := on_rail ft C hx; exact ⟨s, h2.symm⟩
  · rw [inner_out h]; exact mean_lim p.q hb

end

/-- A record whose turn fits the walls. The definition of the turn of a chamber (`HeldTurn`) is not in it. -/
def Rec (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (D : Chamber) (v : Word) (c : ℝ) (τ : ℂ → ℝ) : Prop :=
  (D ∈ I.disks A second ∧ ChamberWord p I A second D v ∧ FitsWalls I A second D τ ∧ c = if second then p.d else 0) ∨
    (second = false ∧ ∃ right : Bool, E3.Pocket I A right D ∧ PocketTurn I D τ ∧ v = pocketWord p right ∧ c = pocketShift p right)

/-- **The side of the held path, from one record**, for any function `V` which is the formula of the record near the side. -/
theorem side_rec (hwall : FlowWallStep) (hp : p.good) (hI : I.marked) (o : I.ordered X) (hb : Bare X) (j : Bool) {V : ℂ → ℝ} {e : Side} {f : ℂ → ℂ}
    {T : ℂ → ℂ → ℝ} {a : ℂ → ℝ} (B : Bank I (pr X j) e 0 1 r f) (hroom : MapsTo f (halfDisk r) (room I X)) (Ft : Fit I (pr X j) e r f T a)
    {v : Word} {c : ℝ} {τ : ℂ → ℝ} (hR : Rec p I (pr X j) (!j) D v c τ) (hchart : ChordChart D.chart (pt '' (pt ⁻¹' D.U)) D.enter D.leave) {k : ℤ}
    (hk : ∀ w ∈ f '' halfDisk r, pt (deck k w) ∈ D.U ∧ plain p I V w = inner p I (pr X j) (!j) (pr X (!j)) D v (inv D.chart (deck k w)) +
      chi p.q * τ (inv D.chart (deck k w)) - c + p.r * k) :
    Tendsto (fun w => plain p I V (f w) - chi p.q * a w) (𝓝[H] (0 : ℂ)) (𝓝 (N79_1Rul.Rai.level p j e)) := by
  have hbA := bank_pr hb j
  obtain ⟨hr, fc, fi, fd, -, ft, -⟩ := id B
  have hk1 : ∀ z ∈ halfDisk r, pt (deck k (f z)) ∈ D.U := fun z hz => (hk _ ⟨z, hz, rfl⟩).1
  have hA := held_pr o j
  -- the end of the proof, from the reading of the wall
  suffices key : ∃ ρ ψ, Core I D (!j) e r f a k τ ρ ψ ∧ v.ordered ∧ (ψ 0).re ∉ v.breaks ∧ v.heights p.q (ψ 0).re - c + p.r * k = N79_1Rul.Rai.level p j e by
    obtain ⟨ρ, ψ, C, h1, h2, h3⟩ := key
    have l1 := (((inner_lim hwall hp hI o ft hroom C h1 h2).sub (C.turn.const_mul (chi p.q))).sub_const c).add_const (p.r * k)
    rw [mul_zero, sub_zero, h3] at l1
    refine l1.congr' ?_
    have hn : halfDisk ρ ∈ 𝓝[H] (0 : ℂ) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) C.up.pos), self_mem_nhdsWithin] with z h1 h2 using ⟨h2, h1⟩
    filter_upwards [hn] with z hz
    have hz' := N79_1Rul.Rai.half_mono C.le hz
    have e1 : inv D.chart (deck k (f z)) = ψ z := by
      obtain ⟨i1, i2⟩ := inv_spec hchart (show deck k (f z) ∈ pt ⁻¹' D.U from hk1 z hz')
      refine N79_1PosSta.chart_inj hchart i1 (C.up.maps hz) (i2.trans ?_)
      show _ = value (D.chart (pt (ψ z)))
      rw [C.read z (subset_closure hz)]; rfl
    rw [(hk _ ⟨z, hz', rfl⟩).2, e1]; ring
  rcases id hR with ⟨hD, hv, ⟨T', hF, walls⟩, rfl⟩ | ⟨hs, right, hP, hτ, rfl, rfl⟩
  · -- a chamber
    obtain ⟨-, -, -, h0, -, E, hE⟩ := walls
    obtain ⟨ρ, ψ, C⟩ := side_core hI o hbA hD.2.1 hD.2.2.1 B Ft hk1 (E := E) (fun e' ξ hξ hξE => by
      rcases hE e' ξ hξ hξE with ⟨h1, -⟩ | ⟨y, -, h1, -⟩ | ⟨y, h1, -⟩
      · obtain ⟨-, s, -, h2⟩ := h1.self_of_nhds; exact ⟨_, h2, Or.inl ⟨s, rfl⟩⟩
      · exact ⟨_, h1.1, Or.inr (Or.inl (by simp))⟩
      · exact ⟨_, h1.1, Or.inr (Or.inr (by simp))⟩) hF
    have ra := rail_at hI o ft C
    obtain ⟨-, z1⟩ := place_zero C
    have near : IsFirst I (!j) D → nearest I (pr X j) D e.opp < |(ψ 0).re| := fun hfst => by
      -- a wall point off the finite set, nearer to the beginning
      set x₀ := (ψ 0).re with hx₀
      have x0 : 0 < e.opp.sign * x₀ := z1
      obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 ra.eventually_nhds
      have hm : 0 < min δ |x₀| := lt_min hδ (abs_pos.2 (ray_ne z1))
      have hsg : e.opp.sign = 1 ∨ e.opp.sign = -1 := by cases e; exacts [Or.inl rfl, Or.inr rfl]
      obtain ⟨s, hs, hsE⟩ : ∃ s ∈ Ioo 0 (min δ |x₀|), x₀ - e.opp.sign * s ∉ E := by
        have h1 : (Ioo 0 (min δ |x₀|) \ (fun s => x₀ - e.opp.sign * s) ⁻¹' (E : Set ℝ)).Nonempty := by
          refine ((Ioo_infinite hm).sdiff (E.finite_toSet.preimage fun a _ b _ h => ?_)).nonempty
          have h2 : x₀ - e.opp.sign * a = x₀ - e.opp.sign * b := h
          exact N78_Mug.sg_inj (sub_right_injective h2)
        obtain ⟨s, h1, h2⟩ := h1; exact ⟨s, h1, h2⟩
      set y := x₀ - e.opp.sign * s with hy
      have sy : e.opp.sign * y = |x₀| - s := by rw [hy, mul_sub, N78_Mug.sg_back, abs_ray z1]
      have yr : y ∈ e.opp.ray := by show 0 < e.opp.sign * y; rw [sy]; linarith [hs.2.trans_le (min_le_right _ _)]
      have ya : |y| < |x₀| := by rw [abs_ray yr, sy]; linarith [hs.1]
      have ry : RailAt I (pr X j) (!j) D e.opp y := hb (by
        rw [Real.dist_eq, hy, sub_sub_cancel_left, abs_neg, abs_mul, show |e.opp.sign| = 1 by rcases hsg with h | h <;> rw [h] <;> simp, one_mul, abs_of_pos hs.1]
        exact hs.2.trans_le (min_le_left _ _))
      rcases hE e.opp y yr hsE with ⟨-, h1⟩ | ⟨y', -, h1, -⟩ | ⟨y', h1, -⟩
      · exact (h1 hfst).trans ya
      · exact (no_rail hbA hI hA hD h1.2 ry).elim
      · exact absurd h1.2.self_of_nhds ry.self_of_nhds.1
    obtain ⟨w1, w2, w3⟩ := chamber_heights (e := e.opp) hp hv h0 z1 near (ra.mono fun y hy => hy.1)
    refine ⟨ρ, ψ, C, w1, w2, ?_⟩
    rw [w3, ← height_eq, C.shift]
    have e1 : e.opp.opp = e := by cases e <;> rfl
    rw [e1, Bool.not_not]
    unfold N79_1Rul.lift
    ring
  · -- a pocket
    obtain rfl : j = true := by simpa using hs
    have hA' : HeldPath I (pr X true) false := hA
    obtain ⟨T', hF⟩ := pocketFitStep I hI (pr X true) hA' hbA (N78_Mua.cleanBank I _) right D hP τ hτ
    obtain ⟨-, hD, hg, -, -, -, -, hw⟩ := N78_Mua.pocket_iff.1 hP
    obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o
    have Q : Arm (pr X true) I.force I.modulus Y₂ := R.two
    have hp2 : pole ∉ (pr X true).trace := Q.pole
    have bank0 : ∀ {x : Sph}, x ∈ I.base → ∃ z : ℂ, x = pt z ∧ z.re = 0 := by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, rfl, hz⟩
    -- the two sides
    have side : ∀ e' : Side, ∀ ξ ∈ e'.ray, (e' = (if right then Side.left else Side.right) → ∃ z, D.chart (realPt ξ) = pt z ∧
        z ∈ range (rail I (pr X true) false e')) ∧ (e' ≠ (if right then Side.left else Side.right) → D.chart (realPt ξ) ∈ I.base) := fun e' ξ hξ => by
      have P1 := (Q.shift (-1))
      have m0 : ∀ x ∈ (pr X true).trace, ∃ z, x = pt z ∧ z ∈ range (ext (pr X true)) := fun x hx => by
        obtain ⟨z, rfl⟩ := N79_1RulHld.exists_pt fun h => hp2 (h ▸ hx)
        exact ⟨z, rfl, Q.range_iff.2 (Or.inr (Or.inl hx))⟩
      have m1 : ∀ x ∈ (AnnularCut.liftShift (pr X true) (-1)).trace, ∃ z, x = pt z ∧ z ∈ range (deck (-1) ∘ ext (pr X true)) := fun x hx => by
        obtain ⟨z, rfl⟩ := N79_1RulHld.exists_pt fun h => P1.pole (h ▸ hx)
        exact ⟨z, rfl, by rw [← Q.range_shift (-1)]; exact P1.range_iff.2 (Or.inr (Or.inl hx))⟩
      cases right <;> cases e'
      · have a0 : 0 < (-1 : ℝ) * ξ := hξ
        have := hw (-ξ) (by linarith)
        simp only [Bool.false_eq_true, ite_false, neg_neg] at this
        exact ⟨fun h => absurd h (by simp), fun _ => this.1.1⟩
      · have a0 : 0 < (1 : ℝ) * ξ := hξ
        have := hw ξ (by linarith)
        simp only [Bool.false_eq_true, ite_false] at this
        exact ⟨fun _ => m1 _ this.2, fun h => absurd rfl h⟩
      · have a0 : 0 < (-1 : ℝ) * ξ := hξ
        have := hw (-ξ) (by linarith)
        simp only [ite_true, neg_neg] at this
        exact ⟨fun _ => m0 _ this.2, fun h => absurd rfl h⟩
      · have a0 : 0 < (1 : ℝ) * ξ := hξ
        have := hw ξ (by linarith)
        simp only [ite_true] at this
        exact ⟨fun h => absurd h (by simp), fun _ => this.1.1⟩
    obtain ⟨ρ, ψ, C⟩ := side_core hI o hbA hD hg B Ft hk1 (E := ∅) (fun e' ξ hξ _ => by
      by_cases h : e' = (if right then Side.left else Side.right)
      · obtain ⟨z, h1, h2⟩ := (side e' ξ hξ).1 h; exact ⟨z, h1, Or.inl h2⟩
      · obtain ⟨z, h1, h2⟩ := bank0 ((side e' ξ hξ).2 h); exact ⟨z, h1, Or.inr (Or.inl h2)⟩) hF
    -- the ray is that of the path
    have hray : e.opp = (if right then Side.left else Side.right) := by
      by_contra hne
      have sub : Icc (-ρ) ρ ⊆ Icc (-r) r := Icc_subset_Icc (by linarith [C.le]) C.le
      have rc : Continuous fun x : ℝ => (x : ℂ) := Complex.continuous_ofReal
      have ms : MapsTo (fun x : ℝ => (x : ℂ)) (Icc (-ρ) ρ) (closure (halfDisk r)) := fun x hx => real_cl hr (sub hx)
      refine no_bank hbA (γ := fun x : ℝ => f x) (show -ρ < ρ by linarith [C.up.pos]) (fc.comp rc.continuousOn ms)
        (fun x hx y hy h => Complex.ofReal_injective (fi (ms hx) (ms hy) h)) (fun x hx => ?_) fun x hx => ?_
      · obtain ⟨z, h1, h2⟩ := bank0 ((side e.opp _ (C.ray x hx)).2 hne)
        have h3 := C.read _ (real_cl C.up.pos hx)
        rw [C.up.at_real hx] at h3
        have h4 : z = deck k (f (x : ℝ)) := pt_emb.injective (h1.symm.trans h3)
        rw [h4] at h2; simpa [deck] using h2
      · obtain ⟨s, hs, h1⟩ := ft x (sub hx)
        show pt (f (x : ℝ)) ∈ _
        rw [h1, ← Q.run_pt (Ioo_subset_Icc_self hs)]; exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩
    obtain ⟨-, z1⟩ := place_zero (j := true) C
    rw [hray] at z1
    obtain ⟨w1, w2, w3⟩ := pocket_heights (p := p) p.q right z1
    refine ⟨ρ, ψ, C, w1, w2, ?_⟩
    rw [w3, C.shift, hray]
    cases right
    · obtain rfl : e = .left := by cases e; rfl; exact absurd hray (by simp [Side.opp])
      simp [pocketShift, copy, N79_1Rul.Rai.level, Side.select]
      ring
    · obtain rfl : e = .right := by cases e; exact absurd hray (by simp [Side.opp]); rfl
      simp [pocketShift, copy, N79_1Rul.Rai.level, Side.select]

/-- **`HeldSideStep`** from the frame and the walls of the flow mean. Its hypothesis contains `RecStep`, which is false in the present words of `HeldTurn`
 See `N78_MyfNew` for the corrected words. -/
theorem heldSide_of (h : Shared) : HeldSideStep := by
  intro p hp I hI X o hb j e r f T a B hroom Ft
  obtain ⟨pre, w, hw⟩ := half_pre B.1
  obtain ⟨D, v, c, τ, hR, k, hk⟩ := h.frame hp hI o hb j (pre.image f (B.2.1.mono subset_closure)) (image_subset_iff.2 hroom) ⟨w, hw, rfl⟩
  refine side_rec h.wall hp hI o hb j B hroom Ft ?_ hR.chart hk
  exact hR.imp (fun h1 => ⟨h1.1, h1.2.1, N78_Mue.turnFit I hI _ _ (held_pr o j) (bank_pr hb j) D h1.1 τ h1.2.2.1, h1.2.2.2⟩) id

/-- **The sides of the held path**, from the shared parts. -/
theorem heldSide : FromShared HeldSideStep := heldSide_of

/-- The shared parts from the three which are not proved here or in the files imported. -/
theorem shared_of (h1 : RecStep) (h2 : CoverStep) (h3 : FlowWallStep) : Shared :=
  ⟨N78_Mxs.sideLowerStep, fun I _ X _ _ => N78_Mua.cleanBank I X.2, h1, h2, chartFitStep, pocketFitStep, h3⟩

/-- **The sides of the held path**, from the three shared parts. -/
theorem heldSide_three (h1 : RecStep) (h2 : CoverStep) (h3 : FlowWallStep) : HeldSideStep := heldSide_of (shared_of h1 h2 h3)

end IGBlueprint.Lib.N78_Myf
