import IGBlueprint.Lib.N76_5Glued

/-! The closed side of the pole of an overlap loop is the set covered by the glued map. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal Real

namespace IGBlueprint.N765

/-- The crosscut of a bead from the right shore point `yR` to the left shore point `yL` (bank
parameters): the image of a straight segment of the strip. -/
def overlapLoop (B : QuantumBead) (yL yR : ℝ) : Set Sph :=
  (fun r : ℝ => B.strip (pt ((1-(r:ℂ))*(yR:ℂ) + (r:ℂ)*(-(yL:ℂ) + π*Complex.I)))) '' Icc 0 1

/-- The seam clock `x` lies on both shores of the bead `n`, at the shore points `yL`, `yR`. -/
def OverlapAt (γ : ℝ) (D : BeadSequence) (n : ℕ) (x yL yR : ℝ) : Prop :=
  x = (beadTotals γ D (Ioo 0 (D n).1)).1 + ((D n).2.length γ .left (Ioi yL)).toReal ∧
  x = (beadTotals γ D (Ioo 0 (D n).1)).2 + ((D n).2.length γ .right (Iio yR)).toReal

/-- The field `g` on the chart domain `V` is the field `k` of the image chart pulled back by `f`,
seam clocks being multiplied by `lam`. Tested away from the initial tip. -/
def FieldAgrees (γ lam : ℝ) (f : SphereMap) (V : Region) (g k : PlaneField) : Prop :=
  PullAdd (V := win {z : ℂ | pt z ∈ V ∧ z ≠ 0}) (localCoord f)
    (fun z => quantumQ γ*Real.log ‖deriv (localCoord f) z‖ - 2/γ*Real.log lam)
    k (restrictField (win {z : ℂ | pt z ∈ V ∧ z ≠ 0}) g)

end IGBlueprint.N765

namespace IGBlueprint.Lib.N76_5Tail

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.N765
open IGBlueprint.Lib.N76_4Rigid (edge sgn bdry_cases pt_closure_half pole_closure_half)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

variable {γ : ℝ} {D : BeadSequence} {A : Curve} {n₀ : ℕ} {x₀ yL yR : ℝ} {xs : Side → ℝ}

/-- The half line coordinates of the two ends of the crosscut. -/
def ends (yL yR : ℝ) : Side → ℝ := fun s => if s = .left then -yL else yR

theorem meet_of_overlap (C : Chain γ D A) (M : Maps D A) (h : OverlapAt γ D n₀ x₀ yL yR) :
    Meet γ D n₀ x₀ (ends yL yR) := by
  have split : ∀ (s : Side) (S T : Set ℝ) (y : ℝ), S = T ∪ {y} →
      (D n₀).2.length γ s S = (D n₀).2.length γ s T := by
    intro s S T y e
    rw [e]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [length_singleton C M, add_zero]))
      (measure_mono subset_union_left)
  refine ⟨fun s => ?_⟩
  have hb : ∀ s, (beadTotals γ D (Ioo 0 (D n₀).1)) =
      ((before γ D n₀ .left).toReal, (before γ D n₀ .right).toReal) := fun _ => by
    unfold beadTotals
    rw [sideMass_Ioo C, sideMass_Ioo C]
  cases s with
  | left =>
    have e : upto γ D n₀ .left (ends yL yR .left) = (D n₀).2.length γ .left (Ioi yL) := by
      refine split .left _ _ yL ?_
      ext y
      change -y ≤ -yL ↔ y ∈ Ioi yL ∪ {yL}
      rw [neg_le_neg_iff, union_singleton, Set.Ioi_insert, mem_Ici]
    rw [e, h.1, hb .left]
  | right =>
    have e : upto γ D n₀ .right (ends yL yR .right) = (D n₀).2.length γ .right (Iio yR) := by
      refine split .right _ _ yR ?_
      ext y
      change y ≤ yR ↔ y ∈ Iio yR ∪ {yR}
      rw [union_singleton, Set.Iio_insert, mem_Iic]
    rw [e, h.2, hb .right]

theorem overlapLoop_eq (M : Maps D A) :
    overlapLoop (D n₀).2 yL yR = loopPt M n₀ (ends yL yR) '' Icc 0 π := by
  have key : ∀ r ∈ Icc (0:ℝ) 1,
      (D n₀).2.strip (pt ((1-(r:ℂ))*(yR:ℂ) + (r:ℂ)*(-(yL:ℂ) + π*Complex.I))) =
        loopPt M n₀ (ends yL yR) (r * π) := by
    intro r hr
    have hθ : r * π ∈ Icc 0 π :=
      ⟨mul_nonneg hr.1 Real.pi_pos.le, mul_le_of_le_one_left Real.pi_pos.le hr.2⟩
    set z : ℂ := (1-(r:ℂ))*(yR:ℂ) + (r:ℂ)*(-(yL:ℂ) + π*Complex.I) with hz
    have ez : z = (line (ends yL yR) (r * π) : ℂ) + ((r * π : ℝ) : ℂ) * Complex.I := by
      have : line (ends yL yR) (r * π) = yR - r * (yR - -yL) := by
        unfold line ends
        rw [mul_div_cancel_right₀ _ Real.pi_ne_zero, if_neg (by decide), if_pos rfl]
      rw [this, hz]
      push_cast
      ring
    have him : z.im = r * π := by
      rw [ez, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im]
      ring
    have hzm : z ∈ closure stripArea := by
      have e : stripArea = Complex.im ⁻¹' Ioo 0 π := rfl
      rw [e, Complex.closure_preimage_im, closure_Ioo Real.pi_ne_zero.symm, mem_preimage, him]
      exact hθ
    rw [M.strip n₀ z hzm, loopPt, clamp_eq hθ, stretchS_pt, stretch_exp hθ, ← ez]
  unfold overlapLoop
  ext p
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r * π, ⟨mul_nonneg hr.1 Real.pi_pos.le,
      mul_le_of_le_one_left Real.pi_pos.le hr.2⟩, (key r hr).symm⟩
  · rintro ⟨θ, hθ, rfl⟩
    have hr : θ / π ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hθ.1 Real.pi_pos.le, (div_le_one Real.pi_pos).2 hθ.2⟩
    refine ⟨θ / π, hr, ?_⟩
    have := key _ hr
    rwa [div_mul_cancel₀ _ Real.pi_ne_zero] at this

theorem continuousAt_stretch_zero : ContinuousAt (stretch xs) 0 := by
  have h0 : stretch xs 0 = 0 := by rw [stretch, mul_zero]
  rw [ContinuousAt, h0]
  refine squeeze_zero_norm (a := fun w => Real.exp (max (xs .left) (xs .right)) * ‖w‖)
    (fun w => ?_) ?_
  · rw [stretch, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h1 : 0 ≤ angle w / π := div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
    have h2 : angle w / π ≤ 1 := (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)
    unfold line
    rcases le_total (xs .left) (xs .right) with h | h
    · rw [max_eq_right h]
      have := mul_nonneg h1 (sub_nonneg.2 h)
      linarith
    · rw [max_eq_left h]
      have := mul_le_mul_of_nonpos_right h2 (sub_nonpos.2 h)
      linarith
  · have : Continuous fun w : ℂ => Real.exp (max (xs .left) (xs .right)) * ‖w‖ := by fun_prop
    simpa using this.tendsto 0

theorem continuous_stretchS : Continuous (stretchS xs) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases h : q = pole
  · rw [h]; exact continuousAt_stretchS_pole
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  refine OnePoint.continuousAt_coe.2 (OnePoint.continuous_coe.continuousAt.comp ?_)
  by_cases hw : w = 0
  · rw [hw]; exact continuousAt_stretch_zero
  · exact continuousAt_stretch hw

/-- The inner part of the half plane of the bead of the loop. -/
def inner₀ (xs : Side → ℝ) : Set Sph := stretchS xs '' (closure half ∩ pt '' closedBall (0:ℂ) 1)

structure Side₀ (γ : ℝ) (D : BeadSequence) (A : Curve) (n₀ : ℕ) (x₀ : ℝ) (xs : Side → ℝ) :
    Type where
  C : Chain γ D A
  M : Maps D A
  meet : Meet γ D n₀ x₀ xs

namespace Side₀

variable (S : Side₀ γ D A n₀ x₀ xs)

def t₀ : ℝ := tmeet S.M n₀ xs
def loop : Set Sph := loopPt S.M n₀ xs '' Icc 0 π
def body₁ : Set Sph :=
  body (futureCurve S.M n₀ xs) (lateSet D n₀) (famH n₀) (famG S.M n₀ xs)
/-- The open side. -/
def side : Set Sph :=
  A.run '' Ioc S.t₀ 1 ∪ ⋃ n ∈ lateSet D n₀, famG S.M n₀ xs n '' famI n₀ n
/-- The compact set on the other side. -/
def past : Set Sph := A.run '' Icc 0 S.t₀ ∪ N76_4Rigid.disc (S.M.F n₀) '' inner₀ xs

theorem t_mem : S.t₀ ∈ Ioo (0:ℝ) 1 := tmeet_mem S.M
theorem clk_t : clk γ D S.t₀ = x₀ := clk_tmeet S.C S.M S.meet

theorem loop_t : A.run S.t₀ ∈ S.loop :=
  ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, loopPt_zero S.C S.M S.meet⟩

/-- No point of the seam after the loop was visited before the loop. -/
theorem no_cross {τ τ' : ℝ} (hτ : τ ∈ Ioc S.t₀ 1) (hτ' : τ' ∈ Icc 0 S.t₀)
    (e : A.run τ = A.run τ') : False := by
  have hm' : τ' ∈ Ico (0:ℝ) 1 := ⟨hτ'.1, hτ'.2.trans_lt S.t_mem.2⟩
  rcases hτ.2.eq_or_lt with h | h
  · rw [h, run_one S.C] at e
    rcases hm'.1.eq_or_lt with c | c
    · rw [← c, show A.run 0 = pt 0 from S.C.start] at e
      exact absurd e.symm (OnePoint.coe_ne_infty _)
    · exact run_ne_pole S.C ⟨c, hm'.2⟩ e.symm
  have hm : τ ∈ Ico (0:ℝ) 1 := ⟨S.t_mem.1.le.trans hτ.1.le, h⟩
  have mt : S.t₀ ∈ Ico (0:ℝ) 1 := ⟨S.t_mem.1.le, S.t_mem.2⟩
  have hq := (S.C.seam.2.2.2 τ hm τ' hm').1 e
  have key := eqvGen_transport (D' := D) S.C S.M S.meet (g := fun z => z) continuous_id
    (fun z hz => by
      obtain ⟨k, hk | hk⟩ := hz
      · exact ⟨k, S.C.pos k, Or.inl hk.2⟩
      · exact ⟨k, S.C.pos k, Or.inr hk.2⟩) hq
  have h1 : x₀ < clk γ D τ := S.clk_t ▸ clk_mono S.C mt hm hτ.1
  have h2 : clk γ D τ' ≤ x₀ := S.clk_t ▸ (clk_mono S.C).monotoneOn hm' mt hτ'.2
  exact absurd (key.2.1.1 h1) (not_lt.2 h2)

theorem seam_off_loop {τ : ℝ} (hτ : τ ∈ Ioc S.t₀ 1) : A.run τ ∉ S.loop := by
  rintro ⟨θ, hθ, e⟩
  have h0 : 0 ≤ τ := (S.t_mem.1.trans hτ.1).le
  have end_ : A.run τ = A.run S.t₀ → False := fun h =>
    S.no_cross hτ ⟨S.t_mem.1.le, le_rfl⟩ h
  rcases hθ.1.eq_or_lt with c | c
  · rw [← c, loopPt_zero S.C S.M S.meet] at e; exact end_ e.symm
  rcases hθ.2.eq_or_lt with c' | c'
  · rw [c', loopPt_pi] at e; exact end_ e.symm
  exact loop_off S.M ⟨c, c'⟩ τ ⟨h0, hτ.2⟩ e

theorem inner_mem {q : Sph} (hq : q ∈ closure half ∩ pt '' closedBall (0:ℂ) 1) :
    N76_4Rigid.disc (S.M.F n₀) (stretchS xs q) ∈ (D n₀).2.openDisk ∨
      N76_4Rigid.disc (S.M.F n₀) (stretchS xs q) ∈ A.run '' Icc 0 S.t₀ := by
  obtain ⟨hq, w, hw, rfl⟩ := hq
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
  rcases (im_nonneg_of_closure hq).eq_or_lt with him | him
  swap
  · refine Or.inl ?_
    rw [← S.M.image]
    refine mem_image_of_mem _ ?_
    rw [stretchS_pt, pt_mem_half]
    exact stretch_im_pos him
  refine Or.inr ?_
  have hwr : w = (w.re : ℂ) := Complex.ext rfl (by simp [← him])
  have hn1 : |w.re| ≤ 1 := by rwa [hwr, Complex.norm_real, Real.norm_eq_abs] at hw1
  have mem : ∀ (s : Side) (y : ℝ), y ≤ xs s → S.M.u n₀ s y ∈ Icc 0 S.t₀ := fun s y hy =>
    ⟨(u_mem01 S.M _ _ _).1.le,
      ((S.M.umono n₀ s).monotone hy).trans (tmeet_eq S.C S.M S.meet s).le⟩
  have far : ∀ (s : Side), w.re ≠ 0 → stretch xs w = (edge s (Real.log |w.re| + xs s) : ℝ) →
      N76_4Rigid.disc (S.M.F n₀) (stretchS xs (pt w)) ∈ A.run '' Icc 0 S.t₀ := by
    intro s h0 es
    refine ⟨_, mem s (Real.log |w.re| + xs s) ?_, ?_⟩
    · have := Real.log_nonpos (abs_nonneg _) hn1
      linarith
    · rw [stretchS_pt, es, S.M.edge]
  rcases lt_trichotomy w.re 0 with hr | hr | hr
  · refine far .left hr.ne ?_
    have hang : angle (w.re : ℂ) = π := by
      rw [angle, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr,
        div_neg, div_self hr.ne, Real.arccos_neg_one]
    have : edge .left (Real.log |w.re| + xs .left) = Real.exp (xs .left) * w.re := by
      simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
      rw [abs_of_neg hr, if_pos trivial, Real.exp_add, Real.exp_log (by linarith)]
      ring
    have el : line xs π = xs .left := by
      unfold line; rw [div_self Real.pi_ne_zero]; ring
    rw [this, hwr, stretch, hang, el, Complex.ofReal_mul, Complex.ofReal_re]
  · have h0 : w = 0 := by rw [hwr, hr, Complex.ofReal_zero]
    have e : stretchS xs (pt w) = pt 0 := by
      rw [stretchS_pt, h0, stretch, mul_zero]
    have ha : S.M.a n₀ .left ∈ Icc 0 S.t₀ :=
      ⟨(S.M.lt n₀ .left).1.le, (u_mem S.M n₀ .left (xs .left)).1.le.trans
        (tmeet_eq S.C S.M S.meet .left).le⟩
    exact ⟨_, ha, by rw [e]; exact (S.M.atZero n₀ .left).symm⟩
  · refine far .right hr.ne' ?_
    have hang : angle (w.re : ℂ) = 0 := by
      rw [angle, Complex.ofReal_re, Complex.norm_of_nonneg hr.le, div_self hr.ne',
        Real.arccos_one]
    have : edge .right (Real.log |w.re| + xs .right) = Real.exp (xs .right) * w.re := by
      simp only [N76_4Rigid.edge, N76_4Rigid.sgn]
      rw [abs_of_pos hr, if_neg (by decide), Real.exp_add, Real.exp_log hr, mul_comm]
    have el : line xs 0 = xs .right := by simp [line]
    rw [this, hwr, stretch, hang, el, Complex.ofReal_mul, Complex.ofReal_re]

/-- Boundary points of an earlier bead were visited before the loop. -/
theorem early_bound {m : ℕ} (hm : (D m).1 < (D n₀).1) {p : Sph}
    (hp : p ∈ N76_4Rigid.disc (S.M.F m) '' closure half) :
    p ∈ (D m).2.openDisk ∨ p ∈ A.run '' Icc 0 S.t₀ := by
  obtain ⟨q, hq, rfl⟩ := hp
  by_cases hqh : q ∈ half
  · exact Or.inl (S.M.image m ▸ mem_image_of_mem _ hqh)
  refine Or.inr ?_
  have hb : ∀ s, S.M.b m s ≤ S.t₀ := fun s =>
    (b_le_a S.C S.M hm s).trans ((u_mem S.M n₀ s (xs s)).1.le.trans
      (tmeet_eq S.C S.M S.meet s).le)
  have time : ∀ s τ, τ ∈ Icc (S.M.a m s) (S.M.b m s) → τ ∈ Icc 0 S.t₀ := fun s τ h =>
    ⟨(S.M.lt m s).1.le.trans h.1, h.2.trans (hb s)⟩
  have inner : ∀ s y, S.M.u m s y ∈ Icc 0 S.t₀ := fun s y =>
    time s _ (Ioo_subset_Icc_self (u_mem S.M m s y))
  rcases bdry_cases hq hqh with rfl | ⟨x, rfl⟩
  · exact ⟨_, time .right _ ⟨(S.M.lt m .right).2.1.le, le_rfl⟩, (S.M.atPole m).symm⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have es : edge .left (Real.log (-x)) = x := by
      unfold N76_4Rigid.edge N76_4Rigid.sgn
      rw [if_pos rfl, Real.exp_log (neg_pos.2 hx), neg_neg]
    exact ⟨_, inner .left (Real.log (-x)), by rw [← S.M.edge, es]⟩
  · exact ⟨_, time .left _ ⟨le_rfl, (S.M.lt m .left).2.1.le⟩,
      by exact_mod_cast (S.M.atZero m .left).symm⟩
  · have es : edge .right (Real.log x) = x := by
      unfold N76_4Rigid.edge N76_4Rigid.sgn
      rw [if_neg (by decide), Real.exp_log hx]
    exact ⟨_, inner .right (Real.log x), by rw [← S.M.edge, es]⟩

theorem body_eq : S.body₁ \ S.loop = S.side := by
  have P := future_discs S.C S.M S.meet
  have key : ∀ p ∈ range (futureCurve S.M n₀ xs), p ∉ S.loop → p ∈ S.side := by
    rintro p ⟨u, rfl⟩ hp
    by_cases hu : (u:ℝ) ≤ 1 / 2
    · refine absurd ?_ hp
      have e : futureCurve S.M n₀ xs u = loopPt S.M n₀ xs (2 * π * u) := if_pos hu
      rw [e]
      refine mem_image_of_mem _ ⟨mul_nonneg (by positivity) u.2.1, ?_⟩
      have := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 2 * π by positivity)
      linarith
    have hu' := not_le.1 hu
    have e : futureCurve S.M n₀ xs u = A.run (S.t₀ + (2 * u - 1) * (1 - S.t₀)) := if_neg hu
    have h1 : 0 < 1 - S.t₀ := by linarith [S.t_mem.2]
    have h2 := mul_pos (show 0 < 2 * (u:ℝ) - 1 by linarith) h1
    have h3 := mul_le_of_le_one_left h1.le (show 2 * (u:ℝ) - 1 ≤ 1 by linarith [u.2.2])
    rw [e]
    exact Or.inl ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  refine Subset.antisymm ?_ ?_
  · rintro p ⟨hp | hp, hl⟩
    · exact key p hp hl
    obtain ⟨n, hn, q, hq, rfl⟩ := mem_iUnion₂.1 hp
    by_cases hqI : q ∈ famI n₀ n
    · exact Or.inr (mem_iUnion₂.2 ⟨n, hn, q, hqI, rfl⟩)
    · exact key _ (P.bdry n hn q hq hqI) hl
  · rintro p (⟨τ, hτ, rfl⟩ | hp)
    · exact ⟨Or.inl (run_mem_range S.M (Ioc_subset_Icc_self hτ) S.C S.meet),
        S.seam_off_loop hτ⟩
    obtain ⟨n, hn, q, hq, rfl⟩ := mem_iUnion₂.1 hp
    refine ⟨Or.inr (mem_iUnion₂.2 ⟨n, hn, q, P.sub n hn hq, rfl⟩), ?_⟩
    rintro ⟨θ, hθ, e⟩
    exact P.off n hn q hq (e ▸ loop_mem_range S.M hθ)

theorem side_open : IsOpen S.side := by
  rw [isOpen_iff_mem_nhds]
  rintro p (⟨τ, hτ, rfl⟩ | hp)
  swap
  · obtain ⟨n, hn, hp⟩ := mem_iUnion₂.1 hp
    exact mem_of_superset ((famI_open S.M n).mem_nhds hp)
      (subset_union_of_subset_right (subset_biUnion_of_mem (u := fun n =>
        famG S.M n₀ xs n '' famI n₀ n) hn) _)
  set K : Set Sph := A.run '' Icc 0 S.t₀ ∪ N76_4Rigid.disc (S.M.F n₀) '' inner₀ xs with hK
  have hin : inner₀ xs ⊆ closure half := by
    rintro _ ⟨q, ⟨hq, w, -, rfl⟩, rfl⟩
    rw [stretchS_pt]
    refine pt_closure_half ?_
    rw [stretch, Complex.im_ofReal_mul]
    exact mul_nonneg (Real.exp_pos _).le (im_nonneg_of_closure hq)
  have hKc : IsCompact K := by
    refine (isCompact_Icc.image (N17_2Window.continuous_run A)).union
      (IsCompact.image_of_continuousOn ?_ ((S.M.cont n₀).mono hin))
    exact (((isCompact_closedBall _ _).image OnePoint.continuous_coe).inter_left
      isClosed_closure).image continuous_stretchS
  have zK : A.run τ ∉ K := by
    rintro (⟨τ', hτ', e⟩ | ⟨_, ⟨q, hq, rfl⟩, e⟩)
    · exact S.no_cross hτ hτ' e.symm
    rcases S.inner_mem hq with h | ⟨τ', hτ', e'⟩
    · exact openDisk_sub S.M n₀ h
        ⟨τ, ⟨(S.t_mem.1.trans hτ.1).le, hτ.2⟩, e.symm⟩
    · exact S.no_cross hτ hτ' (e.symm.trans e'.symm)
  set W := connectedComponentIn Kᶜ (A.run τ) with hW
  refine mem_of_superset ((hKc.isClosed.isOpen_compl.connectedComponentIn).mem_nhds
    (mem_connectedComponentIn (show A.run τ ∈ Kᶜ from zK))) fun y hy => ?_
  have hyK : y ∉ K := connectedComponentIn_subset _ _ hy
  by_cases ht : y ∈ A.trace
  · obtain ⟨σ', hσ, rfl⟩ := ht
    by_cases h : σ' ≤ S.t₀
    · exact absurd (Or.inl ⟨σ', ⟨hσ.1, h⟩, rfl⟩) hyK
    · exact Or.inl ⟨σ', ⟨not_le.1 h, hσ.2⟩, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, y ∈ (D m).2.openDisk := by
    have hc : connectedComponentIn A.traceᶜ y ∈ componentsOf A.traceᶜ := ⟨y, ht, rfl⟩
    obtain ⟨m, -, e⟩ := S.C.seam.2.2.1.1.surjOn hc
    refine ⟨m, ?_⟩
    change (D m).2.openDisk = _ at e
    rw [e]
    exact mem_connectedComponentIn ht
  by_cases hlate : (D n₀).1 ≤ (D m).1
  · refine Or.inr (mem_iUnion₂.2 ⟨m, hlate, ?_⟩)
    rw [← S.M.image] at hm
    obtain ⟨q, hq, rfl⟩ := hm
    by_cases hmn : m = n₀
    swap
    · exact ⟨q, by unfold famI; rw [if_neg hmn]; exact hq, by unfold famG; rw [if_neg hmn]⟩
    subst m
    obtain ⟨w, hw, rfl⟩ := hq
    set w' : ℂ := (Real.exp (-line xs (angle w)) : ℂ) * w with hw'
    have ea : angle w' = angle w := angle_smul (Real.exp_pos _) _
    have es : stretch xs w' = w := by
      rw [stretch, ea, hw', ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
    have him : 0 < w'.im := by
      rw [hw', Complex.im_ofReal_mul]
      exact mul_pos (Real.exp_pos _) hw
    by_cases h1 : ‖w'‖ ≤ 1
    · refine absurd (Or.inr ⟨stretchS xs (pt w'), mem_image_of_mem _
        ⟨pt_closure_half him.le, w', mem_closedBall_zero_iff.2 h1, rfl⟩, ?_⟩) hyK
      rw [stretchS_pt, es]
    refine ⟨pt w', ?_, ?_⟩
    · unfold famI
      rw [if_pos rfl]
      exact ⟨w', ⟨him, not_le.1 h1⟩, rfl⟩
    · unfold famG
      rw [if_pos rfl]
      change N76_4Rigid.disc (S.M.F n₀) (stretchS xs (pt w')) = _
      rw [stretchS_pt, es]
  exfalso
  have hlt := not_le.1 hlate
  have hO : IsOpen (D m).2.openDisk := by
    obtain ⟨z, -, e⟩ := S.M.comp m
    rw [e]
    exact (isCompact_Icc.image (N17_2Window.continuous_run A)).isClosed.isOpen_compl
      |>.connectedComponentIn
  have hcl : closure (D m).2.openDisk ⊆ N76_4Rigid.disc (S.M.F m) '' closure half := by
    refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn
      (S.M.cont m)).isClosed
    rw [← S.M.image]
    exact image_mono subset_closure
  have hsub : W ⊆ (D m).2.openDisk ∪ (closure (D m).2.openDisk)ᶜ := by
    intro x hx
    by_cases hxc : x ∈ closure (D m).2.openDisk
    swap
    · exact Or.inr hxc
    rcases S.early_bound hlt (hcl hxc) with h | h
    · exact Or.inl h
    · exact absurd (Or.inl h) (connectedComponentIn_subset _ _ hx)
  have := isPreconnected_connectedComponentIn.subset_left_of_subset_union hO
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hsub
    ⟨y, hy, hm⟩
  exact openDisk_sub S.M m (this (mem_connectedComponentIn (show A.run τ ∈ Kᶜ from zK)))
    ⟨τ, ⟨(S.t_mem.1.trans hτ.1).le, hτ.2⟩, rfl⟩

theorem cutI_pre : IsPreconnected cutI := by
  have e : cutI = (fun p : ℝ × ℝ => pt ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I))) ''
      (Ioi (1:ℝ) ×ˢ Ioo 0 π) := by
    ext q
    constructor
    · rintro ⟨w, ⟨him, hn⟩, rfl⟩
      have h0 : Complex.arg w ≠ 0 := fun c => him.ne' (Complex.arg_eq_zero_iff.1 c).2
      have hπ : Complex.arg w ≠ π := fun c => him.ne' (Complex.arg_eq_pi_iff.1 c).2
      refine ⟨(‖w‖, Complex.arg w), ⟨hn, lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le)
        h0.symm, lt_of_le_of_ne (Complex.arg_le_pi _) hπ⟩, ?_⟩
      exact congrArg pt (Complex.norm_mul_exp_arg_mul_I w)
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
      have hr0 : (0:ℝ) < r := one_pos.trans hr
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩
      · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr0.le]
        exact hr
  rw [e]
  refine (isPreconnected_Ioi.prod isPreconnected_Ioo).image _ ?_
  exact (OnePoint.continuous_coe.comp (by fun_prop)).continuousOn

theorem famI_pre (n : ℕ) : IsPreconnected (famI n₀ n) := by
  unfold famI
  split
  · exact cutI_pre
  · exact (convex_halfSpace_im_gt 0).isPreconnected.image _ OnePoint.continuous_coe.continuousOn

theorem pole_famI (n : ℕ) : pole ∈ closure (famI n₀ n) := by
  unfold famI
  split
  swap
  · exact pole_closure_half
  have hN : IsOpen (pt '' closedBall (0:ℂ) 1)ᶜ :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have h0 : pole ∈ (pt '' closedBall (0:ℂ) 1)ᶜ := by
    rintro ⟨w, -, e⟩
    exact OnePoint.coe_ne_infty _ e
  refine closure_mono ?_ (hN.inter_closure ⟨h0, pole_closure_half⟩)
  rintro q ⟨h1, w, hw, rfl⟩
  exact ⟨w, ⟨hw, not_le.1 fun c => h1 ⟨w, mem_closedBall_zero_iff.2 c, rfl⟩⟩, rfl⟩

theorem famG_pole (n : ℕ) : famG S.M n₀ xs n pole = A.run (S.M.b n .right) := by
  unfold famG
  split
  · rename_i h
    subst h
    change N76_4Rigid.disc (S.M.F n) (stretchS xs pole) = _
    rw [stretchS_pole, S.M.atPole]
  · exact S.M.atPole n

theorem pole_side : pole ∈ A.run '' Ioc S.t₀ 1 := ⟨1, ⟨S.t_mem.2, le_rfl⟩, run_one S.C⟩

theorem side_pre : IsPreconnected S.side := by
  have P := future_discs S.C S.M S.meet
  set R := A.run '' Ioc S.t₀ 1 with hR
  have hRc : IsPreconnected R :=
    isPreconnected_Ioc.image _ (N17_2Window.continuous_run A).continuousOn
  refine isPreconnected_of_forall pole fun y hy => ?_
  rcases hy with hy | hy
  · exact ⟨R, subset_union_left, S.pole_side, hy, hRc⟩
  obtain ⟨n, hn, hy⟩ := mem_iUnion₂.1 hy
  set T := famG S.M n₀ xs n '' famI n₀ n with hT
  have hTc : IsPreconnected T :=
    (famI_pre n).image _ ((P.cont n hn).mono (P.sub n hn))
  have hpH : pole ∈ famH n₀ n := by
    unfold famH
    split
    · exact ⟨pole_closure_half, fun ⟨w, _, e⟩ => OnePoint.coe_ne_infty _ e⟩
    · exact pole_closure_half
  have hx : famG S.M n₀ xs n pole ∈ closure T :=
    (((P.cont n hn) pole hpH).mono (P.sub n hn)).mem_closure_image (pole_famI n)
  have hxR : famG S.M n₀ xs n pole ∈ R := by
    rw [S.famG_pole]
    refine ⟨_, ⟨?_, (S.M.lt n .right).2.2.le⟩, rfl⟩
    by_cases h : n = n₀
    · subst h
      exact (tmeet_eq S.C S.M S.meet .right).symm.le.trans_lt (u_mem S.M n .right _).2
    · exact (tmeet_lt_a S.C S.M S.meet (late_lt S.C hn h) .right).trans (S.M.lt n .right).2.1
  have hTx : IsPreconnected (T ∪ {famG S.M n₀ xs n pole}) :=
    hTc.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 hx))
  refine ⟨R ∪ (T ∪ {famG S.M n₀ xs n pole}), union_subset subset_union_left
    (union_subset (subset_union_of_subset_right (subset_biUnion_of_mem (u := fun n =>
      famG S.M n₀ xs n '' famI n₀ n) hn) _) (singleton_subset_iff.2 (Or.inl hxR))),
    Or.inl S.pole_side, Or.inr (Or.inl hy), ?_⟩
  exact IsPreconnected.union _ hxR (Or.inr rfl) hRc hTx

theorem side_off : S.side ⊆ S.loopᶜ := by
  rw [← S.body_eq]
  exact fun p h => h.2

/-- The side of the pole of the loop. -/
theorem component_eq : connectedComponentIn S.loopᶜ pole = S.side := by
  have P := future_discs S.C S.M S.meet
  have hp : pole ∈ S.side := Or.inl S.pole_side
  refine Subset.antisymm ?_ (S.side_pre.subset_connectedComponentIn hp S.side_off)
  have hsub : connectedComponentIn S.loopᶜ pole ⊆ S.side ∪ S.body₁ᶜ := by
    intro p h
    by_cases hb : p ∈ S.body₁
    · exact Or.inl (S.body_eq ▸ ⟨hb, connectedComponentIn_subset _ _ h⟩)
    · exact Or.inr hb
  have hd : Disjoint S.side S.body₁ᶜ :=
    disjoint_compl_right.mono_left fun p h => (S.body_eq.symm ▸ h : p ∈ S.body₁ \ S.loop).1
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union S.side_open
    (P.body_compact.isClosed.isOpen_compl) hd hsub
    ⟨pole, mem_connectedComponentIn (S.side_off hp), hp⟩

theorem closure_side : closure S.side ⊆ S.body₁ := by
  have P := future_discs S.C S.M S.meet
  exact closure_minimal (fun p h => (S.body_eq.symm ▸ h : p ∈ S.body₁ \ S.loop).1)
    P.body_compact.isClosed

end Side₀

end IGBlueprint.Lib.N76_5Tail
