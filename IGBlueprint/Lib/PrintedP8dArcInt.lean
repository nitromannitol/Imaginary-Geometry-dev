import IGBlueprint.Lib.PrintedP8dArcOld
import IGBlueprint.Lib.PrintedP8dArcCommon
import IGBlueprint.Lib.PrintedP8dArcChart
import IGBlueprint.Lib.PrintedP5S6aCharts

/-!
The difference between the mean of a ray and the mean of the canonical ray of one of its simple
arcs has the same value at every good point of the arc. In a chart along the arc both means have
explicit boundary values; comparing them at the angle for which the period is three half turns
shows that the force point of the canonical ray has no image inside the chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3 N29_1 N25_6 N27_5
  N29_7 IGBlueprint.PrintedP5

/-- A time of the arc at which it is not revisited and no force point of a rational time sits. -/
def GoodTime (e : PlaneRay) (r t : ℝ) : Prop :=
  Single e r t ∧ ∀ q : ℚ, e.inv q (cpt (-(e.V q))) ≠ pt (e.η t)

theorem exists_goodTime {e : PlaneRay} (h : N27_5.GoodRay e) {s r : ℝ}
    (hinj : InjOn e.η (Icc s r)) {α β : ℝ} (hsα : s ≤ α) (hαβ : α < β) (hβr : β ≤ r) :
    ∃ t ∈ Ioo α β, GoodTime e r t := by
  obtain ⟨t1, ht1, hs1⟩ := exists_single h hαβ hβr
  have h1 : ∀ᶠ t in 𝓝 t1, Single e r t ∧ t ∈ Ioo α β :=
    (eventually_single h (ht1.2.trans_le hβr) hs1).and (isOpen_Ioo.mem_nhds ht1)
  obtain ⟨c, d, hcd, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
  set B : Set ℝ := ⋃ q : ℚ, {t ∈ Icc s r | e.inv q (cpt (-(e.V q))) = pt (e.η t)} with hB
  have hBc : B.Countable := by
    refine countable_iUnion fun q => Set.Subsingleton.countable fun a ha b hb => ?_
    have h2 := ha.2.symm.trans hb.2
    exact hinj ha.1 hb.1 (OnePoint.coe_injective h2)
  obtain ⟨t, htc, htB⟩ := (hBc.dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.2 (hcd.1.trans hcd.2))
  have h3 := hsub htB
  refine ⟨t, h3.2, h3.1, fun q hq => htc (mem_iUnion.2 ⟨q, ?_, hq⟩)⟩
  exact ⟨hsα.trans h3.2.1.le, h3.2.2.le.trans hβr⟩

theorem flow_good {k : ℝ} (hk : 0 < k) (hk4 : k < 4) : (Seed.flow k 0 0).good := by
  refine ⟨hk, ?_⟩
  show -2 < 2 - k + fullTurn * 0 / lam k
  rw [mul_zero, zero_div, add_zero]; linarith

theorem flow_A {k : ℝ} (hk : 0 < k) : (Seed.flow k 0 0).A = 0 := by
  have hs : √k * √k = k := Real.mul_self_sqrt hk.le
  have hs0 : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have hπ := Real.pi_pos.ne'
  show (2 - k + fullTurn * 0 / lam k + 2) * lam k / fullTurn - chi k = 0
  rw [mul_zero, zero_div, add_zero]
  unfold lam chi fullTurn InteractingSLE.sleLambda QuantumZipper.chiC
  field_simp
  nlinarith

/-- The derivative of an injective holomorphic function on the half disk does not vanish. -/
theorem deriv_ne_of_injOn {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (halfDisk 1))
    (hi : InjOn F (halfDisk 1)) : ∀ z ∈ halfDisk 1, deriv F z ≠ 0 := by
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_halfDisk_one z hz
  have hmap : MapsTo (fun w : ℂ => z + r * w) (ball 0 1) (ball z r) := fun w hw => by
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    nlinarith
  have hg : DifferentiableOn ℂ (fun w => F (z + r * w)) (ball 0 1) :=
    (hd.mono hball).comp (by fun_prop) hmap
  have hgi : InjOn (fun w => F (z + r * w)) (ball 0 1) := by
    intro a ha b hb' hab
    have h1 := hi (hball (hmap ha)) (hball (hmap hb')) hab
    exact mul_left_cancel₀ (ofReal_ne_zero.2 hr.ne') (add_left_cancel h1)
  have h0 := Koebe.deriv_ne_zero hg hgi (mem_ball_self one_pos)
  have hdf : HasDerivAt F (deriv F z) (z + r * 0) := by
    rw [mul_zero, add_zero]
    exact (hd.differentiableAt (isOpen_halfDisk_one.mem_nhds hz)).hasDerivAt
  have haff : HasDerivAt (fun w : ℂ => z + r * w) (r : ℂ) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).const_add z
    rw [mul_one] at this
    exact this
  have hc := hdf.comp 0 haff
  intro hzero
  apply h0
  rw [show (fun w => F (z + r * w)) = F ∘ fun w : ℂ => z + r * w from rfl, hc.deriv,
    hzero, zero_mul]

/-- A chart along one side of the simple arc of the times `[s, r]`, with its boundary times. -/
structure SideChart (e : PlaneRay) (s r : ℝ) (F G : ℂ → ℂ) (τ : ℝ → ℝ) (dir : Bool) :
    Prop where
  diff : DifferentiableOn ℂ F (halfDisk 1)
  inj : InjOn F (halfDisk 1)
  off : MapsTo F (halfDisk 1) (e.η '' Icc s r)ᶜ
  cont : ContinuousOn τ (Ioo (-1) 1)
  mono : if dir then StrictMonoOn τ (Ioo (-1) 1) else StrictAntiOn τ (Ioo (-1) 1)
  inner : ∃ s0 s1, s < s0 ∧ s0 < s1 ∧ s1 < r ∧ MapsTo τ (Ioo (-1) 1) (Ioo s0 s1)
  lim : ∀ x ∈ Ioo (-1 : ℝ) 1, Tendsto F (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.η (τ x)))
  logd : DifferentiableOn ℂ G (halfDisk 1)
  log : ∀ w ∈ halfDisk 1, exp (G w) = F w
  loglim : ∀ x ∈ Ioo (-1 : ℝ) 1,
    Tendsto G (𝓝[halfDisk 1] (x : ℂ)) (𝓝 (e.tipLog (τ x)))

theorem halfDisk_one_neBot {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (𝓝[halfDisk 1] (x : ℂ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (N27_5.flat_subset_closure ⟨x, hx, rfl⟩)

/-- The two means in a side chart, and what their difference tends to. -/
theorem chart_values {k : ℝ} (hk : 0 < k) (hk4 : k < 4) {e : PlaneRay} (h : N27_5.GoodRay e)
    {s r : ℝ} {E : PlaneRay} {T : ℝ} (hE : ArcCopy e s r E T) {F G : ℂ → ℂ} {τ : ℝ → ℝ}
    {dir : Bool} (hF : SideChart e s r F G τ dir) {P : ℂ → ℂ} {θ : ℝ → ℝ}
    (hP : ChartCoord E T F (e.η s) P θ) :
    ∃ c : ℝ, ∀ x0 ∈ Ioo (-1 : ℝ) 1, ∀ b : ℝ, τ x0 < b → b < r → Single e b (τ x0) →
      (∀ᶠ w in 𝓝[halfDisk 1] (x0 : ℂ), F w ∈ e.exterior b) →
      (∀ ρ ∈ insert b (range ((↑) : ℚ → ℝ)),
        e.inv ρ (cpt (-(e.V ρ))) ≠ pt (e.η (τ x0))) →
      cis (θ x0 + E.U T) ≠ 1 → cis (θ x0 + E.V T) ≠ 1 →
      Tendsto (fun w => e.mean (Seed.flow k 0 0) b (F w)
          - E.mean (Seed.flow k 0 0) T (F w - e.η s)) (𝓝[halfDisk 1] (x0 : ℂ))
        (𝓝 (c - stair (Seed.flow k 0 0) (E.U T) (E.V T) (θ x0))) := by
  obtain ⟨s0, s1, hs0, hs01, hs1, hτmaps⟩ := hF.inner
  have hsr : s < r := hE.lt
  have hηs : e.η s ∈ e.η '' Icc s r := mem_image_of_mem _ (left_mem_Icc.2 hsr.le)
  obtain ⟨-, hextE⟩ := hE.trace_exterior h
  have hu := ((hE.can.1.2.2.2 T le_rfl).2.1).1
  have hfm : ∀ w ∈ halfDisk 1, F w - e.η s ∈ E.exterior T := fun w hw =>
    hextE _ (by rw [sub_add_cancel]; exact hF.off hw)
  have hFs : ∀ w ∈ halfDisk 1, F w - e.η s ≠ 0 := fun w hw h0 =>
    hF.off hw (by rw [sub_eq_zero.1 h0]; exact hηs)
  obtain ⟨G', hG'd, hG'⟩ := exists_holo_log (hF.diff.sub_const (e.η s)) hFs
  have hF' := deriv_ne_of_injOn hF.diff hF.inj
  obtain ⟨Φ, hΦd, hΦ⟩ := exists_holo_log (hF.diff.deriv isOpen_halfDisk_one) hF'
  have hΦ' : ∀ w ∈ halfDisk 1, exp (Φ w) = deriv (fun w => F w) w := hΦ
  obtain ⟨-, c', -, -, -, hbd⟩ := chart_bdry (Seed.flow k 0 0) hk hu hF.diff hfm hP hG'd hG'
    hΦd hΦ'
  obtain ⟨c0, hc0⟩ := old_value h hsr hE.inj hF.diff hF.inj hF.off hF.cont
    hF.mono hs0 hs01 hs1 hτmaps hF.lim hF.logd hF.log hF.loglim hΦd hΦ
  have hc := hc0 _ (flow_good hk hk4)
  set c : ℝ := (if dir then -lam (Seed.flow k 0 0).q else lam (Seed.flow k 0 0).q)
    + (Seed.flow k 0 0).σ * c0 with hcdef
  refine ⟨c - c', fun x0 hx0 b hb1 hb2 hsing hext hbad hU hV => ?_⟩
  have h1 := hc x0 hx0 b hb1 hsing hext hbad
  have h2 := hbd x0 hx0 hU hV
  have h3 := h1.sub h2
  rw [show c - c' - stair (Seed.flow k 0 0) (E.U T) (E.V T) (θ x0)
    = c - (c' + stair (Seed.flow k 0 0) (E.U T) (E.V T) (θ x0)) by ring]
  refine h3.congr fun w => ?_
  have hA := flow_A hk
  have hb0 : (Seed.flow k 0 0).b = 0 := rfl
  unfold chartRest
  rw [hA, hb0]
  ring

/-- A floor which never passes an integer is constant. -/
theorem floor_const_of_ne {S : Set ℝ} (hS : IsPreconnected S) {f : ℝ → ℝ} (hf : ContinuousOn f S)
    (hne : ∀ x ∈ S, ∀ m : ℤ, f x ≠ m) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : ⌊f x⌋ = ⌊f y⌋ := by
  have key : ∀ a ∈ S, ∀ b ∈ S, ⌊f a⌋ ≤ ⌊f b⌋ := by
    intro a ha b hb
    by_contra hcon
    have h1 : (⌊f b⌋ : ℝ) + 1 ≤ ⌊f a⌋ := by exact_mod_cast not_le.1 hcon
    have h2 : f b ≤ ⌊f b⌋ + 1 := (Int.lt_floor_add_one _).le
    have h3 : (⌊f b⌋ : ℝ) + 1 ≤ f a := h1.trans (Int.floor_le _)
    obtain ⟨z, hz, hfz⟩ := hS.intermediate_value hb ha hf ⟨h2, h3⟩
    exact hne z hz (⌊f b⌋ + 1) (by push_cast; exact hfz)
  exact le_antisymm (key x hx y hy) (key y hy x hx)

/-- The tip of the canonical ray of the arc has no image inside a side chart. -/
theorem chart_tip_off {e : PlaneRay} (h : N27_5.GoodRay e) {s r : ℝ} {E : PlaneRay} {T : ℝ}
    (hE : ArcCopy e s r E T) {F G : ℂ → ℂ} {τ : ℝ → ℝ} {dir : Bool}
    (hF : SideChart e s r F G τ dir) {P : ℂ → ℂ} {θ : ℝ → ℝ}
    (hP : ChartCoord E T F (e.η s) P θ) : ∀ x ∈ Ioo (-1 : ℝ) 1, cis (θ x + E.U T) ≠ 1 := by
  intro x hx hc
  obtain ⟨s0, s1, hs0, -, hs1, hτmaps⟩ := hF.inner
  have htip := ((hE.can.1.2.2.2 T le_rfl).2.1).2
  have hcpt : cpt (θ x) = cpt (E.w T) := by
    have h1 : cis (θ x) = cis (-(E.U T)) := by
      have h2 : cis (θ x + E.U T) = cis (θ x) * cis (E.U T) := by
        unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h3 : cis (-(E.U T)) * cis (E.U T) = 1 := by
        unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
      have h4 : cis (E.U T) ≠ 0 := Complex.exp_ne_zero _
      exact mul_right_cancel₀ h4 (by rw [← h2, hc, h3])
    have h5 : cis (E.w T) = cis (-(E.U T)) := by
      have h6 : cis (fracTurn (E.U T)) = cis (E.U T) := by
        have h7 := Complex.norm_mul_exp_arg_mul_I (cis (E.U T))
        have h8 : ‖cis (E.U T)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
        rw [h8, ofReal_one, one_mul] at h7
        exact h7
      have h9 : ∀ a : ℝ, cis (-a) = (cis a)⁻¹ := fun a => by
        unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring
      show cis (-fracTurn (E.U T)) = cis (-(E.U T))
      rw [h9, h9, h6]
    unfold cpt; rw [h1, h5]
  have hlim : Tendsto (fun w => F w - e.η s) (𝓝[halfDisk 1] (x : ℂ))
      (𝓝 (e.η (τ x) - e.η s)) := (hF.lim x hx).sub_const _
  have h1 := hP.point x hx _ hlim
  change E.inv T (cpt (θ x)) = _ at h1
  rw [hcpt, htip] at h1
  have h2 : E.η T = e.η (τ x) - e.η s := OnePoint.coe_injective h1
  obtain ⟨ψ, -, hψm, hm, hsur, hv⟩ :=
    exists_times hE.lt (continuous_eta h).continuousOn hE.inj hE.can.1 hE.pre
  obtain ⟨u, huT, hur⟩ := hsur ⟨hE.lt, le_rfl⟩
  have hψT : ψ T = r := by
    refine le_antisymm (hm ((le_refl T : T ∈ Iic T))).2 ?_
    rw [← hur]
    exact hψm.monotoneOn huT ((le_refl T : T ∈ Iic T)) huT
  rw [hv T ((le_refl T : T ∈ Iic T)), hψT] at h2
  have h3 := sub_left_injective h2
  have h4 := hτmaps hx
  have h5 := hE.inj (right_mem_Icc.2 hE.lt.le)
    ⟨(hs0.trans h4.1).le, (h4.2.trans hs1).le⟩ h3
  exact absurd h5 (by linarith [h4.2])

end IGBlueprint.PrintedIV.P8d
