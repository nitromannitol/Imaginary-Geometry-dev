import IGBlueprint.Lib.N53_3FinChC
import IGBlueprint.Lib.N46_3FinRdXOri

/-!
# Node 46.3, `ReadStep`: the height of the chart on an arm

The two theorems `arg_line`, `shore` of node 53.3 (`N53_3FinChC`) for an arm `t > 0` in the place of a whole line. The proof is the same.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart lift)
open IGBlueprint.Lib.N53_2Fin (Om lift_mem lift_inj lift_diff)
open IGBlueprint.Lib.N53_3Fin.Ba
open IGBlueprint.Lib.N53_3Fin.Rd
open IGBlueprint.Lib.N53_3Fin.Ch
open IGBlueprint.Lib.N62_8Fin (base SideChart bankHeight cap_pts)

variable {U : Window} {s : ℝ} {f : SphereMap}

/-- **The secant along an arm which stays outside.** -/
theorem arg_arm (h : Chart U s f) {b : Passage} (hc : Continuous b.pos) (hj : InjOn b.pos (Ici 0)) (hr : Tendsto (Complex.re ∘ b.pos) atTop atTop)
    (ha : liftedSecants (Ioi 0) b.pos b.arg) (hn : Nrm b) (hoff : ∀ t > 0, b.pos t ∉ Om U) {x y : ℝ} (hA : Adm (lift f s) (thE f s) x y)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (ex : lift f s x = b.pos u) (ey : lift f s y = b.pos v) {S : ℂ × ℂ → ℝ}
    (hS : Sc2 (lift f s) (thE f s) x y S) : Nn S y x = b.arg u v := by
  obtain ⟨h1, h2⟩ := ha
  have hm : ∀ t : ℝ, 0 ≤ t → (u, v + t) ∈ secantDomain (Ioi 0) := fun t ht =>
    ⟨hu, show (0 : ℝ) < v + t by linarith, by show u < v + t; linarith⟩
  have ht := tendsto_atTop_add_const_left atTop v tendsto_id
  have key := windq hA (far_E h) (X := fun t => b.pos (v + t)) (α := fun t => b.arg u (v + t)) (hc.comp (by fun_prop)).continuousOn
    (fun t ht e => by
      rw [ex] at e
      have := hj (show (0 : ℝ) ≤ v + t by linarith) hu.le e
      linarith)
    (fun t ht z hz e => hoff (v + t) (by linarith) (e ▸ lift_mem h hz))
    (hr.comp ht) (by rw [ey, add_zero])
    (h1.comp (by fun_prop : Continuous fun t : ℝ => (u, v + t)).continuousOn fun t ht => hm t ht)
    (fun t ht => by rw [ex]; exact h2 _ (hm t ht)) ?_ hS
  · rw [key, add_zero]
  · filter_upwards [ht.eventually (hn u hu)] with t ht
    rw [ex]; exact ht

/-- **The chart at a point of an arm is a side chart.** -/
theorem side_arm (h : Chart U s f) {b : Passage}
    (hj : InjOn b.pos (Ici 0)) (hI : b.I = Ioi 0) {t₀ δ : ℝ} (hδ : 0 < δ) {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Ioo (t₀ - δ) (t₀ + δ))) {σ : Side}
    (hm : StrictMonoOn (fun x => σ.opp.sign * ρ x) (Ioo (t₀ - δ) (t₀ + δ))) (hτ : ∀ x ∈ Ioo (t₀ - δ) (t₀ + δ), 0 < ρ x)
    (hF : ∀ x ∈ Ioo (t₀ - δ) (t₀ + δ), Fn f x) (hE : ∀ x ∈ Ioo (t₀ - δ) (t₀ + δ), lift f s x = b.pos (ρ x)) :
    ∃ L, SideChart b σ (ρ t₀) (δ / 2) (fun z => lift f s (t₀ + z)) L (fun z => thE f s (t₀ + z)) (fun x => ρ (t₀ + x)) := by
  set E := lift f s with hEd
  set θ := thE f s with hθ
  set r := δ / 2 with hrd
  have hr0 : 0 < r := by positivity
  have hsh : ∀ x : ℝ, |x| ≤ r → t₀ + x ∈ Ioo (t₀ - δ) (t₀ + δ) := fun x hx => by
    rw [abs_le] at hx; constructor <;> linarith [hx.1, hx.2]
  have hρi : InjOn ρ (Ioo (t₀ - δ) (t₀ + δ)) := fun x hx y hy e => hm.injOn hx hy (by show σ.opp.sign * ρ x = _; rw [e])
  have hcl : ∀ z ∈ closure (halfDisk r), (t₀ : ℂ) + z ∈ H ∪ Complex.ofReal '' Ioo (t₀ - δ) (t₀ + δ) := fun z hz => by
    obtain ⟨h1, h2⟩ := N27_6Fin.clHalf_sub hz
    rcases h1.eq_or_lt with h3 | h3
    · right
      have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h3])
      refine ⟨t₀ + z.re, hsh _ ((Complex.abs_re_le_norm z).trans h2), ?_⟩
      rw [e]; push_cast; simp
    · left; show 0 < (_ : ℂ).im; simpa using h3
  have hi : InjOn E (H ∪ Complex.ofReal '' Ioo (t₀ - δ) (t₀ + δ)) := by
    rintro z (hz | ⟨x, hx, rfl⟩) w (hw | ⟨y, hy, rfl⟩) e
    · exact lift_inj h hz hw e
    · exact absurd (show lift f s y ∈ Om U from (show lift f s z = lift f s y from e) ▸ lift_mem h hz) (off_E h (hF y hy))
    · exact absurd (show lift f s x ∈ Om U from (show lift f s x = lift f s w from e).symm ▸ lift_mem h hw) (off_E h (hF x hx))
    · rw [hE x hx, hE y hy] at e
      rw [hρi hx hy (hj (hτ x hx).le (hτ y hy).le e)]
  have c1 : ContinuousOn (fun z => E (t₀ + z)) (closure (halfDisk r)) := (cont_E h hF).comp (by fun_prop) hcl
  have c2 : InjOn (fun z => E (t₀ + z)) (closure (halfDisk r)) := fun z hz w hw e => add_left_cancel (hi (hcl z hz) (hcl w hw) e)
  have hup : MapsTo (fun z : ℂ => (t₀ : ℂ) + z) (halfDisk r) H := fun z hz => by
    have h1 : 0 < z.im := hz.1
    show 0 < (_ : ℂ).im; simpa using h1
  have c3 : DifferentiableOn ℂ (fun z => E (t₀ + z)) (halfDisk r) := (lift_diff h).comp (by fun_prop) hup
  have c4 : Lift (halfDisk r) (fun z => E (t₀ + z)) (fun z => θ (t₀ + z)) := by
    refine ⟨(thE_lift h).1.comp (by fun_prop) hup, fun z hz => ?_⟩
    rw [deriv_comp_const_add]; exact (thE_lift h).2 _ (hup hz)
  obtain ⟨L, l1, l2⟩ := N62_8Fin.exists_lift hr0 c1 c2 c3 c4
  have hBc : base r ⊆ closure (halfDisk r) := N62_8Fin.base_sub_closure
  have l1' : PairLift (base r) (fun z => E (t₀ + z)) L := N27_3Fin.pairLift_mono l1 hBc
  have hcoe : ∀ x ∈ Ioo (-r) r, (x : ℂ) ∈ base r := fun x hx => ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx⟩
  have hsh' : ∀ x ∈ Ioo (-r) r, t₀ + x ∈ Ioo (t₀ - δ) (t₀ + δ) := fun x hx => hsh x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
  exact ⟨L, hr0, c1.mono hBc, c2.mono hBc, c3, l1', l2, by simp, hρ.comp (by fun_prop) hsh', fun x hx y hy hxy => hm (hsh' x hx) (hsh' y hy) (by linarith),
      fun x hx => ⟨by rw [hI]; exact hτ _ (hsh' x hx), by
        show E (t₀ + (x : ℂ)) = _
        rw [← hE _ (hsh' x hx)]; push_cast; rfl⟩⟩

/-- **The height on an arm.** -/
theorem shore_arm (h : Chart U s f) {p : Seed} {T : PlaneField} {b : Passage} (hc : Continuous b.pos)
    (hj : InjOn b.pos (Ici 0)) (hr : Tendsto (Complex.re ∘ b.pos) atTop atTop) (hI : b.I = Ioi 0) (ha : liftedSecants (Ioi 0) b.pos b.arg) (hn : Nrm b)
    (hoff : ∀ t > 0, b.pos t ∉ Om U) {t₀ δ : ℝ} (hδ : 0 < δ) {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Ioo (t₀ - δ) (t₀ + δ))) {σ : Side}
    (hm : StrictMonoOn (fun x => σ.opp.sign * ρ x) (Ioo (t₀ - δ) (t₀ + δ))) (hτ : ∀ x ∈ Ioo (t₀ - δ) (t₀ + δ), 0 < ρ x)
    (hF : ∀ x ∈ Ioo (t₀ - δ) (t₀ + δ), Fn f x) (hE : ∀ x ∈ Ioo (t₀ - δ) (t₀ + δ), lift f s x = b.pos (ρ x)) (hL : Lbk p T b (ρ t₀)) :
    RdAt T (Complex.exp ∘ lift f s) (Et p (thE f s) (lift f s)) t₀ (σ.sign * lam p.q + b.offset - σ.select 0 (2 * π) * chi p.q) := by
  set E := lift f s with hEd
  set θ := thE f s with hθ
  set r := δ / 2 with hrd
  have hr0 : 0 < r := by positivity
  have hsh : ∀ x : ℝ, |x| ≤ r → t₀ + x ∈ Ioo (t₀ - δ) (t₀ + δ) := fun x hx => by
    rw [abs_le] at hx; constructor <;> linarith [hx.1, hx.2]
  have hρi : InjOn ρ (Ioo (t₀ - δ) (t₀ + δ)) := fun x hx y hy e => hm.injOn hx hy (by show σ.opp.sign * ρ x = _; rw [e])
  have hup : MapsTo (fun z : ℂ => (t₀ : ℂ) + z) (halfDisk r) H := fun z hz => by
    have h1 : 0 < z.im := hz.1
    show 0 < (_ : ℂ).im; simpa using h1
  have c3 : DifferentiableOn ℂ (fun z => E (t₀ + z)) (halfDisk r) := (lift_diff h).comp (by fun_prop) hup
  have c4 : Lift (halfDisk r) (fun z => E (t₀ + z)) (fun z => θ (t₀ + z)) := by
    refine ⟨(thE_lift h).1.comp (by fun_prop) hup, fun z hz => ?_⟩
    rw [deriv_comp_const_add]; exact (thE_lift h).2 _ (hup hz)
  obtain ⟨L, sc⟩ := side_arm h (b := b) hj hI hδ hρ hm hτ hF hE
  have l1' := sc.pair
  have l2 := sc.diag
  have hcoe : ∀ x ∈ Ioo (-r) r, (x : ℂ) ∈ base r := fun x hx => ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hx⟩
  have hsh' : ∀ x ∈ Ioo (-r) r, t₀ + x ∈ Ioo (t₀ - δ) (t₀ + δ) := fun x hx => hsh x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
  obtain ⟨r', hr', hinj, hv⟩ := hL σ r _ L _ _ sc
  -- the height is the right one
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = r' / 2 := ⟨_, rfl⟩
  have hx' : x ∈ Ioo (-r') r' := ⟨by linarith [hr'.1], by linarith [hr'.1]⟩
  have hy' : y ∈ Ioo (-r') r' := ⟨by linarith [hr'.1], by linarith [hr'.1]⟩
  have hxy : x < y := by rw [hx, hy]; linarith [hr'.1]
  have hxr : x ∈ Ioo (-r) r := ⟨by linarith [hx'.1, hr'.2], by linarith [hx'.2, hr'.2]⟩
  have hyr : y ∈ Ioo (-r) r := ⟨by linarith [hy'.1, hr'.2], by linarith [hy'.2, hr'.2]⟩
  have hX := hsh' x hxr
  have hY := hsh' y hyr
  have hne : E ((t₀ + x : ℝ) : ℂ) ≠ E ((t₀ + y : ℝ) : ℂ) := by
    rw [hE _ hX, hE _ hY]; exact fun e => hxy.ne (add_left_cancel (hρi hX hY (hj (hτ _ hX).le (hτ _ hY).le e)))
  have hbv := hv r' ⟨hr'.1, le_rfl⟩ x hx' y hy' hxy
  have hval : bankHeight p.q b σ L (fun x => ρ (t₀ + x)) x y = σ.sign * lam p.q + b.offset - σ.select 0 (2 * π) * chi p.q := by
    have hmxy := hm hX hY (by linarith)
    unfold bankHeight
    cases σ
    · have hlt : ρ (t₀ + x) < ρ (t₀ + y) := by simpa [Side.opp, Side.sign] using hmxy
      have hA := adm_E h (hF _ hX) (hF _ hY) hne
      obtain ⟨S, hS⟩ := hA.exists_sc2
      have k1 := arg_arm h hc hj hr ha hn hoff hA (hτ _ hX) hlt (hE _ hX) (hE _ hY) hS
      have k2 := sc2_eq (r := r) (t₀ := t₀) hA hS l1' l2 (by simpa using hxr) (by simpa using hyr)
      rw [add_sub_cancel_left, add_sub_cancel_left] at k2
      rw [Nn, dn_right (by linarith), add_zero, k2] at k1
      show _ + chi p.q * (b.arg (min (ρ (t₀ + x)) (ρ (t₀ + y))) (max (ρ (t₀ + x)) (ρ (t₀ + y))) - _ - _) = _
      rw [min_eq_left hlt.le, max_eq_right hlt.le, k1]
      simp [Side.select]
    · have hlt : ρ (t₀ + y) < ρ (t₀ + x) := by simpa [Side.opp, Side.sign] using hmxy
      have hA := adm_E h (hF _ hY) (hF _ hX) hne.symm
      obtain ⟨S, hS⟩ := hA.exists_sc2
      have k1 := arg_arm h hc hj hr ha hn hoff hA (hτ _ hY) hlt (hE _ hY) (hE _ hX) hS
      have k2 := sc2_eq (r := r) (t₀ := t₀) hA hS l1' l2 (by simpa using hyr) (by simpa using hxr)
      rw [add_sub_cancel_left, add_sub_cancel_left] at k2
      rw [Nn, dn_left (by linarith), k2, ← (l1'.2 _ (hcoe x hxr) _ (hcoe y hyr) (by exact_mod_cast hxy.ne)).2] at k1
      show _ + chi p.q * (b.arg (min (ρ (t₀ + x)) (ρ (t₀ + y))) (max (ρ (t₀ + x)) (ρ (t₀ + y))) - _ - _) = _
      rw [min_eq_right hlt.le, max_eq_left hlt.le, ← k1]
      simp only [Side.select, reduceCtorEq, ite_false]
      ring
  rw [hval] at hbv
  -- back to the point
  have hd' : DifferentiableOn ℂ (Complex.exp ∘ fun z => E (t₀ + z)) (halfDisk r') := Complex.differentiable_exp.comp_differentiableOn (c3.mono (N62_8Fin.half_mono hr'.2))
  have hb0 : ∀ q, hb 0 q = halfDisk q := fun q => by rw [hb, halfDisk, inter_comm, Complex.ofReal_zero]
  have hw : HB 0 r' = hCap r' := by unfold HB hCap; rw [hb0]
  have hcE : ContinuousOn (Et p (fun z => θ (t₀ + z)) (fun z => E (t₀ + z))) (halfDisk r') := by
    have a1 := c4.1.mono (N62_8Fin.half_mono hr'.2)
    have a2 := (c3.mono (N62_8Fin.half_mono hr'.2)).continuousOn
    unfold N46_3Fin.RdX.Et
    exact ((continuousOn_const.mul a1).sub (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn a2))).sub
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn a2))
  have hR : RdAt T (Complex.exp ∘ fun z => E (t₀ + z)) (Et p (fun z => θ (t₀ + z)) (fun z => E (t₀ + z))) 0
      (σ.sign * lam p.q + b.offset - σ.select 0 (2 * π) * chi p.q) := by
    refine ⟨r', hr'.1, by rwa [hb0], by rwa [hb0], fun _ _ => mem_univ _, by rwa [hb0], ?_⟩
    rw [hw, zero_sub, zero_add]; exact hbv
  have hgm := hR.germ (x := t₀) (κ := fun z => z - t₀) (R := 1) (γ := fun _ => 0) (c := 0) one_pos ⟨by fun_prop, fun x _ => by simp⟩
    (fun z hz => by have : 0 < z.im := hz.2; simpa using this) (fun z _ hz => by simpa using hz) (by simp) (by simp) continuousOn_const (fun _ _ => rfl)
  rw [add_zero] at hgm
  refine hgm.congr one_pos (fun z _ => ?_) fun z _ => ?_
  · show _ = Complex.exp (E (t₀ + (z - t₀))); rw [add_sub_cancel]; rfl
  · show Et p θ E z = Et p (fun z => θ (t₀ + z)) (fun z => E (t₀ + z)) (z - t₀) + 0
    unfold N46_3Fin.RdX.Et
    dsimp only
    rw [add_sub_cancel, add_zero]

end IGBlueprint.Lib.N46_3Fin.RdX
