import IGBlueprint.Lib.N63_3FinPac
import IGBlueprint.Lib.N63_1FinCar
import IGBlueprint.Lib.N63_3FinKps

/-!
# Node 63.3: the bank after the switch is a plane ray or at a fresh shore

`Rct.old_loc`: near a point of an old shore the chart of the common disk is injective, with a finite value. `Ctx.arc_nz`: the final arc does not come back to
the beginning of the shores. `Rct.new_plane`: near a time after the switch the bank is a ray of the list, or it is at a fresh shore. **`planeStep`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N28_4Fin (Nice crv)
open IGBlueprint.Lib.N28_2Fin (Fol)
open IGBlueprint.Lib.N63_1Fin (Phi olS ft pos olS_ok fr)

variable {d : Host} {s : Side}

/-- **Near an old shore** the chart of the common disk is injective. -/
theorem Rct.old_loc {E : ℕ → Side → PlaneRay} (Q : Rct d E) {e : Side} {x₀ : ℝ} (h0 : 0 < e.sign * x₀)
    (h1 : ft (depth d) e ≠ pole → e.sign * x₀ < e.sign * pos (depth d) e) :
    outD d (realPt x₀) ≠ pole ∧ ∃ N ∈ 𝓝 (realPt x₀), InjOn (outD d) (N ∩ closure half) := by
  have C := Q.C
  have he := C.dep
  have c1 : Continuous fun x' : ℝ => e.sign * x' := continuous_const.mul continuous_id
  have hr : ∀ᶠ y in 𝓝 x₀, ∃ p : ℝ, Phi d (realPt y) = realPt p ∧ p ∈ e.ray := by
    by_cases hf : ft (depth d) e = pole
    · filter_upwards [(isOpen_lt continuous_const c1).mem_nhds h0] with x' hx'
      exact N63_1Fin.phi_old C.S he hx' fun h => absurd hf h
    · filter_upwards [(isOpen_lt continuous_const c1).mem_nhds h0, (isOpen_lt c1 continuous_const).mem_nhds (h1 hf)] with x' hx' hx''
      exact N63_1Fin.phi_old C.S he hx' fun _ => hx''
  obtain ⟨T, hT⟩ := Q.wv e
  have hp : ∀ t, (ray d d.j e).pos t = N28_4Fin.pos (E d.j e) d.u t := fun t => congrFun (Q.pos_eq d.j e) t
  have hI : (ray d d.j e).I = univ := by
    obtain ⟨nE, n, hn⟩ := Q.rays d.j e
    exact (N63_1Fin.Pw_facts nE hn).2.1
  obtain ⟨r₀, hr₀, H⟩ := N63_1Fin.cap_at C.X.extV (N63_1Fin.phi_inc C.S C.R) hr (a := ray d d.j e) hI
    (fun t => by rw [Q.pos_eq]; exact (Q.ridge d.j e).arc t) hT.cont hT.mono (fun y hy => by rw [hp]; exact hT.eq y hy) (fun _ => 0)
  obtain ⟨-, a2, a3, -⟩ := H r₀ hr₀ le_rfl
  have hb : x₀ ∈ Receiver.base ⟨x₀, r₀, e, d.V.chartAt d.u ∘ Phi d, fun _ => 0⟩ :=
    ⟨by show x₀ - r₀ < x₀; linarith, by show x₀ < x₀ + r₀; linarith⟩
  have h2 := N62_8Fin.rim_nhds (d := ⟨x₀, r₀, e, d.V.chartAt d.u ∘ Phi d, fun _ => 0⟩) hr₀ hb
  refine ⟨fun h => ?_, _, h2, fun p hp q hq h => a2 (hp.1 hp.2) (hq.1 hq.2) h⟩
  have h3 : outD d (realPt x₀) ∈ onSphere ⊤ := a3 (h2.self_of_nhds (N7_3Fin.realPt_mem x₀))
  exact N63_1Fin.pole_not _ (h ▸ h3)

/-- **In the open half-plane** the chart of the common disk is injective. -/
theorem Ctx.up_loc (C : Ctx d) {p : Sph} (hp : p ∈ half) : outD d p ≠ pole ∧ ∃ N ∈ 𝓝 p, InjOn (outD d) (N ∩ closure half) := by
  refine ⟨fun h => N63_1Fin.pole_not _ (h ▸ (N63_1Fin.outD_mem C.R hp).1), half, N36_2Fin.open_half.mem_nhds hp, fun p hp q hq h => ?_⟩
  have h2 := C.R.2.2.2.2.1.1.1.2.2.1.injOn (N63_1Fin.exch_up hp.1) (N63_1Fin.exch_up hq.1) h
  have := congrArg exchange h2
  rwa [N63_1Fin.exch_exch, N63_1Fin.exch_exch] at this

/-- **The final arc does not come back** to the beginning of the shores. -/
theorem Ctx.arc_nz (C : Ctx d) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : (finalArc d s).run r ≠ pt 0 := by
  intro h
  obtain ⟨o1, o2, o3, -⟩ := olS_ok C.dep s
  set c := olS (depth d) s with hc
  set X := finalArc d s with hX
  have hX' : X = N63_1Fin.arc d.K (depth d) (N63_1Fin.field d) s := N63_1Fin.finalArc_eq d s
  have hS : (c.join X).Simple := by
    have hB := C.A.band
    rw [hX']
    cases s
    · exact hB.1
    · exact hB.2.1
  have hj : c.run 1 = X.run 0 := by
    show c.finish = X.start
    rw [o3, hX']; exact (C.A.start s).symm
  have hcc : ContinuousOn c.run (Icc 0 1) := (N17_2Window.continuous_run c).continuousOn
  have hXc : ContinuousOn X.run (Icc 0 1) := (N17_2Window.continuous_run X).continuousOn
  have e1 : c.join X = Curve.ofFun (N60_3Fin.cat c.run X.run) := by
    conv_lhs => rw [← N62_7Fin.ofFun_run c, ← N62_7Fin.ofFun_run X]
    exact N60_3Fin.join_fun hcc hXc hj
  obtain ⟨Θ, hΘ⟩ := clocked_fun (N64_4Fin.cat_cont hcc hXc hj)
  rw [← e1] at hΘ
  have z0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have z1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have zh : (1/2:ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  have k0 : (c.join X).run (Θ 0) = c.run 0 := by
    rw [hΘ.run 0 z0]; show (if (0:ℝ) ≤ 1/2 then _ else _) = _
    rw [ite_eq_left (by norm_num), mul_zero]
  have kh : (c.join X).run (Θ (1/2)) = c.run 1 := by
    rw [hΘ.run _ zh]; show (if (1/2:ℝ) ≤ 1/2 then _ else _) = _
    rw [ite_eq_left le_rfl]; norm_num
  have hrr : (1 + r)/2 ∈ unitInterval := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have kr : (c.join X).run (Θ ((1 + r)/2)) = pt 0 := by
    rcases hr.1.eq_or_lt with h0 | h0
    · rw [← h0, add_zero, kh, hj, h0]; exact h
    · rw [hΘ.run _ hrr, N60_3Fin.cat_r _ _ (by linarith), show 2 * ((1 + r)/2) - 1 = r by ring]; exact h
  have e2 : Θ 0 = Θ ((1 + r)/2) := hS (hΘ.maps z0) (hΘ.maps hrr) (by rw [k0, kr]; exact o2)
  have e3 : Θ 0 = Θ (1/2) := le_antisymm (hΘ.mono z0 zh zh.1) (by rw [e2]; exact hΘ.mono zh hrr (by linarith [hr.1]))
  rw [← e3, k0] at kh
  exact zero_ne_one (o1 z0 z1 kh)

/-- The bank after the switch, in the plane. -/
theorem Ctx.out_new (C : Ctx d) (hA : (finalArc d s).trace ⊆ closure half) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    d.outC (qr d s (1 + q)) = outD d ((finalArc d s).run q) := by
  unfold qr
  rw [ite_eq_right (by linarith [hq.1]), add_sub_cancel_left]
  exact (N63_1Fin.com_spec C.X C.R (hA ⟨q, ⟨hq.1.le, hq.2⟩, rfl⟩)).2

/-- **After the switch the bank is a ray of the list, or at a fresh shore.** -/
theorem Rct.new_plane {E : ℕ → Side → PlaneRay} (Q : Rct d E) (hC : N63_1Fin.Cvd (finalArc d s) (outD d) fun i => d.b.arm i s) (hs : active d s) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : Plane d s (qr d s) (1 + r) ∨ Fre d s (1 + r) := by
  have C := Q.C
  obtain ⟨-, hfin, h5⟩ := (C.two s).2.2
  obtain ⟨-, -, -, -, hS, hA, hm, hv⟩ := h5 hs
  have hrI : r ∈ unitInterval := ⟨hr.1.le, hr.2.le⟩
  have hi : InjOn (finalArc d s).run (Ico 0 1) := hS.mono Ico_subset_Icc_self
  have hA' : ∀ t ∈ Icc (0:ℝ) 1, (finalArc d s).run t ∈ closure half := fun t ht => hA ⟨t, ht, rfl⟩
  have hF := N63_1Fin.outD_cont C.R
  have hlc : ∀ i, d.b.arm i s = crv (N28_4Fin.pos (E i s) (d.b.label i)) (d.b.label i) := fun i => by
    obtain ⟨nE, n, hn⟩ := Q.rays i s
    show planeBranch _ (d.b.ray i s) = _
    rw [hn]; exact N48_1Fin.branch_eq nE n
  -- a stretch of a ray around the time is enough
  have key : (∃ i a b, a < r ∧ r < b ∧ Icc a b ⊆ Ioo 0 1 ∧ (∀ t ∈ Icc a b, outD d ((finalArc d s).run t) = pt (gv (finalArc d s) (outD d) t)) ∧
      ∃ τ, Fol (gv (finalArc d s) (outD d)) (N28_4Fin.pos (E i s) (d.b.label i)) a b τ) → Plane d s (qr d s) (1 + r) := by
    rintro ⟨i, a, b, ha, hb, h01, hg, τ, hτ⟩
    have hm' : MapsTo (fun T : ℝ => T - 1) (Icc (1 + a) (1 + b)) (Icc a b) := fun T hT => ⟨by linarith [hT.1], by linarith [hT.2]⟩
    obtain ⟨a1, a2⟩ := inc_out (f := d.outC ∘ qr d s) (y := N28_4Fin.pos (E i s) (d.b.label i)) (σ := fun T => τ (T - 1)) (S := Icc (1 + a) (1 + b))
      (T := 1 + r) (hτ.cont.comp (by fun_prop) hm') (fun q hq q' hq' h => hτ.mono (hm' hq) (hm' hq') (by linarith)) (fun T hT => by
        have h1 := hm' hT
        have h2 := h01 h1
        have h3 := C.out_new hA (s := s) (q := T - 1) ⟨h2.1, h2.2.le⟩
        rw [add_sub_cancel] at h3
        show d.outC (qr d s T) = _
        rw [h3, hg _ h1, hτ.pos _ h1]) subset_rfl (by linarith) (by linarith)
    have hPs : Ps (ray d i s) = fun t => pt (N28_4Fin.pos (E i s) (d.b.label i) t) := funext fun x => Q.ps_eq i s x
    exact ⟨i, _, ⟨Q.loc i s _, by rw [hPs]; exact a1⟩, by rw [hPs]; exact a2⟩
  rcases N7_3Fin.closed_cases (hA' r hrI) with hin | hin | ⟨x, hx⟩
  · -- inside
    left
    obtain ⟨hf, hN⟩ := C.up_loc hin
    obtain ⟨ε, hε, HW⟩ := win_ev hr hi hA' hF hf hN
    obtain ⟨h0, h1, h2, h3⟩ := HW (r - ε/2) (r + ε/2) (by linarith) (by linarith)
    rw [show (fun i => d.b.arm i s) = fun i => crv (N28_4Fin.pos (E i s) (d.b.label i)) (d.b.label i) from funext hlc] at hC
    obtain ⟨i, a, b, a1, a2, b1, b2, τ, hτ⟩ := N63_1Fin.cvd_near (fun i => Q.ridge i s) hC (h0 ⟨le_rfl, by linarith⟩).1.le
      (h0 ⟨by linarith, le_rfl⟩).2.le h1 h2 h3 ⟨by linarith, by linarith⟩ hin
    have hsub : Icc a b ⊆ Icc (r - ε/2) (r + ε/2) := Icc_subset_Icc a1.le b2.le
    exact key ⟨i, a, b, a2, b1, hsub.trans h0, fun t ht => h1 t (hsub ht), τ, hτ⟩
  · -- the end
    exact absurd (hS hrI ⟨zero_le_one, le_rfl⟩ (hin.trans hfin.symm)) hr.2.ne
  · -- on the line
    obtain ⟨e, h1 | h1⟩ := old_or C x
    · left
      obtain ⟨o1, o2, o3, -⟩ := olS_ok C.dep e
      have h2 : realPt x ∈ (olS (depth d) e).openTrace := by
        obtain ⟨ρ, hρ, h2⟩ := h1
        refine ⟨ρ, ⟨lt_of_le_of_ne hρ.1 fun h3 => ?_, lt_of_le_of_ne hρ.2 fun h3 => ?_⟩, h2⟩
        · rw [← h3] at h2
          exact C.arc_nz (s := s) hrI (hx.trans (h2.symm.trans o2))
        · rw [h3] at h2
          exact hm e ⟨r, hr, hx.trans (h2.symm.trans o3)⟩
      obtain ⟨x', g1, g2, g3⟩ := N63_1Fin.old_real C.dep h2
      obtain rfl := N7_3Fin.realPt_inj g1
      obtain ⟨hf, hN⟩ := Q.old_loc g2 g3
      obtain ⟨i, hi'⟩ := (hv r hr e).1 (by rw [hx]; exact h2)
      obtain ⟨ε, hε, HW⟩ := win_ev hr hi hA' hF (by rw [hx]; exact hf) (by rw [hx]; exact hN)
      rw [hlc i] at hi'
      obtain ⟨a, b, a1, b1, a2, b2, τ, hτ⟩ := thr_fol (Q.ridge i s) hF hA hε HW hi'
      obtain ⟨h0, h1, -, -⟩ := HW a b a2 b2
      exact key ⟨i, a, b, a1, b1, h0, h1, τ, hτ⟩
    · exact Or.inr ⟨hs, r, hr, rfl, e, by rw [hx]; exact h1⟩

/-- **The step `PlaneStep`.** -/
theorem planeStep : PlaneStep := by
  intro I _ K z L R hK hR
  filter_upwards [rct_host I K z L R hK hR, act_host I K z L R hK hR, N63_1Fin.host_cvd I K z L R hK hR] with h a b c i j hc s
  obtain ⟨E, Q⟩ := a i j hc
  refine ⟨fun T hT => Q.old_plane (b i j hc s) hT, fun T hT => ?_⟩
  by_cases hs : active (hst K z L R h i j) s
  · have h1 : qe (hst K z L R h i j) s = 2 := ite_eq_left hs
    rw [h1] at hT
    have h2 := Q.new_plane (c i j hc s) hs (r := T - 1) ⟨by linarith [hT.1], by linarith [hT.2]⟩
    rwa [add_sub_cancel] at h2
  · have h1 : qe (hst K z L R h i j) s = 1 := ite_eq_right hs
    rw [h1] at hT
    exact absurd (hT.1.trans hT.2) (lt_irrefl _)

end IGBlueprint.Lib.N63_3Fin
