import IGBlueprint.Lib.N68_3FinLow
import IGBlueprint.Lib.N68_3FinEas

/-!
# Node 68.3: exchange of the ends (`flipStep`)

The exchange `z ↦ -1/z` takes the difference `z - p` to `(z - p)/(z p)`. So the turn of the image of an arm about the image of `p` is the turn of the arm about
`p` without its turn about `0`; the last one is read off the ends, since the arm is in the closed upper half-plane (`cturns_ex`). The exterior pieces
contribute the rest: together the two indices give one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)
open IGBlueprint.Lib.ArcTurn (CTurns argOf_sub)
open IGBlueprint.Lib.N68_2Fin (Lft exists_lft path cturns_run cturns_fun Ext)

local notation "I" => unitInterval

/-- The argument of a point of the closed upper half-plane, not `0`. -/
def upp (z : ℂ) : ℝ := (-Complex.I * z).arg + π / 2

theorem upp_of {z : ℂ} (h : 0 ≤ z.im) (h0 : z ≠ 0) : ArgOf (upp z) z ∧ -Complex.I * z ∈ Complex.slitPlane := by
  have h1 : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) h0
  have hre : (-Complex.I * z).re = z.im := by simp
  have him : (-Complex.I * z).im = -z.re := by simp
  have h2 : -Complex.I * z ∈ Complex.slitPlane := by
    rcases h.eq_or_lt with h3 | h3
    · refine Or.inr fun h4 => h0 (Complex.ext ?_ h3.symm)
      rw [him] at h4; show z.re = 0; linarith
    · exact Or.inl (hre ▸ h3)
  refine ⟨⟨h0, ?_⟩, h2⟩
  have h3 := (N40_4Fin.argOf_arg h1).2
  have h4 : z = Complex.I * (-Complex.I * z) := by rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have h5 : ‖-Complex.I * z‖ = ‖z‖ := by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  have h6 : cis (upp z) = Complex.I * cis (-Complex.I * z).arg := by
    unfold cis upp
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]
    congr 1
    rw [show ((π / 2 : ℝ) : ℂ) * Complex.I = π / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  rw [h5] at h3
  conv_lhs => rw [h4, h3]
  rw [h6]; ring

theorem upp_pos {x : ℝ} (hx : 0 < x) : upp x = 0 := by
  unfold upp
  rw [show -Complex.I * (x : ℂ) = (x : ℂ) * (-Complex.I) by ring, Complex.arg_real_mul _ hx, Complex.arg_neg_I]; ring

theorem upp_neg {x : ℝ} (hx : x < 0) : upp x = π := by
  unfold upp
  rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.arg_real_mul _ (by linarith), Complex.arg_I]; ring

/-- Quotients. -/
theorem argOf_div {a b : ℝ} {z v : ℂ} (h : ArgOf a z) (h' : ArgOf b v) : ArgOf (a - b) (z / v) := by
  refine ⟨div_ne_zero h.1 h'.1, ?_⟩
  have h1 : cis (a - b) = cis a / cis b := by
    unfold cis; rw [← Complex.exp_sub]; congr 1; push_cast; ring
  conv_lhs => rw [h.2, h'.2]
  rw [norm_div, Complex.ofReal_div, h1, mul_div_mul_comm]

/-- The exchange of a difference. -/
theorem ex_sub {z p : ℂ} (hz : z ≠ 0) (hp : p ≠ 0) : -z⁻¹ - -p⁻¹ = (z - p) / z / p := by field_simp; ring

theorem ex_coord {p : ℂ} (hp : p ≠ 0) : localCoord exchange p = -p⁻¹ := by
  show value (exchange (pt p)) = _
  rw [N59_2Fin.exchange_of_ne hp]; rfl

theorem ne_zero_of {p : ℂ} (hp : p ∈ H) : p ≠ 0 := fun h => by rw [h] at hp; exact lt_irrefl (0 : ℝ) hp

/-- **The turn of the image of an arm.** -/
theorem cturns_ex {c : Curve} {p : ℂ} (hp : p ∈ H) (hc : c.trace ⊆ closure half) (h1 : pole ∉ c.trace) (h0 : pt 0 ∉ c.trace) {A : ℝ → ℝ}
    (hA : Lft (fun t => value (c.run t)) p 0 1 A) :
    CTurns (c.map exchange) (localCoord exchange p) ((A 1 - A 0) - (upp (value c.finish) - upp (value c.start))) := by
  have hp0 := ne_zero_of hp
  have hrc : ContinuousOn c.run (Icc 0 1) := (N17_2Window.continuous_run c).continuousOn
  have hg : ContinuousOn (fun t => exchange (c.run t)) (Icc 0 1) := N17_2Rev.continuous_exchange.comp_continuousOn hrc
  have e : c.map exchange = Curve.ofFun fun t => exchange (c.run t) := by
    conv_lhs => rw [← N62_7Fin.ofFun_run c]
    exact N62_7Fin.map_ofFun hrc hg
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, pt (value (c.run t)) = c.run t ∧ value (c.run t) ≠ 0 ∧ 0 ≤ (value (c.run t)).im := fun t ht => by
    have k1 : pt (value (c.run t)) = c.run t := N47_2Fin.pt_value fun h => h1 (h ▸ run_mem c ht)
    refine ⟨k1, fun h => h0 ?_, N1_1.mem_closure_half ?_⟩
    · rw [← h, k1]; exact run_mem c ht
    · show pt (value (c.run t)) ∈ _
      rw [k1]; exact hc (run_mem c ht)
  have hx : ∀ t ∈ Icc (0 : ℝ) 1, exchange (c.run t) = pt (-(value (c.run t))⁻¹) := fun t ht => by
    rw [← (hv t ht).1, N59_2Fin.exchange_of_ne (hv t ht).2.1]; rfl
  rw [e]
  have key := cturns_fun (v := localCoord exchange p) (A := fun t => A t - upp (value (c.run t)) - p.arg) hg
    (fun t ht h => by rw [hx t ht] at h; exact OnePoint.coe_ne_infty _ h) ⟨?_, fun t ht => ?_⟩
  · convert key using 1
    show _ = A 1 - upp (value c.finish) - p.arg - (A 0 - upp (value c.start) - p.arg)
    ring
  · refine (hA.1.sub fun t ht => ?_).sub continuousOn_const
    have k1 : ContinuousWithinAt (fun t => -Complex.I * value (c.run t)) (Icc 0 1) t :=
      continuousWithinAt_const.mul ((WindSwap.continuousAt_value fun h => h1 (h ▸ run_mem c ht)).comp_continuousWithinAt (hrc t ht))
    exact (ContinuousAt.comp_continuousWithinAt (f := fun t => -Complex.I * value (c.run t)) (g := Complex.arg)
      (Complex.continuousAt_arg (upp_of (hv t ht).2.2 (hv t ht).2.1).2) k1).add continuousWithinAt_const
  · show ArgOf _ (value (exchange (c.run t)) - _)
    rw [hx t ht, ex_coord hp0]
    show ArgOf _ (-(value (c.run t))⁻¹ - -p⁻¹)
    rw [ex_sub (hv t ht).2.1 hp0]
    exact argOf_div (argOf_div (hA.2 t ht) (upp_of (hv t ht).2.2 (hv t ht).2.1).1) (N40_4Fin.argOf_arg hp0)

/-- **The arguments of the exterior pieces.** -/
theorem low_ex {p : ℂ} (hp : p ∈ H) {x : ℝ} (hx : x ≠ 0) :
    low (localCoord exchange p) (exchange (realPt x)) = low p (realPt x) - p.arg + (if x < 0 then π else 0) := by
  have hp0 := ne_zero_of hp
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  have him : 0 < p.im := hp
  have h1 : exchange (realPt x) = pt (-(x : ℂ)⁻¹) := N59_2Fin.exchange_of_ne hxc
  have h2 : value (exchange (realPt x)) - localCoord exchange p = (x - p) / x / p := by
    rw [h1, ex_coord hp0]; exact ex_sub hxc hp0
  have b1 : low p (realPt x) ∈ Ioo (-π) 0 := by
    have h3 : (value (realPt x) - p).im < 0 := by show ((x : ℂ) - p).im < 0; simp [him]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 h3⟩
  have b2 : low (localCoord exchange p) (exchange (realPt x)) ∈ Ioo (-π) 0 := by
    refine ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 ?_⟩
    rw [h1, ex_coord hp0]
    show (-(x : ℂ)⁻¹ - -p⁻¹).im < 0
    rw [sub_neg_eq_add, Complex.add_im, Complex.neg_im, ← Complex.ofReal_inv, Complex.ofReal_im, neg_zero, zero_add, Complex.inv_im]
    exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.2 hp0)
  have b3 : p.arg ∈ Ioo 0 π := by
    refine ⟨?_, ?_⟩
    · refine (Complex.arg_nonneg_iff.2 him.le).lt_of_ne fun h => ?_
      have := (Complex.arg_eq_zero_iff.1 h.symm).2; linarith
    · refine (Complex.arg_le_pi p).lt_of_ne fun h => ?_
      have := (Complex.arg_eq_pi_iff.1 h).2; linarith
  have a1 : ArgOf (low p (realPt x)) ((x : ℂ) - p) := (low_of hp (N7_3Fin.realPt_not_half x) (N67_2Fin.real_pole x)).1
  have a2 : ArgOf (upp x) x := (upp_of (by simp) hxc).1
  have a3 := argOf_div (argOf_div a1 a2) (N40_4Fin.argOf_arg hp0)
  have a4 : ArgOf (low (localCoord exchange p) (exchange (realPt x))) ((x - p) / x / p) := by
    rw [← h2]; exact N40_4Fin.argOf_arg (h2 ▸ a3.1)
  obtain ⟨n, hn⟩ := argOf_sub a4 a3
  have hpi := Real.pi_pos
  have hT : fullTurn = 2 * π := rfl
  rw [hT] at hn
  rcases lt_or_gt_of_ne hx with h | h
  · rw [ite_eq_left h]
    rw [upp_neg h] at hn
    have h3 : n = 1 := by
      have k1 : (0 : ℝ) < n := by by_contra! h4; nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
      have k2 : (n : ℝ) < 2 := by by_contra! h4; nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
      have k3 : 0 < n := by exact_mod_cast k1
      have k4 : n < 2 := by exact_mod_cast k2
      omega
    rw [h3] at hn; push_cast at hn; linarith
  · rw [ite_eq_right h.le.not_gt]
    rw [upp_pos h] at hn
    have h3 : n = 0 := by
      have k1 : (-1 : ℝ) < n := by by_contra! h4; nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
      have k2 : (n : ℝ) < 1 := by by_contra! h4; nlinarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
      have k3 : -1 < n := by exact_mod_cast k1
      have k4 : n < 1 := by exact_mod_cast k2
      omega
    rw [h3] at hn; push_cast at hn; linarith

/-- The covering takes the closed half-plane into itself. -/
theorem cover_closed {u : ℂ} (hu : u ∈ H) {y : Sph} (hy : y ∈ closure half) : coverIn u y ∈ closure half := by
  by_cases h : y = pt 0
  · rw [h, N56_9Fin.coverIn_zero]; exact subset_closure ⟨u, hu, rfl⟩
  · have h1 : ContinuousAt (coverIn u) y := (N59_2Fin.continuous_diskToHalf u hu).continuousAt.comp (N57_2Fin.cov_cont u h)
    exact h1.continuousWithinAt.mem_closure hy fun v hv => N64_8Fin.P_half hu hv

/-- The turn of an exterior piece. -/
theorem ext_turn {p : ℂ} (hp : p ∈ H) {E : Curve} {a b : ℝ} (h0 : E.start = realPt a) (h1 : E.finish = realPt b) (h : E.openTrace ⊆ halfᶜ)
    (hE : pole ∉ E.trace) : CTurns E p (low p (realPt b) - low p (realPt a)) := by
  have hEh : ∀ t ∈ Icc (0 : ℝ) 1, E.run t ∉ half ∧ E.run t ≠ pole := fun t ht => by
    refine ⟨?_, fun e => hE ⟨t, ht, e⟩⟩
    rcases ht.1.eq_or_lt with k1 | k1
    · rw [← k1, show E.run 0 = _ from h0]; exact N7_3Fin.realPt_not_half _
    rcases ht.2.eq_or_lt with k2 | k2
    · rw [k2, show E.run 1 = _ from h1]; exact N7_3Fin.realPt_not_half _
    · exact h ⟨t, ⟨k1, k2⟩, rfl⟩
  have := cturns_run hE (low_lft hp (N17_2Window.continuous_run E).continuousOn hEh)
  rwa [show E.run 1 = _ from h1, show E.run 0 = _ from h0] at this

theorem ex_real {x : ℝ} (hx : x ≠ 0) : exchange (realPt x) = realPt (-x⁻¹) := by
  show exchange (pt _) = pt _
  rw [N59_2Fin.exchange_of_ne (Complex.ofReal_ne_zero.2 hx)]; push_cast; rfl

/-- **Exchange of the ends.** -/
theorem flipStep : FlipStep := by
  intro K w u p g n hu hp hs hl hpo hz hx hp' hI E' hE'
  choose τ α x hF using foot_of hu hs hl
  have hB := bks_of hu hs
  have hpic := feet_pic hB hF hpo
  have hend := feet_ends hB hF hpo
  set Y := stoppedArm K w u g with hY
  set Y' := stoppedArm K (w.complement K) (localCoord exchange u) (exchangeSigned K g) with hY'
  have hxl : 0 < x .left := by have := (hF .left).pos; simpa only [Side.opp, Side.sign, one_mul] using this
  have hxr : x .right < 0 := by have := (hF .right).pos; simp only [Side.opp, Side.sign] at this; linarith
  have eR : Y' .right = (Y .left).map exchange := hx .left
  have eL : Y' .left = (Y .right).map exchange := hx .right
  have hpt : ∀ s, ∀ y ∈ (Y s).trace, ∃ v ∈ (geometricBanks K w u g).rim, coverIn u v = y := fun s y hy => by
    rw [hpic.trace s] at hy
    obtain ⟨_, ⟨t, ht, rfl⟩, rfl⟩ := hy
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hF s).time.2.le⟩
    exact ⟨_, N68_2Fin.run_rim _ s ht', (N68_2Fin.path_pt hpo s ht').symm⟩
  have hh : ∀ s, (Y s).trace ⊆ closure half := fun s y hy => by
    obtain ⟨v, hv, rfl⟩ := hpt s y hy
    exact cover_closed hu (subset_union_right.trans hB.occ.1.2.2.1 hv)
  have h1 : ∀ s, pole ∉ (Y s).trace := fun s hy => by
    obtain ⟨v, hv, e⟩ := hpt s _ hy; exact hpo ⟨v, hv, e⟩
  have h2 : ∀ s, pt p ∉ (Y s).trace := fun s hy => by
    obtain ⟨v, hv, e⟩ := hpt s _ hy; exact hz ⟨v, hv, e⟩
  have h0 : ∀ s, pt 0 ∉ (Y s).trace := fun s hy => by
    refine hp' s.opp ?_
    rw [show Y' s.opp = (Y s).map exchange from hx s, N7_1C.trace_map _ N17_2Rev.continuous_exchange]
    exact ⟨pt 0, hy, N59_2Fin.exchange_zero⟩
  have hc : ∀ s, ContinuousOn (fun t => value ((Y s).run t)) (Icc 0 1) := fun s => N31_7Fin.continuousOn_value (h1 s)
  choose A hA using fun s => exists_lft (v := p) (hc s) fun t ht e =>
    h2 s (by rw [← e, N47_2Fin.pt_value fun h => h1 s (h ▸ run_mem _ ht)]; exact run_mem _ ht)
  -- the loop
  obtain ⟨E, hE⟩ := closeStep K w u g hl
  obtain ⟨E1, E2, E3, E4, E5⟩ := hE
  have hext : Ext Y E := ⟨fun s => by rw [(hend s).1, (hend s.opp).1], E1, E2, E5⟩
  obtain ⟨m, hm, hw, -⟩ := hext.index (cturns_run (h1 .right) (hA .right)) (ext_turn hp (E1.trans (hend _).2) (E2.trans (hend _).2) E3 E5)
    (cturns_run (h1 .left) (hA .left))
  have hmn : m = n := N31_7Fin.winds_unique hw (hI E ⟨E1, E2, E3, E4, E5⟩)
  -- the exchanged loop
  obtain ⟨F1, F2, F3, -, F5⟩ := hE'
  rw [← hY'] at F1 F2
  have hend' : ∀ s, ((Y s).map exchange).start = exchange (Y s).start ∧ ((Y s).map exchange).finish = exchange (Y s).finish := fun s =>
    N59_2.map_endpoints (A := Y s) N17_2Rev.continuous_exchange.continuousOn
  have hv : localCoord exchange p ∈ H := by
    rw [ex_coord (ne_zero_of hp)]
    show 0 < (-p⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hp (Complex.normSq_pos.2 (ne_zero_of hp))
  have hext' : Ext Y' E' := by
    refine ⟨fun s => ?_, F1, F2, F5⟩
    cases s
    · show (Y' .left).start = (Y' .right).start
      rw [eR, eL, (hend' _).1, (hend' _).1, (hend _).1, (hend _).1]
    · show (Y' .right).start = (Y' .left).start
      rw [eR, eL, (hend' _).1, (hend' _).1, (hend _).1, (hend _).1]
  rw [eR, (hend' _).2, (hend _).2, ex_real hxl.ne'] at F1
  rw [eL, (hend' _).2, (hend _).2, ex_real hxr.ne] at F2
  obtain ⟨k, hk, hw', -⟩ := hext'.index (v := localCoord exchange p) (eR ▸ cturns_ex hp (hh .left) (h1 .left) (h0 .left) (hA .left)) (ext_turn hv F1 F2 F3 F5)
    (eL ▸ cturns_ex hp (hh .right) (h1 .right) (h0 .right) (hA .right))
  rw [(hend _).1, (hend _).1, (hend _).2, (hend _).2, ← ex_real hxl.ne', ← ex_real hxr.ne, low_ex hp hxl.ne', low_ex hp hxr.ne, ite_eq_left hxr,
    ite_eq_right hxl.le.not_gt, show upp (value (realPt (x .left))) = 0 from upp_pos hxl, show upp (value (realPt (x .right))) = π from upp_neg hxr] at hk
  have hpi := Real.pi_pos
  have hT : fullTurn = 2 * π := rfl
  rw [hT] at hk hm
  have h3 : (k : ℝ) * (2 * π) = ((1 - m : ℤ) : ℝ) * (2 * π) := by push_cast; rw [sub_mul, ← hm, ← hk]; ring
  have h4 : k = 1 - m := by exact_mod_cast mul_right_cancel₀ (by positivity) h3
  rw [← hmn, ← h4]; exact hw'

end IGBlueprint.Lib.N68_3Fin

