import IGBlueprint.Lib.N62_5FinCrv
import IGBlueprint.Lib.N62_2FinEnd
import IGBlueprint.Lib.N78_MvaTxt

/-!
# Node 78.1, one seed line alone: the time of the ray along a boundary interval

The ray `γ` from `z` has the curve `c` and ends at any point `p` of the boundary (also at `∞`). If a map sends an interval along `c` with strictly
monotone times, then it is read by the clock of the ray (`exists_time`), with the same direction.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_Mvr

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)

variable {z : ℂ} {γ : Ray} {c : Curve} {p : Sph} {φ E : ℝ → ℝ}

theorem exp_pos (hf : N28_2Fin.Fine (around hWin z) γ) {s : ℝ} (hs : s ∈ Alive (around hWin z) γ) :
    cexp (Ray.logPath (around hWin z) γ s) = N43_1Fin.pos hWin z γ s - z := by
  rw [hf.walks.exp_logPath hs (hf.ne_zero hs)]
  show _ = N25_6Fin.posAt _ _ _ + z - z
  ring

/-- The ray is constant on no interval. -/
theorem not_const (hf : N28_2Fin.Fine (around hWin z) γ) {s t : ℝ} (ht : t ∈ Alive (around hWin z) γ) (hst : s < t) :
    ∃ v ∈ Ioo s t, N43_1Fin.pos hWin z γ v ≠ N43_1Fin.pos hWin z γ s := by
  by_contra! hcon
  have hs : s ∈ Alive (around hWin z) γ := N28_2Fin.low_alive ht hst.le
  have h1 := (hf.walks.continuousAt_logPath hs (hf.ne_zero hs))
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 (2 * π) (by positivity)
  obtain ⟨v, hv1, hv2⟩ := exists_between (show s < min t (s + δ) from lt_min hst (by linarith))
  have hvt : v ∈ Ioo s t := ⟨hv1, hv2.trans_le (min_le_left _ _)⟩
  have hv : v ∈ Alive (around hWin z) γ := N28_2Fin.low_alive ht hvt.2.le
  have h3 := h2 (show dist v s < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv2.trans_le (min_le_right t (s + δ))])
  have h4 : cexp (Ray.logPath (around hWin z) γ v) = cexp (Ray.logPath (around hWin z) γ s) := by
    rw [exp_pos hf hv, exp_pos hf hs, hcon v hvt]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
  rw [hn, dist_eq_norm, add_sub_cancel_left] at h3
  have h5 : ‖(n : ℂ) * (2 * π * I)‖ = |(n : ℝ)| * (2 * π) := by
    rw [norm_mul, Complex.norm_intCast, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    simp
  rw [h5] at h3
  have h6 : |(n : ℝ)| < 1 := by
    by_contra h7; nlinarith [Real.pi_pos, not_lt.1 h7]
  have h7 : n = 0 := by
    rw [← Int.cast_abs] at h6
    have h8 : |n| < 1 := by exact_mod_cast h6
    exact Int.abs_lt_one_iff.1 h8
  rw [h7] at hn
  refine hv1.ne' ((hf.logArc 0).inj hv hs ?_)
  show deck 0 _ = deck 0 _
  rw [hn]; simp

/-- **The curve of the ray as one function of the clock**, with a strictly increasing change of clock. -/
theorem exists_clock (h : Wlk z γ c p) : ∃ φ E ψ : ℝ → ℝ, Clk (Alive (around hWin z) γ) φ E ∧ StrictMonoOn ψ (Icc 0 1) ∧
    SurjOn ψ (Icc 0 1) (Icc 0 1) ∧ ∀ u ∈ Icc (0 : ℝ) 1, c.run (ψ u) = whl z (N43_1Fin.pos hWin z γ) p φ u := by
  have hP := path_of_fine h.fine
  have hw := h.fine.walks
  have hd : ∀ t ∈ Alive (around hWin z) γ, ∀ s ≤ t, s ∈ Alive (around hWin z) γ := fun t ht s hs => N28_2Fin.low_alive ht hs
  obtain ⟨φ, E, hc⟩ := N43_3Fin.exists_clk hP.ne hP.op hd
  have hcont := whl_cont hP (trk_fine h.fine 0).choose.bot h.lim hd hc
  have hlim := limit_whole hc hd hcont (T := Ray.endTime (around hWin z) γ) (fun n => ⟨n, le_rfl⟩)
    (fun a ha => by
      obtain ⟨N, hN⟩ := hw.level ha
      exact eventually_atTop.2 ⟨N, fun n hn => hN.trans_le ((strictMono_nat_of_lt_succ hw.strict).monotone hn)⟩)
    (G := Ray.geometry hWin z γ) (trk_fine h.fine)
  have heq : c = Curve.ofFun (whl z (N43_1Fin.pos hWin z γ) p φ) := by
    rw [limit_unique h.clo.1 hlim]
    exact (N1_2.ofFun_eq_ofRaw fun u => rfl).symm
  obtain ⟨ψ, hψ⟩ := exists_clocked hcont.continuousOn
  refine ⟨φ, E, ψ, hc, hψ.strict fun a b ha hab hb => ?_, hψ.surj, fun u hu => by rw [heq]; exact hψ.run u hu⟩
  by_contra! hcon
  obtain ⟨u, hu1, hu2⟩ := exists_between hab
  obtain ⟨v, hv1, hv2⟩ := exists_between hu2
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hu1, hu2.trans_le hb⟩
  have hv : v ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hv1, hv2.trans_le hb⟩
  obtain ⟨t, ht, hne⟩ := not_const h.fine (hc.maps hv) (hc.mono hu hv hv1)
  have ht' : t ∈ Alive (around hWin z) γ := N28_2Fin.low_alive (hc.maps hv) ht.2.le
  have e1 : u < E t := (hc.lt_iff hu ht').1 ht.1
  have e2 : E t < v := (hc.gt_iff hv ht').1 ht.2
  have h1 := hcon (E t) ⟨(hu1.trans e1).le, (e2.trans hv2).le⟩
  have h2 := hcon u ⟨hu1.le, hu2.le⟩
  rw [← h2, whl_mid (hc.back t ht').1, (hc.back t ht').2, whl_mid hu] at h1
  exact hne (OnePoint.coe_injective h1)

/-- `r` is the time of the ray along `f` on `(s, t)`, in the direction `d`: forward for `left`. -/
structure Tm (z : ℂ) (γ : Ray) (f : ℂ → ℂ) (d : Side) (s t : ℝ) (r : ℝ → ℝ) : Prop where
  cont : ContinuousOn r (Ioo s t)
  mem : ∀ x ∈ Ioo s t, r x ∈ Alive (around hWin z) γ
  val : ∀ x ∈ Ioo s t, f (x : ℂ) = N43_1Fin.pos hWin z γ (r x)
  dir : ∀ x ∈ Ioo s t, ∀ y ∈ Ioo s t, d.select (x < y) (y < x) → r x < r y

theorem Tm.sub {f : ℂ → ℂ} {d : Side} {s t : ℝ} {r : ℝ → ℝ} (h : Tm z γ f d s t r) {s' t' : ℝ} (hs : s ≤ s') (ht : t' ≤ t) :
    Tm z γ f d s' t' r := by
  have hi : ∀ x ∈ Ioo s' t', x ∈ Ioo s t := fun x hx => ⟨hs.trans_lt hx.1, hx.2.trans_le ht⟩
  exact ⟨h.cont.mono hi, fun x hx => h.mem x (hi x hx), fun x hx => h.val x (hi x hx), fun x hx y hy => h.dir x (hi x hx) y (hi y hy)⟩

/-- **The time of the ray along an interval.** -/
theorem exists_time (h : Wlk z γ c p) (hp : p ∉ half) {f : ℂ → ℂ} {τ : ℝ → ℝ} {s t : ℝ} (hO : OnLine f c τ s t) {d : Side}
    (hd : ∀ x ∈ Ioo s t, ∀ y ∈ Ioo s t, d.select (x < y) (y < x) → τ x < τ y) : ∃ r, Tm z γ f d s t r := by
  obtain ⟨φ, E, ψ, hc, hψ, hs, hrun⟩ := exists_clock h
  have h1 : ∀ x : ℝ, ∃ u : ℝ, x ∈ Ioo s t → u ∈ Icc (0 : ℝ) 1 ∧ ψ u = τ x := fun x => by
    by_cases hx : x ∈ Ioo s t
    · obtain ⟨u, hu, he⟩ := hs (hO.2 x hx).2.1
      exact ⟨u, fun _ => ⟨hu, he⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose u hu using h1
  -- smaller and larger times on both sides
  have hlo : ∀ x ∈ Ioo s t, ∃ y ∈ Ioo s t, τ y < τ x := fun x hx => by
    obtain ⟨y1, a1, a2⟩ := exists_between hx.1
    obtain ⟨y2, b1, b2⟩ := exists_between hx.2
    cases d
    · exact ⟨y1, ⟨a1, a2.trans hx.2⟩, hd _ ⟨a1, a2.trans hx.2⟩ _ hx a2⟩
    · exact ⟨y2, ⟨hx.1.trans b1, b2⟩, hd _ ⟨hx.1.trans b1, b2⟩ _ hx b1⟩
  have h0 : ∀ x ∈ Ioo s t, u x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    obtain ⟨m, he⟩ := hu x hx
    refine ⟨lt_of_le_of_ne m.1 fun h3 => ?_, lt_of_le_of_ne m.2 fun h3 => ?_⟩
    · obtain ⟨y, hy, hlt⟩ := hlo x hx
      obtain ⟨m', he'⟩ := hu y hy
      have := hψ.monotoneOn m m' (h3 ▸ m'.1)
      rw [he, he'] at this
      exact absurd hlt (not_lt.2 this)
    · have h4 := hrun _ m
      rw [he, ← (hO.2 x hx).2.2, h3, whl_one] at h4
      exact hp (h4 ▸ ⟨_, (hO.2 x hx).1, rfl⟩)
  have hlt : ∀ x ∈ Ioo s t, ∀ y ∈ Ioo s t, (u x < u y ↔ τ x < τ y) := fun x hx y hy => by
    rw [← (hu x hx).2, ← (hu y hy).2]
    exact (hψ.lt_iff_lt (hu x hx).1 (hu y hy).1).symm
  have hcu : ContinuousOn u (Ioo s t) := fun x hx => by
    have hct := hO.1 x hx
    have m := h0 x hx
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt ha m.1)
      have hb : b ∈ Icc (0 : ℝ) 1 := ⟨(le_max_right _ _).trans hb1.le, (hb2.trans m.2).le⟩
      have h3 : ψ b < τ x := (hu x hx).2 ▸ hψ hb (hu x hx).1 hb2
      filter_upwards [hct.eventually (lt_mem_nhds h3), self_mem_nhdsWithin] with y hy hyI
      rw [← (hu y hyI).2] at hy
      exact ((le_max_left _ _).trans_lt hb1).trans ((hψ.lt_iff_lt hb (hu y hyI).1).1 hy)
    · obtain ⟨b, hb1, hb2⟩ := exists_between (lt_min ha m.2)
      have hb : b ∈ Icc (0 : ℝ) 1 := ⟨(m.1.trans hb1).le, hb2.le.trans (min_le_right _ _)⟩
      have h3 : τ x < ψ b := (hu x hx).2 ▸ hψ (hu x hx).1 hb hb1
      filter_upwards [hct.eventually (gt_mem_nhds h3), self_mem_nhdsWithin] with y hy hyI
      rw [← (hu y hyI).2] at hy
      exact ((hψ.lt_iff_lt (hu y hyI).1 hb).1 hy).trans (hb2.trans_le (min_le_left _ _))
  refine ⟨φ ∘ u, hc.cont.comp hcu h0, fun x hx => hc.maps (h0 x hx), fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · have h4 := hrun _ (hu x hx).1
    rw [(hu x hx).2, ← (hO.2 x hx).2.2, whl_mid (h0 x hx)] at h4
    exact OnePoint.coe_injective h4
  · exact hc.mono (h0 x hx) (h0 y hy) ((hlt x hx y hy).2 (hd x hx y hy hxy))

theorem time_fwd (h : Wlk z γ c p) (hp : p ∉ half) {f : ℂ → ℂ} {s t : ℝ} (hO : RunsFwd f c s t) : ∃ r, Tm z γ f .left s t r := by
  obtain ⟨τ, h1, h2⟩ := hO
  exact exists_time h hp h1 fun x hx y hy hxy => h2 hx hy hxy

theorem time_bwd (h : Wlk z γ c p) (hp : p ∉ half) {f : ℂ → ℂ} {s t : ℝ} (hO : RunsBwd f c s t) : ∃ r, Tm z γ f .right s t r := by
  obtain ⟨τ, h1, h2⟩ := hO
  exact exists_time h hp h1 fun x hx y hy hxy => h2 hy hx hxy

end IGBlueprint.Lib.N78_Mvr
