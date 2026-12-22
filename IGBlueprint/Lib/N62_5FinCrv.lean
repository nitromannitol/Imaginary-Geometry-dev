import IGBlueprint.Lib.N62_5FinTur
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 62.5: the curve of a landed ray and its suffixes

`whole_of`: the curve is one function of the time. `bank_suffix`: a path of the chart along which the clock increases to the landing
is a final part of the curve. `no_back`: a path of the chart along which the clock first decreases is not a final part of the curve.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_2Fin IGBlueprint.Lib.N43_2Fin IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked part_ofFun map_ofFun)
open IGBlueprint.Lib.N59_2Fin (hf)

variable {z : ℂ} {γ : Ray} {c : Curve} {x l r p : ℝ} {D : Set ℝ} {s₁ : ℝ} {φ E : ℝ → ℝ}

/-- The whole curve as a function on `[0, 1]`, with the time `φ` and its inverse `E`. -/
structure Whl (z : ℂ) (γ : Ray) (c : Curve) (x : ℝ) (φ E : ℝ → ℝ) : Prop where
  clk : N43_3Fin.Clk (Alive (around hWin z) γ) φ E
  cont : Continuous (whl z (N43_1Fin.pos hWin z γ) (realPt x) φ)
  eq : c = Curve.ofFun (whl z (N43_1Fin.pos hWin z γ) (realPt x) φ)

theorem whole_of (h : Wlk z γ c (realPt x)) : ∃ φ E, Whl z γ c x φ E := by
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
  refine ⟨φ, E, hc, hcont, ?_⟩
  rw [limit_unique h.clo.1 hlim]
  exact (N1_2.ofFun_eq_ofRaw fun u => rfl).symm

theorem Whl.mid (h : Whl z γ c x φ E) {t : ℝ} (ht : t ∈ Alive (around hWin z) γ) :
    whl z (N43_1Fin.pos hWin z γ) (realPt x) φ (E t) = pt (N43_1Fin.pos hWin z γ t) := by
  rw [whl_mid (h.clk.back t ht).1, (h.clk.back t ht).2]

theorem Whl.lt (h : Whl z γ c x φ E) {s t : ℝ} (hs : s ∈ Alive (around hWin z) γ) (ht : t ∈ Alive (around hWin z) γ) (hst : s < t) :
    E s < E t := by
  by_contra hn
  have h1 := h.clk.mono.monotoneOn (h.clk.back t ht).1 (h.clk.back s hs).1 (not_lt.1 hn)
  rw [(h.clk.back t ht).2, (h.clk.back s hs).2] at h1
  linarith

/-- The ray is constant on no interval. -/
theorem not_const (hr : Lnd z γ x) {s t : ℝ} (ht : t ∈ Alive (around hWin z) γ) (hst : s < t) :
    ∃ v ∈ Ioo s t, N43_1Fin.pos hWin z γ v ≠ N43_1Fin.pos hWin z γ s := by
  by_contra! hcon
  have hs : s ∈ Alive (around hWin z) γ := N28_2Fin.low_alive ht hst.le
  have h1 := (hr.fine.walks.continuousAt_logPath hs (hr.fine.ne_zero hs))
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 (2 * π) (by positivity)
  obtain ⟨v, hv1, hv2⟩ := exists_between (show s < min t (s + δ) from lt_min hst (by linarith))
  have hvt : v ∈ Ioo s t := ⟨hv1, hv2.trans_le (min_le_left _ _)⟩
  have hv : v ∈ Alive (around hWin z) γ := N28_2Fin.low_alive ht hvt.2.le
  have h3 := h2 (show dist v s < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hv2.trans_le (min_le_right t (s + δ))])
  have h4 : cexp (Ray.logPath (around hWin z) γ v) = cexp (Ray.logPath (around hWin z) γ s) := by
    rw [hr.exp hv, hr.exp hs, hcon v hvt]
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
  refine hv1.ne' ((hr.fine.logArc 0).inj hv hs ?_)
  show deck 0 _ = deck 0 _
  rw [hn]; simp

/-- The clock of the curve is strict. -/
theorem Whl.strict (h : Whl z γ c x φ E) (hr : Lnd z γ x) :
    ∃ ψ, Clocked (whl z (N43_1Fin.pos hWin z γ) (realPt x) φ) ψ ∧ StrictMonoOn ψ (Icc 0 1) := by
  obtain ⟨ψ, hψ⟩ := exists_clocked h.cont.continuousOn
  refine ⟨ψ, hψ, hψ.strict fun a b ha hab hb => ?_⟩
  by_contra! hcon
  obtain ⟨u, hu1, hu2⟩ := exists_between hab
  obtain ⟨v, hv1, hv2⟩ := exists_between hu2
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hu1, hu2.trans_le hb⟩
  have hv : v ∈ Ioo (0 : ℝ) 1 := ⟨hu.1.trans hv1, hv2.trans_le hb⟩
  obtain ⟨t, ht, hne⟩ := not_const hr (h.clk.maps hv) (h.clk.mono hu hv hv1)
  have ht' : t ∈ Alive (around hWin z) γ := N28_2Fin.low_alive (h.clk.maps hv) ht.2.le
  have e1 : u < E t := by
    have := h.lt (h.clk.maps hu) ht' ht.1; rwa [h.clk.inv hu] at this
  have e2 : E t < v := by
    have := h.lt ht' (h.clk.maps hv) ht.2; rwa [h.clk.inv hv] at this
  have h1 := hcon (E t) ⟨(hu1.trans e1).le, (e2.trans hv2).le⟩
  have h2 := hcon u ⟨hu1.le, hu2.le⟩
  rw [← h2, h.mid ht', whl_mid hu] at h1
  exact hne (OnePoint.coe_injective h1)

/-- The path of the chart from `p` to `e`. -/
def pth (c : Curve) (p e : ℝ) (m : ℝ) : Sph := c.hydroChart (realPt (p + m * (e - p)))

theorem pth_eq (h : Hyd z γ c x l r) (p e m : ℝ) : pth c p e m = pt (hf c ((p + m * (e - p) : ℝ) : ℂ)) := h.f_real _

theorem pth_cont (h : Hyd z γ c x l r) (p e : ℝ) : Continuous (pth c p e) := by
  have h1 : Continuous fun m : ℝ => pt (hf c ((p + m * (e - p) : ℝ) : ℂ)) :=
    OnePoint.continuous_coe.comp (h.crn.cont.comp (by fun_prop : Continuous fun m : ℝ => p + m * (e - p)))
  exact h1.congr fun m => (pth_eq h p e m).symm

theorem map_line (h : Hyd z γ c x l r) (p e : ℝ) : (linePiece p e).map c.hydroChart = Curve.ofFun (pth c p e) :=
  map_ofFun (F := fun t => realPt (p + t * (e - p))) (P := c.hydroChart)
    ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn) (pth_cont h p e).continuousOn

/-- **A bank along which the clock increases is a final part of the curve.** -/
theorem bank_suffix (h : Hyd z γ c x l r) (hD : Dom z γ D s₁) {e : ℝ} {τ : ℝ → ℝ} (he : hf c e = x)
    (hτ : ∀ m ∈ Ioo (0 : ℝ) 1, τ m ∈ D ∧ hf c ((p + m * (e - p) : ℝ) : ℂ) = N43_1Fin.pos hWin z γ (τ m))
    (hm : StrictMonoOn τ (Ioo 0 1)) : ((linePiece p e).map c.hydroChart).suffixOf c := by
  have hr := h.lnd
  obtain ⟨φ, E, hW⟩ := whole_of h.wlk
  obtain ⟨ψ, hψ, hψs⟩ := hW.strict hr
  set G := whl z (N43_1Fin.pos hWin z γ) (realPt x) φ with hG
  have hI : ∀ m ∈ Ioo (0 : ℝ) 1, τ m ∈ Alive (around hWin z) γ := fun m hm => hD.sub (hτ m hm).1
  have hg01 : ∀ m ∈ Ioo (0 : ℝ) 1, E (τ m) ∈ Ioo (0 : ℝ) 1 := fun m hm => (hW.clk.back _ (hI m hm)).1
  have hgm : StrictMonoOn (fun m => E (τ m)) (Ioo 0 1) := fun a ha b hb hab => hW.lt (hI a ha) (hI b hb) (hm ha hb hab)
  set S := (fun m => E (τ m)) '' Ioo (0 : ℝ) 1 with hS
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hSne : S.Nonempty := ⟨_, 1 / 2, hhalf, rfl⟩
  have hSb : BddBelow S := ⟨0, by rintro _ ⟨m, hm, rfl⟩; exact (hg01 m hm).1.le⟩
  set w := sInf S with hw
  have hwm : ∀ m ∈ Ioo (0 : ℝ) 1, w < E (τ m) := fun m hm => by
    obtain ⟨m', h1, h2⟩ := exists_between hm.1
    have h3 : m' ∈ Ioo (0 : ℝ) 1 := ⟨h1, h2.trans hm.2⟩
    exact (csInf_le hSb ⟨m', h3, rfl⟩).trans_lt (hgm h3 hm h2)
  have hw0 : 0 ≤ w := le_csInf hSne (by rintro _ ⟨m, hm, rfl⟩; exact (hg01 m hm).1.le)
  have hw1 : w < 1 := (hwm _ hhalf).trans (hg01 _ hhalf).2
  obtain ⟨h1, h2⟩ := part_ofFun hψ hψs (τ := w) ⟨hw0, hw1⟩
  have hd : 0 < 1 - w := by linarith
  refine ⟨ψ w, ⟨h1.1, h1.2.le⟩, ?_⟩
  rw [← hW.eq] at h2
  rw [h2, map_line h]
  symm
  refine N29_6Fin.curve_eq (g := fun m => (E (τ m) - w) / (1 - w)) (pth_cont h p e).continuousOn
    ((hW.cont.comp (by fun_prop : Continuous fun r : ℝ => w + (1 - w) * r)).continuousOn)
    (fun a ha b hb hab => (div_lt_div_iff_of_pos_right hd).2 (by linarith [hgm ha hb hab]))
    (fun m hm => ⟨div_nonneg (by linarith [hwm m hm]) hd.le, (div_le_one hd).2 (by linarith [(hg01 m hm).2])⟩)
    (fun m hm => ?_) ?_ (fun ε hε => ?_) fun a b ha hab hb hne => ?_
  · show pth c p e m = G (w + (1 - w) * ((E (τ m) - w) / (1 - w)))
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, hG, hW.mid (hI m hm), pth_eq h, (hτ m hm).2]
  · show pth c p e 1 = G (w + (1 - w) * 1)
    rw [mul_one, add_sub_cancel, hG, whl_one, pth_eq h, one_mul, add_sub_cancel, he]
    rfl
  · obtain ⟨_, ⟨m, hm, rfl⟩, h3⟩ := exists_lt_of_csInf_lt hSne (show sInf S < w + ε * (1 - w) by rw [← hw]; nlinarith)
    exact ⟨m, hm, (div_lt_iff₀ hd).2 (by simp only at h3; linarith)⟩
  · have hu : w + (1 - w) * a ∈ Ioo (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
    have h3 : φ (w + (1 - w) * a) ∈ D := by
      obtain ⟨_, ⟨m, hm, rfl⟩, h4⟩ := exists_lt_of_csInf_lt hSne (show sInf S < w + (1 - w) * a by rw [← hw]; nlinarith)
      refine hD.up _ (hτ m hm).1 _ (hW.clk.maps hu) ?_
      have h5 := hW.clk.mono (hg01 m hm) hu h4
      rwa [(hW.clk.back _ (hI m hm)).2] at h5
    have hne' : G (w + (1 - w) * a) = G (w + (1 - w) * b) := hne
    rw [hG, whl_mid hu] at hne'
    rcases hb.lt_or_eq with hb | hb
    · have hu' : w + (1 - w) * b ∈ Ioo (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
      have h4 := hW.clk.mono hu hu' (by nlinarith)
      rw [whl_mid hu'] at hne'
      exact h4.ne (hD.inj h3 (hD.up _ h3 _ (hW.clk.maps hu') h4) (OnePoint.coe_injective hne'))
    · rw [hb, mul_one, add_sub_cancel, whl_one] at hne'
      have h4 : 0 < (N43_1Fin.pos hWin z γ (φ (w + (1 - w) * a))).im := hr.path.maps (hW.clk.maps hu)
      have h5 : N43_1Fin.pos hWin z γ (φ (w + (1 - w) * a)) = (x : ℂ) := OnePoint.coe_injective hne'
      rw [h5] at h4; simp at h4

end IGBlueprint.Lib.N62_5Fin
