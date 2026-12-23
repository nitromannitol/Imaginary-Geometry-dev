import IGBlueprint.Lib.N47_4FinLst

/-!
# Node 47.4: the last cell of the limit, its data and the means

`Lat.last`: the last cell of the limit has good data, and the means of the late bands converge in it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_3Fin (trace_part)
open IGBlueprint.Lib.N47_2Fin (edge_times disk_ne run_mem)

local notation "I" => unitInterval

variable {K : ℝ} {w : Word} {u : ℂ} {Z : BankPair} {X : Curve} {Y : ℕ → BankPair} {X' : ℕ → Curve} {τ : ℕ → Sph} {V : ℕ → Region}

/-- `mf` is the mean of the field in the coordinates of the valid data of every cell. -/
def MeanOf (K : ℝ) (w : Word) (u : ℂ) (Z : BankPair) (mf : ℂ → ℝ) : Prop :=
  ∀ C ∈ Z.disks, ∀ R : RoundCell, R.valid K w u Z C → ∀ ξ ∈ H, mf (localCoord (R.chart u) ξ) = cellMean K R ξ

theorem half_front {x : Sph} (h : x ∈ half) : x ∉ frontier half := fun hh => by
  rw [N1_1.isOpen_half.frontier_eq] at hh; exact hh.2 h

/-- Pins in the limit against the lift of a late cell. -/
theorem Lat.pin (L : Lat K w u Z X Y X' τ V) {T T' : Chamber} (hT : T ∈ Z.disks) {f : SphereMap} (hf : Z.fits T f) {n : ℕ} {z₀ : ℂ} {r : ℝ} {Q : RoundCell}
    (hVf : ∀ z ∈ closure H, f (pt z) ∈ V n → ‖z‖ ≤ r) (A : At K w u (Y n) T f (τ n) z₀ r T' Q) {s : Side} {t v x y : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hv : v ∈ Ioo t 1) (hx : x ∈ s.ray) (hy : y ∈ s.ray) (hrx : r < |x|) (hry : r < |y|)
    (hp : (((Z s).map (toOut u)).part t v).trace ⊆ half) (e1 : ((Z s).map (toOut u)).run t = toOut u (f (realPt x)))
    (e2 : ((Z s).map (toOut u)).run v = toOut u (f (realPt y))) {q : ℝ → ℝ → ℝ} (hq : escapingSecants ((Z s).map (toOut u)) q) :
    q t v = Q.turn (chg f Q.f x) (chg f Q.f y) + s.select π 0 := by
  obtain ⟨φ, a, b, hφ⟩ := L.lim.clk (L.band n) (L.join n) s
  have hA : ∀ {x : ℝ}, r < |x| → (x : ℂ) ∈ Ann r := fun hx => ⟨N47_2FinLaw.real_cl _, by rwa [Complex.norm_real, Real.norm_eq_abs]⟩
  have hre : ∀ {x : ℝ}, r < |x| → chg f Q.f x = (((chg f Q.f x).re : ℝ) : ℂ) := fun hx => Complex.ext rfl (A.tr.real _ hx)
  have hch : ∀ {x : ℝ}, r < |x| → toOut u (f (realPt x)) = Q.chart u (realPt (chg f Q.f x).re) := fun {x} hx => by
    show toOut u (f (pt (x : ℂ))) = toOut u (Q.f (pt _))
    rw [A.fac _ (hA hx), hre hx, Complex.ofReal_re]
  have hbk : f (realPt x) ∈ (Z s).trace := by
    have h1 : f (realPt x) ∈ bank f s := ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [hf.2 s] at h1
    exact N47_2Fin.across_sub hT (N47_2Fin.open_sub _ h1)
  have hnV : f (realPt x) ∉ V n := fun hh => by
    have := hVf (x : ℂ) (N47_2FinLaw.real_cl _) hh
    rw [Complex.norm_real, Real.norm_eq_abs] at this; linarith
  have hat : a < t := L.lim.after (L.inn n) hφ hbk hnV ⟨ht.1, ht.2.le⟩ e1 le_rfl
  rw [Rnd.strong_at (L.band n) hφ A.strong hat hv.1 hv.2 (A.ray s x hx hrx) (A.ray s y hy hry) hp (e1.trans (hch hrx)) (e2.trans (hch hry)) hq,
    ← hre hrx, ← hre hry]

/-- Two points of the first piece of the last cell. -/
theorem Rnd.first_pins {X : Curve} (h : Rnd K u Z X (pt 0)) {T : Chamber} (hT : T ∈ Z.disks) (hTl : T.leave = pt 0) {f : SphereMap} (hf : Z.fits T f) :
    ∃ t ∈ Ico (0 : ℝ) 1, ∃ v ∈ Ioo t 1, ∃ x ∈ Side.left.ray, ∃ y ∈ Side.left.ray, x ≠ y ∧ (((Z .left).map (toOut u)).part t v).trace ⊆ half ∧
      ((Z .left).map (toOut u)).run t = toOut u (f (realPt x)) ∧ ((Z .left).map (toOut u)).run v = toOut u (f (realPt y)) := by
  obtain ⟨δ, hδ, h1⟩ := h.early .left
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.simple .left) hT
  have hl0 : l = 0 := h.simple .left hl ⟨le_rfl, zero_le_one⟩ (by rw [e1, hTl, h.start])
  subst hl0
  obtain ⟨σ, hσ⟩ := h.seen .left
  set m := min δ e with em
  have hm : 0 < m := lt_min hδ.1 hle
  have m1 : m ≤ δ := min_le_left _ _
  have m2 : m ≤ e := min_le_right _ _
  have he1 := he.2
  have hpt : ∀ t ∈ Ioo 0 m, ∃ x ∈ Side.left.ray, f (realPt x) = (Z .left).run t := fun t ht => by
    have h2 : (Z .left).run t ∈ bank f .left := by rw [hf.2 .left, e3]; exact ⟨t, ⟨ht.1, ht.2.trans_le m2⟩, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h2
    exact ⟨x, hx, e⟩
  obtain ⟨x, hx, ex⟩ := hpt (m / 3) ⟨by linarith, by linarith⟩
  obtain ⟨y, hy, ey⟩ := hpt (2 * m / 3) ⟨by linarith, by linarith⟩
  have tI : m / 3 ∈ I := ⟨by linarith, by linarith⟩
  have vI : 2 * m / 3 ∈ I := ⟨by linarith, by linarith⟩
  have h1I : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have k1 : σ (m / 3) < σ (2 * m / 3) := hσ.mono tI vI (by linarith)
  have k2 : σ (2 * m / 3) < 1 := by have := hσ.mono vI h1I (by linarith); rwa [hσ.one] at this
  have k0 := (hσ.mem tI).1
  refine ⟨σ (m / 3), ⟨k0, k1.trans k2⟩, σ (2 * m / 3), ⟨k1, k2⟩, x, hx, y, hy, fun e' => ?_, ?_, ?_, ?_⟩
  · have := h.simple .left tI vI (by rw [← ex, ← ey, e'])
    linarith
  · rw [trace_part _ k0 k1.le k2.le]
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hσ.surj (show r ∈ I from ⟨k0.trans hr.1, hr.2.trans k2.le⟩)
    rw [hσ.run p hp]
    refine N64_6Fin.out_half h.hu (h1 p ⟨hp.1, ?_⟩)
    have := (hσ.mono.le_iff_le hp vI).1 hr.2
    linarith
  · rw [hσ.run _ tI, ex]
  · rw [hσ.run _ vI, ey]

/-- **The last cell of the limit has good data, and the means of the late bands converge in it.** -/
theorem Lat.last (L : Lat K w u Z X Y X' τ V) : ∃ T ∈ Z.disks, T.leave = pt 0 ∧ ∃ R : RoundCell, R.valid K w u Z T ∧ Strong R u Z ∧
    ∀ mf : ℕ → ℂ → ℝ, (∀ n, MeanOf K w u (Y n) (mf n)) →
      (∀ ξ ∈ H, Tendsto (fun n => mf n (localCoord (R.chart u) ξ)) atTop (𝓝 (cellMean K R ξ))) ∧
      ∀ s : ℝ, 0 < s → ∀ᶠ n in atTop, ∀ ξ ∈ H, s < ‖ξ‖ →
        |mf n (localCoord (R.chart u) ξ) - cellMean K R ξ| ≤ 2 * (lam K * (crit K + 3)) + |chi (dual K)| := by
  have hu := L.lim.hu
  obtain ⟨T, hT, hTl⟩ := L.lim.last_ex
  obtain ⟨f, hf, z₀, hz₀, h1, e₀⟩ := L.lim.exists_chart hT
  -- one rate
  have hk : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 2) ∧ (1 : ℝ) / (k + 2) < 1 := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  obtain ⟨κ, hκ, hev⟩ := exists_rate fun k : ℕ => L.stage hT hTl hf hz₀ h1 e₀ (hk k).1 (hk k).2
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let ρ : ℕ → ℝ := fun n => 1 / (κ (n + N) + 2)
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp only [Function.comp_apply]; push_cast; ring
    exact h2.comp (hκ.comp (tendsto_add_atTop_nat N))
  have hst : ∀ n, (∀ z ∈ closure H, f (pt z) ∈ V (n + N) → ‖z‖ ≤ ρ n) ∧ ∃ T' Q, At K w u (Y (n + N)) T f (τ (n + N)) z₀ (ρ n) T' Q :=
    fun n => hN (n + N) (Nat.le_add_left _ _)
  have hVf := fun n => (hst n).1
  choose T' Q A using fun n => (hst n).2
  let φ : ℕ → ℂ → ℂ := fun n => chg f (Q n).f
  have hF : Fac (localCoord (toOut u ∘ f)) (fun n => localCoord ((Q n).chart u)) φ ρ (fun n => (Q n).turn) z₀ :=
    { cont := L.lim.chart_cont hT hf
      inj := L.lim.chart_inj hT hf
      hol := L.lim.chart_hol hT hf
      holG := fun n => (L.band _).chart_hol (A n).mem (A n).valid.1
      injG := fun n => (L.band _).chart_inj (A n).mem (A n).valid.1
      tr := fun n => (A n).tr
      lim := hρ
      mem := hz₀
      one := h1
      keep := fun n => (A n).keep
      fac := fun n z hz => congrArg (fun x => value (toOut u x)) ((A n).fac z hz)
      lift := fun n => (A n).valid.2.2.1.1 }
  obtain ⟨t, ht, v, hv, x₀, hx₀, y₀, hy₀, hxy, p1, p2, p3⟩ := L.lim.first_pins hT hTl hf
  obtain ⟨q, hq⟩ := L.lim.esc .left
  have ray0 : ∀ {s : Side} {x : ℝ}, x ∈ s.ray → x ≠ 0 := fun {s x} hx e => by
    have h2 : 0 < s.sign * x := hx
    rw [e, mul_zero] at h2; exact lt_irrefl _ h2
  have hsm : ∀ {x : ℝ}, x ≠ 0 → ∀ᶠ n in atTop, ρ n < |x| := fun hx => hρ.eventually (gt_mem_nhds (abs_pos.2 hx))
  have hpin : ∀ {s : Side} {t v x y : ℝ}, t ∈ Ico (0 : ℝ) 1 → v ∈ Ioo t 1 → x ∈ s.ray → y ∈ s.ray → (((Z s).map (toOut u)).part t v).trace ⊆ half →
      ((Z s).map (toOut u)).run t = toOut u (f (realPt x)) → ((Z s).map (toOut u)).run v = toOut u (f (realPt y)) → ∀ {q : ℝ → ℝ → ℝ},
      escapingSecants ((Z s).map (toOut u)) q → ∀ᶠ n in atTop, q t v = (Q n).turn (φ n x) (φ n y) + s.select π 0 := fun ht hv hx hy h1 h2 h3 q hq => by
    filter_upwards [hsm (ray0 hx), hsm (ray0 hy)] with n a1 a2
    exact L.pin hT hf (hVf n) (A n) ht hv hx hy a1 a2 h1 h2 h3 hq
  obtain ⟨Lt, hLt, hconv⟩ := hF.exists_turn (ray0 hx₀) (ray0 hy₀) hxy (c := q t v - Side.left.select π 0)
    ((hpin ht hv hx₀ hy₀ p1 p2 p3 hq).mono fun n hn => by rw [hn]; ring)
  have hreal : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → x ≠ y → ∀ᶠ n in atTop, Lt x y = (Q n).turn (φ n x) (φ n y) := fun {x y} hx hy hxy => by
    have hm : 0 < min |x| |y| / 2 := by have := lt_min (abs_pos.2 hx) (abs_pos.2 hy); linarith
    filter_upwards [hF.turn_real hconv hm] with n hn
    exact hn.2 x y (by linarith [min_le_left |x| |y|]) (by linarith [min_le_right |x| |y|]) hxy
  -- the data on the line
  have hchart : ∀ b : Steps, (⟨f, Lt, b⟩ : RoundCell).chart u = toOut u ∘ f := fun b => rfl
  have hTail : ∀ (b : Steps) n, Tail (⟨f, Lt, b⟩ : RoundCell) (Q n) u (φ n) (ρ n) := fun b n =>
    ⟨(A n).tr.pos, (A n).tr, fun x hx y hy e => hf.1.2 hx hy (N64_6Fin.out_injective hu e), fun z hz => congrArg (toOut u) ((A n).fac z hz), (A n).ray⟩
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ x : ℝ, |x| ≤ δ → f (realPt x) ∈ disc := by
    have h2 : ContinuousAt (fun x : ℝ => f (realPt x)) 0 := by
      have h3 : ContinuousOn (fun x : ℝ => f (realPt x)) univ := hf.1.1.1.2.comp
        ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn) fun x _ => N47_2Fin.real_cl x
      exact h3.continuousAt univ_mem
    have h3 : f (realPt 0) = pt 0 := by rw [N7_3Fin.realPt_zero, hf.1.1.2.1, hTl]
    obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhds_iff.1 (h2.preimage_mem_nhds (disc_open.mem_nhds (by rw [h3]; exact L.lim.mem)))
    refine ⟨δ / 2, half_pos hδ, fun x hx => h4 ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
  obtain ⟨n₀, hn₀⟩ := (hρ.eventually (gt_mem_nhds (half_pos hδ))).exists
  obtain ⟨b, hb⟩ := (hTail (Q n₀).b n₀).exists_data L.hK (A n₀).valid.2.2.2 fun x hx =>
    half_front (N64_6Fin.out_half hu (hδ' x (by linarith)))
  set R : RoundCell := ⟨f, Lt, b⟩ with eR
  have hst' : Strong R u Z := by
    intro s t' ht' v' hv' x hx y hy a1 a2 a3 q' hq'
    have hne : x ≠ y := fun e => by
      have h2 : ((Z s).map (toOut u)).run t' = ((Z s).map (toOut u)).run v' := by rw [a2, a3, e]
      exact hv'.1.ne (L.lim.wsimple s ⟨ht'.1, ht'.2.le⟩ ⟨ht'.1.trans hv'.1.le, hv'.2.le⟩ h2)
    obtain ⟨n, h2, h3⟩ := ((hpin ht' hv' hx hy a1 a2 a3 hq').and (hreal (ray0 hx) (ray0 hy) hne)).exists
    rw [h2, ← h3]
  have hvalid : R.valid K w u Z T := by
    refine ⟨hf, ⟨z₀, hz₀, h1, e₀⟩, ⟨hLt, (lift_dg (L.lim.chart_hol hT hf) ((L.lim.chart_inj hT hf).mono subset_closure) hLt).1, .left, t, ht, v, hv, x₀, hx₀, y₀, hy₀,
      p1, p2, p3, q, hq, ?_⟩, hb⟩
    exact hst' .left t ht v hv x₀ hx₀ y₀ hy₀ p1 p2 p3 q hq
  refine ⟨T, hT, hTl, R, hvalid, hst', fun mf hmf => ?_⟩
  have hp : ∀ x : ℝ, R.chart u (realPt x) ≠ pole := fun x => L.lim.chart_fin hT hf (N47_2FinLaw.real_cl x)
  obtain ⟨c1, c2⟩ := cell_conv L.hK (hTail b) hF hLt hconv hb (fun n => (A n).valid.2.2.2) hp
  have hval : ∀ n, ∀ ξ ∈ H, ρ n < ‖ξ‖ → mf (n + N) (localCoord (R.chart u) ξ) = cellMean K (Q n) (φ n ξ) := fun n ξ hξ hξ' => by
    have h2 : localCoord (R.chart u) ξ = localCoord ((Q n).chart u) (φ n ξ) := hF.fac n ξ ⟨subset_closure hξ, hξ'⟩
    rw [h2]
    exact hmf _ _ (A n).mem _ (A n).valid _ ((A n).tr.up ξ hξ hξ')
  constructor
  · intro ξ hξ
    have h0 : ξ ≠ 0 := fun e => by rw [e] at hξ; exact lt_irrefl (0 : ℝ) hξ
    rw [← tendsto_add_atTop_iff_nat N]
    refine (c1 ξ hξ).congr' ?_
    filter_upwards [hρ.eventually (gt_mem_nhds (norm_pos_iff.2 h0))] with n hn using (hval n ξ hξ hn).symm
  · intro s hs
    obtain ⟨M, hM⟩ := eventually_atTop.1 ((c2 s hs).and (hρ.eventually (gt_mem_nhds hs)))
    refine eventually_atTop.2 ⟨M + N, fun n hn ξ hξ hs' => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
    obtain ⟨h2, h3⟩ := hM m (by omega)
    rw [hval m ξ hξ (h3.trans hs')]
    exact h2 ξ hξ hs'

end IGBlueprint.Lib.N47_4Fin
