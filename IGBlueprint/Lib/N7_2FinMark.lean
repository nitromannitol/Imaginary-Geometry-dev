import IGBlueprint.Lib.N7_2FinFlow
import IGBlueprint.Lib.N7_2FinLim

/-!
# Node 7.2: the marks on an avoided shore

`Mk a s x H`: the process `H` (a mark seen from the driver) started at the point `x` of the closed
shore `s`. `Shore.sideLim`: the limit data `SideLim` of the marks of an avoided shore.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint IGBlueprint.Lib.N4_5ZE IGBlueprint.Lib.N4_5ZH IGBlueprint.Lib.N4_5ZI
open IGBlueprint.Lib.N4_5ZJ IGBlueprint.Lib.N4_5ZK IGBlueprint.Lib.N4_5W
open QuantumZipper (IsForwardSol fwdMap fwdHull logDerivFwd)

variable {a : Stage} {s : Side}

/-- A mark of the closed shore, seen from the driver. -/
structure Mk (a : Stage) (s : Side) (x : ℝ) (H : ℝ≥0 → ℝ) : Prop where
  mem : x ∈ s.ray ∨ x = 0
  eq : x ∈ s.ray → ∀ t : ℝ≥0, H t = Fl a t x
  nonneg : ∀ t, 0 ≤ s.sign * H t
  lim : x = 0 → Tendsto (fun t : ℝ≥0 => lamF a (pk a.path s) t * H t + muF a (pk a.path s) t) atTop
    (𝓝 0)
  lt : x = 0 → ∀ t : ℝ≥0, ∀ y ∈ s.ray, s.sign * H t < s.sign * Fl a t y

theorem half_mem {y : ℝ} (hy : y ∈ s.ray) : y / 2 ∈ s.ray := by
  have : 0 < s.sign * y := hy
  show 0 < s.sign * (y / 2)
  linarith

/-- The value of a right mark is nonnegative. -/
theorem right_nonneg {w : Word} (hc : Continuous a.W) (h0 : a.W 0 = 0)
    (htr : a.toDrive.transports w) (hl : a.life = ⊤) (i : Fin w.right.length) (t : ℝ≥0) :
    0 ≤ a.toDrive.right w i t - a.W t := by
  have htl : (t : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  have hx : 0 ≤ w.xR i := xR_nonneg htr (by rw [hl]; exact ENNReal.zero_lt_top) i
  rw [right_sub htr htl i]
  refine Real.sInf_nonneg ?_
  rintro c ⟨y, hy, ⟨u, hu⟩, rfl⟩
  exact (re_pos_of_alive (hc.comp continuous_real_toNNReal) (by simp [h0]) t.coe_nonneg hu
    (hx.trans_lt hy)).le

theorem left_nonpos {w : Word} (hc : Continuous a.W) (h0 : a.W 0 = 0)
    (htr : a.toDrive.transports w) (hl : a.life = ⊤) (i : Fin w.left.length) (t : ℝ≥0) :
    a.toDrive.left w i t - a.W t ≤ 0 := by
  have htl : (t : ℝ≥0∞) < a.life := by rw [hl]; exact ENNReal.coe_lt_top
  have hx : w.xL i ≤ 0 := xL_nonpos htr (by rw [hl]; exact ENNReal.zero_lt_top) i
  rw [left_sub htr htl i]
  refine Real.sSup_nonpos ?_
  rintro c ⟨y, hy, ⟨u, hu⟩, rfl⟩
  exact (re_neg_of_alive (hc.comp continuous_real_toNNReal) (by simp [h0]) t.coe_nonneg hu
    (hy.trans_le hx)).le

/-- **The right marks.** -/
theorem mk_right (h : Shore a .right) {w : Word} (htr : a.toDrive.transports w)
    (i : Fin w.right.length) :
    Mk a .right (w.xR i) (fun t => a.toDrive.right w i t - a.W t) := by
  have hx : 0 ≤ w.xR i := xR_nonneg htr (by rw [h.top]; exact ENNReal.zero_lt_top) i
  have hn := right_nonneg h.cont h.zero htr h.top i
  refine ⟨?_, fun hx t => right_eq a w htr (h.lt t) i (h.alive hx t), fun t => by
    simpa [Side.sign] using hn t, fun h0 => ?_, fun h0 t y hy => ?_⟩
  · rcases hx.eq_or_lt with h | h
    · exact .inr h.symm
    · exact .inl (by simpa [Side.ray, Side.sign] using h)
  · have h1 := (start_right h.of h.gen h.simple h.gd h.cW h.zero htr h.side i fun x hx => by
      rw [h0, max_self, mul_zero]; exact (base_pt h.of hx).2).mono_left h.le_lc
    refine (EReal.tendsto_coe.1 h1).congr fun t => ?_
    have : fjumps w (fun _ : Unit => a) () t (Sum.inr (Sum.inr i)) =
        max 0 (a.toDrive.right w i t - a.W t) := rfl
    rw [this, max_eq_right (hn t)]
  · simp only [Side.sign, one_mul]
    have hy2 := half_mem hy
    rw [right_sub htr (h.lt t) i, h0]
    refine lt_of_le_of_lt (csInf_le ⟨0, ?_⟩ ⟨y / 2, by simpa [Side.ray, Side.sign] using hy2,
      h.alive hy2 t, rfl⟩) (h.strictMono t hy2 hy (by
        have : 0 < y := by simpa [Side.ray, Side.sign] using hy
        linarith))
    rintro c ⟨z, hz, ⟨u, hu⟩, rfl⟩
    exact (re_pos_of_alive h.cW (by simp [drR, h.zero]) t.coe_nonneg hu hz).le

/-- **The left marks.** -/
theorem mk_left (h : Shore a .left) {w : Word} (htr : a.toDrive.transports w)
    (i : Fin w.left.length) :
    Mk a .left (w.xL i) (fun t => a.toDrive.left w i t - a.W t) := by
  have hx : w.xL i ≤ 0 := xL_nonpos htr (by rw [h.top]; exact ENNReal.zero_lt_top) i
  have hn := left_nonpos h.cont h.zero htr h.top i
  refine ⟨?_, fun hx t => left_eq a w htr (h.lt t) i (h.alive hx t), fun t => by
    simpa [Side.sign] using hn t, fun h0 => ?_, fun h0 t y hy => ?_⟩
  · rcases hx.eq_or_lt with h | h
    · exact .inr h
    · exact .inl (by simpa [Side.ray, Side.sign] using h)
  · have h1 := (start_left h.of h.gen h.simple h.gd h.cW h.zero htr h.side i fun x hx => by
      rw [h0, min_self, mul_zero]; exact (base_pt h.of hx).2).mono_left h.le_lc
    refine (EReal.tendsto_coe.1 h1).congr fun t => ?_
    have : fjumps w (fun _ : Unit => a) () t (Sum.inr (Sum.inl i)) =
        min 0 (a.toDrive.left w i t - a.W t) := rfl
    rw [this, min_eq_right (hn t)]
  · simp only [Side.sign, neg_mul, one_mul, neg_lt_neg_iff]
    have hy2 := half_mem hy
    rw [left_sub htr (h.lt t) i, h0]
    refine lt_of_lt_of_le (h.strictMono t hy hy2 (by
        have : y < 0 := by simpa [Side.ray, Side.sign] using hy
        linarith)) (le_csSup ⟨0, ?_⟩ ⟨y / 2, by simpa [Side.ray, Side.sign] using hy2,
      h.alive hy2 t, rfl⟩)
    rintro c ⟨z, hz, ⟨u, hu⟩, rfl⟩
    exact (re_neg_of_alive h.cW (by simp [drR, h.zero]) t.coe_nonneg hu hz).le

/-- The chart of the shore fixes `0`. -/
theorem Shore.chart_zero (h : Shore a s) : (pk a.path s).chart (realPt 0) = realPt 0 := by
  have h0 : (0 : ℝ) ∉ (pk a.path s).side.ray := by simp [Side.ray]
  obtain ⟨t₀, -, te, -, he, hlim⟩ := entry_data h.of h.gen h.gd h.simple h0
  have h1 : hR (pk a.path s) 0 = 0 := by
    by_contra hne
    refine h.not_mem (r := hR (pk a.path s) 0) ?_ te he
    have h2 : 0 ≤ s.sign * hR (pk a.path s) 0 := by
      have := ray_neBot s
      refine ge_of_tendsto ((hlim.mono_left
        (nhdsWithin_le_nhds (s := s.ray))).const_mul s.sign) (eventually_mem_nhdsWithin.mono fun y hy => ?_)
      have := (base_pt h.of (h.mem hy)).2
      rw [h.side] at this
      exact le_of_lt this
    refine lt_of_le_of_ne h2 (Ne.symm (mul_ne_zero ?_ hne))
    rcases s with _ | _ <;> simp [Side.sign]
  have hexit := h.exit
  have hreal : realPt 0 = pt 0 := by simp [realPt]
  by_cases hp : (pk a.path s).chart (realPt 0) = pole
  · exfalso
    have hinj := h.of.2.2.2.2.1.2
    have h3 : realPt 0 = pole := hinj (realPt_mem_cl 0)
      N4_5.pole_mem_closure_half (hp.trans hexit.symm)
    exact OnePoint.coe_ne_infty _ h3
  · have h2 := (entry_real h.of hp).1
    have : (pk a.path s).chart (realPt 0) = pt (value ((pk a.path s).chart (realPt 0))) := by
      cases hq : (pk a.path s).chart (realPt 0) using OnePoint.rec with
      | infty => exact absurd hq hp
      | coe z => rfl
    rw [this, h2, h1]
    simp [realPt]

/-- The inverse chart fixes `0`. -/
theorem Shore.inv_zero (h : Shore a s) : (pk a.path s).realInv 0 = 0 :=
  N6_6.realInv_of_chart h.of h.chart_zero

theorem Mk.lim' (h : Shore a s) {x : ℝ} {H : ℝ≥0 → ℝ} (hM : Mk a s x H) :
    Tendsto (fun t : ℝ≥0 => lamF a (pk a.path s) t * H t + muF a (pk a.path s) t) atTop
      (𝓝 ((pk a.path s).realInv x)) := by
  rcases hM.mem with hx | hx
  · simp only [hM.eq hx]; exact h.val_lim hx
  · rw [hx, h.inv_zero]; exact hM.lim hx

theorem Shore.inv_inj (h : Shore a s) {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray ∨ y = 0)
    (hxy : x ≠ y) : (pk a.path s).realInv x ≠ (pk a.path s).realInv y := by
  intro he
  rcases hy with hy | rfl
  · apply hxy
    rw [← (h.inv hx).2, ← (h.inv hy).2, he]
  · rw [h.inv_zero] at he
    have := (h.inv hx).1
    rw [he] at this
    simp [Side.ray] at this

theorem Mk.ne (h : Shore a s) {x y : ℝ} {H K : ℝ≥0 → ℝ} (hM : Mk a s x H) (hN : Mk a s y K)
    (hx : x ∈ s.ray) (hxy : x ≠ y) (t : ℝ≥0) : H t ≠ K t := by
  rcases hN.mem with hy | hy
  · rw [hM.eq hx, hN.eq hy]
    exact fun he => hxy ((h.strictMono t).injOn hx hy he)
  · intro he
    have := hN.lt hy t x hx
    rw [← hM.eq hx, he] at this
    exact lt_irrefl _ this

variable {ι : Type} [Fintype ι]

/-- **The limit data of an avoided shore.** -/
theorem Shore.sideLim (h : Shore a s) {k : ℝ} {x : ι → ℝ} {H L : ι → ℝ≥0 → ℝ}
    (hM : ∀ i, Mk a s (x i) (H i)) {ρ ρ' : ι → ℝ} (hsum : ∑ i, ρ' i = ∑ i, ρ i)
    (hch : ∀ i, ρ i ≠ ρ' i → x i ≠ 0 ∧ ∀ j, j ≠ i → x i ≠ x j)
    (hL : ∀ i, ρ i ≠ ρ' i → ∀ t : ℝ≥0, L i t = ∫ r in (0 : ℝ)..t, 2 / H i r.toNNReal ^ 2) :
    SideLim k atTop s.sign ρ ρ' H L (blkE k ρ ρ' (fun i => (pk a.path s).realInv (x i))
      fun i => deriv (pk a.path s).realInv (x i)) := by
  have hr : ∀ i, ρ i ≠ ρ' i → x i ∈ s.ray := fun i hi =>
    (hM i).mem.resolve_right (hch i hi).1
  refine SideLim.of_scale h.lam h.mu hsum (fun i => (hM i).lim' h)
    (fun i hi j hj => h.inv_inj (hr i hi) (hM j).mem ((hch i hi).2 j hj))
    (fun i hi => (h.deriv_lim (hr i hi)).1) (fun i hi => ?_)
    fun i => Eventually.of_forall (hM i).nonneg
  refine (h.deriv_lim (hr i hi)).2.congr fun t => ?_
  have e : ∫ r in (0 : ℝ)..t, 2 / Fl a r (x i) ^ 2 = ∫ r in (0 : ℝ)..t, 2 / H i r.toNNReal ^ 2 := by
    refine intervalIntegral.integral_congr fun r hr' => ?_
    rw [uIcc_of_le (show (0 : ℝ) ≤ t from t.2)] at hr'
    rw [(hM i).eq (hr i hi), Real.coe_toNNReal r hr'.1]
  rw [hL i hi t, dFl, e]

end IGBlueprint.Lib.N7_2Fin
