import IGBlueprint.Lib.N61_3FinGiv
import IGBlueprint.Lib.N49_1FinMrv

/-!
# Node 61.3: the comparison field as a measurable function of the past and the rest

`SS a t Y c`: the pasts for which `c = (g, cap)` is a good choice for the pole `Y`. `corr`: the correction. `HH`: the comparison field in the
half-plane of the cut, for a measurable choice `c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_2Fin (Pst pos)
open IGBlueprint.Lib.N33_1Fin (hd dh)
open IGBlueprint.Lib.N49_1Fin (hF hFm nfm meas_hFm meas_nfm nf)
open IGBlueprint.Lib.N49_2Fin (rK)

/-- A choice: the gap of the auxiliary pole and the cap. -/
abbrev Chc := ℚ × Prm

variable {K : ℝ} {a : CircleWord} {t : ℝ≥0} {Y : Pst → ℝ} {c : Chc} {p : Pst}

/-- The last index. -/
abbrev lst (a : CircleWord) : ℕ := a.data.length - 1

/-- The pasts for which the choice is good. -/
def SS (a : CircleWord) (t : ℝ≥0) (Y : Pst → ℝ) (c : Chc) : Set Pst :=
  {p | p ∈ Clr a t ∧ gp t p 0 < c.1 ∧ (c.1 : ℝ) < gp t p (lst a) ∧ (∀ i < a.data.length, gp t p i ≠ c.1) ∧ (gp t p 0 ≤ Y p ∧ Y p ≤ gp t p (lst a)) ∧
    Y p ≠ c.1 ∧ (0 < (c.2.2.1 : ℝ) ∧ 0 < c.2.2.2.1 ∧ |(c.2.1 : ℝ)| < c.2.2.1) ∧
    pos (up c.1) (gp t p (lst a) - c.1) < (c.2.1 : ℝ) - c.2.2.1 * (c.2.2.2.1 + 2) / c.2.2.2.1 ∧
    (c.2.1 : ℝ) + c.2.2.1 * (c.2.2.2.1 + 2) / c.2.2.2.1 < pos (up c.1) (gp t p 0 + 2 * π - c.1)}

theorem meas_pos (u : ℂ) : Measurable (pos u) := by
  unfold pos
  have : Measurable Real.cot := by
    have e : Real.cot = fun x => Real.cos x / Real.sin x := funext fun x => Real.cot_eq_cos_div_sin x
    rw [e]; exact Real.measurable_cos.div Real.measurable_sin
  exact measurable_const.sub (measurable_const.mul (this.comp (measurable_id.div_const 2)))

theorem meas_SS (hY : Measurable Y) (c : Chc) : MeasurableSet (SS a t Y c) := by
  have h0 := meas_gp t 0
  have h1 := meas_gp t (lst a)
  have h2 : MeasurableSet {p : Pst | ∀ i < a.data.length, gp t p i ≠ c.1} := by
    have e : {p : Pst | ∀ i < a.data.length, gp t p i ≠ c.1} = ⋂ i : ℕ, ⋂ _ : i < a.data.length, {p : Pst | gp t p i = c.1}ᶜ := by ext p; simp
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => (measurableSet_eq_fun (meas_gp t i) measurable_const).compl
  refine (meas_clr a t).inter ((measurableSet_lt h0 measurable_const).inter ((measurableSet_lt measurable_const h1).inter (h2.inter
    (((measurableSet_le h0 hY).inter (measurableSet_le hY h1)).inter ((measurableSet_eq_fun hY measurable_const).compl.inter
      ((MeasurableSet.const _).inter ((measurableSet_lt ((meas_pos _).comp (h1.sub_const _)) measurable_const).inter
        (measurableSet_lt measurable_const ((meas_pos _).comp ((h0.add_const _).sub_const _))))))))))

theorem SS_ok (h : p ∈ SS a t Y c) : Ok (c.1 : ℝ) (gp t p 0) (gp t p (lst a)) c.2 := by
  obtain ⟨-, -, -, -, -, -, ⟨h1, h2, h3⟩, h4, h5⟩ := h
  exact ⟨h1, h2, h3, fun x hx => ⟨h4.trans_le hx.1, hx.2.trans_lt h5⟩⟩

/-- Every good cap is a good choice. -/
theorem mem_SS {g : ℚ} {q : Prm} (hC : p ∈ Clr a t) (h1 : gp t p 0 < g) (h2 : (g : ℝ) < gp t p (lst a)) (h3 : ∀ i < a.data.length, gp t p i ≠ g)
    (h4 : gp t p 0 ≤ Y p ∧ Y p ≤ gp t p (lst a)) (h5 : Y p ≠ g) (hq : Ok (g : ℝ) (gp t p 0) (gp t p (lst a)) q) : p ∈ SS a t Y (g, q) := by
  obtain ⟨a1, a2, a3, a4⟩ := hq
  have hR : (0 : ℝ) < q.2.2.1 := Nat.cast_pos.2 a2
  have h0 : 0 ≤ (q.2.1 : ℝ) * (q.2.2.1 + 2) / q.2.2.1 := by positivity
  exact ⟨hC, h1, h2, h3, h4, h5, ⟨a1, a2, a3⟩, (a4 ⟨le_rfl, by linarith⟩).1, (a4 ⟨by linarith, le_rfl⟩).2⟩

/-- The word with one mark at the pole. -/
def pw (K : ℝ) (t : ℝ≥0) (Y : Pst → ℝ) (p : Pst) : CircleWord := pW K (p.1 t) (Y p)

theorem meas_pw (hY : Measurable Y) : Measurable (pw K t Y) := by
  have h1 := meas_drv t
  exact (RMk.measurable_one (K - 6)).comp (h1.prodMk (h1.add hY))

/-- The correction for one choice. -/
def corr (K : ℝ) (a : CircleWord) (t : ℝ≥0) (Y : Pst → ℝ) (c : Chc) (p : Pst) : DiskField :=
  if p ∈ SS a t Y c then regular dWin (dlt K c.1 (bw a t p) (pw K t Y p) c.2) else 0

theorem gap_two_pi (hn : a.data ≠ []) (h : p ∈ SS a t Y c) : (c.1 : ℝ) ∈ Ioo 0 (2 * π) := by
  have hpos := List.length_pos_of_ne_nil hn
  exact ⟨(h.1 0 hpos).1.trans h.2.1, h.2.2.1.trans (h.1 (lst a) (by unfold lst; omega)).2⟩

theorem meas_w : Measurable fun b : CircleWord => b.w :=
  measurable_fst.comp (comap_measurable (fun a : CircleWord => (a.w, a.data)))

theorem meas_harm {b : Pst → CircleWord} (hb : Measurable b) (K : ℝ) : Measurable fun x : Pst × ℂ => (b x.1).harmonic K 0 x.2 := by
  have h : Measurable fun x : Pst × ℂ => (b x.1, x.2) := (hb.comp measurable_fst).prodMk measurable_snd
  exact (N21_1Pair.measurable_wordHarmonic K 0).comp h

theorem meas_dh (u : ℂ) : Measurable (dh u) := by
  have h1 : Measurable fun z : ℂ => u - z * star u := by fun_prop
  have h2 : Measurable fun z : ℂ => 1 - z := by fun_prop
  exact h1.div h2

theorem meas_dlt' {b b' : Pst → CircleWord} (hb : Measurable b) (hb' : Measurable b') (g : ℝ) (q : Prm) (hq : Measurable (psi q)) :
    Measurable fun x : Pst × ℂ => dlt K g (b x.1) (b' x.1) q x.2 := by
  have h1 := meas_harm hb K
  have h2 := meas_harm hb' K
  have h0 : Measurable fun x : Pst × ℂ => (b x.1).w := meas_w.comp (hb.comp measurable_fst)
  have hw : Measurable fun x : Pst × ℂ => -((b x.1).w + g) := (h0.add_const _).neg
  have h4 : Measurable fun x : Pst × ℂ => cis (-((b x.1).w + g)) * x.2 := (N22_1Fin.continuous_cis.measurable.comp hw).mul measurable_snd
  have h5 : Measurable fun x : Pst × ℂ => psi q (dh (up g) (cis (-((b x.1).w + g)) * x.2)) := hq.comp ((meas_dh _).comp h4)
  exact (measurable_const.sub h5).mul (h1.sub h2)

theorem meas_dlt (hY : Measurable Y) (c : Chc) (hq : Measurable (psi c.2)) :
    Measurable fun x : Pst × ℂ => dlt K c.1 (bw a t x.1) (pw K t Y x.1) c.2 x.2 :=
  meas_dlt' (meas_bw a t) (meas_pw hY) c.1 c.2 hq

theorem corr_apply (hn : a.data ≠ []) (c : Chc) (φ : LQGMetric.TestOn dWin) (p : Pst) :
    corr K a t Y c p φ = if p ∈ SS a t Y c then ∫ z, dlt K c.1 (bw a t p) (pw K t Y p) c.2 z * φ z else 0 := by
  unfold corr
  split_ifs with h
  · refine N25_2.regular_apply (ContinuousOn.locallyIntegrableOn ?_ dWin.isOpen.measurableSet) φ
    rw [N33_1Fin.points_dWin]; exact dlt_cont (gap_two_pi hn h) (SS_ok h)
  · rfl

theorem meas_corr (hY : Measurable Y) (hn : a.data ≠ []) (c : Chc) : Measurable (corr K a t Y c) := by
  by_cases hs : (SS a t Y c).Nonempty
  swap
  · have e : corr K a t Y c = fun _ => 0 := funext fun p => ite_eq_right fun h => hs ⟨p, h⟩
    rw [e]; exact measurable_const
  obtain ⟨p₀, h₀⟩ := hs
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  rw [funext (corr_apply hn c φ)]
  exact Measurable.ite (meas_SS hY c) ((meas_dlt hY c (psi_smooth (SS_ok h₀)).continuous.measurable).mul
    (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable measurable_const

/-- **The comparison field in the half-plane of the cut** for the choice `ch`. -/
def HH (K : ℝ) (a : CircleWord) (t : ℝ≥0) (Y : Pst → ℝ) (ch : Pst → Chc) (x : Pst × DiskPair) : HField :=
  hFm K (nfm K (x.2.2 - corr K a t Y (ch x.1) x.1, 2 * π - (x.1.1 t + Y x.1)), vY (Y x.1))

theorem meas_HH (hY : Measurable Y) (hn : a.data ≠ []) {ch : Pst → Chc} (hc : Measurable ch) : Measurable (HH K a t Y ch) := by
  have h1 : Measurable fun x : Pst × DiskPair => corr K a t Y (ch x.1) x.1 := by
    have h2 : Measurable fun x : Chc × Pst => corr K a t Y x.1 x.2 := measurable_from_prod_countable_right fun c => meas_corr hY hn c
    exact h2.comp ((hc.comp measurable_fst).prodMk measurable_fst)
  have h3 : Measurable fun x : Pst × DiskPair => x.2.2 - corr K a t Y (ch x.1) x.1 := N21_1RestartCore.measurable_sub_fld.comp (measurable_snd.snd.prodMk h1)
  have h4 : Measurable fun x : Pst × DiskPair => 2 * π - (x.1.1 t + Y x.1) :=
    measurable_const.sub (((meas_drv t).comp measurable_fst).add (hY.comp measurable_fst))
  have h5 : Measurable fun x : Pst × DiskPair => vY (Y x.1) :=
    N22_1Fin.continuous_cis.measurable.comp ((measurable_const.sub (hY.comp measurable_fst)).div_const 2)
  exact (meas_hFm K).comp (((meas_nfm K).comp (h3.prodMk h4)).prodMk h5)

theorem HH_eq {ch : Pst → Chc} (hY : Y p ∈ Ioo 0 (2 * π)) (x : DiskPair) :
    HH K a t Y ch (p, x) = Uq K (vY (Y p)) (2 * π - (p.1 t + Y p)) (x.2 - corr K a t Y (ch p) p) := by
  unfold HH hFm nfm Uq nf
  rw [N49_1Fin.sn_eq (vY_mem hY).1]

end IGBlueprint.Lib.N61_3Fin
