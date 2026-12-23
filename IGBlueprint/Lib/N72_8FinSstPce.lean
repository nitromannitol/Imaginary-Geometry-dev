import IGBlueprint.Lib.N72_8FinSstDefs
import IGBlueprint.Lib.N72_7FinAbtAsm

/-!
# Node 72.8, `StartStage`: the walk is at the point of the diameter

`piece_at`: a piece of a simple chord `X`, which goes with the chart `f` of `Near` to a piece of the left bank through the start of the lap, is at the point `s` of the diameter at the time
of the start of the lap. The chart need not be injective on the diameter, so this uses the access path of the bank (`Abt.way`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N72_8Fin.Sst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (coverStep coverStep_im coverInv_step)
open IGBlueprint.Lib.N47_2FinLaw (vl path01_of pt_vl)
open IGBlueprint.Lib.N72_3Fin (Fit T Good banks shape)
open IGBlueprint.Lib.N72_3Fin.Lap (dn em)
open IGBlueprint.Lib.N72_5Fin (WalkTests mE)
open IGBlueprint.Lib.N72_6Fin (plate_ne)
open IGBlueprint.Lib.N72_7Fin IGBlueprint.Lib.N72_7Fin.Abt
open IGBlueprint.Lib.N72_7Fin.Abf (mu)
open QuantumZipper (Hbar)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision} {v : ℝ≥0} {y ρ : ℝ} {f : SphereMap}

/-- **The chart in the cover of the disc**: the point `s` goes to the lift of the tip. -/
theorem chart_step (hG : Good p x.1) (hd : d.record p x) (hv : v < T p x.1) (hN : Near p x v y ρ f) {s : ℝ} (e1 : f (realPt s) = d.lap.start)
    (e2 : (x.1.rest v).tip (T p x.1 - v) = Complex.exp (Complex.I * ((y : ℂ) + ρ * mE (realPt s)))) :
    ∃ y' : ℝ, Near p x v y' ρ f ∧ coverStep x.1.W v (T p x.1) (x.1.W (T p x.1)) = yy y' ρ s ∧
      ∀ z : ℂ, 0 ≤ z.im → radialCoverInv x.1.W v (yy y' ρ z) ∈ H ∧ f (pt z) = pt (-(radialCoverInv x.1.W v (yy y' ρ z))⁻¹) := by
  have hA := hG.sound.gen
  set θ := x.1.W with hθ
  set τ := T p x.1 with hτ
  have hv' : v ≤ τ := le_of_lt hv
  set ξ := coverStep θ v τ (θ τ) with hξ
  have e3 : Complex.exp (Complex.I * ξ) = Complex.exp (Complex.I * ((y : ℝ) + (ρ : ℝ) * mu s)) := by
    have h4 : (x.1.rest v).tip (τ - v) = Complex.exp (Complex.I * ξ) := by
      rw [hξ, ← N23_1Fin.tip_step (W := θ) v τ hv']
      exact (N23_1.radialCoverTip_exp (RadSew.continuous_shiftW hA.cont _) (hA.gen _ _)).symm
    rw [← h4]; exact e2
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 e3
  have e4 : ξ = yy (y + 2 * π * m) ρ s := by
    refine mul_left_cancel₀ Complex.I_ne_zero (hm.trans ?_)
    unfold yy; push_cast; ring
  have hN' : Near p x v (y + 2 * π * m) ρ f := near_turn hN m
  refine ⟨_, hN', e4, chart_id hA hN' (s := (s : ℂ)) (by simp) ?_⟩
  have h5 : f (pt (s : ℂ)) = d.embed (pt ((0:ℝ) : ℂ)) := e1.trans (lap_start hd).1
  rw [h5, Fnr.emb_pt hG hd (by rw [Complex.ofReal_im]), ← e4, hξ, ← coverInv_step hA hv' (by rw [Complex.ofReal_im])]
  unfold N72_3Fin.Lap.em; rw [Complex.ofReal_zero, mul_zero, add_zero]

/-- **The walk is at `s` at the start of the lap.** -/
theorem piece_at (hG : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) (hv : v < T p x.1) (h0 : realPt 0 ∈ closure ((d.walls .left).trace ∩ half))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hte : (banks p x .left).run t = d.lap.start) (hN : Near p x v y ρ f) {s : ℝ} (e1 : f (realPt s) = d.lap.start)
    (e2 : (x.1.rest v).tip (T p x.1 - v) = Complex.exp (Complex.I * ((y : ℂ) + ρ * mE (realPt s))))
    {R : Curve} (hR : R.Simple) (hR' : halfChord R) {l r q w : ℝ} (hl : l ∈ Ioo 0 t) (hr : r ∈ Ioo t 1) (hq : 0 ≤ q) (hqw : q < w) (hw : w ≤ 1)
    (e : (R.part q w).map f = (banks p x .left).part l r) :
    ∃ κ : ℝ → ℝ, ContinuousOn κ (Icc q w) ∧ MonotoneOn κ (Icc q w) ∧ MapsTo κ (Icc q w) (Icc l r) ∧ (∀ o ∈ Icc q w, (banks p x .left).run (κ o) = f (R.run o)) ∧ ∃ u ∈ Ioo q w, κ u = t ∧ R.run u = realPt s := by
  obtain ⟨ω, w1, w2, w3, w4, w5, w6⟩ := way hG hp hs hd hv.le h0 ht hte
  obtain ⟨y', hN', e4, hf⟩ := chart_step hG hd.rcd hv hN e1 e2
  have hρ : 0 < ρ := hN.pos
  have h := cov (v := v) hG.sound.gen
  set F := radialCoverInv x.1.W v with hF
  set B := banks p x .left with hBd
  have hB : B.Simple := (N72_8Fin.bank_half hs .left).1
  have hfc : ContinuousOn f (closure half) := hN.chart.1.2
  rw [e4] at w5
  obtain ⟨hW, z0, -, -⟩ := path01_of hR hR'
  have hRs : (R.part q w).trace ⊆ closure half := fun x hx => by
    rw [N15_1.trace_part R hq hqw.le hw] at hx
    exact hR'.2.2 (image_mono (Icc_subset_Icc hq hw) hx)
  have hl0 : 0 < l := hl.1
  have hr1 : r < 1 := hr.2
  obtain ⟨-, κ, k1, k2, k3, k4, k5⟩ := N72_6Fin.Car.exists_clock hR hB hq hqw.le hw hl0.le (hl.2.trans hr.1) hr1.le (hfc.mono hRs) e
  have hκm : ∀ o ∈ Icc q w, κ o ∈ Icc l r := fun o ho => ⟨k3 ▸ k2 ⟨le_rfl, hqw.le⟩ ho ho.1, k4 ▸ k2 ho ⟨hqw.le, le_rfl⟩ ho.2⟩
  set S := {o ∈ Icc q w | κ o = t} with hSd
  have hSc : IsCompact S := by
    have : S = Icc q w ∩ κ ⁻¹' {t} := rfl
    rw [this]; exact isCompact_Icc.of_isClosed_subset (k1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hSn : S.Nonempty := by
    obtain ⟨o, ho, h1⟩ := intermediate_value_Icc hqw.le k1 (show t ∈ Icc (κ q) (κ w) by rw [k3, k4]; exact ⟨hl.2.le, hr.1.le⟩)
    exact ⟨o, ho, h1⟩
  obtain ⟨u, ⟨hu, hut⟩, hmin⟩ := hSc.exists_isLeast hSn
  have hqu : q < u := lt_of_le_of_ne hu.1 fun h => by rw [← h, k3] at hut; exact hl.2.ne hut
  have huw : u < w := lt_of_le_of_ne hu.2 fun h => by rw [h, k4] at hut; exact hr.1.ne' hut
  have hu01 : u ∈ Ioo (0:ℝ) 1 := ⟨hq.trans_lt hqu, huw.trans_le hw⟩
  have hbef : ∀ o ∈ Ico q u, κ o < t := fun o ho => lt_of_le_of_ne (hut ▸ k2 ⟨ho.1, ho.2.le.trans hu.2⟩ hu ho.2.le) fun h =>
    (hmin ⟨⟨ho.1, ho.2.le.trans hu.2⟩, h⟩).not_gt ho.2
  have hpos : ∀ o ∈ Icc q w, 0 < κ o := fun o ho => hl0.trans_le (hκm o ho).1
  have hZ : ∀ o ∈ Ico (0:ℝ) 1, 0 ≤ (vl R o).im ∧ R.run o = pt (vl R o) := fun o ho => ⟨hW.up o ho, (pt_vl hR hR' ho).symm⟩
  have hqI : ∀ o ∈ Icc q u, o ∈ Ico (0:ℝ) 1 := fun o ho => ⟨hq.trans ho.1, ho.2.trans_lt hu01.2⟩
  have hqW : ∀ o ∈ Icc q u, o ∈ Icc q w := fun o ho => ⟨ho.1, ho.2.trans hu.2⟩
  have hκt : ∀ o ∈ Icc q u, κ o ∈ Ioc 0 t := fun o ho =>
    ⟨hpos o (hqW o ho), by rcases ho.2.eq_or_lt with h | h; exacts [by rw [h, hut], (hbef o ⟨ho.1, h⟩).le]⟩
  have hFe : ∀ o ∈ Icc q u, F (yy y' ρ (vl R o)) = F (ω (κ o)) := fun o ho => by
    have h1 := k5 o (hqW o ho)
    rw [(hZ o (hqI o ho)).2, (hf _ (hZ o (hqI o ho)).1).2, (w3 _ (hκt o ho)).2] at h1
    exact (inv_injective (neg_injective (OnePoint.coe_injective h1))).symm
  have hYe : ∀ o ∈ Icc q u, ω (κ o) ∈ H → yy y' ρ (vl R o) = ω (κ o) := fun o ho hH => by
    by_contra hne
    exact plate_ne h.plate (yy_up hρ (hZ o (hqI o ho)).1) hH hne (hFe o ho)
  have cZ : ContinuousOn (vl R) (Icc q u) := hW.cont.mono hqI
  have cY : ContinuousOn (fun o => yy y' ρ (vl R o)) (Icc q u) := yy_cont.comp cZ fun o ho => (hZ o (hqI o ho)).1
  have c0 : ContinuousOn (fun o => ω (κ o)) (Icc q u) := w1.comp (k1.mono hqW) hκt
  have good : ∀ o ∈ Ico q u, ∃ o' ∈ Ioo o u, ω (κ o') ∈ H := fun o ho => by
    obtain ⟨v, hv, hvH⟩ := w6 (κ o) ⟨hpos o (hqW o ⟨ho.1, ho.2.le⟩), hbef o ho⟩
    obtain ⟨o', ho', h1⟩ := intermediate_value_Ioo ho.2.le (k1.mono fun x hx => ⟨ho.1.trans hx.1, hx.2.trans hu.2⟩) (show v ∈ Ioo (κ o) (κ u) by rw [hut]; exact hv)
    exact ⟨o', ho', by rw [h1]; exact hvH⟩
  have mu' : u ∈ Icc q u := ⟨hqu.le, le_rfl⟩
  have hYu : yy y' ρ (vl R u) = yy y' ρ s := by
    have h1 : {o ∈ Icc q u | yy y' ρ (vl R o) = ω (κ o)} = Icc q u ∩ (fun o => yy y' ρ (vl R o) - ω (κ o)) ⁻¹' {0} := by
      ext o; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, sub_eq_zero]; rfl
    have h2 : IsClosed {o ∈ Icc q u | yy y' ρ (vl R o) = ω (κ o)} := by
      rw [h1]; exact (cY.sub c0).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have h3 : u ∈ closure {o ∈ Icc q u | yy y' ρ (vl R o) = ω (κ o)} := Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨o', ho', hH⟩ := good (max q (u - ε)) ⟨le_max_left _ _, max_lt hqu (by linarith)⟩
      have ho2 : o' ∈ Icc q u := ⟨(le_max_left _ _).trans ho'.1.le, ho'.2.le⟩
      refine ⟨o', ⟨ho2, hYe o' ho2 hH⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_right q (u - ε)).trans_lt ho'.1, ho'.2]
    rw [h2.closure_eq] at h3
    rw [h3.2, hut, w5]
  have hZu : vl R u = s := yy_inj hρ (hZ u (hqI u mu')).1 (by simp) hYu
  exact ⟨κ, k1, k2, hκm, k5, u, ⟨hqu, huw⟩, hut, by rw [(hZ u (hqI u mu')).2, hZu]; rfl⟩

end IGBlueprint.Lib.N72_8Fin.Sst
