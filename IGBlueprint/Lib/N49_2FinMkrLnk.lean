import IGBlueprint.Lib.N49_2FinCut
import IGBlueprint.Lib.N49_1FinMlk
import IGBlueprint.Lib.N36_2FinTarDet

/-!
# Node 49.2, change of the target: the driver and the mark of the root

`Oth u v r r'`: each domain of the path to `u` which contains `v` is a domain of the path to `v`. `oth_of_split`: this follows from the
agreement of the two branches up to the split of `u` and `v` (the last clause of 35.3); no filling curve is used. `drvR`, `markR`: the driver
and the mark of the branch to `v` are the images of those of the branch to `u` (the argument of `N49_1FinLnk` and `N49_1FinMlk`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N36_2Fin (Past Sv Cell exists_cell exists_link avail exists_scale)
open IGBlueprint.Lib.GapPath (antitoneOn_cot_half')
open IGBlueprint.Lib.N49_1Fin (Ur Cr past_branch sv_cr isClosed_cr mem_chalf Old rho bet pv cz ang mm Mb Wn toHalf_cz toHalf_Mb Ur_inj dom_maps drv_eq mm_start mm_add rho_zero bet_zero rr cl_eq Clock ac_const ac_mm zero_of_ac mark_deriv mm_gap')

variable {s : Side} {u v : ℂ} {r r' : Radial} {W : Angle} {T : ℝ≥0} {y : ℝ → ℂ}

/-- Each domain of the path to `u` which contains `v` is a domain of the path to `v`. -/
def Oth (u v : ℂ) (r r' : Radial) : Prop := ∀ t, pt v ∈ Ur u r t → ∃ t', Ur v r' t' = Ur u r t

/-- **The domains of two branches which agree up to the split.** -/
theorem oth_of_split (hr : Whole r) (hu : u ∈ H) (hr' : Whole r') (hv : v ∈ H)
    (h : agreeToSplit half (pt u) (pt v) (r.path.map (diskToHalf u)) (r'.path.map (diskToHalf v))) : Oth u v r r' := by
  intro t hm
  obtain ⟨σ, σ', L⟩ := exists_link h
  obtain ⟨ρ, hρ, e⟩ := (past_branch hr hu).1 t
  have hc := (sv_cr hr hu t).1
  have h1 : ρ ≤ σ := L.le ρ hρ (avail hρ (e ▸ hc) hm)
  obtain ⟨x, hx, rfl⟩ := exists_scale hρ.1 h1
  have h2 : Past (r'.path.map (diskToHalf v)) (σ' * x) = Cr u r t := (L.past hx).symm.trans e
  have h3 : pt v ∉ Cr u r t := (hc.sub hm).2
  obtain ⟨t', ht'⟩ := (past_branch hr' hv).2 (σ' * x) (unitInterval.mul_mem L.s' hx) (by rw [h2]; exact h3)
  refine ⟨t', ?_⟩
  rw [← (sv_cr hr' hv t').2.1, ← ht', h2]
  exact hc.eq_of (isClosed_cr hr hu t) (mem_chalf hv) h3 (subset_closure hm)

theorem oth_self : Oth u u r r := fun t _ => ⟨t, rfl⟩

/-- **The driver of the branch to `v` is the new driver.** -/
theorem drvR (hu : u ∈ H) (hr' : Whole r') (hv : v ∈ H) (O : Oth u v r r') (hs : r.W 0 = 2 * u.arg) (hs' : r'.W 0 = 2 * v.arg)
    (h : Old r.W T (cz u v) y) {t : ℝ≥0} (htT : t ≤ T) :
    Ur v r' (rho r.W T y t).toNNReal = Ur u r t ∧ r'.dom (rho r.W T y t).toNNReal = Mb (ang u v) (cz u v) '' r.dom t ∧
      r'.W (rho r.W T y t).toNNReal = mm (bet r.W T y (ang u v) t) (y t) (r.W t) := by
  have key : ∀ s : ℝ≥0, s ≤ T → Ur v r' (rho r.W T y s).toNNReal = Ur u r s ∧
      radialDomain (Wn r.W T y (ang u v)) (rho r.W T y s).toNNReal = radialDomain r'.W (rho r.W T y s).toNNReal := by
    intro s hs
    have hm : pt v ∈ Ur u r s := ⟨_, ⟨_, ⟨y, N21_3.diskSol_restrict h.sol hs⟩, rfl⟩, toHalf_cz hu hv⟩
    obtain ⟨t', ht'⟩ := O s hm
    have h1 : diskToHalf v '' (pt '' radialDomain (Wn r.W T y (ang u v)) (rho r.W T y s).toNNReal) = Ur u r s := by
      rw [h.dom_new hs, image_image, image_image]
      unfold Ur
      rw [image_image]
      refine image_congr fun z hz => ?_
      exact toHalf_Mb hu hv (mem_ball_zero_iff.1 (RadSew.radialDomain_subset_D hz))
    have h2 := Ur_inj hv (h1.trans ht'.symm)
    obtain ⟨h3, -⟩ := dom_maps h.Wn_cont hr'.cont h2
    rw [← h3] at h2 ht'
    exact ⟨ht', h2⟩
  have hsI : (t:ℝ) ∈ Icc (0:ℝ) T := ⟨t.coe_nonneg, by exact_mod_cast htT⟩
  refine ⟨(key t htT).1, (key t htT).2.symm.trans (h.dom_new htT), ?_⟩
  have h5 : Wn r.W T y (ang u v) 0 = r'.W 0 := by
    have := h.Wn_rho (b₀ := ang u v) (s := 0) ⟨le_rfl, T.coe_nonneg⟩
    rw [rho_zero, bet_zero, Real.toNNReal_zero, h.sol.1, hs, mm_start hu hv] at this
    rw [this, hs']
  have h6 := drv_eq (T := (rho r.W T y t).toNNReal) h.Wn_cont hr'.cont h5 (fun t ht => ?_) le_rfl
  · rw [← h6, h.Wn_rho hsI, Real.toNNReal_coe]
  · have ht' : (t:ℝ) ∈ Icc 0 (rho r.W T y _) := ⟨t.coe_nonneg, by
      have := NNReal.coe_le_coe.2 ht; rwa [Real.coe_toNNReal _ (h.rho_nonneg hsI.1)] at this⟩
    have h7 := h.th_mem ht'
    have h8 := (key ⟨_, h7.1⟩ (by exact_mod_cast h7.2.trans hsI.2)).2
    have e : (rho r.W T y (N49_1Fin.th r.W T y t)).toNNReal = t := by rw [h.rho_th, Real.toNNReal_coe]
    have h9 : radialDomain (Wn r.W T y (ang u v)) (rho r.W T y (N49_1Fin.th r.W T y t)).toNNReal =
      radialDomain r'.W (rho r.W T y (N49_1Fin.th r.W T y t)).toNNReal := h8
    rwa [e] at h9

/-! ### The mark of the root -/

/-- The gap density of a branch. -/
def ctR (s : Side) (r : Radial) (x : ℝ) : ℝ := Real.cot (gq (ix s) r x.toNNReal / 2)

/-- The angle at which the mark starts. -/
def st (s : Side) (v : ℂ) : ℝ := 2 * v.arg + s.select (2*π) 0

theorem mm_st (hu : u ∈ H) (hv : v ∈ H) (s : Side) : mm (ang u v) (cz u v) (st s u) = st s v := by
  cases s
  · show mm _ _ (2 * u.arg + 2 * π) = 2 * v.arg + 2 * π; rw [mm_add, mm_start hu hv]
  · show mm _ _ (2 * u.arg + 0) = 2 * v.arg + 0; rw [add_zero, add_zero, mm_start hu hv]

theorem FineR.int (F : FineR s v r) (t : ℝ≥0) : IntervalIntegrable (ctR s r) volume 0 t :=
  GapContraction.intervalIntegrable_cot ((F.cV _).sub F.cW) (F.free t)

theorem FineR.mark' (F : FineR s v r) {x : ℝ} (hx : 0 ≤ x) : r.V (ix s) x.toNNReal = st s v + ∫ z in (0:ℝ)..x, ctR s r z := by
  rw [F.mark]; unfold cotInt ctR st; rw [Real.coe_toNNReal x hx]

/-- **The mark of the branch to `v` is the image of the mark of the branch to `u`.** -/
theorem markR (hu : u ∈ H) (hr' : Whole r') (hv : v ∈ H) (O : Oth u v r r') (F : FineR s u r) (F' : FineR s v r')
    (h : Old r.W T (cz u v) y) {t : ℝ≥0} (hsT : t ≤ T) :
    r'.V (ix s) (rho r.W T y t).toNNReal = mm (bet r.W T y (ang u v) t) (y t) (r.V (ix s) t) := by
  have hsT' : (t:ℝ) ≤ T := by exact_mod_cast hsT
  set ρ := rho r.W T y
  set k := fun x => rr (pv r.W T y x)
  have K : Clock ρ k := h.clock
  set F1 : ℝ → ℝ := fun x => mm (bet r.W T y (ang u v) x) (y x) (r.V (ix s) x.toNNReal)
  set F2 : ℝ → ℝ := fun x => r'.V (ix s) (ρ x).toNNReal
  have hu1 : uIcc 0 (t:ℝ) = Icc 0 (t:ℝ) := uIcc_of_le t.coe_nonneg
  have i1 := F.int t
  have i2 : IntervalIntegrable (ctR s r') volume 0 (ρ t) := by
    have := F'.int (ρ t).toNNReal
    rwa [Real.coe_toNNReal _ (K.nonneg t.coe_nonneg)] at this
  have i3 := (K.prim t.coe_nonneg).1 i2
  -- the two primitives
  have p1 : EqOn (fun x => st s u + ∫ z in (0:ℝ)..x, ctR s r z) (fun x => r.V (ix s) x.toNNReal) (Icc 0 t) := fun x hx => (F.mark' hx.1).symm
  have p2 : EqOn (fun x => st s v + ∫ z in (0:ℝ)..x, k z * ctR s r' (ρ z)) F2 (Icc 0 t) := fun x hx => by
    show _ = r'.V (ix s) (ρ x).toNNReal
    rw [F'.mark' (K.nonneg hx.1), (K.prim hx.1).2]
  have a1 : AbsolutelyContinuousOnInterval (fun x : ℝ => r.V (ix s) x.toNNReal) 0 t :=
    ((ac_const (st s u) t).add (i1.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr (by rw [hu1]; exact p1)
  have a2 : AbsolutelyContinuousOnInterval F2 0 t :=
    ((ac_const (st s v) t).add (i3.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)).congr (by rw [hu1]; exact p2)
  obtain ⟨m, hm, hb⟩ := diskSol_bound h.sol h.sol
  have a3 : AbsolutelyContinuousOnInterval F1 0 t := ac_mm (h.ac_bet t) (h.ac_y t.coe_nonneg hsT') a1 hm fun x hx => by
    rw [hu1] at hx; exact (hb x ⟨hx.1, hx.2.trans hsT'⟩).1
  have hD := a3.sub a2
  have h00 : F1 0 - F2 0 = 0 := by
    show mm (bet r.W T y (ang u v) 0) (y 0) (r.V (ix s) (0:ℝ).toNNReal) - r'.V (ix s) (ρ 0).toNNReal = 0
    rw [bet_zero, h.sol.1, K.zero, F.mark' le_rfl, F'.mark' le_rfl, intervalIntegral.integral_same, intervalIntegral.integral_same, add_zero,
      add_zero, mm_st hu hv, sub_self]
  have hne : ∀ᵐ x ∂volume.restrict (Icc 0 (t:ℝ)), x ∈ Ioo 0 (t:ℝ) := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact ae_restrict_mem measurableSet_Ioo
  have d1 : ∀ᵐ x ∂volume.restrict (Icc 0 (t:ℝ)), HasDerivAt (fun x => ∫ z in (0:ℝ)..x, ctR s r z) (ctR s r x) x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [i1.ae_hasDerivAt_integral] with x h5 hx
    exact h5 (by rwa [hu1]) 0 (by simp)
  have d2 : ∀ᵐ x ∂volume.restrict (Icc 0 (t:ℝ)), HasDerivAt (fun x => ∫ z in (0:ℝ)..x, k z * ctR s r' (ρ z)) (k x * ctR s r' (ρ x)) x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [i3.ae_hasDerivAt_integral] with x h5 hx
    exact h5 (by rwa [hu1]) 0 (by simp)
  have g2 : ∀ᵐ x ∂volume.restrict (Icc 0 (t:ℝ)), gq (ix s) r' (ρ x).toNNReal ∈ Ioo 0 (2*π) := by
    have := (F'.free (ρ t).toNNReal).1
    rw [Real.coe_toNNReal _ (K.nonneg t.coe_nonneg)] at this
    exact K.null (P := fun x => gq (ix s) r' x.toNNReal ∈ Ioo 0 (2*π)) this
  have key := zero_of_ac (d := fun x => k x * Real.cot ((F1 x - mm (bet r.W T y (ang u v) x) (y x) (r.W x.toNNReal)) / 2) - k x * ctR s r' (ρ x))
    t.coe_nonneg hD h00 (by
    filter_upwards [hne, d1, d2, (F.free t).1, g2] with x hx e1 e2 e3 e4
    have hxI : x ∈ Icc 0 (t:ℝ) := Ioo_subset_Icc_self hx
    have hxT : x ∈ Icc 0 (T:ℝ) := ⟨hxI.1, hxI.2.trans hsT'⟩
    have hpv : pv r.W T y x = y x * cis (-r.W x.toNNReal) := by unfold pv; rw [cl_eq hxT]
    have n1 : Icc (0:ℝ) t ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have n2 : Icc (0:ℝ) T ∈ 𝓝 x := Icc_mem_nhds hx.1 (hx.2.trans_le hsT')
    have f1 : HasDerivAt (fun x : ℝ => r.V (ix s) x.toNNReal) (ctR s r x) x :=
      (e1.const_add (st s u)).congr_of_eventuallyEq (eventually_of_mem n1 fun z hz => (p1 hz).symm)
    have f2 : HasDerivAt F2 (k x * ctR s r' (ρ x)) x :=
      (e2.const_add (st s v)).congr_of_eventuallyEq (eventually_of_mem n1 fun z hz => (p2 hz).symm)
    have f3 := mark_deriv (S := univ) (s := x) (w := r.W x.toNNReal) (y := y) (b := bet r.W T y (ang u v)) (V := fun x : ℝ => r.V (ix s) x.toNNReal)
      uniqueDiffWithinAt_univ f1.hasDerivWithinAt (by rw [← hpv]; exact ((h.y_deriv hxT).hasDerivAt n2).hasDerivWithinAt)
      (by rw [← hpv]; exact (h.bet_deriv x).hasDerivWithinAt) (h.y_lt hxT) e3
    rw [← hpv] at f3
    refine ⟨(f3.hasDerivAt univ_mem).sub f2, ?_⟩
    have w1 : r'.W (ρ x).toNNReal = mm (bet r.W T y (ang u v) x) (y x) (r.W x.toNNReal) := by
      have := (drvR hu hr' hv O F.start F'.start h (t := ⟨x, hxT.1⟩) (by exact_mod_cast hxT.2)).2.2
      have e : (⟨x, hxT.1⟩ : ℝ≥0) = x.toNNReal := (Real.toNNReal_of_nonneg hxT.1).symm
      rw [e, Real.coe_toNNReal _ hxT.1] at this
      exact this
    have g1 := (mm_gap' (h.y_lt hxT) (bet r.W T y (ang u v) x)).2 e3
    set w := mm (bet r.W T y (ang u v) x) (y x) (r.W x.toNNReal)
    have g3 : F2 x - w ∈ Ioo 0 (2*π) := by rw [← w1]; exact e4
    have g4 : ctR s r' (ρ x) = Real.cot ((F2 x - w) / 2) := by rw [← w1]; rfl
    show (k x * Real.cot ((F1 x - w) / 2) - k x * ctR s r' (ρ x)) * (F1 x - F2 x) ≤ 0
    rw [g4, ← mul_sub, mul_assoc]
    refine mul_nonpos_of_nonneg_of_nonpos (K.pos x).le ?_
    rcases le_total (F1 x) (F2 x) with h7 | h7
    · have := antitoneOn_cot_half' g1 g3 (show F1 x - w ≤ F2 x - w by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 this) (by linarith)
    · have := antitoneOn_cot_half' g3 g1 (show F2 x - w ≤ F1 x - w by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 this) (by linarith))
  have h9 : F1 t - F2 t = 0 := key
  have h10 : F1 t = mm (bet r.W T y (ang u v) t) (y t) (r.V (ix s) t) := by
    show mm _ _ (r.V (ix s) (t:ℝ).toNNReal) = _; rw [Real.toNNReal_coe]
  rw [← h10]; exact (sub_eq_zero.1 h9).symm

end IGBlueprint.Lib.N49_2Fin
