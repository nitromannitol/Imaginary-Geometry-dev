import IGBlueprint.Lib.N63_3FinHos
import IGBlueprint.Lib.N63_3FinBArc

/-!
# Node 63.3: the last copy of the completion as a launch

The chart of the last copy is `nmap a a.turns`, the curve is `nrun a a.turns`. `cpy_sid`, `cpy_ctc`, `cpy_beg`: the last copy has the data of `Sid`, `Ctc`,
`Beg` of the arc file. `cpy_whole`: the chart is a chart of the complement of the stem. `cpy_agr`: the completion is the last copy after the last joint.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit LogLift BankClock width_pos nearEnd nearEnd_mem data_valid)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_2Fin (hf ext Hc)

/-! ### The chart -/

section Chart

variable {a : Arrival} (S : Slit a.stem a.z a.x a.port a.seam)
include S

theorem cpy_inc (j : ℕ) : N63_1Fin.Inc (nmap a j) := by
  have hp := fun {z : ℂ} (hz : z ∈ H) => nmap_pt S j hz
  have R := nlyr_rdg S j
  refine ⟨nmap_cont S j, ?_, ?_, R.hol⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hp hz
    exact ⟨_, h2, h1.symm⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    exact congrArg pt (R.inj hz hw (congrArg value he))

/-- The chart of the last copy. -/
theorem nmap_end {z : ℂ} (hz : 0 ≤ z.im) : nmap a a.turns (pt z) = pt (hf a.stem (z + (a.port a.chosen : ℂ))) := by
  unfold nmap
  rw [ite_eq_right (lt_irrefl _)]
  exact S.f_pt (by simpa using hz)

omit S in
theorem oki_end (a : Arrival) (x : ℝ) : Oki a a.turns x := fun h => absurd h (lt_irrefl _)

omit S in
theorem vv_end (x : ℝ) : vv a a.turns x = a.port a.chosen + x := by unfold vv; rw [ite_eq_right (lt_irrefl _)]

omit S in
theorem lft_end (x : ℝ) : lft a a.turns x = 0 := by unfold lft; simp

/-- Beyond a corner the chart is real, and it is beyond the landing point. -/
theorem out_pt (t : Side) {v : ℝ} (hv : t.sign * a.port t < t.sign * v) : ∃ p : ℝ, a.stem.hydroChart (realPt v) = realPt p ∧ t.sign * a.x < t.sign * p := by
  have h1 := (S.out_real (out_not t hv)).2
  refine ⟨(hf a.stem v).re, by rw [S.f_real, h1]; simp [realPt], ?_⟩
  cases t with
  | left => simp only [Side.sign] at hv ⊢; linarith [S.re_out.1 (show v < a.port .left by linarith)]
  | right => simp only [Side.sign] at hv ⊢; linarith [S.re_out.2 (show a.port .right < v by linarith)]

omit S in
/-- The data near a point of the copy. -/
theorem data_near {j : ℕ} {x D : ℝ} (hx : Oki a j x) (hD : ∀ᶠ v in 𝓝 (vv a j x), a.slitData.value v = D) :
    ∀ᶠ z in 𝓝 (a.chosen.sign * x), (a.data j).value z = a.chosen.sign * D + lft a j x * period a.k := by
  have hs := sgn_mul a.chosen
  have h0 : ∀ᶠ y in 𝓝 x, (a.data j).value (a.chosen.sign * y) = a.chosen.sign * D + lft a j x * period a.k := by
    filter_upwards [oki_near hx, (vv_cont hx).tendsto.eventually hD] with y ⟨h1, h2⟩ h3
    rw [data_vv h1, h3, h2]
  have hc : Continuous fun y : ℝ => a.chosen.sign * y := by fun_prop
  have h3 : Tendsto (fun z : ℝ => a.chosen.sign * z) (𝓝 (a.chosen.sign * x)) (𝓝 x) := by
    have := hc.tendsto (a.chosen.sign * x)
    rwa [← mul_assoc, hs, one_mul] at this
  filter_upwards [h3.eventually h0] with z hz
  rwa [← mul_assoc, hs, one_mul] at hz

end Chart

/-! ### The word at a point where the data are constant, and at the start -/

theorem nwrd_mark {a : Arrival} {j : ℕ} (hv : (a.data j).valid) {x D : ℝ} (hx : x ≠ 0) (h : ∀ᶠ z in 𝓝 (a.chosen.sign * x), (a.data j).value z = D) :
    x ∉ (nwrd a j).marks := by
  have key : ∀ y : ℝ, y ≠ 0 → (∀ᶠ z in 𝓝 y, (a.data j).value z = D) → y ∉ (a.word j).marks := fun y hy h => by
    show y ∉ ((a.data j).word a.k 0 0).marks
    rw [N5_2Fin.word_marks hv, add_zero]
    rintro (h1 | h1)
    · exact hy h1
    · exact h1 ((N5_2Fin.limL_eq (nhdsWithin_le_nhds h)).trans (N5_2Fin.limR_eq (nhdsWithin_le_nhds h)).symm)
  unfold nwrd
  cases hc : a.chosen with
  | right =>
    rw [hc] at h
    simp only [Side.sign, one_mul] at h
    exact key x hx h
  | left =>
    rw [hc] at h
    simp only [Side.sign, neg_one_mul] at h
    exact fun h1 => key (-x) (neg_ne_zero.2 hx) h (N15_3.marks_swap h1)

theorem nwrd_zero {a : Arrival} {j : ℕ} (hk : 0 < a.k) (hv : (a.data j).valid) (q : Side) {r D : ℝ} (hr : 0 < r)
    (h : ∀ y, q.sign * y ∈ Ioo 0 r → (a.data j).value (a.chosen.sign * y) = D) : (nwrd a j).cum q 0 = q.sign * a.chosen.sign * D / lam a.k - 1 := by
  unfold nwrd
  cases hc : a.chosen with
  | right =>
    rw [hc] at h
    have e : Side.right.sign = 1 := rfl
    rw [e, mul_one]
    exact N63_1Fin.cum_of (F := ∅) hk hv finite_empty le_rfl hr fun y hy _ => by
      have h1 := h y hy
      rw [e, one_mul] at h1
      rw [add_zero, zero_mul, add_zero, h1]
  | left =>
    rw [hc] at h
    show (a.word j).swap.cum q 0 = _
    rw [N5_4.cum_swap]
    have e : q.opp.sign = -q.sign := by cases q <;> simp [Side.opp, Side.sign]
    refine (N63_1Fin.cum_of (F := ∅) (A := q.opp.sign * D) hk hv finite_empty le_rfl hr fun y hy _ => ?_).trans ?_
    · have h1 := h (-y) (by rw [e] at hy; rwa [mul_neg, ← neg_mul])
      simp only [Side.sign, neg_one_mul, neg_neg] at h1
      rw [add_zero, zero_mul, add_zero, h1]
    · rw [e]; simp only [Side.sign]; ring

/-! ### The data of the copies in one host -/

section Cop

variable {d : Host} {s : Side} {u : ℂ} {S₀ : Set Sample}

theorem arr_valid (d : Host) (u : ℂ) (s : Side) : (arr d u s).b.valid := N47_2Fin.outerSteps_valid d.K .bare

/-- **A copy is a side of the comparison.** -/
theorem cpy_sid (C : Ctx d) (P : Cpy S₀ s (arr d u s)) {j : ℕ} (hj : j ≤ (arr d u s).turns) :
    Sid (dual d.K) s.opp.θ S₀ d.b.h d.outC (nwrd (arr d u s) j) (nrun (arr d u s) j) (nlyr (arr d u s) j) (nmap (arr d u s) j) :=
  ⟨cpy_inc P.facts.slit j, P.gd j hj, host_rdg (N63_1Fin.dual_flow C.hK).1 C.hc (lyr_rdg (u := u) (s := s) (g := d.g) j P.facts.slit) fun _ hz => nmap_pt P.facts.slit j hz⟩

/-- The weight of the two sides. -/
theorem wgt_val {K : ℝ} (hK : narrow K) (e s : Side) :
    (e.sign * (e.sign * (lam (dual K) - 3 * period (dual K) / 4) - s.sign * (period (dual K) / 4))) / lam (dual K) - 1 =
      if e = s then dual K - 4 else avoid (dual K) := by
  have hk := N63_1Fin.dual_flow hK
  have hl : 0 < lam (dual K) := lam_pos hK
  have hp : period (dual K) = (4 - dual K) * lam (dual K) := N25_6Fin.period_eq hk.1
  rw [hp]
  unfold avoid
  field_simp
  cases e <;> cases s <;> simp [Side.sign] <;> ring

/-- **A genuine contact of the last copy against the wall.** -/
theorem cpy_ctc (C : Ctx d) (P : Cpy S₀ s (arr d u s)) (Q : Skp (arr d u s)) {r x p : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hx : (nrun (arr d u s) (arr d u s).turns).run r = realPt x) (hp : nmap (arr d u s) (arr d u s).turns (realPt x) = realPt p) (h : 0 < x * p) :
    Ctc (nmap (arr d u s) (arr d u s).turns) (nwrd (arr d u s) (arr d u s).turns) (nrun (arr d u s) (arr d u s).turns) s (dual d.K - 4) r x := by
  set a := arr d u s with ha
  have S := P.facts.slit
  have hk := N63_1Fin.dual_flow C.hK
  have hO : Oki a a.turns x := oki_end a x
  have hx0 : x ≠ 0 := fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h
  have hp0 : p ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h
  have hp' := hp
  rw [nmap_vv hO] at hp'
  have hout : vv a a.turns x ∉ Icc (a.port .left) (a.port .right) := fun hin => by
    have h1 := S.inner_mem hin
    rw [hp'] at h1
    have h2 : p = a.x := by exact_mod_cast S.trace_real (w := (p : ℂ)) h1 (by simp)
    rw [h2, S.corner, vv_end] at hp'
    have h3 : a.port a.chosen + x = a.port a.chosen ∨ a.port a.chosen + x = a.port a.chosen.opp := by
      cases hc : a.chosen <;> rw [hc] at hp' <;> simp only [Side.opp] <;> tauto
    rcases h3 with h3 | h3
    · exact hx0 (by linarith)
    · refine Q.far a.turns le_rfl a.chosen.opp ⟨r, ⟨hr.1.le, hr.2.le⟩, hx.trans (congrArg realPt ?_)⟩
      rw [port_far] at h3
      have h4 : a.chosen.opp.sign = -a.chosen.sign := by cases a.chosen <;> simp [Side.opp, Side.sign]
      rw [h4]; linarith
  obtain ⟨t, ht⟩ := out_side hout
  obtain ⟨e, he⟩ : ∃ e : Side, 0 < e.sign * p := by
    rcases lt_or_gt_of_ne hp0 with h1 | h1
    · exact ⟨.left, by simp only [Side.sign]; linarith⟩
    · exact ⟨.right, by simp only [Side.sign]; linarith⟩
  have hex : 0 < e.sign * x := by
    have h1 : (e.sign * x) * (e.sign * p) = x * p := by linear_combination (x * p) * sgn_mul e
    exact pos_of_mul_pos_left (by rw [h1]; exact h) he.le
  have hD := gen_val C.hK s d.g S t e ht hp' he
  have hw := wgt (j := a.turns) (a := a) hk (arr_valid d u s) S e hO hex hD
  have hval : ∀ᶠ y in 𝓝 x, 0 < e.sign * y ∧ (nwrd a a.turns).cum e |y| = if e = s then dual d.K - 4 else avoid (dual d.K) := by
    filter_upwards [hw] with y hy
    refine ⟨hy.1, hy.2.trans ?_⟩
    rw [lft_end, mul_zero, zero_mul, add_zero]
    exact wgt_val C.hK e s
  obtain ⟨X, hX⟩ := (P.gd a.turns le_rfl).2
  have hes : e = s := by
    by_contra hne
    simp only [ite_eq_right hne] at hval
    exact no_avoid hX hr hx hval le_rfl
  subst hes
  simp only [ite_true] at hval
  refine ⟨hr, hx, hex, nwrd_mark (data_valid S (arr_valid d u e) a.turns) hx0 (data_near hO hD), hval.self_of_nhds.2, ?_⟩
  have h5 : ∀ᶠ y in 𝓝 x, t.sign * a.port t < t.sign * vv a a.turns y := (vv_cont hO).tendsto.eventually (out_open a t ht)
  filter_upwards [h5] with y hy
  obtain ⟨p', h6, -⟩ := out_pt S t hy
  exact ⟨p', by rw [nmap_vv (oki_end a y), h6]⟩

/-- **The start of the first copy**, when the stem lands against the wall. -/
theorem cpy_beg (C : Ctx d) (P : Cpy S₀ s (arr d u s)) (hT : ∃ T, LogLift (arr d u s).z (arr d u s).stem T) (h : 0 < (arr d u s).chosen.sign * (arr d u s).x) :
    Beg (nmap (arr d u s) (arr d u s).turns) (nwrd (arr d u s) (arr d u s).turns) s (dual d.K - 4) (zr (arr d u s)) 1 (arr d u s).x := by
  obtain ⟨hc, ht⟩ := P.idx h
  set a := arr d u s with ha
  have S := P.facts.slit
  have hk := N63_1Fin.dual_flow C.hK
  have hl : 0 < lam (dual d.K) := lam_pos C.hK
  have hv := data_valid S (arr_valid d u s) a.turns
  have hs := sgn_mul s
  have hcor : a.stem.hydroChart (realPt (a.port s)) = realPt a.x := (S.corner _).2 (by cases s <;> simp)
  have hdat : ∀ y, (a.data a.turns).value (a.chosen.sign * y) = s.sign * a.slitData.value (a.port s + y) := fun y => by
    rw [data_vv (oki_end a y), lft_end, vv_end, zero_mul, add_zero, hc]
  rw [hc] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nwrd_zero hk.1 hv s one_pos (D := s.sign * (s.sign * (lam (dual d.K) - 3 * period (dual d.K) / 4) - s.sign * (period (dual d.K) / 4))) fun y hy => ?_]
    · have h1 := wgt_val C.hK s s
      rw [ite_eq_left rfl] at h1
      rw [hc, ← h1]
      show _ / lam (dual d.K) - 1 = _
      congr 2
      linear_combination (s.sign * (s.sign * (lam (dual d.K) - 3 * period (dual d.K) / 4) - s.sign * (period (dual d.K) / 4))) * hs
    · have h2 : s.sign * a.port s < s.sign * (a.port s + y) := by rw [mul_add]; linarith [hy.1]
      obtain ⟨p, h3, h4⟩ := out_pt S s h2
      rw [hdat, (gen_val C.hK s d.g S s s h2 h3 (h.trans h4)).self_of_nhds]
  · have hn := nearEnd_mem S
    rw [nwrd_zero hk.1 hv s.opp (r := -nearEnd a) (D := -lam (dual d.K)) (by linarith [hn.2]) fun y hy => ?_]
    · rw [hc]
      show _ / lam (dual d.K) - 1 = _
      have h1 : s.opp.sign * s.sign = -1 := by cases s <;> simp [Side.opp, Side.sign]
      rw [h1, neg_one_mul, neg_neg, div_self hl.ne', sub_self]
    · have h1 : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]
      rw [h1] at hy
      have h2 : a.chosen.sign * (a.port s + y - a.port a.chosen) ∈ Ioo (nearEnd a) 0 := by
        rw [hc, add_sub_cancel_left]; constructor <;> linarith [hy.1, hy.2]
      rw [hdat, ((bnk_val S (j := a.turns) le_rfl).1 h2).self_of_nhds, hc, ht]
      show s.sign * (s.sign * (-lam (dual d.K) - _ - _)) = _
      simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.sub_zero]
      rw [← mul_assoc, hs, one_mul]
  · obtain ⟨T, hT⟩ := hT
    obtain ⟨τ, σ, B⟩ := N62_7Fin.bank_clock S hT s
    set w := s.sign * (a.port s - a.seam) with hw
    have hw0 : 0 < w := by
      have := S.mid
      rw [hw]; cases s <;> simp only [Side.sign] <;> linarith [this.1, this.2]
    have hσ : StrictMonoOn σ (Ioc 0 1) := fun x hx y hy hxy => by
      have h1 : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, x < y → σ x < σ y := fun x hx y hy hxy =>
        lt_of_le_of_ne (B.mono ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy.le) fun e => hxy.ne (B.eq_of S hx hy (by rw [e]))
      obtain ⟨m, m1, m2⟩ := exists_between hxy
      exact (h1 x ⟨hx.1, hxy.trans_le hy.2⟩ m ⟨hx.1.trans m1, m2.trans_le hy.2⟩ m1).trans_le
        (B.mono ⟨(hx.1.trans m1).le, m2.le.trans hy.2⟩ ⟨hy.1.le, hy.2⟩ m2.le)
    have hin : ∀ x ∈ Icc 0 (w / 2), 1 - x / w ∈ Ioc (0 : ℝ) 1 := fun x hx =>
      ⟨by have : x / w < 1 := (div_lt_one hw0).2 (by linarith [hx.2]); linarith, by have := div_nonneg hx.1 hw0.le; linarith⟩
    refine ⟨w / 2, half_pos hw0, fun x => σ (1 - x / w), B.cont.comp (by fun_prop) fun x hx => ⟨(hin x hx).1.le, (hin x hx).2⟩, fun x hx y hy hxy =>
      hσ (hin y hy) (hin x hx) (by have := div_lt_div_of_pos_right hxy hw0; linarith), by simp only [zero_div, sub_zero]; exact B.one, fun x hx => ?_⟩
    have h1 := B.maps ⟨(hin x hx).1.le, (hin x hx).2⟩
    rw [nmap_vv (oki_end a _), vv_end, hc]
    show _ = zr a (σ (1 - x / w))
    unfold zr
    rw [ite_eq_left h1.2, ← B.run _ ⟨(hin x hx).1.le, (hin x hx).2⟩]
    congr 2
    have h2 : a.port s - a.seam = s.sign * w := by rw [hw, ← mul_assoc, hs, one_mul]
    rw [h2]; field_simp; linear_combination h2
  · refine ⟨?_, 1, one_pos, fun x hx => ?_⟩
    · rw [← N7_3Fin.realPt_zero, nmap_vv (oki_end a _), vv_end, hc, add_zero]; exact hcor
    · obtain ⟨p, h3, h4⟩ := out_pt S s (v := a.port s + s.sign * x) (by rw [mul_add, ← mul_assoc, hs, one_mul]; linarith [hx.1])
      exact ⟨p, h4, by rw [nmap_vv (oki_end a _), vv_end, hc]; exact h3⟩

end Cop

/-! ### The complement of the stem -/

/-- **The chart of the last copy is a chart of the complement of the stem.** -/
theorem cpy_whole {a : Arrival} {s : Side} (S : Slit a.stem a.z a.x a.port a.seam) (hc : a.chosen = s) :
    Whole (nmap a a.turns) (zr a) 1 s a.x := by
  have hT := N59_2Fin.isCompact_slit S.trace_sub
  have hcor : ∀ t, a.stem.hydroChart (realPt (a.port t)) = realPt a.x := fun t => (S.corner _).2 (by cases t <;> simp)
  have hre : ∀ y : ℝ, nmap a a.turns (realPt y) = a.stem.hydroChart (realPt (a.port s + y)) := fun y => by rw [nmap_vv (oki_end a _), vv_end, hc]
  refine ⟨fun z hz => ?_, fun K => ?_, fun C hC hCp hCs ⟨v, hv, hvC⟩ => ?_, fun y v h1 h2 => ?_, fun y h1 h2 => ?_⟩
  · rw [nmap_end S hz]; exact OnePoint.coe_ne_infty _
  · obtain ⟨M, hM⟩ := S.bdd
    refine ⟨K + M + ‖(a.port a.chosen : ℂ)‖, fun z hz h => ?_⟩
    have hz' : 0 ≤ z.im := le_of_lt hz
    have h1 : localCoord (nmap a a.turns) z = hf a.stem (z + (a.port a.chosen : ℂ)) := by show value (nmap a a.turns (pt z)) = _; rw [nmap_end S hz']; rfl
    rw [h1] at h
    have h2 := hM (z + (a.port a.chosen : ℂ)) (show 0 ≤ (z + (a.port a.chosen : ℂ)).im by simpa using hz')
    have h3 : z = hf a.stem (z + (a.port a.chosen : ℂ)) - (hf a.stem (z + (a.port a.chosen : ℂ)) - (z + (a.port a.chosen : ℂ))) - (a.port a.chosen : ℂ) := by ring
    calc ‖z‖ = _ := by rw [h3]
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith [norm_sub_le (hf a.stem (z + (a.port a.chosen : ℂ))) (hf a.stem (z + (a.port a.chosen : ℂ)) - (z + (a.port a.chosen : ℂ)))]
  · -- the connected set meets a small half-disk at a genuine point
    have hvx : v ≠ a.x := fun e => by rw [e] at hv; exact lt_irrefl _ hv
    obtain ⟨o, hext⟩ : ∃ o, ext a.stem = connectedComponentIn (H \ a.stem.finiteTrace) o := by
      obtain ⟨R, hR⟩ := hT.isBounded.subset_ball (0 : ℂ)
      have h1 := InteractingSLE.H_diff_fillH (A := a.stem.finiteTrace) (R := max R 1) (by positivity)
        (by rw [hT.isClosed.closure_eq]; exact hR.trans (ball_subset_ball (le_max_left _ _)))
      rw [hT.isClosed.closure_eq] at h1
      exact ⟨_, h1⟩
    have hvT : (v : ℂ) ∉ a.stem.finiteTrace := fun h => hvx (by exact_mod_cast S.trace_real h (by simp))
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hT.isClosed.isOpen_compl _ hvT
    set B := ball (v : ℂ) ρ ∩ H with hB
    have hBp : IsPreconnected B := ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hBs : B ⊆ H \ a.stem.finiteTrace := fun w hw => ⟨hw.2, hball hw.1⟩
    have hCs' : C ⊆ H \ a.stem.finiteTrace := fun w hw => ⟨hC hw, fun ⟨r, hr, e⟩ => hCs w hw r hr (by
      show pt w = zr a r
      unfold zr; rw [ite_eq_left hr.2]; exact e.symm)⟩
    obtain ⟨w₁, w1, w2⟩ := mem_closure_iff_nhds.1 (S.real_closure hvx) _ (ball_mem_nhds _ hρ)
    obtain ⟨w₂, w3, w4⟩ := mem_closure_iff_nhds.1 hvC _ (ball_mem_nhds _ hρ)
    have hw₁ : w₁ ∈ B := ⟨w1, (S.ext_sub_H w2).1⟩
    have hsub : B ∪ C ⊆ ext a.stem := by
      have hu : IsPreconnected (B ∪ C) := hBp.union w₂ ⟨w3, hC w4⟩ w4 hCp
      have h5 := hu.subset_connectedComponentIn (Or.inl hw₁) (union_subset hBs hCs')
      rw [hext] at w2 ⊢
      rwa [connectedComponentIn_eq w2]
    intro w hw
    obtain ⟨z, hz, e⟩ := S.bij.surjOn (hsub (Or.inr hw))
    refine ⟨z - (a.port a.chosen : ℂ), by show 0 < (z - (a.port a.chosen : ℂ)).im; simpa using (show 0 < z.im from hz), ?_⟩
    show value (nmap a a.turns (pt _)) = _
    rw [nmap_end S (by simpa using (show 0 < z.im from hz).le), sub_add_cancel, e]; rfl
  · rw [hre] at h1
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with h3 | h3
    · have h4 : y = 0 := (mul_eq_zero.1 h3).resolve_left (sign_ne s)
      rw [h4, add_zero, hcor] at h1
      have : a.x = v := Complex.ofReal_injective (OnePoint.coe_injective h1)
      rw [this] at h2; exact lt_irrefl _ h2
    · cases s with
      | left =>
        simp only [Side.sign] at h2 h3
        have := slit_le S (v := a.port .left + y) (v' := a.port .left) (by linarith) h1 (hcor _); linarith
      | right =>
        simp only [Side.sign] at h2 h3
        have := slit_le S (v := a.port .right) (v' := a.port .right + y) (by linarith) (hcor _) h1; linarith
  · rw [hre, S.corner] at h1
    have h3 := S.mid
    cases s <;> simp only [Side.sign] at h2 <;> rcases h1 with h1 | h1 <;> linarith [h3.1, h3.2]

/-! ### The completion after the last joint -/

/-- **After the last joint the completion is the last copy.** -/
theorem cpy_agr {a : Arrival} (h0 : (nrun a a.turns).run 0 = pt 0) (h1 : a.turns = 0 → nmap a a.turns (pt 0) = a.stem.run 1) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (h : r₁ = 0 → a.turns = 0) (h2 : r₂ < 1) :
    Agr (fun u => nmap a a.turns ((nrun a a.turns).run u)) (zr a) r₁ r₂ (a.turns + 1 + r₁) (a.turns + 1 + r₂) (fun u => a.turns + 1 + u) := by
  refine ⟨by fun_prop, fun x _ y _ hxy => by show (a.turns + 1 + x : ℝ) < a.turns + 1 + y; linarith, rfl, rfl, fun u hu => ?_⟩
  rcases (hr₁.trans hu.1).eq_or_lt with h3 | h3
  · have h4 : a.turns = 0 := h (le_antisymm (h3 ▸ hu.1) hr₁)
    show nmap a a.turns ((nrun a a.turns).run u) = zr a (a.turns + 1 + u)
    rw [← h3, h0, h1 h4, h4]
    unfold zr
    rw [ite_eq_left (by norm_num)]; norm_num
  · exact (zr_last a ⟨h3, hu.2.trans_lt h2⟩).symm

/-- A curve whose image is in the half-plane just before a genuine contact is there itself. -/
theorem half_near {k : ℝ} {S : Set Sample} {w : Word} {g : HField} {c : Curve} {M : SphereMap} {s : Side} {q τ x₀ : ℝ} (G : Gsm k S w g c)
    (K : Ctc M w c s q τ x₀) (h : ∃ r < τ, ∀ u ∈ Ioo r τ, M (c.run u) ∈ half) : ∃ r < τ, ∀ u ∈ Ioo r τ, c.run u ∈ half := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨X, hX⟩ := G.2
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 K.real
  have hopen : IsOpen (pt '' ball (x₀ : ℂ) ε) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have h2 : ∀ᶠ u in 𝓝 τ, c.run u ∈ pt '' ball (x₀ : ℂ) ε := (N60_4Fin.run_cont c).continuousAt.eventually
    (hopen.mem_nhds (by rw [K.run]; exact ⟨_, mem_ball_self hε, rfl⟩))
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨max (max r 0) (τ - δ), max_lt (max_lt hr K.time.1) (by linarith), fun u hu => ?_⟩
  have u1 := (max_lt_iff.1 hu.1)
  have u2 := (max_lt_iff.1 u1.1)
  obtain ⟨z, hz, e⟩ := h3 u (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.2])
  have h4 := h u ⟨u2.1, hu.2⟩
  have h5 : c.run u ∈ closure half := hX.cl ⟨u2.2.le, (hu.2.trans K.time.2).le⟩
  rw [← e] at h4 h5 ⊢
  rcases (N8_4Fin.half_pt.1 h5).eq_or_lt with h6 | h6
  · exfalso
    have h7 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h6])
    obtain ⟨y, hy⟩ := h1 z.re (by
      rw [mem_ball, Real.dist_eq, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← h7, ← dist_eq_norm]; exact hz)
    have h8 : M (pt z) = realPt y := by rw [hy]; exact congrArg (fun w => M (pt w)) h7
    rw [h8] at h4
    exact N62_7Fin.Slit.real_notMem_half y h4
  · exact ⟨z, h6, rfl⟩

end IGBlueprint.Lib.N63_3Fin
