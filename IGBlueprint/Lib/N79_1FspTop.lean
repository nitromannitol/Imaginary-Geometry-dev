import IGBlueprint.Lib.N79_1FspBnk
import IGBlueprint.Lib.N23_1FinCode

/-!
# Node 79.1, second line: `PlaneStep`

`planeStep`: 30.4 for the run of the two lines gives the mean `M` of the field with its integers counted from the origin of the run. The origin is the lift of the first line plus the
integer `cnt` of its normalized version, which is read from the stub; so `M` shifted by `cnt r` is the mean on the sheet of the first line, with the values of the two lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fsv
open IGBlueprint.Lib.N22_1Fin (SamePast)
open IGBlueprint.Lib.N30_2Meas (idxv Reg)

variable {p : PairParameters} {v : ℝ} {γ : Smp p → Fin 2 → Ray} {Y : Smp p → Radial} {k : Smp p}

/-- The integer of the stub. -/
def cnt (p : PairParameters) (k : Smp p) : ℤ := idxv (((one p k).exitRay (exhauster ⊤ 0)).U 1)

theorem aem_cnt (hp : p.good) : AEMeasurable (cnt p) (wpField (ps p).r) := by
  have hm1 : Measurable (one p) := (one_version hp).1
  have h1 : ∀ᵐ e ∂(wpField (ps p).r).map (one p), e ∈ N22_1Fin.Good :=
    (ae_map_iff hm1.aemeasurable N22_1Fin.measurableSet_good).2 ((ae_ln hp).mono fun k h => h.1.good)
  exact (N30_2Meas.measurable_idxv.comp (N79_1Fogeo.ray_U 1)).comp_aemeasurable ((N23_1Fin.aemeasurable_exitRay h1 _).comp_measurable hm1)

theorem origin_eq (h : Ok p v Y γ k) (t : ℝ≥0) : (rn p v Y γ t).origin k = idxv ((γ k 0 0).U 1) := by
  rw [← index_eq (p := p) h.reg 0 1 true]
  show Request.origin (srv p).b.U (srv p).z (γ k) (List.ofFn (rq _)) = _
  unfold Request.origin
  rw [ite_eq_left (show (srv p).b.U = ⊤ from rfl), list_rq, List.find?_cons_of_pos (by simp)]

theorem origin_lift (h : Ok p v Y γ k) (t : ℝ≥0) {i j : ℤ} (hij : Lifts p k i j) : (rn p v Y γ t).origin k = cnt p k + i := by
  rw [origin_eq h, (h.pt i j hij).g1, lift_eq]; rfl

/-- The field of the run, moved to the sheet of the first line. -/
theorem sheet_eq (h : Ok p v Y γ k) (t : ℝ≥0) : shift ((rn p v Y γ t).field k) ((cnt p k : ℝ) * (ps p).r) = sheet p k := by
  obtain ⟨i, j, hij⟩ := h.lifts
  have hl : Lifts p k (lift p k) j := ⟨Classical.epsilon_spec (p := fun i : ℤ => ((one p k).addIndex i).aligned (ps p) k.rep) ⟨i, hij.1⟩, hij.2⟩
  show shift (shift k.rep (-((rn p v Y γ t).origin k : ℝ) * (ps p).r)) _ = shift k.rep _
  rw [origin_lift h t hl, N25_2Pin.shift_shift]
  congr 1
  push_cast; ring

/-- **What is left of the plane.** -/
theorem rest_eq (h : Ok p v Y γ k) {t : ℝ≥0} (hR : N30_4Fin.Reg (rn p v Y γ t) k) : points ((rn p v Y γ t).complement k) = rest p v Y t k := by
  obtain ⟨i, j, hij⟩ := h.lifts
  have P := h.pt i j hij
  have g0 := P.rg 0
  have g1 := P.rg 1
  rw [P.g1] at g0
  rw [P.g2] at g1
  have s0 : ((rn p v Y γ t).s k 0).seen (srv p).b.U (srv p).z ((rn p v Y γ t).γ k) = (one p k).trace 1 := by
    show (Ray.front ⊤ 0 (γ k 0) 1).finiteTrace = _
    rw [P.g1, seen_eq P.l1.tip g0]
  have s1 : ((rn p v Y γ t).s k 1).seen (srv p).b.U (srv p).z ((rn p v Y γ t).γ k) = (two p k).trace (clk p v Y k t) := by
    show (Ray.front ⊤ 0 (γ k 1) (clk p v Y k t)).finiteTrace = _
    rw [P.g2, seen_eq P.l2.tip g1]
  rw [hR.points_complement]
  show univ \ _ = _
  rw [← compl_eq_univ_sdiff]
  unfold rest
  congr 1
  ext z
  simp only [mem_iUnion, Fin.exists_fin_two, s0, s1, mem_union]

theorem positive_univ (t : ℝ≥0) : (rn p v Y γ t).positive = univ := eq_univ_of_forall fun _ => ⟨0, fun h => RayCut.noConfusion h⟩

/-- **`PlaneStep`: the survey of the two lines.** -/
theorem planeStep : PlaneStep := by
  intro p hp v Y hYm hY hH t ht
  have i0 := N79_1For.prob hp
  obtain ⟨γ, a1, a2, a3⟩ := exists_family hp
  have hγ : Rays p γ := ⟨a1, a2, a3⟩
  have hO := ae_ok hp hY hH hγ
  set r := rn p v Y γ t with hr
  have hg : r.geometric (wpField (ps p).r) := legal_run hp hYm hY hH hγ ht
  have hl : r.legal (wpField (ps p).r) := ⟨a2, Or.inl hg⟩
  have hc : r.compact (wpField (ps p).r) := ae_of_all _ fun k j => by
    fin_cases j <;> exact fun h => RayCut.noConfusion h
  have hpos : (wpField (ps p).r).restrict r.positive = wpField (ps p).r := by rw [positive_univ, Measure.restrict_univ]
  obtain ⟨⟨M, hM, hP, -⟩, -⟩ := n30_4 _ r hl hc
  obtain ⟨-, -, -, -, -, hharm, hgreen, -⟩ := hM
  unfold SurveyRun.prescriptions at hP
  rw [hpos] at hharm hgreen hP
  have hreg := N30_4Fin.ae_reg (N30_4Fin.fit_of_legal hl hc)
  have hσ := sigma_eq hp hYm hY hO hγ ht hg
  rw [show readSigma (wpField (ps p).r) (rn p v Y γ t).R = Gw p v Y t from hσ] at hgreen
  -- the integer of the stub is known
  obtain ⟨m, hm, hme⟩ : ∃ m : Smp p → ℤ, Measurable[Gw p v Y t] m ∧ cnt p =ᵐ[wpField (ps p).r] m := by
    rw [← hσ]
    obtain ⟨S, _, _, f, g, hf, -, hfg⟩ := N30_2Fin.std_rec (n := 2) (m := 2)
    refine known_int (std_wp hp) (N25_1.aemeasurable_schedule_record a1.aemeasurable (aem_rq (aem_clk hp hYm hY ht))
      (hO.mono fun k h l m => cont_of_good (h.good l m)) .all) hf hO (aem_cnt hp) fun k h k' h' he => ?_
    have h2 := (hfg _ (rn_mem h t)).symm.trans ((congrArg g he).trans (hfg _ (rn_mem h' t)))
    have hE := (eqv_of_R h h' h2).2
    obtain ⟨i, j, hij⟩ := h.lifts
    obtain ⟨i', j', hij'⟩ := h'.lifts
    have h0 : SamePast ((one p k).addIndex 0) (one p k') 1 := by
      rw [N25_1Fin.addIndex_zero']; exact hE.stub
    have := lift_turned (h.pt i j hij).l1.tip (h'.pt i' j' hij').l1.tip h0
    rw [add_zero] at this
    exact this.symm
  -- the field of the run is measurable
  have hfm : AEMeasurable r.field (wpField (ps p).r) := by
    have h1 : Measurable fun k : Smp p => shift k.rep (-(idxv ((γ k 0 0).U 1) : ℝ) * (ps p).r) := by
      refine N28_2P3.measurable_shift_joint (N21_2.measurable_rep (N21_2.seed_r_pos (ps_good hp))) (Measurable.mul_const (Measurable.neg ?_) _)
      exact (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (N30_2Meas.measurable_idxv.comp ((N79_1Fogeo.ray_U 1).comp
        ((measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp a1))))
    refine h1.aemeasurable.congr (hO.mono fun k h => ?_)
    show _ = shift k.rep _
    rw [origin_eq h]
    rfl
  have hκ : Measurable[Gw p v Y t] fun k => (m k : ℝ) * (ps p).r :=
    ((measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp hm).mul_const _
  have hs := green_shift (N21_3.readSigma_le _ _) hfm hgreen hκ (κ := fun k => (cnt p k : ℝ) * (ps p).r) (hme.mono fun k h => by
    show (cnt p k : ℝ) * _ = _
    rw [h])
  have hrest : ∀ᵐ k ∂wpField (ps p).r, points (r.complement k) = rest p v Y t k := by
    filter_upwards [hO, hreg] with k h1 h2 using rest_eq h1 h2
  have hharm' : ∀ᵐ k ∂wpField (ps p).r, HarmonicDist (shift (M k) ((cnt p k : ℝ) * (ps p).r)) (rest p v Y t k) ∧
      ∀ z ∈ rest p v Y t k, hvalue (shift (M k) ((cnt p k : ℝ) * (ps p).r)) z = hvalue (M k) z + (cnt p k : ℝ) * (ps p).r := by
    filter_upwards [hharm, hrest] with k h1 h2
    rw [← h2]
    exact hvalue_shift (r.complement k).isOpen (subset_univ _) h1 _
  refine ⟨fun k => shift (M k) ((cnt p k : ℝ) * (ps p).r), ⟨?_, hharm'.mono fun k h => h.1⟩, ?_⟩
  · obtain ⟨b1, b2, b3⟩ := N26_1Fin.greenGiven_congr hs (ae_of_all _ fun _ => rfl) hrest
    refine ⟨b1, b2, fun φ => (condExp_congr_ae (hO.mono fun k h => ?_)).trans (b3 φ)⟩
    show cis (sheet p k φ) = cis (shift (r.field k) _ φ)
    rw [← sheet_eq h t]; rfl
  · filter_upwards [hO, hrest, hharm', hP] with k h h1 h2 h3 i j hij
    have P := h.pt i j hij
    have ho := origin_lift h t hij
    have hq : 0 < (ps p).q := (ps_good hp).1
    have hV : points (r.complement k) = rest p v Y t k := h1
    obtain ⟨-, h3⟩ := h3
    refine ⟨?_, fun a ha => ?_⟩
    · have h4 := h3 0 1 (show (((1 : ℚ) : ℝ)) ≤ 1 by norm_num)
      have e0 : (srv p).θ (r.s k 0).label * (srv p).p.σ = 0 := zero_mul _
      simp only [show around (srv p).b.U ((srv p).z (r.s k 0).label) = ⊤ from around_top 0, e0] at h4
      have h5 := bank_of (i := i) (o := cnt p k + i) (a := 1) (θ := 0) (κ := (cnt p k : ℝ) * (ps p).r) (c := i * (ps p).r) hq P.l1
        (V := rest p v Y t k) (M := M k) (N := shift (M k) ((cnt p k : ℝ) * (ps p).r)) (fun z hz hz' => hz (Or.inl (by simpa using hz'))) h2.2
        (by push_cast; ring) (by
          rw [← P.g1, ← ho, ← hV]
          exact h4)
      simpa using h5
    · have h4 := h3 1 a ha
      have e1 : (srv p).θ (r.s k 1).label * (srv p).p.σ = p.d := div_mul_cancel₀ _ (s_pos hp).ne'
      simp only [show around (srv p).b.U ((srv p).z (r.s k 1).label) = ⊤ from around_top 1, e1] at h4
      refine bank_of (i := j) (o := cnt p k + i) (θ := p.d) (κ := (cnt p k : ℝ) * (ps p).r) hq P.l2 (M := M k)
        (fun z hz hz' => hz (Or.inr (trace_mono ha hz'))) h2.2 (by push_cast; ring) ?_
      rw [← P.g2, ← ho, ← hV]
      exact h4

end IGBlueprint.Lib.N79_1Fsp
