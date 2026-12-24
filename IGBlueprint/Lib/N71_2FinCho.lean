import IGBlueprint.Lib.N71_2FinCri
import IGBlueprint.Lib.N71_2FinTrn
import IGBlueprint.Lib.N53_1FinCCor
import IGBlueprint.Lib.N53_3FinMeA

/-!
# Node 71.2: the capacity clock of the chord

`cap_ext`: the capacity of a cut is a function of the survivor of the pole. `chord_par`: the path of a good stage with interior null tips has the clock
of its capacity time.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N71_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Sv usr)
open IGBlueprint.Lib.N48_2Fin (Cut vp)
open IGBlueprint.Lib.N50_2Fin (Fits)

local notation "I" => unitInterval

/-- The capacity of a cut. -/
def capV (A : Curve) : ℝ := (A.halfCut.cap 1 : ℝ≥0)

/-- The vertical path. -/
def vrt : HalfPath := ⟨fun t => (t : ℝ) * Complex.I⟩

theorem vrt_valid : vrt.valid := by
  refine ⟨?_, ?_, fun t => ?_, ?_, ?_⟩
  · show Continuous fun t : ℝ≥0 => ((t : ℝ) : ℂ) * Complex.I
    fun_prop
  · show (((0 : ℝ≥0) : ℝ) : ℂ) * Complex.I = 0
    simp
  · show 0 ≤ (((t : ℝ) : ℂ) * Complex.I).im
    simp
  · rw [show (pt ∘ vrt.η) = fun t => pt (vrt.η t) from rfl]
    refine OnePoint.tendsto_coe_infty.comp ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    refine (NNReal.tendsto_coe_atTop.2 tendsto_id).congr fun t => ?_
    show (t : ℝ) = ‖((t : ℝ) : ℂ) * Complex.I‖
    simp
  · refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
    rcases eq_or_ne x 0 with rfl | h0
    · obtain ⟨y, hy, hy0⟩ := (nhdsWithin_Ioi_neBot (le_refl (0 : ℝ≥0))).nonempty_of_mem
        (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hx)) self_mem_nhdsWithin)
      exact ⟨y, hy, by show 0 < (((y : ℝ) : ℂ) * Complex.I).im; simpa using hy0⟩
    · exact ⟨x, hx, by show 0 < (((x : ℝ) : ℂ) * Complex.I).im; simpa using pos_iff_ne_zero.2 h0⟩

theorem vrt_ext : vrt.exterior 0 = H := by
  rw [N29_4Fin.ext_eq vrt_valid, show N29_4Fin.Kf vrt 0 = ∅ from N29_3.fillH_zero vrt_valid.2.1, sdiff_empty]
  rfl

theorem cap_congr {a c : HalfPath} {s t : ℝ≥0} (h : a.exterior s = c.exterior t) : a.cap s = c.cap t := by
  unfold HalfPath.cap HalfPath.data HalfPath.hydro; rw [h]

/-- The survivor of a point. -/
theorem sv_zero {u : Sph} (hu : u ∈ closure half) (hu0 : u ≠ pt 0) : Sv {pt 0} u = half := by
  have e : half \ {pt 0} = half := by
    refine sdiff_singleton_eq_self ?_
    rintro ⟨w, hw, e⟩
    have h1 : w = 0 := OnePoint.coe_injective e
    have h2 : (0 : ℝ) < w.im := hw
    rw [h1] at h2; simp at h2
  have hc : IsPreconnected half := N1_2.isRegion_half.2.isPreconnected
  unfold Sv activeRegion
  rw [ite_eq_right (show u ∉ ({pt 0} : Set Sph) from hu0), e]
  refine subset_antisymm (fun x hx => hx.1) fun x hx => ⟨hx, ?_⟩
  rw [hc.connectedComponentIn hx]; exact hu

theorem nc_cut {B : Curve} (h : Nc B) (hp : pole ∉ B.trace) : B.trace = {pt 0} ∨ Cut B :=
  h.dns.imp id fun hd => ⟨fun _ hx => ⟨h.sub hx, fun e => hp (e ▸ hx)⟩, h.start, hd⟩

/-- **The exterior of a cut is the survivor of the pole.** -/
theorem cap_ext {B : Curve} (h : Nc B) (hp : pole ∉ B.trace) : B.halfCut.exterior 1 = {w | pt w ∈ Sv B.trace pole} := by
  rcases nc_cut h hp with e | hC
  · rw [e, sv_zero N1_1.pole_mem_closure_half (OnePoint.infty_ne_coe _)]
    have h1 : B.halfCut.track 1 = vrt.track 0 := by
      have h2 : B.halfCut.track 1 = {0} := by
        refine subset_antisymm ?_ ?_
        · rintro _ ⟨t, ht, rfl⟩
          have h3 : B.run t ∈ B.trace := ⟨t, ⟨t.2, by exact_mod_cast ht.2⟩, rfl⟩
          rw [e] at h3
          show value (B.run t) = 0
          rw [h3]; rfl
        · rintro _ rfl
          refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
          show value (B.run ((0 : ℝ≥0) : ℝ)) = 0
          rw [NNReal.coe_zero, show B.run 0 = pt 0 from h.start]; rfl
      rw [h2]
      show _ = vrt.η '' Icc 0 0
      rw [Icc_self, image_singleton, vrt_valid.2.1]
    have h3 : B.halfCut.exterior 1 = vrt.exterior 0 := by unfold HalfPath.exterior; rw [h1]
    rw [h3, vrt_ext]
    ext w
    exact ⟨fun hw => ⟨w, hw, rfl⟩, fun ⟨w', hw', e'⟩ => OnePoint.coe_injective e' ▸ hw'⟩
  · ext w; exact N53_1Fin.ext_iff hC

theorem capV_congr {A B : Curve} (hA : Nc A) (hpA : pole ∉ A.trace) (hB : Nc B) (hpB : pole ∉ B.trace)
    (h : Sv B.trace pole = Sv A.trace pole) : capV B = capV A := by
  unfold capV
  rw [cap_congr (show B.halfCut.exterior 1 = A.halfCut.exterior 1 by rw [cap_ext hA hpA, cap_ext hB hpB, h])]

theorem capV_zero {A : Curve} (hA : Nc A) (h : A.trace = {pt 0}) : capV A = 0 := by
  have hp : pole ∉ A.trace := by rw [h]; exact OnePoint.infty_ne_coe _
  unfold capV
  rw [cap_congr (c := vrt) (t := 0) ?_, (IGBlueprint.n29_3 vrt vrt_valid).2.1]
  · rfl
  · rw [cap_ext hA hp, vrt_ext, h, sv_zero N1_1.pole_mem_closure_half (OnePoint.infty_ne_coe _)]
    ext w
    exact ⟨fun ⟨w', hw', e'⟩ => OnePoint.coe_injective e' ▸ hw', fun hw => ⟨w, hw, rfl⟩⟩

theorem Cut.nc {A : Curve} (h : Cut A) : Nc A := ⟨h.start, h.sub.trans sdiff_subset, .inr h.dns⟩

/-- A constant part. -/
theorem nc_zero {X : Curve} (h : X.start = pt 0) : Nc (X.part 0 0) ∧ (X.part 0 0).trace = {pt 0} := by
  have e : (X.part 0 0).trace = {pt 0} := by
    rw [N15_1.trace_part X le_rfl le_rfl zero_le_one, Icc_self, image_singleton]
    exact congrArg _ h
  have h1 : (X.part 0 0).start ∈ (X.part 0 0).trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  rw [e] at h1
  refine ⟨⟨h1, ?_, .inl e⟩, e⟩
  rw [e]; rintro _ rfl
  exact StrongMarkov.pt_mem_closure_half' le_rfl

/-- The cuts of a good stage, in its capacity time. -/
theorem fits_time {β : Stage} (hg : β ∈ StrongMarkov.GoodSt) {φ : ℝ → ℝ} (h : N17_3Fin.Clocked β.path β.fromTime φ) {S : ℝ≥0} (hS : 0 < S) :
    φ (usr S) ∈ Ioo (0 : ℝ) 1 ∧ Fits (β.path.part 0 (φ (usr S))) β S := by
  have hβ : N16_1Fin.Nice β := N16_1Fin.nice_of_goodSt hg
  have hI : ∀ S : ℝ≥0, usr S ∈ I ∧ usr S < 1 := fun S => N36_2Fin.usr_mem S.coe_nonneg
  have hrun : ∀ S : ℝ≥0, β.path.run (φ (usr S)) = pt (β.η S) := fun S => (h.run _ (hI S).1).trans (N53_2Fin.from_usr S)
  have hmono : ∀ {S S' : ℝ≥0}, S ≤ S' → φ (usr S) ≤ φ (usr S') := fun hS => h.mono (hI _).1 (hI _).1 (N53_2Fin.usr_le hS)
  have h1 : φ (usr S) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne (h.maps (hI S).1).1 fun h0 => ?_, lt_of_le_of_ne (h.maps (hI S).1).2 fun h0 => ?_⟩
    · refine N15_1.eta_grows hg.1.1 hβ.2.2.1 hβ.2.2.2 hS (by rw [hg.2.1]; exact ENNReal.coe_lt_top) ?_
      rintro _ ⟨r, hr, rfl⟩
      have h2 : φ (usr r) = φ (usr (0 : ℝ≥0)) := by
        have a1 := hmono hr.1
        have a2 := hmono hr.2
        have a3 := (h.maps (hI 0).1).1
        rw [← h0] at a2; exact le_antisymm (a2.trans a3) a1
      have h3 := (hrun r).symm.trans ((congrArg _ h2).trans (hrun 0))
      exact .inl ⟨0, ⟨le_rfl, le_rfl⟩, (OnePoint.coe_injective h3).symm⟩
    · have h2 := hrun S
      rw [h0, ← N33_1FinHo.clock_one h, h.run 1 ⟨zero_le_one, le_rfl⟩, N33_1FinHo.from_one hβ] at h2
      exact OnePoint.infty_ne_coe _ h2
  refine ⟨h1, ?_⟩
  have hA := N53_2Fin.cut_part hg rfl h1
  refine ⟨hA, hg, hS, ?_⟩
  ext y
  by_cases hy : y ∈ H
  · rw [N50_2Fin.cut_sv hA hy, N15_1.trace_part _ le_rfl h1.1.le h1.2.le]
    exact (N50_2Fin.stage_sv hβ h S hy).symm
  · exact iff_of_false (fun h1 => hy h1.1) fun h1 => hy ((QuantumZipper.fwdHull_mono (W := β.toDrive.realDriver)).2 _ h1)

/-- **The clock of a good stage.** -/
theorem chord_par {β : Stage} (hg : β ∈ StrongMarkov.GoodSt) (ht : Tips ⊤ β.η) : ∃ τ, Par capV pole β.path τ 0 := by
  have hβ : N16_1Fin.Nice β := N16_1Fin.nice_of_goodSt hg
  obtain ⟨φ, h⟩ := N33_1FinHo.clocked hβ
  have hI : ∀ S : ℝ≥0, usr S ∈ I ∧ usr S < 1 := fun S => N36_2Fin.usr_mem S.coe_nonneg
  have hrun : ∀ S : ℝ≥0, β.path.run (φ (usr S)) = pt (β.η S) := fun S => (h.run _ (hI S).1).trans (N53_2Fin.from_usr S)
  have h0 : φ (usr ((0 : ℝ≥0) : ℝ)) = 0 := by
    rw [show usr ((0 : ℝ≥0) : ℝ) = 0 by simp [usr], N33_1FinHo.clock_zero h]
  have hst : β.path.start = pt 0 := by
    show β.path.run 0 = _
    rw [← h0, hrun, hg.1.1.1]
  have hcut : ∀ S : ℝ≥0, Nc (β.path.part 0 (φ (usr S))) ∧ pole ∉ (β.path.part 0 (φ (usr S))).trace ∧
      (β.path.part 0 (φ (usr S))).trace = Past β.path (φ (usr S)) ∧ capV (β.path.part 0 (φ (usr S))) = S ∧ φ (usr S) ∈ Ico (0 : ℝ) 1 := fun S => by
    rcases eq_or_ne S 0 with rfl | hS
    · rw [h0]
      obtain ⟨a1, a2⟩ := nc_zero hst
      refine ⟨a1, by rw [a2]; exact OnePoint.infty_ne_coe _, N15_1.trace_part _ le_rfl le_rfl zero_le_one, capV_zero a1 a2, le_rfl, zero_lt_one⟩
    · obtain ⟨a1, a2⟩ := fits_time hg h (pos_iff_ne_zero.2 hS)
      exact ⟨Cut.nc a2.cut, fun hp => (a2.cut.sub hp).2 rfl, N15_1.trace_part _ le_rfl a1.1.le a1.2.le,
        congrArg NNReal.toReal a2.cap, a1.1.le, a1.2⟩
  refine ⟨fun s => φ (usr s), ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    exact h.mono (hI ⟨s, hs⟩).1 (hI ⟨t, ht⟩).1 (N53_2Fin.usr_le (x := ⟨s, hs⟩) (y := ⟨t, ht⟩) hst)
  · refine subset_antisymm ?_ fun r hr => ?_
    · rintro _ ⟨s, hs, rfl⟩; exact (hcut ⟨s, hs⟩).2.2.2.2
    · obtain ⟨T, hT, -⟩ := N53_2Fin.time_of h ⟨hr.1, hr.2.le⟩ hr.2
      exact ⟨T, T.2, hT⟩
  · obtain ⟨N, -, hN, hH, hZ⟩ := ht
    refine ⟨N, _, hN, ?_, hZ, fun s hs hsN => ?_⟩
    · rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩; exact hH t h1 h2
    · have := hrun ⟨s, hs⟩
      exact ⟨_, ⟨⟨s, hs⟩, ⟨ENNReal.coe_lt_top, hsN⟩, rfl⟩, this.symm⟩
  · intro s hs B hB hp hsv
    obtain ⟨a1, a2, a3, a4, -⟩ := hcut ⟨s, hs⟩
    rw [add_zero, capV_congr a1 a2 hB hp (by rw [a3]; exact hsv)]
    exact a4
  · intro s hs
    obtain ⟨a1, a2, a3, -, -⟩ := hcut ⟨s, hs⟩
    exact ⟨_, a1, a2, by rw [a3]; rfl⟩

end IGBlueprint.Lib.N71_2Fin
