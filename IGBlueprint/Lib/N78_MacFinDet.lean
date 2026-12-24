import IGBlueprint.Lib.N78_SexSidEnd

/-!
# 78.1, `mark_access`: one pair of paths

`O = startPt I true` is the point where the two banks of the stub meet. The second path visits it once, at the time `t₁`.
`after_mark`: from `t₁` on it is in the closed exterior of the stub, since there is no pinch after `t₁` (`N78_SexSid.pinch_le`).
`before_mark`: if `O ≠ 0`, it is in the interior of the filled stub at times below `t₁` as near to `t₁` as one likes, since `O` is a contact of
two neighbouring lifts of the stub (`N78_OlfFin.before_contact`). `access_eq`: so `t₁` is the last time inside the filled stub.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_MacFin

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N78_OlfFin (Clock clock_of fill_ex trace_fill before_contact exists_contact)
open IGBlueprint.Lib.N78_CrossPath (startPt)
open IGBlueprint.Lib.N78_CutMap (stubFill)
open IGBlueprint.Lib.N78_SexFin
open IGBlueprint.Lib.N78_SexSid (Pinch pinch_le ex_after)

variable {I : AnnularCut} {x : DirectedPair} {a b : Passage} {s t₁ : ℝ}

/-- A point of the filled stub off the stub is in the interior. -/
theorem interior_fill (S : Curve) {y : Sph} (hy : y ∈ stubFill S) (hS : y ∉ S.trace) : y ∈ interior (stubFill S) := by
  have hc : IsClosed S.trace := (isCompact_Icc.image (N17_2Window.continuous_run S)).isClosed
  have ho : IsOpen (connectedComponentIn S.traceᶜ y) := hc.isOpen_compl.connectedComponentIn
  refine mem_interior.2 ⟨_, fun z hz hp => ?_, ho, mem_connectedComponentIn hS⟩
  refine hy ?_
  rw [connectedComponentIn_eq hp, ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hS

/-- **After the mark** the second path is not in the interior of the filled stub. -/
theorem after_mark (hC : CutOf I x.1 s) (hP : PairOf a b x s) (once : x.2.times (startPt I true) = {t₁}) {v : ℝ} (hv : v ∈ Ioo t₁ 1) :
    x.2.run v ∉ interior I.fill := by
  have hM := mid_of_ordered hP.lifts
  obtain ⟨-, o, hη, cA⟩ := clock_of hM.cf hP.lifts.1
  obtain ⟨-, o', -, cB⟩ := clock_of hM.ck hP.lifts.2.1
  set U := (coordinateRay x.2).capTime x.2 ∘ o'.symm with hU
  have hex := (fill_ex hP.geo hη hC.stub).1
  have ht : t₁ ∈ x.2.times (startPt I true) := by rw [once]; rfl
  have ht1 : t₁ < 1 := hv.1.trans hv.2
  have hno : ∀ y ∈ {y | t₁ < U y}, ¬ Pinch a.pos b.pos (o s) y := fun y hy h =>
    absurd (pinch_le hC hP once ht1 hη cA cB h) (not_le.2 hy)
  have hJ1 : IsPreconnected {y | t₁ < U y} := (ordConnected_Ioi.preimage_mono cB.mono.monotone).isPreconnected
  obtain ⟨y₀, hy₀⟩ := cB.surj v ⟨ht.1.1.trans_lt hv.1, hv.2⟩
  have hJ2 : ∀ᶠ y in atTop, y ∈ {y | t₁ < U y} := by
    filter_upwards [eventually_ge_atTop y₀] with z hz
    exact (hy₀ ▸ hv.1 : t₁ < U y₀).trans_le (cB.mono.monotone hz)
  intro hin
  have hcont : Continuous fun y => x.2.run (U y) := (N17_2Window.continuous_run x.2).comp cB.cont
  have hN : {y | t₁ < U y ∧ x.2.run (U y) ∈ interior I.fill} ∈ 𝓝 y₀ :=
    ((isOpen_lt continuous_const cB.cont).inter (isOpen_interior.preimage hcont)).mem_nhds ⟨show t₁ < U y₀ from hy₀.symm ▸ hv.1, mem_preimage.2 (hy₀.symm ▸ hin)⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨w, hw, hwg⟩ := hM.dense (show y₀ < y₀ + ε by linarith)
  obtain ⟨h1, h2⟩ := hb (show w ∈ ball y₀ ε by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hw.1], hw.2⟩)
  have h3 := ex_after hM hJ1 hno hJ2 h1 (Mid.gap_off hM.cf hwg (o s))
  rw [← hex, ← cB.run] at h3
  exact h3 (interior_subset h2)

/-- **Before the mark** the second path is in the interior of the filled stub at times near the visit. -/
theorem before_mark (hC : CutOf I x.1 s) (hP : PairOf a b x s) (once : x.2.times (startPt I true) = {t₁}) (h0 : 0 < t₁) {u : ℝ} (hu : u < t₁) :
    ∃ v ∈ unitInterval, u < v ∧ x.2.run v ∈ interior I.fill := by
  have hM := mid_of_ordered hP.lifts
  obtain ⟨-, o, hη, cA⟩ := clock_of hM.cf hP.lifts.1
  obtain ⟨-, o', -, cB⟩ := clock_of hM.ck hP.lifts.2.1
  set U := (coordinateRay x.2).capTime x.2 ∘ o'.symm with hU
  obtain ⟨hex, htr⟩ := fill_ex hP.geo hη hC.stub
  have ht : t₁ ∈ x.2.times (startPt I true) := by rw [once]; rfl
  have hO : startPt I true ≠ pt 0 := fun e => by
    have h1 : (0:ℝ) ∈ x.2.times (startPt I true) := ⟨⟨le_rfl, zero_le_one⟩, by rw [e]; exact hP.second.1⟩
    rw [once] at h1
    exact h0.ne h1
  -- the two times of the first line at the mark
  obtain ⟨r₁, hr1, r₂, hr2, q1, q2, hne, -⟩ := N78_SexSid.bank hC.marked hC.sep hC.marks
  set V := (coordinateRay x.1).capTime x.1 ∘ o.symm with hV
  set κ := (coordinateRay x.1).capTime x.1 s with hκ
  have hκ1 : κ ∈ Ioo (0:ℝ) 1 := N77_5RayMeas.capTime_mem hP.geo s
  have hVT : V (o s) = κ := by simp only [hV, Function.comp, OrderIso.symm_apply_apply, hκ]
  have hrun : ∀ r ∈ Icc (0:ℝ) 1, I.stub.run r = x.1.run (κ * r) := fun r hr => by
    rw [hC.stub, ← QConst.part_cap hP.first hP.geo s]; exact N11_2FinSta.run_part (Ioo_subset_Icc_self hκ1) hr
  have pos : ∀ r ∈ Icc (0:ℝ) 1, startPt I true = I.stub.run r → 0 < r := fun r hr e => by
    refine lt_of_le_of_ne hr.1 fun h => hO ?_
    rw [e, ← h, hrun 0 ⟨le_rfl, zero_le_one⟩, mul_zero]; exact hP.first.1
  have p1 := pos _ hr1 q1
  have p2 := pos _ hr2 q2
  have tm : ∀ r ∈ Icc (0:ℝ) 1, 0 < r → startPt I true = I.stub.run r →
      ∃ z ≤ o s, V z = κ * r ∧ pt (Complex.exp (a.pos z)) = startPt I true := fun r hr h0 e => by
    obtain ⟨z, hz⟩ := cA.surj (κ * r) ⟨mul_pos hκ1.1 h0, by nlinarith [hκ1.1, hκ1.2, hr.2]⟩
    refine ⟨z, cA.mono.le_iff_le.1 ?_, hz, by rw [← cA.run, hz, e, hrun r hr]⟩
    rw [hz, hVT]; nlinarith [hκ1.1, hr.2]
  obtain ⟨z₁, a1, v1, w1⟩ := tm _ hr1 p1 q1
  obtain ⟨z₂, a2, v2, w2⟩ := tm _ hr2 p2 q2
  have hz : z₁ ≠ z₂ := fun e => (hne.resolve_right fun h => p1.ne' h.1) (by
    rw [e, v2] at v1
    exact (mul_left_cancel₀ hκ1.1.ne' v1).symm)
  -- a contact, which the second line passes at the time of the visit
  obtain ⟨u₁, u₂, d1, d2, d3, d4⟩ := exists_contact hM.cf hz (OnePoint.coe_injective (w1.trans w2.symm))
  obtain ⟨x₀, hx⟩ := hM.contact d3
  have hUx : U x₀ = t₁ := by
    have h1 : U x₀ ∈ x.2.times (startPt I true) := ⟨Ioo_subset_Icc_self (cB.mem x₀), by rw [cB.run, hx, d4, w2]⟩
    rw [once] at h1; exact h1
  have hfill := fun {y : ℝ} (hy : y ≤ x₀) =>
    before_contact hM hx (hx.trans d3) (d1.trans (max_le a1 a2)) (d2.trans (max_le a1 a2)) hy
  obtain ⟨y, hy1, hy2⟩ : ∃ y < x₀, u < U y := by
    have h1 : ∀ᶠ y in 𝓝[<] x₀, u < U y := mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const cB.cont).mem_nhds (by show u < U x₀; rw [hUx]; exact hu))
    obtain ⟨y, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨y, h3, h2⟩
  obtain ⟨w, hw, hwg⟩ := hM.dense hy1
  refine ⟨U w, Ioo_subset_Icc_self (cB.mem w), hy2.trans (cB.mono hw.1), ?_⟩
  rw [cB.run]
  refine interior_fill I.stub (not_not.1 fun hn => ?_) fun hn => ?_
  · have hn : pt (Complex.exp (b.pos w)) ∈ I.fillᶜ := hn
    rw [hex] at hn
    exact hfill hw.2.le hn
  · rw [htr] at hn
    obtain ⟨z, hz, e⟩ := hn
    exact Mid.gap_off hM.cf hwg (o s) (OnePoint.coe_injective e ▸ hz)

/-- **The visit of the mark is the last time inside the filled stub.** -/
theorem access_eq (hC : CutOf I x.1 s) (hP : PairOf a b x s) (once : x.2.times (startPt I true) = {t₁}) :
    x.2.firstTime {startPt I true} = sSup {t | t ∈ unitInterval ∧ x.2.run t ∈ interior I.fill} := by
  have ht : t₁ ∈ x.2.times (startPt I true) := by rw [once]; rfl
  have hf : x.2.firstTime {startPt I true} = t₁ := by
    refine le_antisymm (N4_1.firstTime_le ht.1 ht.2) (le_csInf (insert_nonempty _ _) ?_)
    rintro t (rfl | h)
    · exact ht.1.2
    · have : t ∈ x.2.times (startPt I true) := h
      rw [once] at this; exact this.ge
  rw [hf]
  have hub : ∀ t ∈ {t | t ∈ unitInterval ∧ x.2.run t ∈ interior I.fill}, t ≤ t₁ := by
    rintro t ⟨h1, h2⟩
    by_contra hn
    have hn := not_le.1 hn
    rcases h1.2.eq_or_lt with rfl | h3
    · -- times before 1 are in the interior as well
      have hN := (N17_2Window.continuous_run x.2).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h2)
      have h4 : ∀ᶠ v in 𝓝[<] (1:ℝ), x.2.run v ∈ interior I.fill := mem_nhdsWithin_of_mem_nhds hN
      have h8 : ∀ᶠ v in 𝓝[<] (1:ℝ), t₁ < v := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hn)
      obtain ⟨v, h5, h6, h7⟩ := (h4.and (h8.and self_mem_nhdsWithin)).exists
      exact after_mark hC hP once ⟨h6, h7⟩ h5
    · exact after_mark hC hP once ⟨hn, h3⟩ h2
  refine le_antisymm (le_of_forall_lt fun u hu => ?_) (Real.sSup_le hub ht.1.1)
  rcases ht.1.1.eq_or_lt with h0 | h0
  · rw [← h0] at hu
    exact hu.trans_le (Real.sSup_nonneg fun t h => h.1.1)
  · obtain ⟨v, h1, h2, h3⟩ := before_mark hC hP once h0 hu
    exact h2.trans_le (le_csSup ⟨t₁, hub⟩ ⟨h1, h3⟩)

end IGBlueprint.Lib.N78_MacFin
