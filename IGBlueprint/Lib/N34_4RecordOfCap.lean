import IGBlueprint.Lib.N34_4CapDefs
import IGBlueprint.Lib.N27_4LocalRecGeom
import IGBlueprint.Lib.N27_4_CalShift
import IGBlueprint.Lib.N27_4LandingAngle
import IGBlueprint.Lib.N27_4CapBoundary

/-! A radius-four cap of node 34.4 gives the record cap of its slot: the argument lift and the
turn of the conformal map are built here, and the turn is calibrated by a multiple of `2π`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4
open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N27_3 IGBlueprint.Lib.N27_4

/-- Parameters on a bank of a path which follows that bank and ends at the corner. -/
theorem ray_param44 {f : ℂ → ℂ} {ray : Set ℝ} {γ : ℝ → ℂ} {l : Filter ℝ} [l.NeBot]
    (hc : ContinuousOn f (closure (halfDisk 4))) (hi : InjOn f (closure (halfDisk 4)))
    (hg : Tendsto γ l (𝓝 (f 0)))
    (hm : ∀ᶠ t in l, ∃ y ∈ ray ∩ Icc (-2 : ℝ) 2, f y = γ t) :
    ∃ x : ℝ → ℝ, Tendsto x l (𝓝 0) ∧ ∀ᶠ t in l, x t ∈ ray ∧ f (x t) = γ t := by
  let x : ℝ → ℝ := fun t =>
    if h : ∃ y ∈ ray ∩ Icc (-2 : ℝ) 2, f y = γ t then h.choose else 0
  have hx : ∀ᶠ t in l, x t ∈ ray ∩ Icc (-2 : ℝ) 2 ∧ f (x t) = γ t := by
    filter_upwards [hm] with t ht
    have h1 : x t = ht.choose := dif_pos ht
    rw [h1]
    exact ht.choose_spec
  refine ⟨x, ?_, hx.mono fun t ht => ⟨ht.1.1, ht.2⟩⟩
  have hK : IsCompact (Complex.ofReal '' Icc (-2 : ℝ) 2) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hsub : Complex.ofReal '' Icc (-2 : ℝ) 2 ⊆ closure (halfDisk 4) := by
    rintro _ ⟨y, hy, rfl⟩
    exact N27_2.mem_sector (lt_of_le_of_lt (abs_le.2 hy) (by norm_num))
  have h0 : (0 : ℂ) ∈ Complex.ofReal '' Icc (-2 : ℝ) 2 :=
    ⟨0, ⟨by norm_num, by norm_num⟩, Complex.ofReal_zero⟩
  obtain ⟨p, hp, hpz, ht⟩ := N27_4CapBoundary.tendsto_of_comp (l := l) hK (hc.mono hsub)
    (hi.mono hsub) (F := fun t => (x t : ℂ)) (y := f 0)
    (hx.mono fun t ht => mem_image_of_mem _ ht.1.2)
    (hg.congr' (hx.mono fun t ht => ht.2.symm))
  rw [(hi.mono hsub) hp h0 hpz] at ht
  have h1 := (Complex.continuous_re.tendsto 0).comp ht
  rw [Complex.zero_re] at h1
  exact h1.congr fun t => Complex.ofReal_re _

theorem record_of_cap44 {k d : ℝ} {e : Side} {a b : Passage} (hS : Site44 k e a b d)
    (C : GateChart) (O : Window) (hC : C.good O) {s t : ℝ} (hq : (s, t) ∈ a.gateContacts b)
    {u v r s₀ t₁ : ℝ} (hu : s < u) (hv : t < v) (hau : a.gateArc u) (hbv : b.gateArc v)
    {f : ℂ → ℂ} (hf : Cap44 C e a b s t u v r s₀ t₁ f) :
    ∃ R : RecordCap, slot44 policy44 C e a b s t u v r R := by
  obtain ⟨hold, hlate, hbase, hzero, hiso, ⟨M, P, i, hcode⟩, hfront, hback, hcontact,
    w, hw, hwc, hwin⟩ := hf
  obtain ⟨hM, hMc, hMr, hP, hPi, hMP, hfc, hfi, hfd, hfM, hfo, hfe, hfdis, hfeq⟩ := hcode
  have hsa : a.gateArc s := hq.1
  have htb : b.gateArc t := hq.2.1
  have hs1 : s₀ < 1 := hold.2.trans_lt hsa.2.1
  have ht1 : t₁ < 1 := hlate.2.trans_lt htb.2.1
  have h24' : halfDisk 2 ⊆ halfDisk 4 :=
    inter_subset_inter_right _ (Metric.ball_subset_ball (by norm_num))
  have h24 : closure (halfDisk 2) ⊆ closure (halfDisk 4) := closure_mono h24'
  have hc := hfc.mono h24
  have hi := hfi.mono h24
  have hd := hfd.mono h24'
  -- the argument of the derivative
  have hop : IsOpen (halfDisk 4) := N26_2.isOpen_halfDisk 4
  have hqc : ContinuousOn (deriv f) (halfDisk 2) := (hfd.deriv hop).continuousOn.mono h24'
  have hne : ∀ z ∈ halfDisk 2, deriv f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn hop hfd (hfi.mono subset_closure) (h24' hz)
  have hI : Complex.I ∈ halfDisk 2 :=
    ⟨show 0 < Complex.I.im by norm_num, mem_ball_zero_iff.2 (by norm_num)⟩
  have hconv : Convex ℝ (halfDisk 2) := (convex_halfSpace_im_gt 0).inter (convex_ball 0 2)
  have hθ : ArgOf (deriv f Complex.I).arg (deriv f Complex.I) :=
    ⟨hne _ hI, (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  obtain ⟨α, hα, hαa, -⟩ := IGBlueprint.N27_4LandingAngle.exists_lift (hconv.starConvex hI) hI hqc hne hθ
  have hlift : Lift (halfDisk 2) f α := ⟨hα, hαa⟩
  obtain ⟨L, hL, hLt⟩ := exists_pairLift_matching_arg hc hi hd hlift
  -- the two banks
  have htx : Tendsto a.pos (𝓝[>] s₀) (𝓝 (f 0)) := by
    rw [hzero]
    exact (hS.conta.continuousAt (Ico_mem_nhds hold.1 hs1)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hty : Tendsto b.pos (𝓝[<] t₁) (𝓝 (f 0)) := by
    rw [hzero, hbase]
    exact (hS.contb.continuousAt (Ico_mem_nhds hlate.1 ht1)).tendsto.mono_left
      nhdsWithin_le_nhds
  obtain ⟨x, hx0, hx⟩ := ray_param44 hfc hfi htx hfront
  obtain ⟨y, hy0, hy⟩ := ray_param44 hfc hfi hty hback
  let V : Sector := ⟨2, f, L⟩
  have hreal : V.realizes e a b s₀ t₁ x y :=
    ⟨two_pos, hc, hi, hd, hL, hzero, hzero.trans hbase, hx0, hy0, hx, hy⟩
  -- calibration of the turn
  let b' : Passage := { b with I := univ }
  have hbt : b'.localArc t₁ := by
    have hm : 0 < min t₁ (1 - t₁) := lt_min hlate.1 (sub_pos.2 ht1)
    have hsub : Icc (t₁ - min t₁ (1 - t₁) / 2) (t₁ + min t₁ (1 - t₁) / 2) ⊆ Ico 0 1 := by
      intro z hz
      have h1 := min_le_left t₁ (1 - t₁)
      have h2 := min_le_right t₁ (1 - t₁)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    refine ⟨min t₁ (1 - t₁) / 2, half_pos hm, subset_univ _, hS.contb.mono hsub,
      hS.injb.mono hsub, hS.secb.1.mono fun p hp => ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩,
      fun p hp => hS.secb.2 p ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩⟩
  have hreal' : V.realizes e a b' s₀ t₁ x y := hreal
  obtain ⟨n, hn⟩ := exists_calibrated_shift hbt hreal'
  have hW : V.withLift α := ⟨hlift, hLt⟩
  have hreals : (shiftSector V n).realizes e a b s₀ t₁ x y :=
    ⟨two_pos, hc, hi, hd, pairLift_shiftSector hL n, hzero, hzero.trans hbase, hx0, hy0,
      hx, hy⟩
  have hs₀u : s₀ < u := hold.2.trans_lt hu
  have htw : t₁ < w := hlate.2.trans_lt hw.1
  refine ⟨⟨shiftSector V n, fun z => α z + (n : ℝ) * fullTurn, s₀, t₁, w⟩, ?_,
    ⟨hold.2, ⟨hlate.2, hw.1⟩, hq.2.2, hcontact⟩, hw.2, hiso, M, P, i, f, hM, hMc, hMr, hP, hPi,
    hMP, fun z _ => rfl, hfc, hfi, hfd, hfM, hfo, hfe, hfdis, hfeq⟩
  have hgs : a.gateArc s₀ :=
    ⟨hold.1, hs1, hau.2.2.1.mono (Icc_subset_Icc_right hs₀u.le),
      hau.2.2.2.mono_left (Ioc_subset_Ioc_right hs₀u.le)⟩
  have hgw : b.gateArc w :=
    ⟨hlate.1.trans htw, hw.2.trans hbv.2.1, hbv.2.2.1.mono (Icc_subset_Icc_right hw.2.le),
      hbv.2.2.2.mono_left (Ioc_subset_Ioc_right hw.2.le)⟩
  refine ⟨rfl, withLift_shiftSector hW n, hgs, hgw, ⟨hlate.1, htw⟩, ⟨x, y, hreals, hn⟩,
    fun z hz => hC.1 (hMc (interior_subset (hfM (h24 hz)))),
    ⟨u, hs₀u, hau, hfdis.mono_left (image_mono h24'), ?_⟩, ?_,
    fun t' ht' => hwin (mem_image_of_mem _ ht'), hwc⟩
  · exact (image_mono (image_mono (inter_subset_inter_right _
      (Icc_subset_Icc (by norm_num) (by norm_num))))).trans hfo
  · exact (image_mono (image_mono (inter_subset_inter_right _
      (Icc_subset_Icc (by norm_num) (by norm_num))))).trans hfe

end IGBlueprint.Lib.N34_4
