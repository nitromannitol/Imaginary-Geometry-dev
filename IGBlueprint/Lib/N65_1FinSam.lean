import IGBlueprint.Lib.N65_1FinNer
import IGBlueprint.Lib.N65_1FinRf2
import IGBlueprint.Lib.N65_1FinMrk
import IGBlueprint.Lib.N14_3Recovery
import IGBlueprint.Lib.N62_8FinDetFol
import InteractingSLE.Spec.Sec6.DrivingCriterion

/-!
# Node 65.1: two paths which agree have the same times

`seg_unique`: two regular stages with the same directed segment have the same times, tips and drivers. `same_upto`: two samples whose fields agree on a
window have the same tips and drivers as long as the first path stays in the window.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N63_6Fin (Sym Follow lft hd)
open IGBlueprint.Lib.N62_8Fin (Carrier Goes Reads)
open IGBlueprint.Lib.N27_4Fin (drv_cont drv_zero trace_eta)
open QuantumZipper (fwdHull Hbar)

variable {w w' : Word} {a a' : Stage}

theorem seg_times (h : Reg w a) (h' : Reg w' a') {T T' : ℝ≥0} (hT : 0 < T) (hl : (T : ℝ≥0∞) ≤ a.life) (he : a.segment T = a'.segment T') :
    ∃ Θ : ℝ≥0 → ℝ≥0, Monotone Θ ∧ ∀ s ≤ T, Θ s ≤ T' ∧ a'.η (Θ s) = a.η s := by
  obtain ⟨R, h1, h2⟩ := h.segment_eq T
  obtain ⟨R', h1', h2'⟩ := h'.segment_eq T'
  have hT' : (0:ℝ) < T := hT
  have e1 : ((T:ℝ) * ((1 : unitInterval) : ℝ)).toNNReal = T := by simp
  have e0 : ((T:ℝ) * ((0 : unitInterval) : ℝ)).toNNReal = 0 := by simp
  obtain ⟨S, hS, hS'⟩ := N62_8Fin.exists_match (p := R) (q := R') (by rw [← h1, ← h1', he]) (u₀ := 1) (by
    rw [h2, h2, e1, e0]
    intro h3
    exact hT.ne' (h.inj hl (show ((0:ℝ≥0):ℝ≥0∞) ≤ a.life by simp) (OnePoint.coe_injective h3)))
  have hq : Monotone fun s : ℝ≥0 => projIcc (0:ℝ) 1 zero_le_one ((s:ℝ)/T) := fun s t hst =>
    monotone_projIcc _ (div_le_div_of_nonneg_right (NNReal.coe_le_coe.2 hst) hT'.le)
  refine ⟨fun s => ((T':ℝ) * (S (projIcc (0:ℝ) 1 zero_le_one ((s:ℝ)/T)) : ℝ)).toNNReal, fun s t hst => ?_, fun s hs => ⟨?_, ?_⟩⟩
  · exact Real.toNNReal_mono (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 (hS (hq hst))) T'.coe_nonneg)
  · exact Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T'.coe_nonneg (S _).2.2)
  · have h3 := hS' (projIcc (0:ℝ) 1 zero_le_one ((s:ℝ)/T))
    rw [h2, h2'] at h3
    have e2 : ((T:ℝ) * ((projIcc (0:ℝ) 1 zero_le_one ((s:ℝ)/T) : unitInterval) : ℝ)).toNNReal = s := by
      rw [projIcc_of_mem zero_le_one (show (s:ℝ)/T ∈ Icc (0:ℝ) 1 from
        ⟨by positivity, (div_le_one hT').2 (NNReal.coe_le_coe.2 hs)⟩)]
      show ((T:ℝ) * ((s:ℝ)/T)).toNNReal = s
      rw [mul_div_cancel₀ _ hT'.ne', Real.toNNReal_coe]
    rw [e2] at h3
    exact OnePoint.coe_injective h3

theorem hull_eq (h : Reg w a) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) : fwdHull a.toDrive.realDriver t = fillH (a.η '' Icc 0 t) :=
  Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace h.gen.1 ht

/-- **Stages with the same segment.** -/
theorem seg_unique (h : Reg w a) (h' : Reg w' a') {T T' : ℝ≥0} (hT : 0 < T) (hl : (T : ℝ≥0∞) < a.life) (hT' : 0 < T') (hl' : (T' : ℝ≥0∞) < a'.life)
    (he : a.segment T = a'.segment T') : T = T' ∧ ∀ s ≤ T, a.η s = a'.η s ∧ a.W s = a'.W s := by
  obtain ⟨Θ, m1, h1⟩ := seg_times h h' hT hl.le he
  obtain ⟨Φ, m2, h2⟩ := seg_times h' h hT' hl'.le he.symm
  have lv : ∀ {s : ℝ≥0}, s ≤ T → (s : ℝ≥0∞) < a.life := fun hs => (ENNReal.coe_le_coe.2 hs).trans_lt hl
  have lv' : ∀ {s : ℝ≥0}, s ≤ T' → (s : ℝ≥0∞) < a'.life := fun hs => (ENNReal.coe_le_coe.2 hs).trans_lt hl'
  have k1 : ∀ s ≤ T, Φ (Θ s) = s := fun s hs => by
    obtain ⟨a1, a2⟩ := h1 s hs
    obtain ⟨b1, b2⟩ := h2 _ a1
    exact h.inj (lv b1).le (lv hs).le (b2.trans a2)
  have k2 : ∀ s ≤ T', Θ (Φ s) = s := fun s hs => by
    obtain ⟨a1, a2⟩ := h2 s hs
    obtain ⟨b1, b2⟩ := h1 _ a1
    exact h'.inj (lv' b1).le (lv' hs).le (b2.trans a2)
  have tr : ∀ s ≤ T, a.η '' Icc 0 s = a'.η '' Icc 0 (Θ s) := fun s hs => by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨Θ r, ⟨zero_le, m1 hr.2⟩, (h1 r (hr.2.trans hs)).2⟩
    · rintro ⟨r, hr, rfl⟩
      have h3 := h2 r (hr.2.trans (h1 s hs).1)
      exact ⟨Φ r, ⟨zero_le, (m2 hr.2).trans (k1 s hs).le⟩, h3.2⟩
  have hW := drv_cont h
  have hW' := drv_cont h'
  have hW0 := drv_zero h
  have hW0' := drv_zero h'
  have key : ∀ s ≤ T, Θ s = s ∧ fwdHull a.toDrive.realDriver s = fwdHull a'.toDrive.realDriver s := fun s hs => by
    have e1 : fwdHull a.toDrive.realDriver s = fwdHull a'.toDrive.realDriver (Θ s) := by
      rw [hull_eq h (lv hs), hull_eq h' (lv' (h1 s hs).1), tr s hs]
    have e2 : (⟨fwdHull a.toDrive.realDriver s, isHPHull_fwdHull hW s.coe_nonneg⟩ : HPHull) =
        ⟨fwdHull a'.toDrive.realDriver (Θ s), isHPHull_fwdHull hW' (Θ s).coe_nonneg⟩ := Subtype.ext e1
    have e3 := congrArg HPHull.hcap e2
    rw [hcap_fwdHull hW hW0 s.coe_nonneg, hcap_fwdHull hW' hW0' (Θ s).coe_nonneg] at e3
    have e4 : Θ s = s := NNReal.eq (by linarith)
    exact ⟨e4, by rw [e1, e4]⟩
  have hTT : T = T' := le_antisymm ((key T le_rfl).1 ▸ (h1 T le_rfl).1) (by
    have h3 := (h2 T' le_rfl).1
    have h4 := k2 T' le_rfl
    rw [(key _ h3).1] at h4
    rwa [h4] at h3)
  have hd := Sec6.eqOn_of_fwdHull_eq hW hW' hW0 hW0' T.coe_nonneg fun s hs => by
    have h3 := (key ⟨s, hs.1⟩ (NNReal.coe_le_coe.1 hs.2)).2
    exact h3
  refine ⟨hTT, fun s hs => ⟨?_, ?_⟩⟩
  · have h3 := (h1 s hs).2
    rw [(key s hs).1] at h3; exact h3.symm
  · have h3 := hd (show (s:ℝ) ∈ Icc (0:ℝ) T from ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩)
    show a.W s = a'.W s
    have h4 : a.W (s:ℝ).toNNReal = a'.W (s:ℝ).toNNReal := h3
    rwa [Real.toNNReal_coe] at h4

/-- What `exists_mark` gives for a set of samples. -/
structure MarkSet (k : ℝ) (U : Set (Word × (Curve × HField))) : Prop where
  car : Carrier k U
  good : ∀ p ∈ U, Goes p.1 p.2.1 ∧ Reads k p.1 p.2.2
  same : ∀ p ∈ U, ∀ q ∈ U, ∀ (L θ L' θ' : ℂ → ℂ) (c : ℝ), Sym L θ → Sym L' θ' →
      coordField (hCap 1) L (fun u => (θ u).im) (chi k) p.2.2 = coordField (hCap 1) L' (fun u => (θ' u).im) (chi k) (shift q.2.2 c) →
      (∀ u ∈ Ioo (-1:ℝ) 1, (L u).re ∉ p.1.marks → (L' u).re ∉ q.1.marks → p.1.heights k (L u).re = q.1.heights k (L' u).re + c) ∧
      (c = 0 → ∀ r ∈ Ioo (0:ℝ) 1, Follow L L' p.2.1 q.2.1 r)

theorem exists_markSet {k : ℝ} (hk : flowing k) : ∃ U, MarkSet k U := by
  obtain ⟨U, h1, h2, h3⟩ := exists_mark hk
  exact ⟨U, h1, h2, h3⟩

theorem hcap_pts : points (hCap 1) = halfDisk 1 := N6_3Arg.points_hCap 1

/-- **Two samples whose fields agree on a window** follow each other as long as the first path stays in the window. -/
theorem same_upto {k : ℝ} {U : Set (Word × (Curve × HField))} (hU : MarkSet k U) {h h' : HField} (ha : Reg w a) {v v' : Word} (hp : (v, (a.path, h)) ∈ U)
    (ha' : Reg w' a') (hl' : a'.life = ⊤) (hq : (v', (a'.path, h')) ∈ U) {L θ : ℂ → ℂ} (S : Sym L θ) (hV : IsOpen (L '' ball 0 1))
    (hA : Agr (L '' ball 0 1) h h') {T : ℝ≥0} (hT : 0 < T) (hl : (T : ℝ≥0∞) < a.life) (hin : a.η '' Icc 0 T ⊆ L '' ball 0 1) :
    ∀ s ≤ T, a.η s = a'.η s ∧ a.W s = a'.W s := by
  have hLb : ContinuousOn L (ball 0 1) := S.hol.continuousOn
  have hF := hA.coord hV (W := hCap 1) (f := L) (a := fun u => (θ u).im) (chi k)
    (by rw [hcap_pts]; exact S.hol.mono inter_subset_right) (by rw [hcap_pts]; exact S.inj.mono inter_subset_right)
    (by rw [hcap_pts]; exact fun z hz => ⟨S.maps hz, z, hz.2, rfl⟩)
    (by rw [hcap_pts]; exact Complex.continuous_im.comp_continuousOn (S.thol.continuousOn.mono inter_subset_right))
  have hfol := (hU.same _ hp _ hq L θ L θ 0 S S (by rw [N25_2Pin.shift_zero]; exact hF)).2 rfl
  -- a smaller disk
  have hK : IsCompact (a.η '' Icc 0 T) := isCompact_Icc.image ha.cont
  obtain ⟨n, hn⟩ : ∃ n, a.η '' Icc 0 T ⊆ L '' ball 0 (rn n) := by
    refine hK.elim_directed_cover (fun n => L '' ball 0 (rn n))
      (fun n => QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (S.hol.mono (rn_sub n)) (S.inj.mono (rn_sub n))) (fun z hz => ?_)
      (Monotone.directed_le fun n m hnm => image_mono (ball_subset_ball (rn_mono hnm)))
    obtain ⟨u, hu, rfl⟩ := hin hz
    rw [mem_ball_zero_iff] at hu
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hu)
    refine mem_iUnion.2 ⟨n, u, mem_ball_zero_iff.2 ?_, rfl⟩
    have : 1/((n:ℝ)+2) ≤ 1/((n:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    unfold rn; linarith
  have hcl := StrongMarkov.cl_mem a T
  have hla : 0 < a.life := pos_of_gt hl
  have hpart := N4_6PrefixGeom.segment_eq_part_alive ha.gen (N4_6PrefixGeom.clock_raw_pos_alive ha.gen ha.fr.1 ha.zero hla) T
  obtain ⟨d, -, -, hd2, t', ht', hd3⟩ := hfol (rn n) (rn_mem n) (StrongMarkov.cl a T) hcl (by
    show a.path.run '' Icc 0 (StrongMarkov.cl a T) ⊆ _
    rw [← N15_1.trace_part _ le_rfl hcl.1 hcl.2, ← hpart]
    intro p hp
    have hg : p ≠ pole := by
      rintro rfl
      exact (ha.geo hT hl.le).fin hp
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hg
    | coe z =>
      have h1 := (trace_eta ha hT).1 hp
      obtain ⟨u, hu, h2⟩ := hn h1
      refine ⟨u, ⟨?_, (mem_ball_zero_iff.1 hu).le⟩, by show pt (L u) = pt z; rw [h2]⟩
      refine N63_6Fin.im_of (N63_6Fin.of_sym S) (rn_sub n hu) ?_
      rw [h2]
      obtain ⟨s, -, rfl⟩ := h1
      exact N63_6Fin.eta_bar ha s)
  have he : a.segment T = a'.path.part 0 t' := by rw [hpart, ← hd2, hd3]
  have hla' : 0 < a'.life := by rw [hl']; exact ENNReal.zero_lt_top
  have hfin : a'.path.run t' = pt (a.η T) := by rw [← N31_6.finish_part a'.path 0 t', ← he, N40_1Fin.seg_finish ha]
  have ht1 : t' < 1 := lt_of_le_of_ne ht'.2 fun h1 => by
    rw [h1] at hfin
    exact OnePoint.infty_ne_coe _ ((ha'.path_facts hla' hl').2.1.symm.trans hfin)
  obtain ⟨τ, a1, a2, a3⟩ := N4_6LandingDensity.exists_alive_time_of_run ha'.gen ha'.fr.1 ha'.zero hla' ⟨ht'.1, ht1⟩
  rw [← a2, ← N4_6PrefixGeom.segment_eq_part_alive ha'.gen (N4_6PrefixGeom.clock_raw_pos_alive ha'.gen ha'.fr.1 ha'.zero hla') τ] at he
  have h0 : 0 < τ := pos_iff_ne_zero.2 fun h0 => by
    have h1 := hfin.symm.trans a3
    rw [h0, ha'.gen.1.1, ← ha.gen.1.1] at h1
    exact hT.ne' (ha.inj hl.le (show ((0:ℝ≥0):ℝ≥0∞) ≤ a.life by simp) (OnePoint.coe_injective h1))
  exact (seg_unique ha ha' hT hl h0 a1 he).2

end IGBlueprint.Lib.N65_1Fin
