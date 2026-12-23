import IGBlueprint.Lib.PullAddCongr
import IGBlueprint.Lib.N72_2FinFpB
import IGBlueprint.Lib.N72_8FinOryCal

/-!
# Node 72.8, `OldRay`: the frames with their argument

`Wide p e ω`: the argument `ω` of the frame `e` is continuous up to the circle and is `0` at the start of the path. `followStep'`: the frames of 72.2 have such an argument.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo.Ory

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N31_1Fin (img img_bij psh pull_mean)
open IGBlueprint.Lib.N72_8Fin.Ory (Reads)

/-- The argument `ω` of a frame, up to the circle. -/
structure Wide (p : ConeProfile) (e : Frame) (ω : ℂ → ℝ) : Prop where
  reads : Reads p e ω
  cont : ContinuousOn ω {v | pt v ∈ e.O ∧ ‖v‖ ≤ 1}
  arg : ∀ v, pt v ∈ e.O → ‖v‖ ≤ 1 → ArgOf (ω v) v
  one : ω 1 = 0

variable {o : Wop}

/-- (ADAPTED COPY of `win_read`, with the argument itself in the text.) -/
theorem wide_read (g : Geo o) (hw : o.a.w = 0) {q b C : ℝ} (hC : calC o q C 0 = -(2 * Real.pi * chi q)) :
    ContinuousOn (fun v => aw o (o.inv v)) (Ow o ∩ {v | ‖v‖ ≤ 1}) ∧ (∀ v ∈ Ow o, ‖v‖ ≤ 1 → ArgOf (aw o (o.inv v)) v) ∧ aw o (o.inv 1) = 0 ∧
    ∀ h : DiskField, coordField (ovw o) (localCoord (InverseOn (chS o) (closure half))) (thw o) (chi q) (XF g q b C h) =
      restrictField (ovw o) h + regular (ovw o) (fun v => o.a.strength q * aw o (o.inv v) + b * Real.log ‖v‖) := by
  have hz := g.z_pos
  have hP := points_ovw g
  have hle : ovw o ≤ dWin := fun v hv => by
    have : v ∈ points (ovw o) := hv
    rw [hP] at this
    show v ∈ points dWin
    rw [N36_2Fin.Rad.points_dWin]; exact this.1
  have hca : ∀ v, ‖v‖ ≤ 1 → v ∈ Ow o → ContinuousAt (fun v => aw o (o.inv v)) v := fun v hv hvO => by
    have hi := (diff_inv hvO.1).continuousAt
    have h1 := (contAt_poleLog g (inv_pt hz hv hvO.1)).comp_of_eq hi rfl
    have h2 := ((g.br_cont _ hvO.2).continuousAt (g.open_N.mem_nhds hvO.2)).comp_of_eq hi rfl
    exact (continuousAt_const.add (Complex.continuous_im.continuousAt.comp h2)).sub (Complex.continuous_im.continuousAt.comp h1)
  have hn : ∀ v ∈ D ∩ Ow o, ‖v‖ ≤ 1 := fun v hv => by
    have : ‖v‖ < 1 := by simpa [D] using hv.1
    exact this.le
  have hvz : ∀ v ∈ D ∩ Ow o, v ≠ 0 := fun v hv h => zero_notMem g (by rw [← h]; exact hv.2)
  have hne : ∀ v ∈ D ∩ Ow o, o.inv v ≠ o.z := fun v hv h => z_notMem g (by rw [← h]; exact hv.2.2)
  refine ⟨fun v hv => (hca v hv.2 hv.1).continuousWithinAt, fun v hv hv1 => ?_, ?_, fun h => ?_⟩
  · have hz0 : v ≠ 0 := fun h => zero_notMem g (by rw [← h]; exact hv)
    refine ⟨hz0, ?_⟩
    have h1 := (f_polar g hv.2 (inv_pt hz hv1 hv.1) fun h => z_notMem g (by rw [← h]; exact hv.2)).1
    rwa [f_inv hz hv.1] at h1
  · have h1 : (1 : ℂ) ≠ o.poleImage := by rw [← f_zero hz hw]; exact f_ne_pole hz (by simp)
    have h3 : o.inv 1 = 0 := by rw [← f_zero hz hw]; exact inv_f hz (by simp)
    have h4 : (1 : ℂ) ∈ Ow o := ⟨h1, by rw [h3]; exact g.zero_N⟩
    have h7 := g.br_real 0 (by simpa using g.zero_N)
    simp only [Complex.ofReal_zero] at h7
    rw [h3, aw, hw, h7]; simp [poleLog]
  · have he : EqOn (localCoord (InverseOn (chS o) (closure half))) o.inv (points (ovw o)) := fun v hv => by
      rw [hP] at hv; exact loc_inverse hz hv.1
    have hL : ContinuousOn (fun v => -chi q * thw o v) (points (ovw o)) := by
      rw [hP]; exact fun v hv => (continuousAt_const.mul (contAt_thw g (hn v hv) hv.2.1)).continuousWithinAt
    unfold coordField
    rw [PullAddCongr.pullAdd_congr he, XF, pull_mean (inv_diffOn hz) (inv_inj' hz) (inv_maps hz) hle hL (continuousOn_cH g q b C) _
      (push_push hz h)]
    congr 1
    refine N29_12Fin.regular_congr fun v hv => ?_
    rw [hP] at hv
    show cH g q b C (o.inv v) + -chi q * thw o v = _
    rw [cH_win g q b C hv.2.2 (f_inv_D hz hv.1).2 (hne v hv), hC, (f_inv_D hz hv.1).1]
    unfold thw
    ring

theorem wide_frm {p : ConeProfile} {e : ℝ} (hp : p.good) (T : Tie p e o) : Wide p (frm p e T.geo) (fun v => aw o (o.inv v)) := by
  have g := T.geo
  have hw : o.a.w = 0 := by rw [T.word]; rfl
  obtain ⟨h1, h2, h3, h4⟩ := wide_read g hw (q := p.K) (b := -p.b) (C := p.C) (tie_const hp T)
  have hO : ∀ v, pt v ∈ pt '' Ow o → v ∈ Ow o := fun v ⟨u, hu, e⟩ => by rwa [OnePoint.coe_injective e] at hu
  have hP : ∀ v ∈ points (ovw o), v ∈ Ow o ∧ ‖v‖ ≤ 1 := fun v hv => by
    rw [points_ovw g] at hv
    have : ‖v‖ < 1 := by simpa [D] using hv.1
    exact ⟨hv.2, this.le⟩
  refine ⟨⟨h1.mono hP, fun v hv => h2 v (hP v hv).1 (hP v hv).2, fun h => (h4 h).trans ?_⟩, h1.mono fun v hv => ⟨hO v hv.1, hv.2⟩,
    fun v hv hv1 => h2 v (hO v hv) hv1, h3⟩
  have hs : o.a.strength p.K = p.circular.strength p.K := by
    unfold CircleWord.strength
    rw [circ_total, T.word, marked_total]
  rw [hs]
  show _ = restrictField (ovw o) h + regular (ovw o) _
  congr 2
  funext v
  ring

variable {p : ConeProfile}

/-- **The frames of 72.2 with their argument.** (ADAPTED COPY of `Fo.followStep`.) -/
theorem followStep' : ∀ p : ConeProfile, p.good → -2 < p.c → ∃ E : Set Frame, E.Countable ∧ (∀ d ∈ E, d.Good p ∧ ∃ ω, Wide p d ω) ∧
    ∀ᵐ x ∂markedLaw p, ∀ t, x.1.untouched (markedWord p) t → ∃ d ∈ E, (x.1.arc t).trace ⊆ d.O ∧
      planarFill (x.1.arc t).trace ∩ disc ⊆ d.O ∧ cis d.e ∈ closure (x.1.dom t) \ x.1.trace t ∧
      ∃ τ ∈ Icc (0 : ℝ) 1, x.1.arc t = ((d.path p.K x.2).part 0 τ).map d.chart := by
  intro p hp hc
  obtain ⟨S₀, hS₀, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ
  obtain ⟨Q, hQ, hQd⟩ := TopologicalSpace.exists_countable_dense ℂ
  set S : Set ℝ := S₀ \ range (markedWord p).gap with hS
  have hSc : S.Countable := hS₀.mono sdiff_subset
  have hSD : _root_.Dense S := hSd.sdiff_finite (finite_range _)
  have hSm : ∀ e ∈ S, e ∈ Ioo 0 (2 * Real.pi) → ¬circleMark p e := fun e he hI hm => he.2 ((gap_iff hI).2 hm)
  have := hSc.to_subtype
  have := hQ.to_subtype
  let ι := S × List Q × ℚ × ℚ
  let L : ι → List ℂ := fun i => i.2.1.map Subtype.val
  let G : ι → Set Frame := fun i => {d | ∃ (he : (i.1 : ℝ) ∈ Ioo 0 (2 * Real.pi)) (h : Pw (ze i.1) (L i) i.2.2.1 i.2.2.2),
    d = frm p i.1 (tie_wp hp he (hSm _ i.1.2 he) h).geo}
  have hG : ∀ i, (G i).Countable := fun i => by
    refine Set.Subsingleton.countable ?_
    rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
    rfl
  refine ⟨⋃ i, G i, countable_iUnion hG, fun d hd => ?_, ?_⟩
  · obtain ⟨i, he, h, rfl⟩ := mem_iUnion.1 hd
    exact ⟨frm_good hp hc (tie_wp hp he (hSm _ i.1.2 he) h), _, wide_frm hp (tie_wp hp he (hSm _ i.1.2 he) h)⟩
  have hae : ∀ᵐ x ∂markedLaw p, ∀ i : ι, ∀ (he : (i.1 : ℝ) ∈ Ioo 0 (2 * Real.pi)) (h : Pw (ze i.1) (L i) i.2.2.1 i.2.2.2),
      Reg (wp (markedWord p) (ze i.1) (L i) i.2.2.1 i.2.2.2) x.1 ∧ ∀ t ≤ (wp (markedWord p) (ze i.1) (L i) i.2.2.1 i.2.2.2).time x.1,
        ∃ τ ∈ Icc (0 : ℝ) 1, x.1.arc t = (((frm p i.1 (tie_wp hp he (hSm _ i.1.2 he) h).geo).path p.K x.2).part 0 τ).map
          (chS (wp (markedWord p) (ze i.1) (L i) i.2.2.1 i.2.2.2)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun he => ae_all_iff.2 fun h => ?_
    exact (tie_follow hp hc (tie_wp hp he (hSm _ i.1.2 he) h)).2
  filter_upwards [hae, lifeStep p hp hc] with x hx hW t hu
  have hr : Whole x.1 := hW.1
  obtain ⟨e, heS, l, M, c, he, hl, hPw, hef, hV, hfill⟩ := cover_det hr hu hSD hQd
  obtain ⟨l', rfl⟩ : ∃ l' : List Q, l'.map Subtype.val = l :=
    ⟨l.attach.map fun q => ⟨q.1, hl q.1 q.2⟩, by simp [List.map_map, Function.comp_def]⟩
  let i : ι := (⟨e, heS⟩, l', M, c)
  obtain ⟨hReg, hτ⟩ := hx i he hPw
  have T := tie_wp hp he (hSm _ heS he) hPw
  have ht : t ≤ (wp (markedWord p) (ze e) (l'.map Subtype.val) M c).time x.1 := by
    by_contra hcon
    exact (hReg.exit_spec T.geo).2.2.1 (hV _ (not_le.1 hcon).le)
  refine ⟨frm p e T.geo, mem_iUnion.2 ⟨i, he, hPw, rfl⟩, ?_, ?_, hef, hτ t ht⟩
  · rw [hr.arc_trace]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨x.1.tip s, ⟨fun h => ?_, ?_⟩, rfl⟩
    · rw [← T.pole] at h
      exact hef.2 (by rw [← h]; exact ⟨s, hs, rfl⟩)
    · have h1 := hV s hs.2
      exact ⟨by linarith [h1.1, hPw.M_pos], by linarith [h1.2, hPw.c_pos]⟩
  · rw [hr.arc_trace]; exact hfill

end IGBlueprint.Lib.N72_2Fin.Fo.Ory
