import IGBlueprint.Lib.N72_3FinRun
import IGBlueprint.Lib.N72_2FinFpB
import IGBlueprint.Lib.N57_1Fin
import IGBlueprint.Lib.N47_3FinFst

/-!
# Node 72.5, `TipStep`: from a radial path to a chord

`to_rad`: from the disk law to the radial law. `cover_pole`: the window for a given pole. `chord_of`: what holds for almost every chord of the word of an
opening holds for a chord whose prefix, in the chart, is the radial path, as long as the pole is on the free arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair
open IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N72_2Fin.Fo
open IGBlueprint.Lib.N47_2Fin (Whole)

/-- (ADAPTED COPY of `N72_3Fin.to_path`.) -/
theorem to_rad {q β C : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.ordered) {A : Radial → Prop} (h : ∀ᵐ x ∂diskK q β C a, A x.1) :
    ∀ᵐ r ∂radial q (β / √q) a, A r := by
  have hc : ∀ᵐ r ∂radial q (β / √q) a, r ∈ N21_3.Cset := RepDisk.ae_cont hq ha
  have hP : IsProbabilityMeasure (radial q (β / √q) a) := N24_2Fin.prob_radial hq ha
  have hm : (diskK q β C a).map Prod.fst = radial q (β / √q) a := ((N35_2Fin.diskK_spec q β C hq).2 _ ha).1.1
  have hfm : AEMeasurable (Prod.fst : DiskPair → Radial) (diskK q β C a) := measurable_fst.aemeasurable
  have hJ : IsProbabilityMeasure (diskK q β C a) := (Measure.isProbabilityMeasure_map_iff hfm).1 (hm ▸ hP)
  have hcx : ∀ᵐ x ∂diskK q β C a, x.1 ∈ N21_3.Cset := by rw [← hm] at hc; exact ae_of_ae_map hfm hc
  set J' := (diskK q β C a).map N24_2Fin.pc with hJ'
  have hJ'p : IsProbabilityMeasure J' := (Measure.isProbabilityMeasure_map_iff N24_2Fin.measurable_pc.aemeasurable).2 hJ
  have e1 : J'.map N24_2Fin.pd = diskK q β C a := by
    rw [hJ', Measure.map_map N24_2Fin.measurable_pd N24_2Fin.measurable_pc]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [hcx] with x hx
    exact N24_2Fin.pd_pc hx
  have h1 : ∀ᵐ y ∂J', A (N24_2Fin.pd y).1 := by
    rw [← e1] at h; exact ae_of_ae_map N24_2Fin.measurable_pd.aemeasurable h
  have h2 : ∀ᵐ c ∂J'.map Prod.fst, A (decodeRadial c) := AeFactor.ae_map_of_ae measurable_fst (p := fun c => A (decodeRadial c)) h1
  have e2 : J'.map Prod.fst = (radial q (β / √q) a).map encodeRadial := by
    rw [← hm, hJ', Measure.map_map measurable_fst N24_2Fin.measurable_pc, Measure.map_map measurable_encodeRadial measurable_fst]
    rfl
  rw [e2] at h2
  filter_upwards [ae_of_ae_map measurable_encodeRadial.aemeasurable h2, hc] with r h3 h4
  rwa [decodeRadial_encode h4] at h3

/-- The opening of a word with the pole at the angle `e`. -/
def opb (b : CircleWord) (e : ℝ) : Opening := ⟨b, ze e, 0, 0⟩

theorem opb_pole {b : CircleWord} (hw : b.w = 0) (e : ℝ) : (opb b e).poleImage = cis e := by
  have h := ze_pole (p := ⟨0, 0, 0, .bare, 0⟩) e [] 0 0
  rw [← h]
  show cis b.w * star (ze e) / ze e = cis 0 * star (ze e) / ze e
  rw [hw]

/-- **The window of a given pole.** (ADAPTED COPY of the first part of `Fo.cover_det`.) -/
theorem cover_pole {b : CircleWord} (hw : b.w = 0) {r : Radial} (hr : Whole r) {t : ℝ≥0} {e : ℝ} (he : e ∈ Ioo 0 (2 * Real.pi))
    (hef : cis e ∈ closure (r.dom t) \ r.trace t) {Q : Set ℂ} (hQ : Dense Q) : ∃ l : List ℂ, ∃ M c : ℚ, (∀ q ∈ l, q ∈ Q) ∧ Pw (ze e) l M c ∧
      ∀ s ≤ t, (wp b (ze e) l M c).inv (r.tip s) ∈ Vp (ze e) l M c := by
  set o : Opening := ⟨b, ze e, 0, 0⟩ with ho
  have hz : 0 < o.z.im := ze_im he
  have hP : o.poleImage = cis e := opb_pole hw e
  have hcomp := w_compact hr t
  have hTne : ∀ v ∈ r.trace t, v ≠ o.poleImage := fun v hv h => hef.2 (by rw [← hP, ← h]; exact hv)
  have hTn : ∀ v ∈ r.trace t, ‖v‖ ≤ 1 := by rintro _ ⟨s, -, rfl⟩; exact w_norm hr s
  have hdD : ∀ v ∈ r.dom t, v ∈ D ∧ v ∉ r.trace t := fun v hv => by
    rw [w_dom hr] at hv
    have h1 : v ∈ D \ r.trace t := connectedComponentIn_subset _ _ hv
    exact h1
  set A : Set ℂ := o.inv '' r.trace t with hA
  have hAc : IsCompact A := hcomp.image_of_continuousOn fun v hv => (diff_inv (o := wp b (ze e) [] 0 0) (hTne v hv)).continuousAt.continuousWithinAt
  have hAim : ∀ w ∈ A, 0 ≤ w.im := by
    rintro _ ⟨v, hv, rfl⟩
    exact inv_pt (o := wp b (ze e) [] 0 0) hz (hTn v hv) (hTne v hv)
  set U : Set ℂ := o.inv '' r.dom t with hU
  have hUeq : U = {w : ℂ | 0 < w.im} ∩ o.f ⁻¹' r.dom t := by
    ext w; constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨h1, h2⟩ := f_inv_D hz (hdD v hv).1
      exact ⟨h2, by rw [mem_preimage, h1]; exact hv⟩
    · rintro ⟨h1, h2⟩
      exact ⟨o.f w, h2, inv_f hz (le_of_lt h1)⟩
  have hUo : IsOpen U := by
    rw [hUeq]
    exact (fbij hz).1.continuousOn.isOpen_inter_preimage hWin.isOpen (w_open hr t)
  have hUc : IsPreconnected U := by
    refine IsPreconnected.image ?_ _ fun v hv => ?_
    · rw [w_dom hr]; exact isPreconnected_connectedComponentIn
    · exact (diff_inv (o := wp b (ze e) [] 0 0) (ne_pole (o := wp b (ze e) [] 0 0) hz (hdD v hv).1)).continuousAt.continuousWithinAt
  have hUH : ∀ w ∈ U, 0 < w.im := fun w hw => by rw [hUeq] at hw; exact hw.1
  have hUA : Disjoint U A := by
    refine Set.disjoint_left.2 ?_
    rintro _ hw ⟨v, hv, rfl⟩
    rw [hUeq] at hw
    have h1 : o.f (o.inv v) ∈ r.dom t := hw.2
    rw [f_inv hz (hTne v hv)] at h1
    exact (hdD v h1).2 hv
  obtain ⟨R, hR⟩ := hAc.isBounded.exists_norm_le
  obtain ⟨w₁, hw₁, hR₁⟩ : ∃ w ∈ U, R < ‖w‖ := by
    by_contra hcon
    push Not at hcon
    have hK : IsCompact (o.f '' (closedBall 0 R ∩ {w : ℂ | 0 ≤ w.im})) :=
      ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)).image_of_continuousOn
        ((continuousOn_f hz).mono inter_subset_right)
    have h1 : r.dom t ⊆ o.f '' (closedBall 0 R ∩ {w : ℂ | 0 ≤ w.im}) := fun v hv =>
      ⟨o.inv v, ⟨by simpa using hcon _ ⟨v, hv, rfl⟩, (hUH _ ⟨v, hv, rfl⟩).le⟩, (f_inv_D hz (hdD v hv).1).1⟩
    obtain ⟨w, hw, hwe⟩ := closure_minimal h1 hK.isClosed hef.1
    exact f_ne_pole hz hw.2 (hwe.trans hP.symm)
  have hzU : o.z ∈ U := by
    rw [hUeq]
    exact ⟨hz, by rw [mem_preimage, f_center]; exact w_zero hr t⟩
  obtain ⟨l, hl, hld⟩ := exists_polygon hUo hUc hUH hQ hUA hR hw₁ hR₁ hzU
  have hlp : ∀ q ∈ l, 0 < q.im := fun q hq => (hl q hq).2
  obtain ⟨M, c, hPw, hAV⟩ := exists_window (A := insert 0 A) (hAc.insert 0) (by
    rintro w (rfl | hw)
    · simp
    · exact hAim w hw) (mem_insert _ _) hz hlp (by
    refine Set.disjoint_left.2 ?_
    rintro w hw (rfl | hw')
    · have := chain_H hz hlp _ hw; simp at this
    · exact Set.disjoint_left.1 hld hw hw')
  exact ⟨l, M, c, fun q hq => (hl q hq).1, hPw, fun s hs => hAV (Or.inr ⟨r.tip s, ⟨s, ⟨zero_le, hs⟩, rfl⟩, rfl⟩)⟩

/-- **The radial path is a prefix of a chord** while the pole is on the free arc. -/
theorem chord_of {K μ : ℝ} (hK : 0 < K) {b : CircleWord} (hb : b.legal) (hw : b.w = 0) {e : ℝ} (he : e ∈ Ioo 0 (2 * Real.pi))
    (hm : ∀ i, cis (b.v i) ≠ cis e) {P : Curve → Prop} (hP : ∀ᵐ c ∂chordal K (opb b e).word, P c) :
    (opb b e).word.legal ∧ ∀ᵐ r ∂radial K μ b, Whole r → ∀ T, cis e ∈ closure (r.dom T) \ r.trace T →
      ∃ C : Curve, ∃ τ ∈ Icc (0 : ℝ) 1, C.start = pt 0 ∧ C.finish = pole ∧ C.trace ⊆ closure half ∧ P C ∧
        r.arc T = (C.part 0 τ).map (chS (opb b e)) := by
  have hz : 0 < (opb b e).z.im := ze_im he
  have hle : (opb b e).word.legal := word_legal hz (by rw [opb_pole hw]; exact hm) hb
  refine ⟨hle, ?_⟩
  obtain ⟨Q, hQ, hQd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have := hQ.to_subtype
  have hs : 0 < √K := Real.sqrt_pos.2 hK
  have hβ : μ * √K / √K = μ := mul_div_cancel_right₀ _ hs.ne'
  rw [← hβ]
  refine to_rad (C := 0) hK hb.1 ?_
  have hg : ∀ (l : List ℂ) (M c : ℝ), Pw (ze e) l M c → N72_2Fin.Fo.Geo (wp b (ze e) l M c) := fun l M c h =>
    geo_wp h hb.1 fun i => by
      rw [show (wp b (ze e) l M c).poleImage = (opb b e).poleImage from rfl, opb_pole hw]; exact hm i
  have hC : ∀ᵐ g ∂(opb b e).word.field K, ∃ C : Curve, C = N47_2Fin.jointGraph ((K, (opb b e).word), g) ∧
      C.start = pt 0 ∧ C.finish = pole ∧ C.trace ⊆ closure half ∧ P C := by
    filter_upwards [N47_3Fin.graph_joint hK hle.1, N49_3Fin.graph_side hK hle,
      N57_1Fin.of_graph hK hle.1 (N15_6.fieldGraph_graphPath hK hle.1) hP] with g a b c
    exact ⟨_, a, b.1, b.2.1, b.2.2, c⟩
  have hae : ∀ᵐ x ∂diskK K (μ * √K) 0 b, ∀ (l : List Q) (M c : ℚ) (h : Pw (ze e) (l.map Subtype.val) M c),
      N72_2Fin.Fo.Reg (wp b (ze e) (l.map Subtype.val) M c) x.1 ∧ ∀ t ≤ (wp b (ze e) (l.map Subtype.val) M c).time x.1,
        ∃ τ ∈ Icc (0 : ℝ) 1, ∃ C : Curve, C.start = pt 0 ∧ C.finish = pole ∧ C.trace ⊆ closure half ∧ P C ∧
          x.1.arc t = (C.part 0 τ).map (chS (opb b e)) := by
    refine ae_all_iff.2 fun l => ae_all_iff.2 fun M => ae_all_iff.2 fun c => ae_all_iff.2 fun h => ?_
    have h1 := follow_wide (q := K) (b := μ * √K) (C := 0) hK (hg _ _ _ h) hb (show (wp b (ze e) (l.map Subtype.val) M c).toOpening.word.legal from hle)
    have h2 := ae_of_ae_map ((measurable_XF (hg _ _ _ h) K (μ * √K) 0).comp measurable_snd).aemeasurable
      (h1.1.ae_le (show ∀ᵐ g ∂(wp b (ze e) (l.map Subtype.val) M c).toOpening.word.field K, _ from hC))
    filter_upwards [h1.2, h2] with x ⟨a1, a2⟩ ⟨C, a3, a4⟩
    refine ⟨a1, fun t ht => ?_⟩
    obtain ⟨τ, hτ, h3⟩ := a2 t ht
    refine ⟨τ, hτ, C, a4.1, a4.2.1, a4.2.2.1, a4.2.2.2, h3.trans ?_⟩
    rw [a3]; rfl
  filter_upwards [hae] with x hx hr T hT
  obtain ⟨l, M, c, hl, hPw, hV⟩ := cover_pole hw hr he hT hQd
  obtain ⟨l', rfl⟩ : ∃ l' : List Q, l'.map Subtype.val = l :=
    ⟨l.attach.map fun q => ⟨q.1, hl q.1 q.2⟩, by simp [List.map_map, Function.comp_def]⟩
  obtain ⟨hReg, hτ⟩ := hx l' M c hPw
  have ht : T ≤ (wp b (ze e) (l'.map Subtype.val) M c).time x.1 := by
    by_contra hcon
    exact (hReg.exit_spec (hg _ _ _ hPw)).2.2.1 (hV _ (not_le.1 hcon).le)
  obtain ⟨τ, h1, C, h2⟩ := hτ T ht
  exact ⟨C, τ, h1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩

end IGBlueprint.Lib.N72_5Fin
