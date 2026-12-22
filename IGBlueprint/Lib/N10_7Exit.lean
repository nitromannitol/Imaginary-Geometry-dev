import IGBlueprint.Lib.N10_7Small
import IGBlueprint.Lib.N8_3FarEnd
import IGBlueprint.Lib.N62_4ProbeEvent

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # A chord of a far-marked word leaves every small disk (node 10.7). -/

namespace IGBlueprint.Lib.N10_7

open IGBlueprint InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov MartChar
  MartChar.RealFlow IGBlueprint.Lib IGBlueprint.Lib.N6_1

local instance : BorelSpace Sph := ⟨rfl⟩

/-- A generated stage of a far-marked word ends outside the unit disk. -/
theorem endPoint_mem_far {k : ℝ} {w : Word} (hw : w.ready) {a0 b0 : ℝ} (ha0 : -2 < a0)
    (hb0 : -2 < b0) {LL LR : Marks} (hl : w.left = (0,a0) :: LL) (hr : w.right = (0,b0) :: LR)
    (hLL : ∀ m ∈ LL, m.1 ≤ -1) (hLR : ∀ m ∈ LR, 1 ≤ m.1) {R : ℝ} (hR : R ≤ 1)
    {a : Stage} {b : ℝ≥0 → ℝ} (hg : a.generated) (hfrz : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W (a.toDrive.left w) (a.toDrive.right w)
      b a.life) : a.endPoint ∈ farSet107 R := by
  by_cases hfin : a.life = ⊤
  · left
    unfold Stage.endPoint
    rw [if_pos hfin]
  have hne0 : a.life ≠ 0 := fun h => hw.2 (hp.isForcePath.threshold_of_eq_zero h)
  have hW : Continuous a.W := hfrz.1
  have hW0 : a.W 0 = 0 := hp.1
  have hgc : Continuous a.realDriver := continuous_realDriver hW
  set T : ℝ≥0 := a.life.toNNReal with hTdef
  have hTe : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hfin
  have hT0 : 0 < T := ENNReal.toNNReal_pos hne0 hfin
  haveI : (𝓝[<] T).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hT0⟩
  have hfar : 1 ≤ ‖a.η T‖ := by
    have hfp := hp.isSLEPathUpTo le_rfl
    have hVL : ∀ i : Fin w.left.length, a.toDrive.left w i T = limg a.realDriver (w.xL i) T :=
      fun i => Assembly.eq_of_eqOn_Iio hT0 (hfrz.2.1 .left i).continuousOn
        (continuous_imgL hgc w i).continuousOn
        fun s hs => path_imgL hfp hW (hTe ▸ ENNReal.coe_lt_coe.2 hs) i
    have hVR : ∀ j : Fin w.right.length,
        a.toDrive.right w j T = rightImg a.realDriver (w.xR j) T :=
      fun j => Assembly.eq_of_eqOn_Iio hT0 (hfrz.2.1 .right j).continuousOn
        (continuous_imgR hgc w j).continuousOn
        fun s hs => path_imgR hfp hW (hTe ▸ ENNReal.coe_lt_coe.2 hs) j
    have htend : Tendsto (fun s => (a.W s, fun i => a.toDrive.left w i s,
          fun j => a.toDrive.right w j s)) (𝓝[<] T)
        (𝓝 (a.W T, fun i => a.toDrive.left w i T, fun j => a.toDrive.right w j T)) :=
      ((hW.prodMk ((continuous_pi fun i : Fin w.left.length => hfrz.2.1 .left i.val).prodMk
        (continuous_pi fun j : Fin w.right.length => hfrz.2.1 .right j.val))).tendsto T).mono_left
        nhdsWithin_le_nhds
    have hthr := hp.isForcePath.threshold_of_tendsto hT0 hTe htend
    -- a set of colliding marks of weight at most `-2` contains a far mark
    have key : ∀ (L : Marks) (c : ℝ) (rest : Marks), L = (0,c) :: rest → -2 < c →
        ∀ S : Finset (Fin L.length), ∑ i ∈ S, (L.get i).2 ≤ -2 →
          ∃ i ∈ S, L.get i ∈ rest := by
      rintro L c rest rfl hc S hS
      by_contra hno
      push Not at hno
      have hsub : S ⊆ {⟨0, by simp⟩} := by
        rintro ⟨i, hi⟩ hiS
        rw [Finset.mem_singleton]
        rcases i with _ | j
        · rfl
        · refine absurd ?_ (hno _ hiS)
          simp only [List.get_eq_getElem, List.getElem_cons_succ]
          exact List.getElem_mem _
      rcases Finset.subset_singleton_iff.1 hsub with h | h
      · rw [h, Finset.sum_empty] at hS; norm_num at hS
      · rw [h, Finset.sum_singleton] at hS
        simp only [List.get_eq_getElem, List.getElem_cons_zero] at hS
        linarith
    rcases hthr with hL | hR'
    · obtain ⟨i, hi, hmem⟩ := key w.left a0 LL hl ha0 _ hL
      have hcoll : a.toDrive.left w i T = a.W T := (Finset.mem_filter.1 hi).2
      have hx : w.xL i ≤ -1 := hLL _ hmem
      have hlimg : rightImg (fun s : ℝ => -a.W s.toNNReal) (-w.xL i) T = -a.W T := by
        have h1 := hVL i
        rw [hcoll, limg] at h1
        change a.W T = -rightImg (fun s : ℝ => -a.W s.toNNReal) (-w.xL i) T at h1
        linarith
      have htip := N2_4Swallow.tip_at_contact (N1_1.generated_refl hg).1 (Continuous.neg hW)
        (by show -a.W 0 = 0; rw [hW0, neg_zero]) (by linarith : (0:ℝ) ≤ -w.xL i) hT0 hTe.le hlimg
      have hre : ((N1_1.reflStage a).η T).re = -(a.η T).re := by
        show (-(starRingEnd ℂ) (a.η T)).re = -(a.η T).re; simp
      have h2 := htip.2.1
      rw [hre] at h2
      have h3 := Complex.abs_re_le_norm (a.η T)
      have h4 := neg_le_abs (a.η T).re
      linarith
    · obtain ⟨j, hj, hmem⟩ := key w.right b0 LR hr hb0 _ hR'
      have hcoll : a.toDrive.right w j T = a.W T := (Finset.mem_filter.1 hj).2
      have hx : 1 ≤ w.xR j := hLR _ hmem
      have hrimg : rightImg (fun s : ℝ => a.W s.toNNReal) (w.xR j) T = a.W T := by
        have h1 := hVR j; rw [hcoll] at h1; exact h1.symm
      have htip := N2_4Swallow.tip_at_contact hg.1 hW hW0 (by linarith : (0:ℝ) ≤ w.xR j)
        hT0 hTe.le hrimg
      have h2 := htip.2.1
      have h3 := Complex.abs_re_le_norm (a.η T)
      have h4 := le_abs_self (a.η T).re
      linarith
  right
  refine ⟨a.η T, ?_, hR.trans hfar⟩
  unfold Stage.endPoint
  rw [if_neg hfin]

theorem exit107 (k : ℝ) (hk : ordinary k) (s : Side) (e : End) (u : Wall) (hu : u.valid)
    (n : ℕ) (W : ℝ) (w : Word) (hw : w.ready) (hf : FarExt n W (base107 k s e u) w)
    (hd : 0 < e.displacement u) (R : ℝ) (hR : R ≤ 1) : ∀ᵐ c ∂chordal k w, Exits107 R c := by
  have havoid : -2 < avoid k := by unfold avoid; linarith [hk.1]
  have hfar : -2 < -2 + |e.displacement u| := by linarith [abs_pos.2 hd.ne']
  obtain ⟨LL, LR, hl, hr, -, -, hLL, hLR⟩ := hf
  have hbase : ∃ a0 b0 : ℝ, -2 < a0 ∧ -2 < b0 ∧ (base107 k s e u).left = [(0,a0)] ∧
      (base107 k s e u).right = [(0,b0)] := by
    have key : ∀ s' : Side, ∃ a0 b0 : ℝ, -2 < a0 ∧ -2 < b0 ∧
        (Word.two (s'.select (-2 + |e.displacement u|) (avoid k))
          (s'.select (avoid k) (-2 + |e.displacement u|)) 0 0).left = [(0,a0)] ∧
        (Word.two (s'.select (-2 + |e.displacement u|) (avoid k))
          (s'.select (avoid k) (-2 + |e.displacement u|)) 0 0).right = [(0,b0)] := by
      intro s'
      cases s'
      · exact ⟨_, _, hfar, havoid, by simp [Word.two, Side.select], by simp [Word.two, Side.select]⟩
      · exact ⟨_, _, havoid, hfar, by simp [Word.two, Side.select], by simp [Word.two, Side.select]⟩
    exact key _
  obtain ⟨a0, b0, ha0, hb0, hbl, hbr⟩ := hbase
  rw [hbl, List.singleton_append] at hl
  rw [hbr, List.singleton_append] at hr
  obtain ⟨E, X, hRun, hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hw.1
  have hXm := hRun.1
  have hMap : chordal k w = E.law.map (Stage.path ∘ X) := by
    unfold chordal; rw [← hLaw.2]
    exact AEMeasurable.map_map_of_aemeasurable
      (by rw [hLaw.2]; exact PathMeasurable.aemeasurable_path hk.1 hw.1) hXm.aemeasurable
  have hX : AEMeasurable (Stage.path ∘ X) E.law := by
    have hm := PathMeasurable.aemeasurable_path hk.1 hw.1
    rw [← hLaw.2] at hm; exact hm.comp_measurable hXm
  rw [hMap]
  apply (ae_map_iff hX (returns_meas107 e 0 R).1).2
  obtain ⟨-, ⟨F, B, hP, hE⟩, hgen⟩ := hRun
  filter_upwards [hgen, hE.2.2.2.2] with ω hg hp
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  show (X ω).path.finish ∈ farSet107 R
  rw [N62_4.finish_eq_endpoint hg.2]
  exact endPoint_mem_far hw ha0 hb0 hl hr (fun m hm => (hLL m hm).1) (fun m hm => (hLR m hm).1) hR
    hg.2 hg.1 hp

end IGBlueprint.Lib.N10_7
