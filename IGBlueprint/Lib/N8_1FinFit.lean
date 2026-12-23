import IGBlueprint.Lib.N8_1FinWeak
import IGBlueprint.Lib.N7_3FinLife
import IGBlueprint.Lib.N7_2FinLife
import IGBlueprint.Lib.N8_3FinEnd

/-!
# Node 8.1: almost every stage fits

`aeFit`: almost every stage of a word met by a pass is simple, misses the side opposite to the pass, and
ends, if it does so in finite time, on the ray of the pass with the threshold reached.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (Fit Dies Facts sign_opp)
open InteractingSLE.Theorem14.SB.Vq (IsBadPoint wR wL)

variable {k : ℝ} {s : Side} {w : Word}

/-- Almost every chord is simple. -/
theorem ae_simple (hk : ordinary k) (hw : w.ready) (hopp : ∀ r, 0 ≤ r → -2 < w.cum s.opp r) :
    ∀ᵐ c ∂chordal k w, c.Simple := by
  have := PathMeasurable.sph_borel
  have hS : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  obtain ⟨e, X, ⟨hXm, ⟨F, B, hE⟩, hae⟩, hXa, hlaw⟩ := hS
  have := hE.1
  have hp : AEMeasurable Stage.path (e.law.map X) := by
    rw [hlaw]; exact PathMeasurable.aemeasurable_path hk.1 hw.1
  have hch : chordal k w = e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable hp hXa]
  have hF := N7_2Fin.ae_facts hk hw
  have hl := N6_2Assembly.ae_life_pos hk hw
  rw [← hlaw] at hF hl
  rw [hch, ae_map_iff (hp.comp_aemeasurable hXa) N4_5I.measurableSet_simple]
  filter_upwards [hE.2.2.2.2.2, ae_of_ae_map hXa hF, ae_of_ae_map hXa hl] with ω h1 h2 h3
  have hfa : Facts w (X ω) := ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1⟩
  exact N7_3Fin.path_simple hfa.gen hfa.simple h3 fun hl =>
    (N7_3Fin.dies_of (s := s) hw h1 hfa hopp (lt_top_iff_ne_top.2 hl)).2.first

/-- The side of the end of a stage. -/
theorem bad_side (hw : w.ready) (hopp : ∀ r, 0 ≤ r → -2 < w.cum s.opp r) {z : ℂ}
    (hz : IsBadPoint w.xL w.xR w.ρL w.ρR z) : 0 < s.sign * z.re ∧
      (s = .right → wR w.xR w.ρR z.re ≤ -2) ∧ (s = .left → wL w.xL w.ρL z.re ≤ -2) := by
  have hcR : ∀ y, w.cum .right y = wR w.xR w.ρR y := fun y => N5_1End.cum_right_eq w hw.1 y
  have hcL : ∀ y, y ≤ 0 → w.cum .left (-y) = wL w.xL w.ρL y := fun y hy => by
    have h4 : w.cum .left (-y) = ∑ i : Fin w.left.length, if |w.xL i| ≤ -y then w.ρL i else 0 := rfl
    rw [h4, ← Finset.sum_filter]
    unfold wL
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [abs_of_nonpos (hw.1.2.1 i), neg_le_neg_iff]
  have hnR : -2 < wR w.xR w.ρR 0 := by
    by_contra hc
    refine hw.2 (Or.inr (le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) (not_lt.1 hc)))
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.le, fun h => le_antisymm h (hw.1.2.2.2 j)⟩
  have hnL : -2 < wL w.xL w.ρL 0 := by
    by_contra hc
    refine hw.2 (Or.inl (le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) (not_lt.1 hc)))
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.ge, fun h => le_antisymm (hw.1.2.1 j) h⟩
  obtain ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hz
  · cases s
    · have := hopp z.re h1
      rw [show Side.left.opp = .right from rfl, hcR] at this
      linarith
    · refine ⟨?_, fun _ => h2, fun h => by cases h⟩
      simp only [Side.sign, one_mul]
      refine lt_of_le_of_ne h1 fun e => ?_
      rw [← e] at h2
      linarith
  · cases s
    · refine ⟨?_, fun h => (by cases h), fun _ => h2⟩
      simp only [Side.sign, neg_mul, one_mul]
      refine neg_pos.2 (lt_of_le_of_ne h1 fun e => ?_)
      rw [e] at h2
      linarith
    · have := hopp (-z.re) (neg_nonneg.2 h1)
      rw [show Side.right.opp = .left from rfl, hcL _ h1] at this
      linarith

theorem aeFit (hk : ordinary k) (s : Side) : AeFit k s := by
  intro w hw hcum
  have hopp : ∀ r, 0 ≤ r → -2 < w.cum s.opp r := fun r hr =>
    lt_of_lt_of_le (by unfold avoid; linarith [hk.1]) (hcum r hr)
  have hpm := PathMeasurable.aemeasurable_path hk.1 hw.1
  filter_upwards [N7_2Fin.ae_facts hk hw, N6_2Assembly.ae_life_pos hk hw,
    ae_of_ae_map hpm (ae_simple (s := s) hk hw hopp), ae_of_ae_map hpm (N8_3Fin.ae_finish hk hw),
    ae_of_ae_map hpm (N14_1.ae_avoid hk hw s.opp hcum), ae_of_ae_map hpm (only_finish hk hw)]
    with a h2 hpos hsim hbad hav hof
  have hF : Facts w a := ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1⟩
  -- the end of a stage of finite life
  have hd : a.life < ⊤ → Dies s w a := by
    intro hl
    set T := a.life.toNNReal with hTdef
    have hζ : (T : ℝ≥0∞) = a.life := ENNReal.coe_toNNReal hl.ne
    have hT : 0 < T := by
      rw [← hζ] at hpos
      exact ENNReal.coe_pos.1 hpos
    have hfin : a.path.finish = pt (a.η T) := by
      rw [N7_3Fin.finish_eq hF.gen, ite_eq_right hl.ne]
    obtain ⟨z, hz, hb⟩ := hbad (by rw [hfin]; exact OnePoint.coe_ne_infty _)
    rw [hfin] at hz
    have hηz : a.η T = z := OnePoint.coe_injective hz
    obtain ⟨hx, hsR, hsL⟩ := bad_side hw hopp hb
    have hηx : a.η T = ((z.re : ℝ) : ℂ) := by
      rw [hηz]
      exact Complex.ext rfl (by rw [hb.1]; simp)
    have hfr : ∀ t, T ≤ t → a.W t = a.W T := fun t ht => (hF.frozen.2.2.2 t (by
      rw [← hζ]; exact ENNReal.coe_le_coe.2 ht)).1
    have hfirst : ∀ u < T, a.η u ≠ a.η T := by
      intro u hu he
      obtain ⟨φ, hmono, -, -, -, hrun, -⟩ := N5_2Fin.path_clock hF.gen hF.simple hpos
      obtain ⟨t, hut, htT, him⟩ := N7_3Fin.interior_time' hF.gen hF.frozen.1 hF.zero hu hζ.le
      have hI : ∀ v : ℝ≥0, (v : ℝ) / (1 + v) ∈ unitInterval := fun v =>
        ⟨div_nonneg v.2 (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
      have hlt : ∀ v : ℝ≥0, (v : ℝ) / (1 + v) < 1 := fun v =>
        (div_lt_one (by positivity)).2 (by linarith)
      have hfrom : ∀ v : ℝ≥0, a.fromTime ((v : ℝ) / (1 + v)) = pt (a.η v) := fun v => by
        unfold Stage.fromTime
        have e : (v : ℝ) / (1 + v) / (1 - v / (1 + v)) = v := by
          have h1 : (1 + (v : ℝ)) ≠ 0 := by positivity
          field_simp
          ring
        rw [ite_eq_left (hlt v), e, Real.toNNReal_coe]
      have h1 : φ ⟨_, hI u⟩ = 1 := by
        refine Subtype.ext (hsim (φ ⟨_, hI u⟩).2 (1 : unitInterval).2 ?_)
        rw [hrun ⟨_, hI u⟩]
        show a.fromTime _ = a.path.finish
        rw [hfrom u, he, hfin]
      have h2 : φ ⟨_, hI t⟩ = 1 := by
        refine le_antisymm unitInterval.le_one' ?_
        rw [← h1]
        refine hmono (show (u : ℝ) / (1 + u) ≤ t / (1 + t) from ?_)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (u : ℝ) ≤ t := NNReal.coe_le_coe.2 hut.le
        nlinarith
      have h3 := hrun ⟨_, hI t⟩
      rw [h2] at h3
      have h4 : a.path.finish = pt (a.η t) := h3.trans (hfrom t)
      rw [hfin] at h4
      rw [← OnePoint.coe_injective h4, hηx] at him
      simp at him
    have hrw : Continuous a.toDrive.realDriver := hF.frozen.1.comp continuous_real_toNNReal
    have hR : ∀ j, a.toDrive.right w j T =
        InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR j) T := fun j => by
      have hc : Continuous fun s : ℝ≥0 =>
          InteractingSLE.MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR j) s :=
        (InteractingSLE.MartChar.RealFlow.continuousOn_rightImg hrw _).comp_continuous
          NNReal.continuous_coe fun s => s.coe_nonneg
      exact N42_1Fin.eq_upto (hF.frozen.2.1 .right j) hc
        (fun s hs => N42_1Fin.right_img hF.frozen.1 hF.zero hF.trans hs j) hT hζ.le
    have hL : ∀ i, a.toDrive.left w i T = -InteractingSLE.MartChar.RealFlow.rightImg
        (fun s => -a.toDrive.realDriver s) (-w.xL i) T := fun i => by
      have hc : Continuous fun s : ℝ≥0 => -InteractingSLE.MartChar.RealFlow.rightImg
          (fun s => -a.toDrive.realDriver s) (-w.xL i) s :=
        ((InteractingSLE.MartChar.RealFlow.continuousOn_rightImg hrw.neg _).comp_continuous
          NNReal.continuous_coe fun s => s.coe_nonneg).neg
      exact N42_1Fin.eq_upto (hF.frozen.2.1 .left i) hc
        (fun s hs => N42_1Fin.left_img hF.frozen.1 hF.trans hs i) hT hζ.le
    refine ⟨hT, hfr, ⟨z.re, hx, hηx⟩, hfirst, hR, hL, fun hr => ?_⟩
    obtain ⟨η, hη, hX⟩ := N7_3Fin.exists_ext w hF.frozen.1 hF.zero hF.gen hζ.symm hfr
    have hln : N7_3Fin.Lnd s a.toDrive.realDriver T z.re := by
      refine N7_3Fin.lnd_of hX.good hT hx ?_ fun u hu => ?_
      · show η T = _
        rw [hη T le_rfl, hηx]
      · show η u ≠ _
        rw [hη u hu.le, ← hηx]
        exact hfirst u hu
    rw [N15_1M.ready_reword_iff] at hr
    refine hr.2 ?_
    have hWT : a.toDrive.realDriver T = a.W T := congrArg a.W (Real.toNNReal_coe)
    cases s
    · refine Or.inl (le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) (hsL rfl))
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h5 := hln.iff (w.xL i)
      simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff] at h5
      rw [← h5, hL i, ← hWT]
      exact Iff.rfl
    · refine Or.inr (le_trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)) (hsR rfl))
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h5 := hln.iff (w.xR j)
      simp only [Side.sign, one_mul] at h5
      rw [← h5, hR j, ← hWT]
      exact Iff.rfl
  refine ⟨hF.frozen.1, hF.zero, hF.gen, hsim, ?_, N7_3Fin.path_thin hF.gen hF.frozen.1 hF.zero
    hF.simple, hd⟩
  refine Set.disjoint_left.2 ?_
  rintro _ hm ⟨x, hx, rfl⟩
  by_cases hxm : x ∈ w.marks
  · have h4 := hof s.opp x (N7_3Fin.site_of_mark hw.1 hx hxm) hx hm
    rw [N7_3Fin.finish_eq hF.gen] at h4
    split_ifs at h4 with hl
    · exact OnePoint.coe_ne_infty _ h4.symm
    · obtain ⟨y, hy, hy'⟩ := (hd (lt_top_iff_ne_top.2 hl)).land
      rw [hy'] at h4
      have h5 : y = x := N7_3Fin.realPt_inj h4
      have h6 : 0 < s.opp.sign * x := hx
      rw [sign_opp, ← h5] at h6
      linarith
  · exact Set.disjoint_left.1 hav hm ⟨hx, hxm⟩

end IGBlueprint.Lib.N8_1Fin
