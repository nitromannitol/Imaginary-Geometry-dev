import IGBlueprint.Lib.N14_3StrictClosed
import IGBlueprint.Lib.N14_3
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N14_1Pocket
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N7_1Norm
import IGBlueprint.Lib.N5_3UniformGraph
import IGBlueprint.Lib.N5_2G
import IGBlueprint.Lib.N1_1Mirror
import InteractingSLE.Spec.Seal.Final
import InteractingSLE.Spec.Sec7.FlowReflectFlow
import InteractingSLE.Spec.Supplement.GW2JDetR3Inverse

/-!
# Node 14.3 strict route: the two disjoint `κ = 2` flow lines on the common field

For `x > 0` and `w = Word.one .right x 1`, set `wL = w.more 0 2` and `wR = w.more 2 0`.
On `P = wL.field 2`, this module constructs the two `InteractingSLE.IsFlowLine` witnesses
`ηR` (angle `-2π`) and `ηL` (angle `0`) of the common field `id : HField → HField`, identifies
their completed traces almost surely with `N14_1.pathR 2 w` and `N14_1.pathL 2 w`, packages them
as a `DisjointFlowPair2` (proving almost sure simplicity, transience, ray-avoidance, interior
disjointness, and `Supp7.IsOrdinaryRetainedPair` at every pair of positive cutoffs `(u, r)`),
and provides the reflected `DisjointFlowPair2` via `InteractingSLE.Sec7.FlowReflect.IsFlowLine.reflect`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N14_3Strict

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The `κ = 2` angle shift `-2π · χ(2)` equals `-2λ(2)`. -/
theorem neg_two_pi_mul_chiC_two :
    (-2 * Real.pi) * QuantumZipper.chiC 2 = -(2 * lam 2) := by
  have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold QuantumZipper.chiC lam sleLambda
  field_simp [hsq]
  nlinarith [hsq2]

theorem chi_eq_chiC (k : ℝ) : chi k = QuantumZipper.chiC k := rfl

theorem sleLambda_eq_lam (k : ℝ) : sleLambda k = lam k := rfl

/-- Explicit piecewise-constant values of `((Word.one .right x 1).more 0 2).heights 2` for `x > 0`. -/
theorem heights_wL {x : ℝ} (hx : 0 < x) (t : ℝ) :
    ((Word.one .right x 1).more 0 2).heights 2 t =
      if t < 0 then -lam 2 else if t < x then 3 * lam 2 else 4 * lam 2 := by
  rw [N7_1H.heights_eq]
  change (if t < 0 then -lam 2 * (1 + ([(0, 0)].map fun m : ℝ × ℝ => if t < m.1 then m.2 else 0).sum)
    else lam 2 * (1 + (([(0, 2), (x, 1)]).map fun m : ℝ × ℝ => if m.1 ≤ t then m.2 else 0).sum)) = _
  by_cases h0 : t < 0
  · simp [h0]
  · have h0' : 0 ≤ t := not_lt.1 h0
    by_cases htx : t < x
    · have hnt : ¬ x ≤ t := not_le.2 htx
      simp [h0, h0', htx, hnt]
      ring
    · have hxt : x ≤ t := not_lt.1 htx
      simp [h0, h0', htx, hxt]
      ring

private theorem leftLim_wL_zero {x : ℝ} (hx : 0 < x) :
    PiecewiseConstantBoundaryData.leftLim (((Word.one .right x 1).more 0 2).heights 2) 0 = -lam 2 := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [heights_wL hx t, if_pos (show t < 0 from ht)]

private theorem rightLim_wL_zero {x : ℝ} (hx : 0 < x) :
    PiecewiseConstantBoundaryData.rightLim (((Word.one .right x 1).more 0 2).heights 2) 0 = 3 * lam 2 := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with t ht
  rw [heights_wL hx t, if_neg (not_lt.2 ht.1.le), if_pos ht.2]

private theorem leftLim_wL_x {x : ℝ} (hx : 0 < x) :
    PiecewiseConstantBoundaryData.leftLim (((Word.one .right x 1).more 0 2).heights 2) x = 3 * lam 2 := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hx] with t ht
  rw [heights_wL hx t, if_neg (not_lt.2 ht.1.le), if_pos ht.2]

private theorem rightLim_wL_x {x : ℝ} (hx : 0 < x) :
    PiecewiseConstantBoundaryData.rightLim (((Word.one .right x 1).more 0 2).heights 2) x = 4 * lam 2 := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : x < t := ht
  rw [heights_wL hx t, if_neg (not_lt.2 (hx.trans ht').le), if_neg (not_lt.2 ht'.le)]

private theorem marksF_wL (x : ℝ) :
    N7_1H.marksF ((Word.one .right x 1).more 0 2) = ({0, x} : Finset ℝ) := by
  ext y
  rw [← Finset.mem_coe, N7_1H.coe_marksF, N7_1H.mem_marks]
  simp [Word.more, Word.one, Side.select, eq_comm]

private theorem jumpSet_wL {x : ℝ} (hx : 0 < x) :
    PiecewiseConstantBoundaryData.jumpSet (((Word.one .right x 1).more 0 2).heights 2)
      (N7_1H.marksF ((Word.one .right x 1).more 0 2)) = ({0, x} : Finset ℝ) := by
  have hlam : 0 < lam 2 := N14_1.lam_pos' (by norm_num)
  rw [marksF_wL]
  ext y
  simp only [PiecewiseConstantBoundaryData.jumpSet, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, ?_⟩
      rw [leftLim_wL_zero hx, rightLim_wL_zero hx]
      linarith
    · refine ⟨Or.inr rfl, ?_⟩
      rw [leftLim_wL_x hx, rightLim_wL_x hx]
      linarith

private theorem jumpSet_wL_filter_lt {x : ℝ} (hx : 0 < x) :
    (PiecewiseConstantBoundaryData.jumpSet (((Word.one .right x 1).more 0 2).heights 2)
      (N7_1H.marksF ((Word.one .right x 1).more 0 2))).filter (· < 0) = ∅ := by
  rw [jumpSet_wL hx]
  ext y
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
    iff_false, not_and, not_lt]
  rintro (rfl | rfl)
  · exact le_rfl
  · exact hx.le

private theorem jumpSet_wL_filter_gt {x : ℝ} (hx : 0 < x) :
    (PiecewiseConstantBoundaryData.jumpSet (((Word.one .right x 1).more 0 2).heights 2)
      (N7_1H.marksF ((Word.one .right x 1).more 0 2))).filter (0 < ·) = {x} := by
  rw [jumpSet_wL hx]
  ext y
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hy⟩
    · exact absurd hy (lt_irrefl _)
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, hx⟩

private theorem flowLineNL_wL {x : ℝ} (hx : 0 < x) :
    flowLineNL (((Word.one .right x 1).more 0 2).heights 2)
      (N7_1H.marksF ((Word.one .right x 1).more 0 2)) 0 = 1 := by
  unfold flowLineNL
  rw [jumpSet_wL_filter_lt hx]
  rfl

private theorem flowLineNR_wL {x : ℝ} (hx : 0 < x) :
    flowLineNR (((Word.one .right x 1).more 0 2).heights 2)
      (N7_1H.marksF ((Word.one .right x 1).more 0 2)) 0 = 2 := by
  unfold flowLineNR
  rw [jumpSet_wL_filter_gt hx]
  rfl

/-- At angle `0`, the flow-line word of `stepsOf 2 wL` is literally `wL`. -/
theorem stepsOf_word_zero {x : ℝ} (hx : 0 < x) :
    (N7_1H.stepsOf 2 ((Word.one .right x 1).more 0 2)).word 2 0 0 =
      (Word.one .right x 1).more 0 2 := by
  have hlam : (lam 2 : ℝ) ≠ 0 := (N14_1.lam_pos' (by norm_num)).ne'
  set wL := (Word.one .right x 1).more 0 2
  set b := N7_1H.stepsOf 2 wL
  have hNL : flowLineNL b.value b.changes 0 = 1 := flowLineNL_wL hx
  have hNR : flowLineNR b.value b.changes 0 = 2 := flowLineNR_wL hx
  set S := (PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter (0 < ·)
  have hS : S = {x} := jumpSet_wL_filter_gt hx
  have hord0 : S.orderEmbOfFin rfl ⟨0, by rw [hS]; simp⟩ = x := by
    set y0 := S.orderEmbOfFin rfl ⟨0, by rw [hS]; simp⟩
    have hmem : y0 ∈ S := S.orderEmbOfFin_mem rfl ⟨0, by rw [hS]; simp⟩
    rw [hS] at hmem
    exact Finset.mem_singleton.1 hmem
  cases h : b.word 2 0 0 with
  | mk L R =>
    have hL : L = [(0, 0)] := by
      have he : (b.word 2 0 0).left = L := congrArg Word.left h
      rw [← he]
      dsimp [Steps.word]
      refine List.ext_getElem (by simp [hNL]) fun i hi _ => ?_
      have hi0 : i = 0 := by simp [hNL] at hi; omega
      subst hi0
      simp only [List.getElem_ofFn, List.getElem_cons_zero]
      refine Prod.ext ?_ ?_
      · change flowLineXL b.value b.changes 0 (0 : Fin (_ + 1)) = 0
        unfold flowLineXL; erw [Fin.cons_zero]
      · change flowLineRhoL 2 b.value b.changes 0 0 (0 : Fin (_ + 1)) = 0
        unfold flowLineRhoL; erw [Fin.cons_zero]
        have hbv : b.value = wL.heights 2 := rfl
        rw [hbv, leftLim_wL_zero hx, sleLambda_eq_lam]
        simp [hlam]
    have hR : R = [(0, 2), (x, 1)] := by
      have he : (b.word 2 0 0).right = R := congrArg Word.right h
      rw [← he]
      dsimp [Steps.word]
      refine List.ext_getElem (by simp [hNR]) fun i hi _ => ?_
      have hi2 : i = 0 ∨ i = 1 := by simp [hNR] at hi; omega
      rcases hi2 with rfl | rfl
      · simp only [List.getElem_ofFn, List.getElem_cons_zero]
        refine Prod.ext ?_ ?_
        · change flowLineXR b.value b.changes 0 (0 : Fin (_ + 1)) = 0
          unfold flowLineXR; erw [Fin.cons_zero]
        · change flowLineRhoR 2 b.value b.changes 0 0 (0 : Fin (_ + 1)) = 2
          unfold flowLineRhoR; erw [Fin.cons_zero]
          have hbv : b.value = wL.heights 2 := rfl
          rw [hbv, rightLim_wL_zero hx, sleLambda_eq_lam]
          field_simp [hlam]; ring
      · simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_cons_zero]
        have hScard : 0 < S.card := by rw [hS]; simp
        refine Prod.ext ?_ ?_
        · change flowLineXR b.value b.changes 0 (Fin.succ ⟨0, hScard⟩) = x
          unfold flowLineXR; erw [Fin.cons_succ]; simp only [sub_zero]
          exact hord0
        · change flowLineRhoR 2 b.value b.changes 0 0 (Fin.succ ⟨0, hScard⟩) = 1
          unfold flowLineRhoR; erw [Fin.cons_succ]
          rw [hord0]; dsimp only
          have hbv : b.value = wL.heights 2 := rfl
          rw [hbv, rightLim_wL_x hx, leftLim_wL_x hx, sleLambda_eq_lam]
          field_simp [hlam]; ring
    simp [wL, Word.more, Word.one, Side.select, hL, hR]

/-- At angle `-2π`, the flow-line word of `stepsOf 2 wL` is literally `wR`. -/
theorem stepsOf_word_neg_two_pi {x : ℝ} (hx : 0 < x) :
    (N7_1H.stepsOf 2 ((Word.one .right x 1).more 0 2)).word 2 0 (-2 * Real.pi) =
      (Word.one .right x 1).more 2 0 := by
  have hlam : (lam 2 : ℝ) ≠ 0 := (N14_1.lam_pos' (by norm_num)).ne'
  set wL := (Word.one .right x 1).more 0 2
  set b := N7_1H.stepsOf 2 wL
  have hNL : flowLineNL b.value b.changes 0 = 1 := flowLineNL_wL hx
  have hNR : flowLineNR b.value b.changes 0 = 2 := flowLineNR_wL hx
  set S := (PiecewiseConstantBoundaryData.jumpSet b.value b.changes).filter (0 < ·)
  have hS : S = {x} := jumpSet_wL_filter_gt hx
  have hord0 : S.orderEmbOfFin rfl ⟨0, by rw [hS]; simp⟩ = x := by
    set y0 := S.orderEmbOfFin rfl ⟨0, by rw [hS]; simp⟩
    have hmem : y0 ∈ S := S.orderEmbOfFin_mem rfl ⟨0, by rw [hS]; simp⟩
    rw [hS] at hmem
    exact Finset.mem_singleton.1 hmem
  cases h : b.word 2 0 (-2 * Real.pi) with
  | mk L R =>
    have hL : L = [(0, 2)] := by
      have he : (b.word 2 0 (-2 * Real.pi)).left = L := congrArg Word.left h
      rw [← he]
      dsimp [Steps.word]
      refine List.ext_getElem (by simp [hNL]) fun i hi _ => ?_
      have hi0 : i = 0 := by simp [hNL] at hi; omega
      subst hi0
      simp only [List.getElem_ofFn, List.getElem_cons_zero]
      refine Prod.ext ?_ ?_
      · change flowLineXL b.value b.changes 0 (0 : Fin (_ + 1)) = 0
        unfold flowLineXL; erw [Fin.cons_zero]
      · change flowLineRhoL 2 b.value b.changes 0 (-2 * Real.pi) (0 : Fin (_ + 1)) = 2
        unfold flowLineRhoL; erw [Fin.cons_zero]
        have hbv : b.value = wL.heights 2 := rfl
        rw [hbv, leftLim_wL_zero hx, neg_two_pi_mul_chiC_two, sleLambda_eq_lam]
        field_simp [hlam]; ring
    have hR : R = [(0, 0), (x, 1)] := by
      have he : (b.word 2 0 (-2 * Real.pi)).right = R := congrArg Word.right h
      rw [← he]
      dsimp [Steps.word]
      refine List.ext_getElem (by simp [hNR]) fun i hi _ => ?_
      have hi2 : i = 0 ∨ i = 1 := by simp [hNR] at hi; omega
      rcases hi2 with rfl | rfl
      · simp only [List.getElem_ofFn, List.getElem_cons_zero]
        refine Prod.ext ?_ ?_
        · change flowLineXR b.value b.changes 0 (0 : Fin (_ + 1)) = 0
          unfold flowLineXR; erw [Fin.cons_zero]
        · change flowLineRhoR 2 b.value b.changes 0 (-2 * Real.pi) (0 : Fin (_ + 1)) = 0
          unfold flowLineRhoR; erw [Fin.cons_zero]
          have hbv : b.value = wL.heights 2 := rfl
          rw [hbv, rightLim_wL_zero hx, neg_two_pi_mul_chiC_two, sleLambda_eq_lam]
          field_simp [hlam]; ring
      · simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_cons_zero]
        have hScard : 0 < S.card := by rw [hS]; simp
        refine Prod.ext ?_ ?_
        · change flowLineXR b.value b.changes 0 (Fin.succ ⟨0, hScard⟩) = x
          unfold flowLineXR; erw [Fin.cons_succ]; simp only [sub_zero]
          exact hord0
        · change flowLineRhoR 2 b.value b.changes 0 (-2 * Real.pi) (Fin.succ ⟨0, hScard⟩) = 1
          unfold flowLineRhoR; erw [Fin.cons_succ]
          rw [hord0]; dsimp only
          have hbv : b.value = wL.heights 2 := rfl
          rw [hbv, rightLim_wL_x hx, leftLim_wL_x hx, sleLambda_eq_lam]
          field_simp [hlam]; ring
    simp [Word.more, Word.one, Side.select, hL, hR]

private theorem isTranslateAddConst_zero_eq {c : ℝ} {h h' : HField}
    (ht : IsTranslateAddConst 0 c h h') : h' = shift h c := by
  ext φ
  have h1 := ht φ φ (fun z => by simp)
  rw [h1, N25_2Pin.shift_apply]
  rfl

private theorem ae_eq_graphPath_of_pathOf {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {H : Ω → HField} {X : Ω → Curve}
    (hX : PathOf k w P H X) : ∀ᵐ ω ∂P, X ω = graphPath k w (H ω) := by
  have hg := N5_3.uniformGraph_spec hk hw
  have h1 : ∀ᵐ ω ∂P, N5_3.uniformGraph ((k, w), H ω) = X ω :=
    ae_of_ae_map hX.1 (hX.2.symm ▸ hg.2)
  have hHm : P.map H = w.field k := by
    rw [← N4_1.paired_snd' hk hw, ← hX.2,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hX.1]
    rfl
  have h2 : ∀ᵐ ω ∂P, N5_3.uniformGraph ((k, w), H ω) = graphPath k w (H ω) :=
    ae_of_ae_map (measurable_snd.comp_aemeasurable hX.1) (hHm.symm ▸ N5_3.uniformGraph_ae_eq hk hw)
  filter_upwards [h1, h2] with ω e1 e2
  exact e1.symm.trans e2

private theorem injective_of_good_generating {w : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ}
    (hw : Continuous w) (hw0 : w 0 = 0) (hgen : IsGeneratingTrace w ⊤ η)
    (hreg : N5_2.Regular η ⊤) (hgood : N4_5I.Good (completedTrace η ⊤)) :
    Function.Injective η := by
  have hF := N5_2.continuousOn_ctFun hreg
  have hL := N5_2.clock_pos hreg
  set p := N5_2.rawOf (N5_2.ctFun η ⊤)
  have hpu : ∀ u : unitInterval, p u = N5_2.ctFun η ⊤ u := N1_2.ofFun_spec hF
  intro s t hst
  by_contra hne
  wlog hlt : s < t generalizing s t
  · exact this hst.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  let us : unitInterval := ⟨N1_2.psi s, N1_2.psi_mem s.2⟩
  let ut : unitInterval := ⟨N1_2.psi t, N1_2.psi_mem t.2⟩
  have hrun_s : (completedTrace η ⊤).run (N4_3Rep.Phi p us) = pt (η s) := by
    rw [N5_2.completedTrace_eq, N5_2.run_Phi hF hL]; exact N5_2.ctFun_psi η s
  have hrun_t : (completedTrace η ⊤).run (N4_3Rep.Phi p ut) = pt (η t) := by
    rw [N5_2.completedTrace_eq, N5_2.run_Phi hF hL]; exact N5_2.ctFun_psi η t
  have hPhi_eq : N4_3Rep.Phi p us = N4_3Rep.Phi p ut := Subtype.ext <|
    hgood.1 (N4_3Rep.Phi p us).2 (N4_3Rep.Phi p ut).2 (by rw [hrun_s, hrun_t, hst])
  -- Since `Phi p us = Phi p ut`, `p` is constant on `[us, ut]`, so `η` is constant on `[s, t]`!
  have hpsi_le : ∀ {a b : ℝ≥0}, a ≤ b → N1_2.psi a ≤ N1_2.psi b := fun {a b} hab => by
    show (a : ℝ) / (1 + (a : ℝ)) ≤ (b : ℝ) / (1 + (b : ℝ))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (a : ℝ) ≤ (b : ℝ) := hab
    nlinarith
  have hconst : ∀ r ∈ Set.Icc s t, η r = η s := by
    intro r hr
    let ur : unitInterval := ⟨N1_2.psi r, N1_2.psi_mem r.2⟩
    have h1 : us ≤ ur := Subtype.mk_le_mk.2 (hpsi_le hr.1)
    have h2 : ur ≤ ut := Subtype.mk_le_mk.2 (hpsi_le hr.2)
    have hPhi_r : N4_3Rep.Phi p us = N4_3Rep.Phi p ur :=
      le_antisymm (N4_3Rep.Phi_mono p h1) (hPhi_eq ▸ N4_3Rep.Phi_mono p h2)
    have hp_eq := N4_3Rep.eq_of_Phi_eq p hL hPhi_r
    rw [hpu us, hpu ur, N5_2.ctFun_psi η s, N5_2.ctFun_psi η r] at hp_eq
    exact OnePoint.coe_injective hp_eq.symm
  have himg : η '' Set.Icc 0 t = η '' Set.Icc 0 s := by
    refine Subset.antisymm ?_ (image_mono (Icc_subset_Icc_right hlt.le))
    rintro _ ⟨r, ⟨hr0, hrt⟩, rfl⟩
    by_cases hrs : r ≤ s
    · exact ⟨r, ⟨hr0, hrs⟩, rfl⟩
    · exact ⟨s, ⟨zero_le, le_rfl⟩, (hconst r ⟨(le_of_not_ge hrs), hrt⟩).symm⟩
  have hfill_s := hgen.2.2 s ENNReal.coe_lt_top
  have hfill_t := hgen.2.2 t ENNReal.coe_lt_top
  have hfh_eq : QuantumZipper.fwdHull (fun u : ℝ => w u.toNNReal) t =
      QuantumZipper.fwdHull (fun u : ℝ => w u.toNNReal) s := by
    have hsub_st : QuantumZipper.fwdHull (fun u : ℝ => w u.toNNReal) s ⊆
        QuantumZipper.fwdHull (fun u : ℝ => w u.toNNReal) t :=
      (QuantumZipper.fwdHull_mono (W := fun u : ℝ => w u.toNNReal)).1 (show (s : ℝ) ≤ t from hlt.le)
    have hsub_sH : QuantumZipper.fwdHull (fun u : ℝ => w u.toNNReal) s ⊆ QuantumZipper.H :=
      (QuantumZipper.fwdHull_mono (W := fun u : ℝ => w u.toNNReal)).2 s
    have hsub_tH : QuantumZipper.fwdHull (fun u : ℝ => w u.toNNReal) t ⊆ QuantumZipper.H :=
      (QuantumZipper.fwdHull_mono (W := fun u : ℝ => w u.toNNReal)).2 t
    obtain ⟨⟨z_s, _, hcc_s⟩, _⟩ := hfill_s
    obtain ⟨⟨z_t, hzt, hcc_t⟩, _⟩ := hfill_t
    rw [himg] at hcc_t
    have hzt_s : z_t ∈ connectedComponentIn (QuantumZipper.H \ η '' Set.Icc 0 s) z_s := by
      rw [hcc_s]; exact ⟨hzt.1, fun h => hzt.2 (hsub_st h)⟩
    have hdiff_eq : QuantumZipper.H \ QuantumZipper.fwdHull (fun u : ℝ => w u.toNNReal) t =
        QuantumZipper.H \ QuantumZipper.fwdHull (fun u : ℝ => w u.toNNReal) s := by
      rw [← hcc_t, ← hcc_s, connectedComponentIn_eq hzt_s]
    ext z
    constructor
    · intro hz
      by_contra hns
      have h1 : z ∈ QuantumZipper.H \ QuantumZipper.fwdHull (fun u : ℝ => w u.toNNReal) s := ⟨hsub_tH hz, hns⟩
      rw [← hdiff_eq] at h1
      exact h1.2 hz
    · exact fun hz => hsub_st hz
  have hcap_s := Theorem14.GW2JDetR3.hcapHit_fwdHull_of_live_trace hgen hw.continuousOn hw0 (t := s) ENNReal.coe_lt_top
  have hcap_t := Theorem14.GW2JDetR3.hcapHit_fwdHull_of_live_trace hgen hw.continuousOn hw0 (t := t) ENNReal.coe_lt_top
  change WholeField.hcapHit (QuantumZipper.fwdHull (fun u : ℝ => w u.toNNReal) s) = _ at hcap_s
  change WholeField.hcapHit (QuantumZipper.fwdHull (fun u : ℝ => w u.toNNReal) t) = _ at hcap_t
  rw [hfh_eq, hcap_s] at hcap_t
  have h2eq : 2 * (s : ℝ) = 2 * (t : ℝ) :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 hcap_t
  linarith [show (s : ℝ) < (t : ℝ) from hlt]

private theorem mem_H_of_pos_of_avoid {η : ℝ≥0 → ℂ} (hreg : N5_2.Regular η ⊤)
    (hgood : N4_5I.Good (completedTrace η ⊤)) (h0 : η 0 = 0) (hinj : Function.Injective η)
    (havL : Disjoint (completedTrace η ⊤).realTrace Side.left.ray)
    (havR : Disjoint (completedTrace η ⊤).realTrace Side.right.ray)
    {t : ℝ≥0} (ht : 0 < t) : η t ∈ QuantumZipper.H := by
  have hmem_fin : η t ∈ (completedTrace η ⊤).finiteTrace := by
    rw [N5_2.finiteTrace_completed hreg]
    exact ⟨t, show ((t : ℝ≥0) : ℝ≥0∞) ≤ ⊤ from le_top, rfl⟩
  have hmem_cl : pt (η t) ∈ closure half := hgood.2.2.2.1 hmem_fin
  have him_nonneg : 0 ≤ (η t).im := by
    rcases N1_1.mem_cl_cases hmem_cl with h | ⟨z, hz, hze⟩
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have hzt : η t = z := OnePoint.coe_injective hze
      rw [hzt]; exact hz
  rcases him_nonneg.lt_or_eq with hpos | him0
  · exact hpos
  · exfalso
    have hreal : η t = ((η t).re : ℂ) := Complex.ext rfl (by simp [him0.symm])
    have hrt : (η t).re ∈ (completedTrace η ⊤).realTrace := by
      show pt ((η t).re : ℂ) ∈ (completedTrace η ⊤).trace
      rw [← hreal]
      exact hmem_fin
    have hre0 : (η t).re = 0 := by
      rcases lt_trichotomy (η t).re 0 with hneg | h0' | hpos
      · exact False.elim (Set.disjoint_left.1 havL hrt (show 0 < -1 * (η t).re by linarith))
      · exact h0'
      · exact False.elim (Set.disjoint_left.1 havR hrt (show 0 < 1 * (η t).re by linarith))
    have hη0 : η t = 0 := by rw [hreal, hre0, Complex.ofReal_zero]
    exact ht.ne' (hinj (hη0.trans h0.symm))

private theorem unbounded_tail_of_tendsto_pole {η : ℝ≥0 → ℂ}
    (htr : Tendsto (pt ∘ η) atTop (𝓝 pole)) (u : ℝ≥0) :
    ¬ Bornology.IsBounded (η '' Set.Ioi u) := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : ℂ)
  have hinf : Tendsto (fun t : ℝ≥0 => ‖η t‖) atTop atTop := by
    have h2 : Tendsto η atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
      tendsto_comap_iff.2 htr
    rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
    exact tendsto_norm_cocompact_atTop.comp h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hinf.eventually_gt_atTop (max R 0))
  let t : ℝ≥0 := max u N + 1
  have htu : u < t := lt_of_le_of_lt (le_max_left u N) (lt_add_one _)
  have htN : N ≤ t := (le_max_right u N).trans (le_add_of_nonneg_right zero_le_one)
  have hgt : max R 0 < ‖η t‖ := hN t htN
  have hle : ‖η t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR ⟨t, htu, rfl⟩
  linarith [le_max_left R 0]

private theorem tip_mem_closure_activeDomain_left {η₁ η₂ : ℝ≥0 → ℂ}
    (hc₁ : Continuous η₁) (htr₁ : Tendsto (pt ∘ η₁) atTop (𝓝 pole))
    (hinj₁ : Function.Injective η₁)
    (hH₁ : ∀ t : ℝ≥0, 0 < t → η₁ t ∈ QuantumZipper.H)
    (h0₂ : η₂ 0 = 0)
    (hdisj : ∀ s t : ℝ≥0, 0 < s → 0 < t → η₁ s ≠ η₂ t)
    {u r : ℝ≥0} :
    η₁ u ∈ closure (activeDomain η₁ u η₂ r) := by
  set U : Set ℂ := QuantumZipper.H \ (η₁ '' Set.Icc 0 u ∪ η₂ '' Set.Icc 0 r)
  set S : Set ℂ := η₁ '' Set.Ioi u
  have hSU : S ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 < t := lt_of_le_of_lt zero_le ht
    refine ⟨hH₁ t ht0, ?_⟩
    rintro (⟨s, hs, hst⟩ | ⟨s, hs, hst⟩)
    · exact ht.not_ge (hinj₁ hst ▸ hs.2)
    · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs0
      · have hpos := hH₁ t ht0
        rw [← hst, h0₂] at hpos
        exact lt_irrefl (0 : ℝ) hpos
      · exact hdisj t s ht0 hs0 hst.symm
  have hSconn : IsPreconnected S := isPreconnected_Ioi.image η₁ hc₁.continuousOn
  have hSunb : ¬ Bornology.IsBounded S := unbounded_tail_of_tendsto_pole htr₁ u
  have hSsub : S ⊆ activeDomain η₁ u η₂ r := by
    intro z hz
    refine ⟨hSU hz, fun hbd => hSunb (hbd.subset (hSconn.subset_connectedComponentIn hz hSU))⟩
  have hcl : η₁ u ∈ closure S := by
    have hmem : u ∈ closure (Set.Ioi u) := by
      rw [mem_closure_iff_nhds]
      intro V hV
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
      refine ⟨u + ⟨ε / 2, by positivity⟩, ?_, ?_⟩
      · apply hball
        rw [Metric.mem_ball, NNReal.dist_eq]
        change |((u : ℝ) + ε / 2) - (u : ℝ)| < ε
        rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]
        linarith
      · show u < u + ⟨ε / 2, by positivity⟩
        exact lt_add_of_pos_right u (by exact_mod_cast half_pos hε)
    exact image_closure_subset_closure_image hc₁ ⟨u, hmem, rfl⟩
  exact closure_mono hSsub hcl

private theorem tip_mem_closure_activeDomain_right {η₁ η₂ : ℝ≥0 → ℂ}
    (hc₂ : Continuous η₂) (htr₂ : Tendsto (pt ∘ η₂) atTop (𝓝 pole))
    (hinj₂ : Function.Injective η₂)
    (hH₂ : ∀ t : ℝ≥0, 0 < t → η₂ t ∈ QuantumZipper.H)
    (h0₁ : η₁ 0 = 0)
    (hdisj : ∀ s t : ℝ≥0, 0 < s → 0 < t → η₁ s ≠ η₂ t)
    {u r : ℝ≥0} :
    η₂ r ∈ closure (activeDomain η₁ u η₂ r) := by
  have heq : activeDomain η₁ u η₂ r = activeDomain η₂ r η₁ u := by
    unfold activeDomain
    rw [Set.union_comm]
  rw [heq]
  exact tip_mem_closure_activeDomain_left hc₂ htr₂ hinj₂ hH₂ h0₁
    (fun s t hs ht h => hdisj t s ht hs h.symm)

private theorem ordinaryRetainedPair_of_disjoint {η₁ η₂ : ℝ≥0 → ℂ}
    (hc₁ : Continuous η₁) (hc₂ : Continuous η₂)
    (htr₁ : Tendsto (pt ∘ η₁) atTop (𝓝 pole)) (htr₂ : Tendsto (pt ∘ η₂) atTop (𝓝 pole))
    (hinj₁ : Function.Injective η₁) (hinj₂ : Function.Injective η₂)
    (h0₁ : η₁ 0 = 0) (h0₂ : η₂ 0 = 0)
    (hH₁ : ∀ t : ℝ≥0, 0 < t → η₁ t ∈ QuantumZipper.H)
    (hH₂ : ∀ t : ℝ≥0, 0 < t → η₂ t ∈ QuantumZipper.H)
    (hdisj : ∀ s t : ℝ≥0, 0 < s → 0 < t → η₁ s ≠ η₂ t)
    (hord : ∀ u r : ℝ≥0, HasOrderedProperCompletions η₁ u η₂ r)
    {u r : ℝ≥0} (hu : 0 < u) (hr : 0 < r) :
    Supp7.IsOrdinaryRetainedPair η₁ ⊤ u η₂ ⊤ r := by
  refine ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top, hH₁ u hu, hH₂ r hr, ?_, ?_, ?_, ?_, hord u r⟩
  · rintro ⟨s, _, hs⟩
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs0
    · have hpos := hH₂ r hr
      rw [← hs, h0₁] at hpos
      exact lt_irrefl (0 : ℝ) hpos
    · exact hdisj s r hs0 hr hs
  · rintro ⟨t, _, ht⟩
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht0
    · have hpos := hH₁ u hu
      rw [← ht, h0₂] at hpos
      exact lt_irrefl (0 : ℝ) hpos
    · exact hdisj u t hu ht0 ht.symm
  · exact tip_mem_closure_activeDomain_left hc₁ htr₁ hinj₁ hH₁ h0₂ hdisj
  · exact tip_mem_closure_activeDomain_right hc₂ htr₂ hinj₂ hH₂ h0₁ hdisj

/-- A pair of disjoint, ray-avoiding `κ = 2` flow lines `(η₁, η₂)` from `0` on a common GFF `h`
with angle separation `θ₂ - θ₁ = 2π`, so that `η₂` stays strictly left of `η₁` and `(η₁, η₂)` is
almost surely an `IsOrdinaryRetainedPair` at every pair of positive cutoffs `(u, r)`. -/
structure DisjointFlowPair2 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] where
  b : ℝ → ℝ
  jumps : Finset ℝ
  hb : IsPiecewiseConstantBoundaryData b jumps
  h : Ω → HField
  hh : IsGFFWithBoundaryData P h b jumps
  θ₁ : ℝ
  θ₂ : ℝ
  hθ : θ₁ < θ₂
  hθ_diff : θ₂ - θ₁ = 2 * Real.pi
  η₁ : Ω → ℝ≥0 → ℂ
  η₂ : Ω → ℝ≥0 → ℂ
  ζ₁ : Ω → ℝ≥0∞
  ζ₂ : Ω → ℝ≥0∞
  hfl₁ : IsFlowLine 2 b jumps 0 θ₁ P h η₁ ζ₁
  hfl₂ : IsFlowLine 2 b jumps 0 θ₂ P h η₂ ζ₂
  hae : ∀ᵐ ω ∂P,
    ζ₁ ω = ⊤ ∧ ζ₂ ω = ⊤ ∧
    Continuous (η₁ ω) ∧ Continuous (η₂ ω) ∧
    Tendsto (pt ∘ η₁ ω) atTop (𝓝 pole) ∧ Tendsto (pt ∘ η₂ ω) atTop (𝓝 pole) ∧
    Function.Injective (η₁ ω) ∧ Function.Injective (η₂ ω) ∧
    η₁ ω 0 = 0 ∧ η₂ ω 0 = 0 ∧
    (∀ t : ℝ≥0, 0 < t → η₁ ω t ∈ QuantumZipper.H) ∧
    (∀ t : ℝ≥0, 0 < t → η₂ ω t ∈ QuantumZipper.H) ∧
    (∀ s t : ℝ≥0, 0 < s → 0 < t → η₁ ω s ≠ η₂ ω t) ∧
    (∀ u r : ℝ≥0, 0 < u → 0 < r → Supp7.IsOrdinaryRetainedPair (η₁ ω) (ζ₁ ω) u (η₂ ω) (ζ₂ ω) r)

private theorem tendsto_pt_reflectC_pole {η : ℝ≥0 → ℂ}
    (htr : Tendsto (pt ∘ η) atTop (𝓝 pole)) :
    Tendsto (pt ∘ fun t => LP.reflectC (η t)) atTop (𝓝 pole) := by
  have h2 : Tendsto η atTop (Filter.comap ((↑) : ℂ → OnePoint ℂ) (𝓝 (OnePoint.infty : OnePoint ℂ))) :=
    tendsto_comap_iff.2 htr
  rw [OnePoint.comap_coe_nhds_infty, Filter.coclosedCompact_eq_cocompact] at h2
  have hinf : Tendsto (fun t => ‖η t‖) atTop atTop := tendsto_norm_cocompact_atTop.comp h2
  have hinf' : Tendsto (fun t => ‖LP.reflectC (η t)‖) atTop atTop := by
    refine hinf.congr fun t => ?_
    simp [LP.reflectC]
  have hcob : Tendsto (fun t => LP.reflectC (η t)) atTop (Filter.cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact]; exact tendsto_norm_atTop_iff_cobounded.1 hinf'
  rw [← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty] at hcob
  exact tendsto_comap_iff.1 hcob

/-- Reflecting a `DisjointFlowPair2` across the imaginary axis via `FlowReflect.IsFlowLine.reflect`
swaps the two flow lines and negates their angles, preserving `DisjointFlowPair2`. -/
def DisjointFlowPair2.reflect {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (D : DisjointFlowPair2 Ω P) : DisjointFlowPair2 Ω P := by
  have hb' : IsPiecewiseConstantBoundaryData (Sec7.FlowReflect.reflData D.b)
      (Sec7.FlowReflect.reflJumps D.jumps) :=
    Sec7.FlowReflect.isPiecewiseConstantBoundaryData_reflData D.hb
  have hh' : IsGFFWithBoundaryData P (fun ω => Sec7.FlowReflect.reflField (D.h ω))
      (Sec7.FlowReflect.reflData D.b) (Sec7.FlowReflect.reflJumps D.jumps) :=
    Sec7.FlowReflect.IsGFFWithBoundaryData.reflect D.hh
  have hfl₁' : IsFlowLine 2 (Sec7.FlowReflect.reflData D.b) (Sec7.FlowReflect.reflJumps D.jumps)
      0 (-D.θ₂) P (fun ω => Sec7.FlowReflect.reflField (D.h ω))
      (fun ω t => LP.reflectC (D.η₂ ω t)) D.ζ₂ := by
    simpa only [neg_zero] using Sec7.FlowReflect.IsFlowLine.reflect D.hb D.hfl₂
  have hfl₂' : IsFlowLine 2 (Sec7.FlowReflect.reflData D.b) (Sec7.FlowReflect.reflJumps D.jumps)
      0 (-D.θ₁) P (fun ω => Sec7.FlowReflect.reflField (D.h ω))
      (fun ω t => LP.reflectC (D.η₁ ω t)) D.ζ₁ := by
    simpa only [neg_zero] using Sec7.FlowReflect.IsFlowLine.reflect D.hb D.hfl₁
  have hθ' : -D.θ₂ < -D.θ₁ := neg_lt_neg D.hθ
  have hθ_diff' : -D.θ₁ - (-D.θ₂) = 2 * Real.pi := by linarith [D.hθ_diff]
  have hsep : Real.pi * 2 / (4 - 2) ≤ -D.θ₁ - (-D.θ₂) := by linarith [Real.pi_pos]
  have hsr := Seal.Final.IsFlowLine_stays_right_of_lt (hκ := by norm_num) (hκ4 := by norm_num)
    (hb := hb') (hx := le_rfl) (hθ := hθ') (hh := hh') (hη₁ := hfl₁') (hη₂ := hfl₂')
  refine ⟨Sec7.FlowReflect.reflData D.b, Sec7.FlowReflect.reflJumps D.jumps, hb',
    fun ω => Sec7.FlowReflect.reflField (D.h ω), hh', -D.θ₂, -D.θ₁, hθ', hθ_diff',
    fun ω t => LP.reflectC (D.η₂ ω t), fun ω t => LP.reflectC (D.η₁ ω t), D.ζ₂, D.ζ₁,
    hfl₁', hfl₂', ?_⟩
  filter_upwards [D.hae, hsr.1] with ω hω hord
  rcases hω with ⟨hζ₁, hζ₂, hc₁, hc₂, htr₁, htr₂, hinj₁, hinj₂, h0₁, h0₂, hH₁, hH₂, hdisj, -⟩
  have hrc_inj : Function.Injective LP.reflectC := Sec7.FlowReflect.reflectC_involutive.injective
  have hrc0 : LP.reflectC 0 = 0 := by simp [LP.reflectC]
  have hc₁' : Continuous (fun t => LP.reflectC (D.η₂ ω t)) := LP.continuous_reflectC.comp hc₂
  have hc₂' : Continuous (fun t => LP.reflectC (D.η₁ ω t)) := LP.continuous_reflectC.comp hc₁
  have htr₁' := tendsto_pt_reflectC_pole htr₂
  have htr₂' := tendsto_pt_reflectC_pole htr₁
  have hinj₁' : Function.Injective (fun t => LP.reflectC (D.η₂ ω t)) := hrc_inj.comp hinj₂
  have hinj₂' : Function.Injective (fun t => LP.reflectC (D.η₁ ω t)) := hrc_inj.comp hinj₁
  have h0₁' : LP.reflectC (D.η₂ ω 0) = 0 := by rw [h0₂, hrc0]
  have h0₂' : LP.reflectC (D.η₁ ω 0) = 0 := by rw [h0₁, hrc0]
  have hH₁' : ∀ t : ℝ≥0, 0 < t → LP.reflectC (D.η₂ ω t) ∈ QuantumZipper.H :=
    fun t ht => Sec7.FlowReflect.reflectC_mem_H (hH₂ t ht)
  have hH₂' : ∀ t : ℝ≥0, 0 < t → LP.reflectC (D.η₁ ω t) ∈ QuantumZipper.H :=
    fun t ht => Sec7.FlowReflect.reflectC_mem_H (hH₁ t ht)
  have hdisj' : ∀ s t : ℝ≥0, 0 < s → 0 < t → LP.reflectC (D.η₂ ω s) ≠ LP.reflectC (D.η₁ ω t) :=
    fun s t hs ht h => hdisj t s ht hs (hrc_inj h).symm
  refine ⟨hζ₂, hζ₁, hc₁', hc₂', htr₁', htr₂', hinj₁', hinj₂', h0₁', h0₂', hH₁', hH₂', hdisj',
    fun u r hu hr => ?_⟩
  rw [hζ₁, hζ₂] at hord ⊢
  exact ordinaryRetainedPair_of_disjoint hc₁' hc₂' htr₁' htr₂' hinj₁' hinj₂' h0₁' h0₂' hH₁' hH₂'
    hdisj' (fun a c => hord a c ENNReal.coe_lt_top ENNReal.coe_lt_top) hu hr

private theorem cum_wL_nonneg {x : ℝ} (hx : 0 < x) (s : Side) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ ((Word.one .right x 1).more 0 2).cum s r := by
  cases s
  · rw [N14_1.cum_more' _ 0 2 .left hr]
    show (0 : ℝ) ≤ 0 + ∑ i : Fin 0, _
    simp
  · rw [N14_1.cum_more' _ 0 2 .right hr]
    change 0 ≤ 2 + ∑ i : Fin 1, (if |([(x, (1 : ℝ))].get i).1| ≤ r then ([(x, (1 : ℝ))].get i).2 else 0)
    rw [Fin.sum_univ_one]
    change 0 ≤ 2 + if |x| ≤ r then (1 : ℝ) else 0
    split_ifs <;> linarith

private theorem cum_wR_nonneg {x : ℝ} (hx : 0 < x) (s : Side) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ ((Word.one .right x 1).more 2 0).cum s r := by
  cases s
  · rw [N14_1.cum_more' _ 2 0 .left hr]
    show (0 : ℝ) ≤ 2 + ∑ i : Fin 0, _
    simp
  · rw [N14_1.cum_more' _ 2 0 .right hr]
    change 0 ≤ 0 + ∑ i : Fin 1, (if |([(x, (1 : ℝ))].get i).1| ≤ r then ([(x, (1 : ℝ))].get i).2 else 0)
    rw [Fin.sum_univ_one]
    change 0 ≤ 0 + if |x| ≤ r then (1 : ℝ) else 0
    split_ifs <;> linarith

/-- **Existence of the disjoint `κ = 2` flow-line pair for `w = Word.one .right x 1` (`x > 0`).**
On `P = (w.more 0 2).field 2`, there exists a `DisjointFlowPair2` with `θ₁ = -2π`, `θ₂ = 0`,
`h = id`, `b = (N7_1H.stepsOf 2 (w.more 0 2)).value`, whose completed traces equal `N14_1.pathR 2 w`
and `N14_1.pathL 2 w` almost surely. -/
theorem exists_flowPair_one_right {x : ℝ} (hx : 0 < x) :
    let w := Word.one .right x 1
    let wL := w.more 0 2
    let b := N7_1H.stepsOf 2 wL
    let P := wL.field 2
    letI : IsProbabilityMeasure P := N14_1.isProb_field w
    ∃ D : DisjointFlowPair2 HField P,
      D.b = b.value ∧ D.jumps = b.changes ∧ D.h = id ∧
      D.θ₁ = -2 * Real.pi ∧ D.θ₂ = 0 ∧
      (∀ᵐ ω ∂P, completedTrace (D.η₁ ω) (D.ζ₁ ω) = N14_1.pathR 2 w ω) ∧
      (∀ᵐ ω ∂P, completedTrace (D.η₂ ω) (D.ζ₂ ω) = N14_1.pathL 2 w ω) := by
  intro w wL b P
  letI : IsProbabilityMeasure P := N14_1.isProb_field w
  have hw : w.legal := N14_3.legal_one_right hx.le (by norm_num)
  have hwL : wL.legal := N14_1.legal_more' hw le_rfl zero_le_two
  have hwR : (w.more 2 0).legal := N14_1.legal_more' hw zero_le_two le_rfl
  have hord2 : ordinary (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hb : b.valid := N7_1H.stepsOf_valid 2 wL
  have hG : IsGFFWithBoundaryData P id b.value b.changes := by
    show IsGFFWithBoundaryData (wL.field 2) id (wL.heights 2) (N7_1H.marksF wL : Set ℝ)
    rw [N7_1H.coe_marksF]
    exact N7_1F.gff_word 2 wL
  obtain ⟨ηR, ζR, hflR⟩ := N7_1L.exists_isFlowLine_pos (by norm_num : (0 : ℝ) < 2) hb (x := 0)
    (θ := -2 * Real.pi) hG
  obtain ⟨ηL, ζL, hflL⟩ := N7_1L.exists_isFlowLine_pos (by norm_num : (0 : ℝ) < 2) hb (x := 0)
    (θ := 0) hG
  have hwordL : b.word 2 0 0 = wL := stepsOf_word_zero hx
  have hwordR : b.word 2 0 (-2 * Real.pi) = w.more 2 0 := stepsOf_word_neg_two_pi hx
  have hlegL : (b.word 2 0 0).legal := hwordL ▸ hwL
  have hlegR : (b.word 2 0 (-2 * Real.pi)).legal := hwordR ▸ hwR
  -- Completed-trace measurability and identification with `pathL`, `pathR`
  have hmL : AEMeasurable (fun ω => completedTrace (ηL ω) (ζL ω)) P := by
    simpa only [N7_1L.map_translate_zero] using N7_1L.aemeasurable_ct (by norm_num) hlegL hflL
  have hmR : AEMeasurable (fun ω => completedTrace (ηR ω) (ζR ω)) P := by
    simpa only [N7_1L.map_translate_zero] using N7_1L.aemeasurable_ct (by norm_num) hlegR hflR
  have hBL : BoundaryLine 2 b 0 0 P id (fun ω => completedTrace (ηL ω) (ζL ω)) :=
    ⟨hmL, ηL, ζL, hflL, Eventually.of_forall fun _ => rfl⟩
  have hBR : BoundaryLine 2 b 0 (-2 * Real.pi) P id (fun ω => completedTrace (ηR ω) (ζR ω)) :=
    ⟨hmR, ηR, ζR, hflR, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨hL', hL'T, hpathL⟩ := N5_2.pathOf_boundary' (by norm_num) hlegL hBL
  obtain ⟨hR', hR'T, hpathR⟩ := N5_2.pathOf_boundary' (by norm_num) hlegR hBR
  have hhL' : hL' = id := by
    funext ω
    have h1 := isTranslateAddConst_zero_eq (hL'T ω)
    simp only [zero_mul, N25_2Pin.shift_zero] at h1
    exact h1
  have hhR' : hR' = fun ω => shift ω (-(2 * lam 2)) := by
    funext ω
    have h1 := isTranslateAddConst_zero_eq (hR'T ω)
    rw [neg_two_pi_mul_chiC_two] at h1
    exact h1
  have hpathL' : PathOf 2 wL P id (fun ω => completedTrace (ηL ω) (ζL ω)) := by
    have h1 := hpathL
    rw [hwordL, hhL'] at h1
    have e : (fun ω => ((completedTrace (ηL ω) (ζL ω)).map (translate (-((0 : ℝ) : ℂ))), id ω)) =
        fun ω => (completedTrace (ηL ω) (ζL ω), id ω) := by
      funext ω; exact Prod.ext (by simpa only [Complex.ofReal_zero, neg_zero] using N7_1L.map_translate_zero _) rfl
    unfold PathOf at h1 ⊢
    rwa [e] at h1
  have hpathR' : PathOf 2 (w.more 2 0) P (fun ω => shift ω (-(2 * lam 2)))
      (fun ω => completedTrace (ηR ω) (ζR ω)) := by
    have h1 := hpathR
    rw [hwordR, hhR'] at h1
    have e : (fun ω => ((completedTrace (ηR ω) (ζR ω)).map (translate (-((0 : ℝ) : ℂ))), shift ω (-(2 * lam 2)))) =
        fun ω => (completedTrace (ηR ω) (ζR ω), shift ω (-(2 * lam 2))) := by
      funext ω; exact Prod.ext (by simpa only [Complex.ofReal_zero, neg_zero] using N7_1L.map_translate_zero _) rfl
    unfold PathOf at h1 ⊢
    rwa [e] at h1
  have haeL_eq : ∀ᵐ ω ∂P, completedTrace (ηL ω) (ζL ω) = N14_1.pathL 2 w ω :=
    ae_eq_graphPath_of_pathOf (by norm_num) hwL.1 hpathL'
  have haeR_eq : ∀ᵐ ω ∂P, completedTrace (ηR ω) (ζR ω) = N14_1.pathR 2 w ω :=
    ae_eq_graphPath_of_pathOf (by norm_num) hwR.1 hpathR'
  -- Marginals of `pathL` and `pathR`
  have hmapL : P.map (N14_1.pathL 2 w) = chordal 2 wL := by
    rw [← (N14_1.pair_marginals (by norm_num) hw.1).1, N14_1.pairLaw,
      Measure.map_map measurable_fst ((N14_1.measurable_pathL (by norm_num) hw.1).prodMk
        (N14_1.measurable_pathR (by norm_num) hw.1))]
    rfl
  have hmapR : P.map (N14_1.pathR 2 w) = chordal 2 (w.more 2 0) := by
    rw [← (N14_1.pair_marginals (by norm_num) hw.1).2, N14_1.pairLaw,
      Measure.map_map measurable_snd ((N14_1.measurable_pathL (by norm_num) hw.1).prodMk
        (N14_1.measurable_pathR (by norm_num) hw.1))]
    rfl
  have hm_pathL : AEMeasurable (N14_1.pathL 2 w) P :=
    (N14_1.measurable_pathL (k := 2) (by norm_num) hw.1).aemeasurable
  have hm_pathR : AEMeasurable (N14_1.pathR 2 w) P :=
    (N14_1.measurable_pathR (k := 2) (by norm_num) hw.1).aemeasurable
  have hgoodL : ∀ᵐ ω ∂P, N4_5I.Good (N14_1.pathL 2 w ω) :=
    ae_of_ae_map hm_pathL (hmapL.symm ▸ (N14_1.ae_left_path hord2 hw).mono fun _ h => h.1)
  have hgoodR : ∀ᵐ ω ∂P, N4_5I.Good (N14_1.pathR 2 w ω) :=
    ae_of_ae_map hm_pathR (hmapR.symm ▸ (N14_1.ae_right_path hord2 hw).mono fun _ h => h.1)
  have havLL : ∀ᵐ ω ∂P, Disjoint (N14_1.pathL 2 w ω).realTrace Side.left.ray :=
    ae_of_ae_map hm_pathL (hmapL.symm ▸ N14_1.ae_avoid_full hord2 hwL .left (cum_wL_nonneg hx .left))
  have havLR : ∀ᵐ ω ∂P, Disjoint (N14_1.pathL 2 w ω).realTrace Side.right.ray :=
    ae_of_ae_map hm_pathL (hmapL.symm ▸ N14_1.ae_avoid_full hord2 hwL .right (cum_wL_nonneg hx .right))
  have havRL : ∀ᵐ ω ∂P, Disjoint (N14_1.pathR 2 w ω).realTrace Side.left.ray :=
    ae_of_ae_map hm_pathR (hmapR.symm ▸ N14_1.ae_avoid_full hord2 hwR .left (cum_wR_nonneg hx .left))
  have havRR : ∀ᵐ ω ∂P, Disjoint (N14_1.pathR 2 w ω).realTrace Side.right.ray :=
    ae_of_ae_map hm_pathR (hmapR.symm ▸ N14_1.ae_avoid_full hord2 hwR .right (cum_wR_nonneg hx .right))
  -- Extract generating drivers `(WR, WL)` from `hflR` and `hflL`
  obtain ⟨_, _, WR, _, _, _, _, hWR_coup, hWR_gen⟩ := id hflR
  obtain ⟨_, _, WL, _, _, _, _, hWL_coup, hWL_gen⟩ := id hflL
  have hWR_reg : ∀ᵐ ω ∂P, (∀ t, (t : ℝ≥0∞) < ζR ω → True) ∧ ContinuousOn (fun t => WR t ω) {t | (t : ℝ≥0∞) < ζR ω} ∧ WR 0 ω = 0 := by
    filter_upwards [hWR_coup.1.2.2.2.2] with ω hω
    exact ⟨fun _ _ => trivial, hω.2.2.2.1, hω.1⟩
  have hWL_reg : ∀ᵐ ω ∂P, ContinuousOn (fun t => WL t ω) {t | (t : ℝ≥0∞) < ζL ω} ∧ WL 0 ω = 0 := by
    filter_upwards [hWL_coup.1.2.2.2.2] with ω hω
    exact ⟨hω.2.2.2.1, hω.1⟩
  -- Lifetimes, continuity, transience
  have hζL := N5_2.ae_life_top (by norm_num) hlegL hflL
  have hζR := N5_2.ae_life_top (by norm_num) hlegR hflR
  have hcL := N5_2.ae_continuousOn hflL
  have hcR := N5_2.ae_continuousOn hflR
  have htrL := N5_2.ae_transient (by norm_num) hlegL.1 hflL
  have htrR := N5_2.ae_transient (by norm_num) hlegR.1 hflR
  -- Theorem 1.5 ordering and non-intersection from `Seal.Final.IsFlowLine_stays_right_of_lt`
  have hθ : (-2 * Real.pi : ℝ) < 0 := by linarith [Real.pi_pos]
  have hsep : Real.pi * 2 / (4 - 2) ≤ 0 - (-2 * Real.pi) := by linarith [Real.pi_pos]
  have hsr := Seal.Final.IsFlowLine_stays_right_of_lt (hκ := by norm_num) (hκ4 := by norm_num)
    (hb := hb) (hx := le_rfl) (hθ := hθ) (hh := hG) (hη₁ := hflR) (hη₂ := hflL)
  have hae : ∀ᵐ ω ∂P,
      ζR ω = ⊤ ∧ ζL ω = ⊤ ∧
      Continuous (ηR ω) ∧ Continuous (ηL ω) ∧
      Tendsto (pt ∘ ηR ω) atTop (𝓝 pole) ∧ Tendsto (pt ∘ ηL ω) atTop (𝓝 pole) ∧
      Function.Injective (ηR ω) ∧ Function.Injective (ηL ω) ∧
      ηR ω 0 = 0 ∧ ηL ω 0 = 0 ∧
      (∀ t : ℝ≥0, 0 < t → ηR ω t ∈ QuantumZipper.H) ∧
      (∀ t : ℝ≥0, 0 < t → ηL ω t ∈ QuantumZipper.H) ∧
      (∀ s t : ℝ≥0, 0 < s → 0 < t → ηR ω s ≠ ηL ω t) ∧
      (∀ u r : ℝ≥0, 0 < u → 0 < r → Supp7.IsOrdinaryRetainedPair (ηR ω) (ζR ω) u (ηL ω) (ζL ω) r) := by
    filter_upwards [hζR, hζL, hcR, hcL, htrR, htrL, haeR_eq, haeL_eq, hgoodR, hgoodL,
      havRL, havRR, havLL, havLR, hWR_reg, hWL_reg, hWR_gen, hWL_gen, hsr.1, hsr.2 hsep] with ω
      hζRω hζLω hcRω hcLω htrRω htrLω eR eL hgR hgL haRL haRR haLL haLR hWRr hWLr hWRg hWLg hord hnocont
    rw [hζRω] at hcRω htrRω eR hWRr hWRg hord hnocont
    rw [hζLω] at hcLω htrLω eL hWLr hWLg hord hnocont
    have hcontR : Continuous (ηR ω) :=
      continuousOn_univ.1 (by convert hcRω using 1; ext t; simp)
    have hcontL : Continuous (ηL ω) :=
      continuousOn_univ.1 (by convert hcLω using 1; ext t; simp)
    have hWR_cont : Continuous (fun t => WR t ω) :=
      continuousOn_univ.1 (by convert hWRr.2.1 using 1; ext t; simp)
    have hWL_cont : Continuous (fun t => WL t ω) :=
      continuousOn_univ.1 (by convert hWLr.1 using 1; ext t; simp)
    have hWR_g' : IsGeneratingTrace (fun t => WR t ω) ⊤ (ηR ω) := by
      simpa only [Complex.ofReal_zero, sub_zero] using hWRg
    have hWL_g' : IsGeneratingTrace (fun t => WL t ω) ⊤ (ηL ω) := by
      simpa only [Complex.ofReal_zero, sub_zero] using hWLg
    have hregR : N5_2.Regular (ηR ω) ⊤ := ⟨hcRω, htrRω⟩
    have hregL : N5_2.Regular (ηL ω) ⊤ := ⟨hcLω, htrLω⟩
    rw [← eR] at hgR haRL haRR
    rw [← eL] at hgL haLL haLR
    have hinjR := injective_of_good_generating hWR_cont hWRr.2.2 hWR_g' hregR hgR
    have hinjL := injective_of_good_generating hWL_cont hWLr.2 hWL_g' hregL hgL
    have h0R : ηR ω 0 = 0 := hWR_g'.1
    have h0L : ηL ω 0 = 0 := hWL_g'.1
    have hHR : ∀ t : ℝ≥0, 0 < t → ηR ω t ∈ QuantumZipper.H :=
      fun t ht => mem_H_of_pos_of_avoid hregR hgR h0R hinjR haRL haRR ht
    have hHL : ∀ t : ℝ≥0, 0 < t → ηL ω t ∈ QuantumZipper.H :=
      fun t ht => mem_H_of_pos_of_avoid hregL hgL h0L hinjL haLL haLR ht
    have hdisj : ∀ s t : ℝ≥0, 0 < s → 0 < t → ηR ω s ≠ ηL ω t := fun s t hs _ heq =>
      hnocont s t ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top, heq, hHR s hs⟩
    refine ⟨hζRω, hζLω, hcontR, hcontL, htrRω rfl, htrLω rfl, hinjR, hinjL, h0R, h0L, hHR, hHL,
      hdisj, fun u r hu hr => ?_⟩
    rw [hζRω, hζLω]
    exact ordinaryRetainedPair_of_disjoint hcontR hcontL (htrRω rfl) (htrLω rfl) hinjR hinjL
      h0R h0L hHR hHL hdisj (fun a c => hord a c ENNReal.coe_lt_top ENNReal.coe_lt_top) hu hr
  exact ⟨⟨b.value, b.changes, hb, id, hG, -2 * Real.pi, 0, hθ, by ring, ηR, ηL, ζR, ζL,
    hflR, hflL, hae⟩, rfl, rfl, rfl, rfl, rfl, haeR_eq, haeL_eq⟩

end IGBlueprint.Lib.N14_3Strict
