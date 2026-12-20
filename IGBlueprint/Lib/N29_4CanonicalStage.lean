import IGBlueprint.Lib.N29_4FullDriverLaw
import InteractingSLE.Spec.Sec7.PocketMartLife

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.MartChar.RealFlow
open InteractingSLE.Sec7.PocketTraversal InteractingSLE.Sec7.PocketMartLife

/-- The canonical completed drive of a continuous capacity driver. -/
def canonicalDrive (w : Word) (W : ℝ≥0 → ℝ) : Drive where
  W := StageLaw.reg W
  V := fun s i t => match s with
    | .left => if hi : i < w.left.length then
        -rightImg (fun u : ℝ => -(StageLaw.reg W) u.toNNReal) (-w.xL ⟨i,hi⟩) t else 0
    | .right => if hi : i < w.right.length then
        rightImg (fun u : ℝ => (StageLaw.reg W) u.toNNReal) (w.xR ⟨i,hi⟩) t else 0
  life := ⊤

def canonicalStage (w : Word) (W : ℝ≥0 → ℝ) : Stage :=
  ⟨canonicalDrive w W,StageLaw.ctrace (canonicalDrive w W)⟩

theorem measurable_canonicalDrive (w : Word) : Measurable (canonicalDrive w) := by
  have hWm : Measurable (StageLaw.reg : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ)) :=
    StageLaw.measurable_reg (X := fun t (W : ℝ≥0 → ℝ) => W t) fun t => measurable_pi_apply t
  have hVm : Measurable fun W => (canonicalDrive w W).V := by
    refine measurable_pi_iff.2 fun s => measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun t => ?_
    cases s
    · by_cases hi : i < w.left.length
      · simp only [canonicalDrive,hi,dite_true]
        exact (MartChar.measurable_rightImg_realPath
          (𝓕 := Filtration.const ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) le_rfl)
          (W := fun u p => -(StageLaw.reg p) u) (fun u => ((measurable_pi_apply u).comp hWm).neg)
          (fun p => (StageLaw.continuous_reg p).neg) (-w.xL ⟨i,hi⟩) t).neg
      · simpa [canonicalDrive,hi] using (measurable_const : Measurable (fun _ : ℝ≥0 → ℝ => (0:ℝ)))
    · by_cases hi : i < w.right.length
      · simp only [canonicalDrive,hi,dite_true]
        exact MartChar.measurable_rightImg_realPath
          (𝓕 := Filtration.const ℝ≥0 (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) le_rfl)
          (W := fun u p => (StageLaw.reg p) u) (fun u => (measurable_pi_apply u).comp hWm)
          (fun p => StageLaw.continuous_reg p) (w.xR ⟨i,hi⟩) t
      · simpa [canonicalDrive,hi] using (measurable_const : Measurable (fun _ : ℝ≥0 → ℝ => (0:ℝ)))
  have hVc (W : ℝ≥0 → ℝ) (s : Side) (i : ℕ) : Continuous ((canonicalDrive w W).V s i) := by
    cases s
    · change Continuous (fun t : ℝ≥0 => if hi : i < w.left.length then -rightImg (fun u : ℝ => -(StageLaw.reg W) u.toNNReal) (-w.xL ⟨i,hi⟩) t else 0)
      split_ifs with hi
      · exact (MartChar.isForcePath_rightImg ((StageLaw.continuous_reg W).neg.comp continuous_real_toNNReal) _).1.neg
      · exact continuous_const
    · change Continuous (fun t : ℝ≥0 => if hi : i < w.right.length then rightImg (fun u : ℝ => (StageLaw.reg W) u.toNNReal) (w.xR ⟨i,hi⟩) t else 0)
      split_ifs with hi
      · exact (MartChar.isForcePath_rightImg ((StageLaw.continuous_reg W).comp continuous_real_toNNReal) _).1
      · exact continuous_const
  have hdec : Measurable fun W => decide (Continuous (canonicalDrive w W).W ∧ ∀ s i, Continuous ((canonicalDrive w W).V s i)) := by
    have he : (fun W => decide (Continuous (canonicalDrive w W).W ∧ ∀ s i, Continuous ((canonicalDrive w W).V s i))) = fun _ => true :=
      funext fun W => decide_eq_true ⟨StageLaw.continuous_reg W,hVc W⟩
    rw [he]; exact measurable_const
  exact StageLaw.measurable_of_comap (hWm.prodMk (hVm.prodMk (measurable_const.prodMk hdec)))

theorem measurable_canonicalStage (w : Word) : Measurable (canonicalStage w) := by
  have hWm : Measurable fun W => (canonicalDrive w W).W := measurable_driveW.comp (measurable_canonicalDrive w)
  have hdt := measurable_snd.comp (LP.measurable_drivingTrace.comp
    (measurable_const.prodMk hWm : Measurable (fun W => ((⊤:ℝ≥0∞),(canonicalDrive w W).W))))
  have hη : Measurable fun W => (canonicalStage w W).η :=
    StageLaw.measurable_creg fun t => (measurable_pi_apply t).comp hdt
  have hdec : Measurable fun W => decide (Continuous (canonicalStage w W).η) := by
    rw [show (fun W => decide (Continuous (canonicalStage w W).η)) = fun _ => true from
      funext fun W => decide_eq_true (StageLaw.continuous_creg _)]
    exact measurable_const
  exact StageLaw.measurable_of_comap ((measurable_canonicalDrive w).prodMk (hη.prodMk hdec))

/-- An infinite-lifetime generated stage is reconstructed from its driver
and the initial word, by the real flow and the Borel trace reconstruction. -/
theorem canonicalStage_eq {w : Word} {a : Stage} (hf : a.toDrive.frozen w) (ht : a.life = ⊤)
    (hgen : a.generated) (htrans : a.toDrive.transports w) (hW0 : a.W 0 = 0) : canonicalStage w a.W = a := by
  have hW : (canonicalDrive w a.W).W = a.W := StageLaw.reg_eq hf.1
  have hV : (canonicalDrive w a.W).V = a.toDrive.V := by
    funext s i t
    cases s
    · by_cases hi : i < w.left.length
      · obtain ⟨v,hv,hagree⟩ := (htrans t (by simp [ht])).1 ⟨i,hi⟩
        have hv' := (Certify2426.isLeftForceImage_iff.1 hv).2.2.2 t
        have he := hagree (show t ∈ Icc 0 t from ⟨zero_le,le_rfl⟩)
        change a.V .left i t = v t at he
        rw [he,hv']
        simp only [canonicalDrive,dif_pos hi,StageLaw.reg_eq hf.1]
        congr 1
        symm
        apply InteractingSLE.Sec7.Lemma71B.rightImg_congr ((hf.1.neg).comp continuous_real_toNNReal) t.coe_nonneg
        intro r hr
        simp [Drive.stopW,min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]
      · have h := hf.2.2.1 .left i (by simpa [Word.atSide,Side.select] using le_of_not_gt hi)
        simp [canonicalDrive,hi,h]
    · by_cases hi : i < w.right.length
      · obtain ⟨v,hv,hagree⟩ := (htrans t (by simp [ht])).2 ⟨i,hi⟩
        have hv' := (Certify2426.isRightForceImage_iff.1 hv).2.2.2 t
        have he := hagree (show t ∈ Icc 0 t from ⟨zero_le,le_rfl⟩)
        change a.V .right i t = v t at he
        rw [he,hv']
        simp only [canonicalDrive,dif_pos hi,StageLaw.reg_eq hf.1]
        symm
        apply InteractingSLE.Sec7.Lemma71B.rightImg_congr (hf.1.comp continuous_real_toNNReal) t.coe_nonneg
        intro r hr
        simp [Drive.stopW,min_eq_right (Real.toNNReal_le_iff_le_coe.2 hr.2)]
      · have h := hf.2.2.1 .right i (by simpa [Word.atSide,Side.select] using le_of_not_gt hi)
        simp [canonicalDrive,hi,h]
  have hdrive : canonicalDrive w a.W = a.toDrive := by
    have hl : (canonicalDrive w a.W).life = a.toDrive.life := ht.symm
    cases hca : canonicalDrive w a.W with
    | mk W' V' life' =>
      cases ha : a.toDrive with
      | mk W V life =>
        rw [hca,ha] at hW hV hl
        change W' = W at hW
        change V' = V at hV
        change life' = life at hl
        subst W V life
        rfl
  have hηc : Continuous a.η := continuousOn_univ.1 (by simpa [ht] using hgen.1.2.1)
  have hη : StageLaw.ctrace a.toDrive = a.η := by
    unfold StageLaw.ctrace
    have hdt := congrArg Prod.snd (LP.drivingTrace_eq hgen.1 hf.1.continuousOn hW0 fun _ _ => rfl)
    rw [hdt,show a.toDrive.life = ⊤ from ht]
    simpa using StageLaw.creg_eq hηc
  cases a with
  | mk D η => change Stage.mk _ _ = Stage.mk D η; rw [hdrive,hη]

/-- The canonical reconstruction sends the reference driver law to the
specified stage law. -/
theorem canonical_stage_law {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) {ν : Measure Drive}
    (hν : ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
      (X : Ω → Drive) B, Evolves q w P F X B → P.map (fun x => (X x).killed w) = ν) :
    (ν.map Drive.W).map (canonicalStage w) = stageLaw q w := by
  obtain ⟨e,Y,hR,hYm,hYlaw⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hq hw.1)
  have htop := N61_1.life_eq_top_of_legal hw hR
  obtain ⟨hYm',⟨F,B,hEv⟩,hG⟩ := hR
  have htrans := N2_1.ae_reciprocal_transports hEv
  have h0 := hEv.2.2.2.2.2
  have hcanon : ∀ᵐ x ∂e.law, canonicalStage w (Y x).W = Y x := by
    filter_upwards [hG,htop,htrans,h0] with x hg ht ht' hpath
    exact canonicalStage_eq hg.1 ht hg.2 ht'.2 hpath.1
  have hkill : ∀ᵐ x ∂e.law, ((Y x).toDrive.killed w).W = (Y x).W := by
    filter_upwards [htop] with x hx
    funext t; simp [Drive.killed,hx]
  rw [←hν _ _ _ _ _ _ hEv,AEMeasurable.map_map_of_aemeasurable measurable_driveW.aemeasurable
    (N2_1.aemeasurable_killed hq hEv)]
  change (e.law.map (fun x => ((Y x).toDrive.killed w).W)).map (canonicalStage w) = _
  rw [Measure.map_congr hkill]
  have hm : Measurable (fun x => (Y x).W) := measurable_driveW.comp ((comap_measurable (fun a : Stage => (a.toDrive,a.η,decide (Continuous a.η)))).fst.comp hYm')
  rw [Measure.map_map (measurable_canonicalStage w) hm]
  change e.law.map (fun x => canonicalStage w (Y x).W) = _
  rw [Measure.map_congr hcanon,hYlaw]
  rfl

end IGBlueprint.Lib.N29_4
