import IGBlueprint.Lib.N6_3Run
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N15_3Visit

/-!
# Node 6.3: the terminal germ through the explicit reading (`hpath`)

On a generated stage of infinite lifetime, the restarted stage at time `t` has the shifted tip
as its trace (`rstage`). The boundary extension of the unzipping map sends the shifted tip at
time `s` to `η (t + s)`. So the reversed restarted path, read in the explicit unzipping chart, is
the reversed path from the target down to `η t`, run with the clock `χ` (`chi`). The two raw
curves agree until `η t`. Every stub smaller than the distance from the target to `η t` is
therefore the same (`N6_3.stub_congr`), and every germ set contains both curves or neither
(`germ_path`). Along runs this is `hpath` of `n6_3_of_uz` (`hpath_run`), and the node reduces to
`n6_3_of_uz'`.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.StageMarkov
open QuantumZipper (Hbar fwdMapInv)
open QuantumZipper.RS (shiftDrive)
open unitInterval (symm)

local notation "HH" => QuantumZipper.H
local notation "I" => unitInterval

/-! ### The restarted stage -/

/-- The restarted stage is generated, of infinite lifetime, and traced by the shifted tip. -/
theorem rstage {w : Word} {t : ℝ≥0} {a : Stage} (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hw0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤) :
    (N61_1.mkStage (N2_1.Ψ w (stSh w t a))).generated ∧
    (N61_1.mkStage (N2_1.Ψ w (stSh w t a))).life = ⊤ ∧
    (N61_1.mkStage (N2_1.Ψ w (stSh w t a))).η =
      fun s : ℝ≥0 => InteractingSLE.loewnerTip (shiftDrive a.toDrive.realDriver t) s := by
  set b := N2_1.Ψ w (stSh w t a) with hbdef
  set η₀ : ℝ≥0 → ℂ := fun s => InteractingSLE.loewnerTip (shiftDrive a.toDrive.realDriver t) s
    with hη₀
  have hbW := N15_3.psi_W (w := w) (t := t) hl hW hV
  have hbl := N15_3.psi_life w t hl
  obtain ⟨hgen, hinf⟩ := N15_3.gen_shift hW hw0 hg hl t
  have hgen' : InteractingSLE.IsGeneratingTrace b.W b.life η₀ := by
    rw [hbW, hbl]
    exact hgen
  have hbWc : Continuous b.W := by
    rw [hbW]
    exact (hW.comp (continuous_const.add continuous_id)).sub continuous_const
  have hb0 : b.W 0 = 0 := by
    rw [hbW]
    simp
  have hG : Stage.generated (N61_1.mkStage b) :=
    StageLaw.generated_ctrace hgen' hbWc hb0 fun _ => hinf
  have hη₀c : Continuous η₀ :=
    continuousOn_univ.1 (hgen.2.1.mono fun t _ => show (t : ℝ≥0∞) ≤ ⊤ from le_top)
  have hct : StageLaw.ctrace b = η₀ := by
    unfold StageLaw.ctrace
    rw [InteractingSLE.LP.drivingTrace_eq hgen' hbWc.continuousOn hb0 fun _ _ => rfl]
    have e : (fun t : ℝ≥0 => η₀ (min (t : ℝ≥0∞) b.life).toNNReal) = η₀ := by
      funext u
      rw [hbl, min_eq_left le_top, ENNReal.toNNReal_coe]
    rw [e]
    exact StageLaw.creg_eq hη₀c
  exact ⟨hG, hbl, hct⟩

/-- The raw path of a generated stage of infinite lifetime ends at the target. -/
theorem raw_one {a : Stage} (hg : a.generated) (hl : a.life = ⊤) :
    PathMeasurable.raw a 1 = pole := by
  rw [PathMeasurable.raw_apply, if_pos (PathMeasurable.good_of_generated hg)]
  simp [Stage.fromTime, Stage.endPoint, hl]

theorem sdist_pole_pos (z : ℂ) : 0 < sdist pole (pt z) := by
  show 0 < 2 * Real.arcsin (1 / Real.sqrt (1 + ‖z‖ ^ 2))
  have h : 0 < 1 / Real.sqrt (1 + ‖z‖ ^ 2) := by positivity
  linarith [Real.arcsin_pos.2 h]

/-! ### The change of clock -/

/-- The clock `u ↦ u / (1 - t u)` up to `1 / (1 + t)`, then `1`. -/
def chiF (t u : ℝ) : ℝ := u / (1 - t * min u (1 / (1 + t)))

def chi (t : ℝ) (u : I) : I := projIcc 0 1 zero_le_one (chiF t u)

theorem chi_den {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : 1 / (1 + t) ≤ 1 - t * min u (1 / (1 + t)) := by
  have h1 : t * min u (1 / (1 + t)) ≤ t * (1 / (1 + t)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) ht
  have h2 : 1 - t * (1 / (1 + t)) = 1 / (1 + t) := by
    field_simp
    ring
  linarith

theorem chi_den_pos {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : 0 < 1 - t * min u (1 / (1 + t)) :=
  lt_of_lt_of_le (by positivity) (chi_den ht u)

theorem continuous_chi {t : ℝ} (ht : 0 ≤ t) : Continuous (chi t) := by
  refine continuous_projIcc.comp ?_
  refine (continuous_subtype_val).div ?_ fun u => (chi_den_pos ht u).ne'
  exact continuous_const.sub (continuous_const.mul (continuous_subtype_val.min continuous_const))

theorem monotone_chi {t : ℝ} (ht : 0 ≤ t) : Monotone (chi t) := by
  intro u u' huu
  refine monotone_projIcc zero_le_one ?_
  have hu : (u : ℝ) ≤ u' := huu
  refine div_le_div₀ u'.2.1 hu (chi_den_pos ht u') ?_
  have := mul_le_mul_of_nonneg_left (min_le_min_right (1 / (1 + t)) hu) ht
  linarith

theorem chi_zero (t : ℝ) : chi t 0 = 0 := by
  unfold chi chiF
  simp

theorem chi_one {t : ℝ} (ht : 0 ≤ t) : chi t 1 = 1 := by
  have h1 : (1 : ℝ) ≤ chiF t ((1 : I) : ℝ) := by
    show 1 ≤ chiF t 1
    unfold chiF
    rw [le_div_iff₀ (chi_den_pos ht 1)]
    have := mul_nonneg ht (le_min zero_le_one (by positivity : (0 : ℝ) ≤ 1 / (1 + t)))
    linarith
  unfold chi
  rw [projIcc_of_right_le _ h1]
  rfl

theorem chi_val {t : ℝ} (ht : 0 ≤ t) {u : I} (hu : (u : ℝ) ≤ 1 / (1 + t)) :
    (chi t u : ℝ) = u / (1 - t * u) := by
  have hmin : min (u : ℝ) (1 / (1 + t)) = u := min_eq_left hu
  have hden : 0 < 1 - t * u := by
    have := chi_den_pos ht u
    rwa [hmin] at this
  have hle : (u : ℝ) / (1 - t * u) ≤ 1 := by
    rw [div_le_one hden]
    rw [le_div_iff₀ (by positivity)] at hu
    linarith
  unfold chi chiF
  rw [hmin, projIcc_of_mem _ ⟨div_nonneg u.2.1 hden.le, hle⟩]

/-! ### The terminal germ -/

/-- **The terminal germ of the reversed chord is the terminal germ of the explicit reading.** -/
theorem germ_path {w : Word} {t : ℝ≥0} (ht : 0 < t) {a : Stage} (hW : Continuous a.W)
    (hV : ∀ s i, Continuous (a.V s i)) (hw0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤)
    (G : Set Curve) (hG : Germ stubSeq G) :
    (a.path.rev ∈ G ↔ uzRead t a (rpath w t a) ∈ G) := by
  set Wr := a.toDrive.realDriver with hWr
  set b' := N61_1.mkStage (N2_1.Ψ w (stSh w t a)) with hb'
  obtain ⟨hgb, hlb, hbη⟩ := rstage (w := w) (t := t) hW hV hw0 hg hl
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := by
    have h := hg.1
    rwa [hl] at h
  have hcW : Continuous Wr := hW.comp continuous_real_toNNReal
  have hW0 : Wr 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hw0]
  have hLT : InteractingSLE.IsLoewnerTrace Wr (fun s : ℝ => a.η s.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  have htr : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have huz : Continuous (N6_3Inv.uzChart Wr t) := N6_3Inv.continuous_uzChart hLT hcW hW0 htr
  -- the two raw curves
  set p₁ : RawCurve := N17_2Rev.revRaw (PathMeasurable.raw a) with hp₁
  set q : RawCurve := N17_2Chart.comp (N6_3Inv.uzChart Wr t)
    (N17_2Rev.revRaw (PathMeasurable.raw b')) (K := univ) huz.continuousOn
    (fun _ => mem_univ _) with hq
  set p₂ : RawCurve := q.comp ⟨chi t, continuous_chi htr.le⟩ with hp₂
  have hpath : a.path.rev = Curve.ofRaw p₁ := by
    rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg), N17_2Rev.rev_ofRaw]
  have hread : uzRead t a (rpath w t a) = Curve.ofRaw p₂ := by
    show (Curve.ofRaw (PathMeasurable.raw b')).rev.map (N6_3Inv.uzChart Wr t) = _
    rw [N17_2Rev.rev_ofRaw, N17_2Chart.map_ofRaw isCompact_univ (fun _ => mem_univ _)
      huz.continuousOn]
    exact (ofRaw_comp_mono (continuous_chi htr.le) (monotone_chi htr.le) (chi_zero _)
      (chi_one htr.le) fun _ => rfl).symm
  -- the time where the reversed path reaches `η t`
  set c : ℝ := 1 / (1 + t) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    linarith [t.2]
  set v : I := ⟨c, hc0.le, hc1⟩ with hv
  have hval : ∀ u : I, 0 < (u : ℝ) → (u : ℝ) ≤ c →
      p₁ u = p₂ u := by
    intro u hpos huc
    have hχ := chi_val htr.le huc
    have hden : 0 < 1 - (t : ℝ) * u := by
      have := chi_den_pos htr.le u
      rwa [min_eq_left huc] at this
    have hχpos : 0 < (chi t u : ℝ) := by rw [hχ]; exact div_pos hpos hden
    have hs1 : ((symm u : I) : ℝ) < 1 := by rw [unitInterval.coe_symm_eq]; linarith
    have hs2 : ((symm (chi t u) : I) : ℝ) < 1 := by rw [unitInterval.coe_symm_eq]; linarith
    show PathMeasurable.raw a (symm u) =
      N6_3Inv.uzChart Wr t (PathMeasurable.raw b' (symm (chi t u)))
    rw [N2_9.raw_lt hg hs1, N2_9.raw_lt hgb hs2, hbη]
    set x : ℝ := ((symm (chi t u) : I) : ℝ) / (1 - ((symm (chi t u) : I) : ℝ)) with hx
    have hx0 : 0 ≤ x := div_nonneg (symm (chi t u)).2.1 (by linarith)
    obtain ⟨hz, hF, -⟩ := hLT.extendFrom_shift_tip hcW hW0 htr.le
      (show (0 : ℝ) ≤ (x.toNNReal : ℝ) from NNReal.coe_nonneg _)
    have hzf : N6_3Inv.foldI (InteractingSLE.loewnerTip (shiftDrive Wr t) (x.toNNReal : ℝ)) =
        InteractingSLE.loewnerTip (shiftDrive Wr t) (x.toNNReal : ℝ) :=
      Complex.ext rfl (abs_of_nonneg hz)
    show _ = ((extendFrom HH (fwdMapInv Wr t)
      (N6_3Inv.foldI (InteractingSLE.loewnerTip (shiftDrive Wr t) (x.toNNReal : ℝ))) : ℂ) : Sph)
    rw [hzf, hF]
    show pt (a.η _) = pt (a.η _)
    congr 3
    rw [Real.coe_toNNReal _ hx0, hx, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, hχ,
      sub_sub_cancel, sub_sub_cancel]
    have hu0 : (u : ℝ) ≠ 0 := hpos.ne'
    have hd0 : (1 : ℝ) - t * u ≠ 0 := hden.ne'
    rw [div_div_eq_mul_div, sub_div' hd0, div_mul_eq_mul_div, div_div,
      mul_comm ((1 : ℝ) - t * u) (u : ℝ), mul_div_mul_right _ _ hd0, div_eq_iff hu0, add_mul,
      div_mul_cancel₀ _ hu0]
    ring
  have heq : ∀ u ≤ v, p₁ u = p₂ u := by
    intro u hu
    have huc : (u : ℝ) ≤ c := hu
    rcases eq_or_lt_of_le u.2.1 with h0 | hpos
    · have hu0 : u = 0 := Subtype.ext h0.symm
      subst hu0
      show PathMeasurable.raw a (symm 0) =
        N6_3Inv.uzChart Wr t (PathMeasurable.raw b' (symm (chi t 0)))
      rw [chi_zero, unitInterval.symm_zero, raw_one hg hl, raw_one hgb hlb]
      rfl
    · exact hval u hpos huc
  -- the reversed path at `v` is `η t`
  have hpv : p₁ v = pt (a.η t) := by
    show PathMeasurable.raw a (symm v) = _
    have hs : ((symm v : I) : ℝ) < 1 := by rw [unitInterval.coe_symm_eq]; linarith
    rw [N2_9.raw_lt hg hs, unitInterval.coe_symm_eq]
    congr 2
    have e : (1 - c) / (1 - (1 - c)) = t := by
      rw [hc]
      field_simp
      ring
    show ((1 - c) / (1 - (1 - c))).toNNReal = t
    rw [e, Real.toNNReal_coe]
  have hp0 : p₁ 0 = pole := by
    show PathMeasurable.raw a (symm 0) = pole
    rw [unitInterval.symm_zero, raw_one hg hl]
  -- a stub radius below the distance to `η t`
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (sdist_pole_pos (a.η t))
  have hr : 0 < rad M := rad_pos M
  have hst : (Curve.ofRaw p₁).stub (rad M) = (Curve.ofRaw p₂).stub (rad M) :=
    stub_congr hr heq ⟨v, le_rfl, by rw [hp0, hpv]; exact hM.le⟩
  obtain ⟨B, -, hBG⟩ := MeasurableSpace.measurableSet_comap.1 (hG M)
  rw [hpath, hread, ← hBG]
  show stubSeq M (Curve.ofRaw p₁) ∈ B ↔ stubSeq M (Curve.ofRaw p₂) ∈ B
  unfold stubSeq
  rw [hst]

/-- **`hpath` along runs.** -/
theorem hpath_run {k : ℝ} {w : Word} (hk : 0 < k) (hw : w.legal) {t : ℝ≥0} (ht : 0 < t) :
    RunAe k w fun a => ∀ G, Germ stubSeq G →
      (a.path.rev ∈ G ↔ uzRead t a (rpath w t a) ∈ G) := by
  intro e X hR hlaw
  have hl := ae_of_ae_map hR.1.aemeasurable (hlaw ▸ ae_life_legal hk hw)
  obtain ⟨-, ⟨F, B, hEv⟩, hae⟩ := hR
  filter_upwards [hEv.2.2.2.2.2, hae, hl] with ω hp hfg hl G hG
  exact germ_path ht hfg.1.1 hfg.1.2.1 hp.1 hfg.2 hl G hG

/-- **Node 6.3 in the explicit unzipping chart**, with `hpath` proved. What remains is the
target identification `hid`, the joint measurability of the explicit reading with the past
(`hΘ`), and the germ invariance of the explicit chart along runs (`hgerm`). -/
theorem n6_3_of_uz' (k : ℝ) (w : Word) (hk : flowing k) (hw : w.legal)
    (hid : ∀ w' : Word, w'.legal → TermIdent k w')
    (hΘ : ∀ t : ℝ≥0, 0 < t →
      Measurable[(pastσ w t).prod inferInstance] fun p : Stage × Curve => uzRead t p.1 p.2)
    (hgerm : ∀ t : ℝ≥0, 0 < t → RunAe k w fun a => ∀ G, Germ stubSeq G →
      Germ stubSeq ((fun c : Curve => c.map (N6_3Inv.uzChart a.toDrive.realDriver t)) ⁻¹' G) ∧
      (termRef k (w.total .right) (w.total .left) G = 0 →
        termRef k (w.total .right) (w.total .left)
          ((fun c : Curve => c.map (N6_3Inv.uzChart a.toDrive.realDriver t)) ⁻¹' G) = 0)) :
    EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w) :=
  n6_3_of_uz k w hk hw hid hΘ (fun _ ht => hpath_run hk.1 hw ht) hgerm

end IGBlueprint.Lib.N6_3
