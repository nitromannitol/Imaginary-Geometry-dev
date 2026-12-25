import MoT.S08HE
import MoT.S03F4D
import MoT.S03A8
import MoT.S08HC

/-!
# 8h, part F: the component fields of an exploration are fine, at all times at once (8h2)

`fine_free`: for one geometry, a free field plus the mean `eq:kernelmean`, read in a component chart, is fine almost surely. Freezing of the
geometry (5.M6) gives it at a deterministic time (`fine_at`), translations at all times (`fine_all`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S08H

open Anc Anc6 Sk08

/-! ## A free field in a component chart -/

theorem loc_disk_free {Y : Type} [MeasurableSpace Y] {P : Measure Y} {h : Y → Fld dWin} (hm : Measurable h)
    (hh : S03F1.IsFree dWin S03F1.kerD P h) : LocGFF dWin (P.map h) := by
  have hP := hh.prob
  obtain ⟨ρ, hρ⟩ := S03F4.exists_unit (U := dWin) ⟨0, S03F1.mem_disk.2 (by simp)⟩
  have h1 := S03F1.free_pin_smooth .disk ρ hρ hh
  have h2 := S03S2.loc_disk ρ _ hρ ((S03F1.isGauss_iff_law h1.meas).1 h1)
  have h3 := S03S2.locGFF_add h1.meas (u := fun y _ => h y ρ) (fun _ => (S03F1.measurable_eval ρ).comp hm)
    (Eventually.of_forall fun _ => continuousOn_const) h2
  refine (congrArg (LocGFF dWin) (congrArg (P.map ·) (funext fun y => ?_))).mp h3
  refine S03S2.fext fun φ => ?_
  rw [S03S2.add_app, S03F1.shift_eval, S03S2.reg_apply (S03S2.loc_cont continuousOn_const), integral_const_mul]
  ring

/-- A free field on the half-plane or the disk is in the class of Section 3. -/
theorem loc_frame (D : Anc6.Frame) {Y : Type} [MeasurableSpace Y] {P : Measure Y} {h : Y → Fld D.win} (hm : Measurable h)
    (hh : S03F1.IsFree D.win D.ker P h) : LocGFF D.win (P.map h) := by
  cases D with
  | half => exact S03S2.loc_free .half hh
  | disk => exact loc_disk_free hm hh

theorem off_img {D : Anc6.Frame} {F : ℂ → ℂ} (h : Conf F quantumStrip D.win) : ∀ ζ ∈ frontier (points D.win), ζ ∉ F '' points quantumStrip := by
  rintro ζ hζ ⟨z, hz, rfl⟩
  have ho : IsOpen (points D.win) := D.win.isOpen
  rw [ho.frontier_eq] at hζ
  exact hζ.2 (h.maps hz)

theorem mean_cont (D : Anc6.Frame) (γ r : ℝ) {F : ℂ → ℂ} {U V : ℂ} (h : FreeEnd D F U V) :
    ContinuousOn (D.mean γ r U V) (F '' points quantumStrip) := by
  have hf := off_img h.conf
  have hl : ∀ p, p ∉ F '' points quantumStrip → ContinuousOn (fun z => Real.log ‖z - p‖) (F '' points quantumStrip) := fun p hp =>
    ContinuousOn.log (by fun_prop) fun z hz h0 => hp (by rwa [← sub_eq_zero.1 (norm_eq_zero.1 h0)])
  have h1 := (continuousOn_const (c := 2 / γ)).mul (hl U (hf U h.tip))
  have h2 := (continuousOn_const (c := r / γ)).mul (hl V (hf V h.force))
  cases D with
  | half => exact (h1.sub h2).sub continuousOn_const
  | disk =>
    refine (h1.sub h2).sub (continuousOn_const.mul ?_)
    simpa using hl 0 (h.zero rfl)

/-- In a component chart the mean is a continuous addition. -/
theorem chg_mean (D : Anc6.Frame) (γ r : ℝ) {F : ℂ → ℂ} {U V : ℂ} (h : FreeEnd D F U V) (y : Fld D.win) :
    chg γ quantumStrip F y = chg γ quantumStrip F (y - regular D.win (D.mean γ r U V)) +
      regular quantumStrip fun z => D.mean γ r U V (F z) := by
  let W : Window := ⟨F '' points quantumStrip, isOpen_img h.conf quantumStrip.isOpen subset_rfl⟩
  have hW : W ≤ D.win := h.conf.maps.image_subset
  have hF : Conf F quantumStrip W := ⟨h.conf.diff, h.conf.inj, fun z hz => mem_image_of_mem _ hz⟩
  have hM : ContinuousOn (D.mean γ r U V) (points W) := mean_cont D γ r h
  rw [← S03S2.chg_rest γ hF hW y, ← S03S2.chg_rest γ hF hW (y - _), ← S03S2.chg_add γ hF _ hM,
    ← S03S2.rest_reg hW (S05M6.locInt_mean D γ r U V), ← S03S2.rest_add hW, sub_add_cancel]

/-- **Lemma 6.1 and Lemmas 3.1, 3.2 for one geometry.** -/
theorem fine_free (D : Anc6.Frame) {γ r : ℝ} (hγ : γ ∈ Ioo 0 2) {F : ℂ → ℂ} {U V : ℂ} (h : FreeEnd D F U V) {ν : Measure (Fld D.win)}
    (hν : S03F1.IsFree D.win D.ker ν fun y => y - regular D.win (D.mean γ r U V)) : ∀ᵐ y ∂ν, Fine γ (chg γ quantumStrip F y) := by
  have hP := hν.prob
  have hs : points quantumStrip = stripArea := S06O2.points_strip
  have hf := off_img h.conf
  have hsub : Measurable fun y : Fld D.win => y - regular D.win (D.mean γ r U V) :=
    Lib.N2_3R.measurable_fld_iff.2 fun φ => (S03F1.measurable_eval φ).sub_const (regular D.win (D.mean γ r U V) φ)
  have hc : ContinuousOn (fun z => D.mean γ r U V (F z)) (points quantumStrip) :=
    (mean_cont D γ r h).comp h.conf.diff.continuousOn fun z hz => mem_image_of_mem _ hz
  -- the class
  have h1 : LocGFF quantumStrip (ν.map (chg γ quantumStrip F)) := by
    have a1 := S03S2.locGFF_chg γ h.conf (loc_frame D hsub hν)
    rw [Measure.map_map (measurable_chg γ h.conf) hsub] at a1
    have a2 := S03S2.locGFF_add ((measurable_chg γ h.conf).comp hsub).aemeasurable (u := fun _ z => D.mean γ r U V (F z))
      (fun _ => measurable_const) (Eventually.of_forall fun _ => hc) a1
    refine (congrArg (LocGFF quantumStrip) (congrArg (ν.map ·) (funext fun y => ?_))).mp a2
    exact (chg_mean D γ r h y).symm
  have hm := (measurable_chg γ h.conf).aemeasurable (μ := ν)
  have h2 := ae_of_ae_map hm (S03A2.area_class hγ _ _ h1)
  have h3 := ae_of_ae_map hm ((S03A5.diffuse_support hγ).1 _ _ h1)
  have h4 := ae_of_ae_map hm (S03A8.sections_null hγ _ _ h1).1
  -- the modes
  have h0 : ∃ q : ℂ, q ∉ F '' points quantumStrip ∧ ∃ a : ℝ, ∀ z, D.mean γ r U V z =
      2 / γ * Real.log ‖z - U‖ + -(r / γ) * Real.log ‖z - V‖ + a * Real.log ‖z - q‖ := by
    cases D with
    | half => exact ⟨U, hf U h.tip, 0, fun z => by simp [Anc6.Frame.mean]; ring⟩
    | disk => exact ⟨0, h.zero rfl, -(Q γ - (r - 2) / (2 * γ)), fun z => by simp [Anc6.Frame.mean]; ring⟩
  obtain ⟨q, hq, a, ha⟩ := h0
  have h5 := S06O2.ae_modeGood D.model hν γ h.conf (fun hu => hf U h.tip (by rw [hs, hu]; trivial)) 3
    (fun j => if j = 0 then U else if j = 1 then V else q) (fun j _ => by
      rw [← hs]; split_ifs
      exacts [hf U h.tip, hf V h.force, hq]) fun j => if j = 0 then 2 / γ else if j = 1 then -(r / γ) else a
  filter_upwards [h2, h3, h4, h5] with y b2 b3 b4 b5
  refine ⟨?_, b2.self.lim, b3, b4⟩
  have e : chg γ quantumStrip F y = S06O2.compFld γ F 3 (fun j => if j = 0 then U else if j = 1 then V else q)
      (fun j => if j = 0 then 2 / γ else if j = 1 then -(r / γ) else a) 0 (y - regular D.win (D.mean γ r U V)) := by
    rw [chg_mean D γ r h y]
    unfold S06O2.compFld
    congr 2
    funext z
    rw [ha]; simp [Finset.sum_range_succ]
  rw [e]; exact b5 0

/-! ## The exploration -/

variable {D : Anc6.Frame} {Ω : Type} [mΩ : MeasurableSpace Ω] {R : Run D Ω} {γ w : ℝ} {P : Measure Ω} {ρ : Test D.win}

/-- At a deterministic time. -/
theorem fine_at (hγ : γ ∈ Ioo 0 2) (G : R.Geom) (L : R.Law γ w P ρ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, R.Active t ω → Fine γ (R.strip γ t ω) := by
  by_cases h0 : ∃ ω, R.Active t ω
  swap
  · exact ae_of_all _ fun ω h => absurd ⟨ω, h⟩ h0
  obtain ⟨ω₀, h0⟩ := h0
  let F : Ω → ℂ → ℂ := fun ω => if ω ∈ {ω | R.Active t ω} then R.chart t ω else R.chart t ω₀
  have hF : ∀ ω, Conf (F ω) quantumStrip D.win := fun ω => by
    show Conf (if ω ∈ {ω | R.Active t ω} then R.chart t ω else R.chart t ω₀) quantumStrip D.win
    split_ifs with h
    exacts [(G.free ω t h).conf, (G.free ω₀ t h0).conf]
  have hFm : ∀ z ∈ points quantumStrip, Measurable[R.info t] fun ω => F ω z := fun z hz => by
    have h := @meas_ite Ω (R.info t) _ _ _ (meas_active G t) (fun ω => R.chart t ω z)
      (@meas_on Ω (R.info t) _ _ _ _ _ (meas_chart_at G t hz)) (R.chart t ω₀ z)
    refine (congrArg (@Measurable _ _ (R.info t) _) (funext fun ω => ?_)).mp h
    show _ = (if ω ∈ {ω | R.Active t ω} then R.chart t ω else R.chart t ω₀) z
    split_ifs <;> rfl
  have hB : MeasurableSet[(R.info t).prod inferInstance] {p : Ω × Fld D.win | R.Active t p.1 → Fine γ (chg γ quantumStrip (F p.1) p.2)} := by
    have h1 := (@S05M6.measurable_chg_family Ω (R.info t) γ _ _ F hF hFm).comp
      (@Measurable.prodMk _ _ _ _ _ (R.info t) _ _ (@measurable_snd Ω (Fld D.win) (R.info t) _) (@measurable_fst Ω (Fld D.win) (R.info t) _))
    have h2 := (@measurable_fst Ω (Fld D.win) (R.info t) inferInstance) (meas_active G t)
    have h3 := @MeasurableSet.union _ ((R.info t).prod inferInstance) _ _ (@MeasurableSet.compl _ _ ((R.info t).prod inferInstance) h2)
      (h1 (meas_fine γ))
    refine (congrArg (@MeasurableSet _ ((R.info t).prod inferInstance)) (Set.ext fun p => ?_)).mp h3
    exact imp_iff_not_or.symm
  have h := S05M6.freeze_ae (L.law t) D.model.ker (ae_of_all _ fun ω _ => S05M6.locInt_mean D γ (w + 2) _ _) hB
    (ae_of_all _ fun ω hω ν hν => (fine_free D hγ (G.free ω t hω) hν).mono fun y hy _ => by
      show Fine γ (chg γ quantumStrip (if ω ∈ {ω | R.Active t ω} then R.chart t ω else R.chart t ω₀) y)
      rw [ite_eq_left hω]; exact hy)
  filter_upwards [h] with ω h1 hω
  have h2 : Fine γ (chg γ quantumStrip (if ω ∈ {ω | R.Active t ω} then R.chart t ω else R.chart t ω₀) (R.field t ω)) := h1 hω hω
  rwa [ite_eq_left (show ω ∈ {ω | R.Active t ω} from hω)] at h2

/-- **8h2: at all times in open gaps at once.** -/
theorem fine_all (hγ : γ ∈ Ioo 0 2) (G : R.Geom) (L : R.Law γ w P ρ) : ∀ᵐ ω ∂P, ∀ t, R.Active t ω → Fine γ (R.strip γ t ω) := by
  filter_upwards [ae_all_iff.2 fun n => fine_at hγ G L (TopologicalSpace.denseSeq ℝ≥0 n)] with ω h t ht
  obtain ⟨g, hg⟩ := gap_of G ht
  obtain ⟨n, h1⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo ⟨t, hg⟩
  have hT := gap_tog G g h1 hg
  have hf := h n (act_left hT)
  rcases le_total (TopologicalSpace.denseSeq ℝ≥0 n) t with hl | hl
  · rw [strip_move G L.move hl hT]; exact hf.slide _
  · rw [strip_back G L.move hl (gap_tog G g hg h1)]; exact hf.slide _

end MoT.S08H
