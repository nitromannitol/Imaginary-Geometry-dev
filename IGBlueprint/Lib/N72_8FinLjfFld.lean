import IGBlueprint.Lib.N72_8FinLjfExt
import IGBlueprint.Lib.N72_8FinLstMea
import IGBlueprint.Lib.N72_8FinLstOn
import IGBlueprint.Lib.N72_8FinWcaLaw
import IGBlueprint.Lib.N72_8FinWcaStp

/-!
# Node 72.8, `CutFam` and `LandAcc`: the field after the collision near a point which depends on the past

`Ps z g`: the field `g` of the disk after the collision, turned so that the tip is at `0`, near the point `z` of the turns, in the half disc of radius `R`. It is measurable in `(z, g)`
(`ps_meas`), its law is absolutely continuous (`ps_ac`, from `Pex.law_ac`), and it is the field of the probes (`ps_eq`). **`past_stage`**: the common lemma of `CutFam` and `LandAcc`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljf

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit hK0 T Rec used72 markedLaw markedWord)
open IGBlueprint.Lib.N72_4Fin (gap one fut hb rad rcd aff aff_cont dfl crc crc_diff crc_H crc_inj_ball mem_hb)
open IGBlueprint.Lib.N72_4Fin.Pex (Fc Fc_bank Fits)
open IGBlueprint.Lib.N36_2Fin.Rad (rot)
open Lst (wgt wrd pfl cst)

variable {p : ConeProfile} {s : Side} {j : ℕ} {R : ℝ}

/-- The field near `z`, as one pull-back. -/
def Ps (p : ConeProfile) (s : Side) (R : ℝ) (q : ℝ × DiskField) : Fld (hCap R) :=
  pullAdd (hCap R) (Fc 0 q.1) (fun y => aff p 0 s (y + q.1) + period (dual p.K)) (-q.2)

theorem neg_meas : Measurable fun g : DiskField => -g := LQGMetric.measurable_distOn_iff.2 fun φ => (LQGMetric.measurable_distOn_apply φ).neg

theorem ps_meas_w (w : ℝ) (hR : 0 < R) (hR4 : R ≤ 1/4) :
    Measurable fun v : DiskField × ℝ => pullAdd (hCap R) (Fc w v.2) (fun y => aff p w s (y + v.2) + period (dual p.K)) v.1 := by
  have b := fun z : ℝ => Fc_bank (w := w) (z := z) hR (by linarith)
  have e : points (hCap R) = halfDisk R := N27_1Q3.points_hCap _
  have cf : ∀ y : ℂ, Continuous fun z : ℝ => Fc w z y := fun y => by unfold N72_4Fin.Pex.Fc N72_4Fin.crc; fun_prop
  have ca : ∀ y : ℂ, Continuous fun z : ℝ => aff p w s (y + z) := fun y => by unfold N72_4Fin.aff; fun_prop
  exact N29_2.measurable_pullAdd_chartFamily (fun z : ℝ => Fc w z) (fun z y => aff p w s (y + z) + period (dual p.K)) (fun z => by rw [e]; exact (b z).2.1)
      (fun z => by rw [e]; exact (b z).2.2.1) (fun z => by rw [e]; exact (b z).2.2.2.1) (fun y _ => (cf y).measurable)
      (fun z => (((aff_cont p w s).comp (continuous_id.add continuous_const)).add continuous_const).continuousOn) fun y _ => ((ca _).add continuous_const).measurable

theorem ps_meas (hR : 0 < R) (hR4 : R ≤ 1/4) : Measurable (Ps p s R) :=
  (ps_meas_w 0 hR hR4).comp (g := fun v : DiskField × ℝ => pullAdd (hCap R) (Fc 0 v.2) (fun y => aff p 0 s (y + v.2) + period (dual p.K)) v.1)
    (f := fun q : ℝ × DiskField => (-q.2, q.1)) ((neg_meas.comp measurable_snd).prodMk measurable_fst)

/-- **The law of the field near a fixed point.** -/
theorem ps_ac (hp : Fit p) {z : ℝ} (hF : Fits j z R) :
    ((one p 0).map Prod.snd).map (fun g => Ps p s R (z, g)) ≪ ((wrd p s j).field (dual p.K)).map (restrictField (hCap R)) := by
  have hK := hK0 hp
  have ho : (CircleWord.one 0 0 p.c).ordered := by
    have := (N35_2Fin.one_legal (w := 0) (x := 0) ⟨le_rfl, Real.two_pi_pos.le⟩ (N72_3Fin.low hp)).1
    rwa [add_zero] at this
  have hsnd : (one p 0).map Prod.snd = gffLaw dWin ((CircleWord.one 0 0 p.c).harmonic p.K p.C) := ((N35_2Fin.diskK_spec p.K (-p.b) p.C hK).2 _ ho).1.2
  obtain ⟨-, d1, d2, d3, -⟩ := Fc_bank (w := 0) (z := z) hF.1 (by linarith [hF.2.1])
  rw [← N27_1Q3.points_hCap] at d1 d2 d3
  have mp : Measurable (pullAdd (hCap R) (Fc 0 z) (fun y => aff p 0 s (y + z) + period (dual p.K)) : DiskField → _) :=
    N27_1Q8.meas_pull d1 d2 d3 (((aff_cont p 0 s).comp (continuous_id.add continuous_const)).add continuous_const).continuousOn
  have h := N72_4Fin.Pex.law_ac (w := 0) (s := s) hp hF
  rw [← N34_5FinDsk.neg_law N21_1Pair.diskWin_admissible (N72_4Fin.Pex.harm_cont _ _ _), ← hsnd, Measure.map_map mp neg_meas] at h
  exact h

/-- The field of a probe in a smaller half disc (ADAPTED from `N72_4Fin.Pex.fld_eq`). -/
theorem fld_two {z r : ℝ} (hRr : R ≤ r) (hr4 : r ≤ 1/4) (w : ℝ) (g : DiskField) (c : ℝ) :
    coordField (hCap R) (fun y => y + (z : ℂ)) (fun _ => 0) (chi (dual p.K)) (shift (dfl p w g s (hb z r)) c) =
      pullAdd (hCap R) (Fc w z) (fun y => aff p w s (y + z) + c) (-g) := by
  have a1 : InjOn (crc w) (points (hb z r)) := (crc_inj_ball w z).mono fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm]; exact (mem_hb.1 hy).2.trans_le (by linarith)
  have a2 : MapsTo (crc w) (points (hb z r)) (points dWin) := fun y hy => by rw [N46_1Noise.dpts]; exact crc_H (mem_hb.1 hy).1
  have hac := (aff_cont p w s).continuousOn (s := points (hb z r))
  have h1 : shift (dfl p w g s (hb z r)) c = pullAdd (hb z r) (crc w) (fun y => aff p w s y + c) (-g) := by
    have := N21_2Fin.pullAdd_shift (crc_diff w).differentiableOn a1 a2 hac 0 (-c) (g' := fun y => aff p w s y + c) (fun y _ => (sub_neg_eq_add _ _).symm) (-g)
    rw [N21_2Fin.shift_zero, zero_sub, neg_neg] at this
    exact this.symm
  rw [h1]
  unfold coordField
  have hm : MapsTo (fun y : ℂ => y + z) (points (hCap R)) (points (hb z r)) := fun y hy => by
    rw [N27_1Q3.points_hCap] at hy
    have h0 : 0 < y.im := hy.1
    exact mem_hb.2 ⟨by simpa using h0, by rw [add_sub_cancel_right]; exact (mem_ball_zero_iff.1 hy.2).trans_le hRr⟩
  rw [N4_6FieldCompose.pullAdd_comp (g := fun y : ℂ => y + z) (a := fun y => aff p w s y + c) (b := fun _ => -chi (dual p.K) * 0) (crc_diff w).differentiableOn a1 a2 (hac.add continuousOn_const)
    (differentiable_id.add_const (z : ℂ)).differentiableOn (fun x _ y _ e => add_right_cancel e) hm continuousOn_const]
  exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun y _ => by simp) _

/-- **The field `Ps` of the turned pair is the field of the probes.** -/
theorem ps_eq (hp : Fit p) {z : ℝ} (hz : R ≤ rad z) (w : ℝ) (g : DiskField) :
    Ps p s R (z, rot w (cst p * w) g) = coordField (hCap R) (fun y => y + (z : ℂ)) (fun _ => 0) (chi (dual p.K)) (pfl p w g s z) := by
  have h1 := Lst.pfl_turn hp w (-w) g s z
  rw [add_neg_cancel, neg_neg, mul_neg, neg_neg] at h1
  rw [← h1]
  exact (fld_two hz (Lst.rad_le4 z) 0 _ _).symm

theorem fits_of {z : ℝ} (hz : z ∈ Ioo ((j : ℝ) - 1) j) (hR : 0 < R) (h : R ≤ rad z) : Fits j z R := by
  have hz' : z ∈ Ioo (((j : ℤ) : ℝ) - 1) (j : ℤ) := by exact_mod_cast hz
  obtain ⟨a1, a2, a3, a4⟩ := N72_4Fin.Pex.rad_fits (j := j) hz
  exact ⟨hR, by linarith, by linarith, by linarith⟩

/-- The common lemma for an abstract independent pair. -/
theorem past_abs {Ω X Γ : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Γ] {ν : Measure Ω} [IsProbabilityMeasure ν] {ρ : Ω → X} {g : Ω → Γ}
    (hρ : Measurable ρ) (hg : AEMeasurable g ν) (hi : IndepFun ρ g ν) {k : ℝ} {W : Word} {N : Window} (hπ : Measurable (restrictField N : HField → Fld N))
    {Ψ : X × Γ → Fld N} (hΨ : Measurable Ψ) {E : Set X} (hE : MeasurableSet E)
    (h : ∀ r ∈ E, (ν.map g).map (fun y => Ψ (r, y)) ≪ (W.field k).map (restrictField N)) :
    ∃ P : Measure (Ω × HField), IsFiniteMeasure P ∧ P.map Prod.fst ≪ ν ∧ P.map (fun y => (ρ y.1, y.2)) ≪ (ν.map ρ).prod (W.field k) ∧
      ∀ G : Set (Ω × HField), (∀ᵐ y ∂P, y ∈ G) → ∀ᵐ x ∂ν, ρ x ∈ E → ∃ g', (x, g') ∈ G ∧ restrictField N g' = Ψ (ρ x, g x) := by
  have hpW : IsProbabilityMeasure (W.field k) := N7_1F.isProb_word _ _
  have hpν : IsProbabilityMeasure ((W.field k).map (restrictField N : HField → Fld N)) := (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).2 inferInstance
  have hac := joint_ac hρ hg hi hΨ hE h
  have mh : AEMeasurable (fun x => Ψ (ρ x, g x)) (ν.restrict (ρ ⁻¹' E)) := (hΨ.comp_aemeasurable (hρ.aemeasurable.prodMk hg)).mono_measure Measure.restrict_le_self
  have : IsProbabilityMeasure (ν.map ρ) := (Measure.isProbabilityMeasure_map_iff hρ.aemeasurable).2 inferInstance
  obtain ⟨P, hP, h1, h2, h3⟩ := exists_two N hπ hρ mh hac
  exact ⟨P, hP, by rw [h1]; exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self, h2, fun G hG => (ae_restrict_iff' (hρ hE)).1 (h3 G hG)⟩

/-- What the common lemma gives. -/
def Past (p : ConeProfile) (s : Side) (j : ℕ) (R : ℝ) (ζ : Rec → ℝ) (E : Set Rec) : Prop :=
  ∃ (P : Measure (DiskPair × HField)) (l : Measure Rec) (ρ : DiskPair → Rec), IsFiniteMeasure P ∧ IsFiniteMeasure l ∧ Measurable ρ ∧ ρ =ᵐ[markedLaw p] rcd p ∧
    P.map Prod.fst ≪ markedLaw p ∧ P.map (fun y => (ρ y.1, y.2)) ≪ l.prod ((wrd p s j).field (dual p.K)) ∧
    ∀ G : Set (DiskPair × HField), (∀ᵐ y ∂P, y ∈ G) → ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → rcd p x ∈ E →
      ∃ g, (x, g) ∈ G ∧ restrictField (hCap R) g =
        coordField (hCap R) (fun y => y + (ζ (rcd p x) : ℂ)) (fun _ => 0) (chi (dual p.K)) (pfl p (x.1.W (T p x.1)) (fut p x).2 s (ζ (rcd p x)))

theorem past_triv {ζ : Rec → ℝ} {E : Set Rec} {ρ : DiskPair → Rec} (mρ : Measurable ρ) (eρ : ρ =ᵐ[markedLaw p] rcd p)
    (h : ∀ᵐ x ∂markedLaw p, x.1.fullFusion (markedWord p) (T p x.1) → rcd p x ∉ E) : Past p s j R ζ E :=
  ⟨0, 0, ρ, inferInstance, inferInstance, mρ, eρ, by rw [Measure.map_zero]; exact Measure.AbsolutelyContinuous.zero _,
    by rw [Measure.map_zero]; exact Measure.AbsolutelyContinuous.zero _, fun G _ => h.mono fun x a b c => absurd c (a b)⟩

/-- **The common lemma.** `ζ` is a function of the past. There is a measure of pairs `(x, g)`, `g` a field of the word of the wall and the cell, such that `g` is the field after the
collision near `ζ`, and the joint law of the past and `g` is absolutely continuous with respect to a product. -/
theorem past_stage (hp : Fit p) (hR : 0 < R) {ζ : Rec → ℝ} (hζ : Measurable ζ) {E : Set Rec} (hE : MeasurableSet E)
    (hf : ∀ r ∈ E, ζ r ∈ Ioo ((j : ℝ) - 1) j ∧ R ≤ rad (ζ r)) : Past p s j R ζ E := by
  have := N72_4Fin.prob_marked hp
  obtain ⟨ρ, u, mρ, mu, eρ, hF, hu, hcond⟩ := Wca.cut_law hp
  have mB : MeasurableSet (ρ ⁻¹' Wca.Fus) := mρ Wca.meas_fus
  -- there is nothing to do without a fusion or without a point
  by_cases h0 : markedLaw p (ρ ⁻¹' Wca.Fus) = 0
  · refine past_triv mρ eρ ?_
    filter_upwards [hF, measure_eq_zero_iff_ae_notMem.1 h0] with x a b hf
    exact absurd (a hf) b
  by_cases hE0 : E = ∅
  · exact past_triv mρ eρ (ae_of_all _ fun x _ h => by rw [hE0] at h; exact h)
  obtain ⟨r₀, hr₀⟩ := nonempty_iff_ne_empty.2 hE0
  have hR4 : R ≤ 1/4 := (hf r₀ hr₀).2.trans (Lst.rad_le4 _)
  obtain ⟨hi, hlaw⟩ := hcond h0
  have : IsProbabilityMeasure (ProbabilityTheory.cond (markedLaw p) (ρ ⁻¹' Wca.Fus)) := cond_isProbabilityMeasure h0
  have ac : ProbabilityTheory.cond (markedLaw p) (ρ ⁻¹' Wca.Fus) ≪ markedLaw p := cond_absolutelyContinuous
  have mu' := mu.mono_ac ac
  have hlaw' : (ProbabilityTheory.cond (markedLaw p) (ρ ⁻¹' Wca.Fus)).map (fun x => (u x).2) = (one p 0).map Prod.snd := by
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable mu']; rfl
  have mΨ : Measurable fun q : Rec × DiskField => Ps p s R (ζ q.1, q.2) := (ps_meas hR hR4).comp ((hζ.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨P, hP, h1, h2, h3⟩ := past_abs (k := dual p.K) (W := wrd p s j) mρ (measurable_snd.comp_aemeasurable mu') (hi.comp measurable_id measurable_snd)
    (N25_2.measurable_restrictField (N24_1Fin.hCap_le_hWin R)) mΨ hE fun r hr => by
      have h4 := ps_ac (s := s) hp (fits_of (hf r hr).1 hR (hf r hr).2)
      rw [← hlaw'] at h4; exact h4
  have : IsFiniteMeasure ((ProbabilityTheory.cond (markedLaw p) (ρ ⁻¹' Wca.Fus)).map ρ) := inferInstance
  refine ⟨P, _, ρ, hP, this, mρ, eρ, h1.trans ac, h2, fun G hG => ?_⟩
  filter_upwards [Wca.ae_of_cond mB (h3 G hG), hF, hu, eρ] with x a1 a2 a3 a4 hf' hx
  obtain ⟨g, g1, g2⟩ := a1 (a2 hf') (by rw [a4]; exact hx)
  refine ⟨g, g1, g2.trans ?_⟩
  show Ps p s R (ζ (ρ x), (u x).2) = _
  rw [a3.2, a4, ps_eq hp (hf _ hx).2, Lst.fut_W0]

end IGBlueprint.Lib.N72_8Fin.Ljf
