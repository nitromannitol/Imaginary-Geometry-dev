import IGBlueprint.Lib.N78_MspSpc
import IGBlueprint.Lib.N78_MriGra
import IGBlueprint.Lib.N30_5Fin
import IGBlueprint.Lib.N30_5FinRan
import IGBlueprint.Lib.N30_5FinFamRun
import IGBlueprint.Lib.N28_4FinHist
import IGBlueprint.Lib.N37_1Fin
import IGBlueprint.Lib.N37_2FinKer

/-!
# Node 78.1, the Markov step: finitely many complete seed lines are a local set

`rays`: the complete seed lines from the points `z i` with the angles `θ i`, as functions of the field in the half-plane. `runH`: the survey run which
completes them all. `rays_kernel`: given the rays the field is Gaussian with the Green covariance off their ranges, and its mean is harmonic there (nodes
30.5 and 37.1). For any word, any finite number of rays and any angles.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mco

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N30_5Fin (famRun)
open IGBlueprint.Lib.N30_2Rec (entry measurable_entry measurable_ofFn)
open IGBlueprint.Lib.N37_2Fin (report_all origin_zero shown known_live known_live_geo known_of)

variable {q : ℝ} {n : ℕ}

/-- The survey of the seed lines. -/
def srvH (q : ℝ) (w : Word) (z : Fin n → ℂ) (θ : Fin n → ℝ) : Survey n := ⟨.proper hWin (w.mean q), .flow q 0 0, z, θ⟩

/-- The complete seed lines of the field. -/
def rays (q : ℝ) (w : Word) (z : Fin n → ℂ) (θ : Fin n → ℝ) (h : HField) : Fin n → Ray := fun i => seedLine q w (z i) (θ i) h

/-- The run which completes the seed lines. -/
def runH (q : ℝ) (w : Word) (z : Fin n → ℂ) (θ : Fin n → ℝ) : SurveyRun (srvH q w z θ) n HField := famRun (srvH q w z θ) id (rays q w z θ)

/-- What the seed lines draw. -/
def drawn (z : Fin n → ℂ) (g : Fin n → Ray) : Set ℂ := ⋃ i, Ray.rangeAt hWin (z i) (g i)

theorem mean_proper (q : ℝ) (w : Word) : properMean hWin (w.mean q) :=
  ⟨N6_4Fin.greenian_hWin, N25_6Fin.hWin_ne_top, (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩, N78_Msp.mean_harmonic q w⟩

theorem prob_field (q : ℝ) (w : Word) : IsProbabilityMeasure (w.field q) := N31_3Fin.isProb_gffLaw (mean_proper q w)

variable {w : Word} {z : Fin n → ℂ} {θ : Fin n → ℝ}

theorem measurable_rays (hq : flowing q) (hz : ∀ i, z i ∈ H) : Measurable (rays q w z θ) :=
  measurable_pi_iff.2 fun i => (N78_Msp.seedLine_all hq w (hz i) (θ i)).1

theorem samplesH (hq : flowing q) (hz : ∀ i, z i ∈ H) : (srvH q w z θ).samples (w.field q) id (rays q w z θ) := by
  have hP := prob_field q w
  have hm := mean_proper q w
  refine ⟨N25_6Fin.good_flow hq, hq.2, .inl rfl, ⟨.inl ⟨hm.1, hm.2.1, hm.2.2.2, rfl⟩, hm.2.2.1, fun h => absurd h hm.2.1⟩, hP,
    ⟨aemeasurable_id, Measure.map_id.trans (ite_eq_right hm.2.1).symm⟩, fun i => ⟨hz i, (N78_Msp.seedLine_all hq w (hz i) (θ i)).1.aemeasurable, ?_⟩,
    N28_4Fin.indep_graph measurable_id (measurable_rays hq hz)⟩
  exact (ite_eq_right (show ¬ (srvH q w z θ).b.U = ⊤ from hm.2.1)).mpr (N78_Msp.seedLine_all hq w (hz i) (θ i)).2

theorem reportH (l : RequestList n) (h : HField) :
    Request.report hWin z (rays q w z θ h) l .all = l.map fun r => (r.label, r.atCut, true, shown (rays q w z θ h r.label) r.atCut) :=
  report_all N25_6Fin.hWin_ne_top z _ l

/-- The entry which belongs to the request number `j`. -/
theorem entry_now [NeZero n] (j : Fin n) (c : RayCut) (b : Bool) (h : HField) :
    (entry (Request.report hWin z (rays q w z θ h) ((List.ofFn fun i : Fin n => (⟨i, .full, false⟩ : Request n)).take j.val ++ [⟨j, c, b⟩]) .all) j.val).2.2.2 =
      shown (rays q w z θ h j) c := by
  have hl : (((List.ofFn fun i : Fin n => (⟨i, .full, false⟩ : Request n)).take j.val).map fun r : Request n =>
      ((r.label, r.atCut, true, shown (rays q w z θ h r.label) r.atCut) : N30_2Rec.Entry n)).length = j.val := by
    rw [List.length_map, List.length_take, List.length_ofFn]; exact min_eq_left j.2.le
  rw [reportH, List.map_append]
  unfold entry
  rw [List.getElem?_append_right hl.le, hl, Nat.sub_self]
  rfl

theorem adaptedH [NeZero n] (hq : flowing q) (hz : ∀ i, z i ∈ H) :
    Schedule.adapted (srvH q w z θ).b.U (srvH q w z θ).z (w.field q) (runH q w z θ).γ (runH q w z θ).s .all := by
  have hs := samplesH (w := w) (θ := θ) hq hz
  obtain ⟨hγ, hrg⟩ := N30_2FinG.ae_rays hs
  have hG := hrg.mono fun x hx => N30_2FinG.gfam_of_rg hx
  let sch : Schedule n n := fun i => ⟨i, .full, false⟩
  refine ⟨aemeasurable_const, fun j => ⟨ae_of_all _ fun _ => trivial, ?_, ?_, fun t => ?_⟩⟩
  · obtain ⟨f, hf, hfe⟩ := N30_2FinG.exists_old (srvH q w z θ).b.U (srvH q w z θ).z (m := n) j
    refine ⟨?_, fun _ => (j, false), measurable_const, ae_of_all _ fun x => ?_⟩
    · refine (hf.comp_aemeasurable (hγ.prodMk (aemeasurable_const (b := sch)))).congr ?_
      filter_upwards [hG] with x hx
      exact hfe _ hx sch
    · exact Prod.ext rfl (by simp [runH, famRun])
  · obtain ⟨f, hf, hfe⟩ := N30_2FinG.exists_now (srvH q w z θ).b.U (srvH q w z θ).z (m := n) j
    refine ⟨?_, fun _ => false, measurable_const, ae_of_all _ fun x => rfl⟩
    refine (hf.comp_aemeasurable ((hγ.prodMk (aemeasurable_const (b := sch))).prodMk
      (aemeasurable_const (b := RayCut.full)))).congr ?_
    filter_upwards [hG] with x hx
    exact hfe _ hx sch .full
  · refine known_of (f := fun L : Reports n => (entry L j.val).2.2.2)
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry j.val)))) (fun x => ?_) (known_live hs j t)
    refine Eq.trans ?_ (entry_now (z := z) (θ := θ) (w := w) (q := q) j (.cut t) true x).symm
    simp [shown, rays]

theorem legalH [NeZero n] (hq : flowing q) (hz : ∀ i, z i ∈ H) : (runH q w z θ).legal (w.field q) := by
  have hs := samplesH (w := w) (θ := θ) hq hz
  exact ⟨hs, Or.inr ⟨adaptedH hq hz, fun j t => known_of measurable_snd (fun x => rfl) (known_live_geo hs j t)⟩⟩

theorem escapesH [NeZero n] (hq : flowing q) (hz : ∀ i, z i ∈ H) : (runH q w z θ).escapes (w.field q) := by
  refine Or.inr ((ae_all_iff.2 fun i => ?_ : ∀ᵐ h ∂w.field q, ∀ i, Ray.escapes hWin (z i) (rays q w z θ h i)).mono fun _ hx j _ => hx j)
  have hs := (N78_Msp.seedLine_all hq w (hz i) (θ i)).2
  have h1 := N37_1Fin.n37_1 _ _ _ ⟨hq.1, hq.2⟩ (N25_6Fin.good_flow hq) (N78_Msp.seen_proper q (θ i) w (hz i))
  rw [← hs.2] at h1
  filter_upwards [ae_of_ae_map hs.1 h1] with h h2 L hL hc
  have hL' : (fun y => y - z i) '' L ⊆ points (around hWin (z i)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact N25_6Fin.mem_around_hWin.2 (by rw [sub_add_cancel]; exact hL hy)
  obtain ⟨k, hk⟩ := h2 _ hL' (hc.image (continuous_id.sub continuous_const))
  refine ⟨k, fun t h3 h4 h5 => ?_⟩
  unfold Ray.atPoint at hk
  rw [N25_6Fin.around_zero] at hk
  refine hk t h3 h4 ⟨_, h5, ?_⟩
  show _ + z i - z i = _
  rw [add_sub_cancel_right, add_zero]
  rfl

/-- **Finitely many complete seed lines are a local set.** -/
theorem rays_kernel [NeZero n] (hq : flowing q) (hz : ∀ i, z i ∈ H) :
    ∃ M : HField → HField, GreenGiven (w.field q) (readSigma (w.field q) (rays q w z θ)) id M (fun h => H \ drawn z (rays q w z θ h)) ∧
      ∀ᵐ h ∂w.field q, HarmonicDist (M h) (H \ drawn z (rays q w z θ h)) ∧ IsOpen (H \ drawn z (rays q w z θ h)) := by
  have hl := legalH (w := w) (θ := θ) hq hz
  have he := escapesH (w := w) (θ := θ) hq hz
  set P := w.field q
  set r := runH q w z θ
  obtain ⟨⟨M, hM, -⟩, -⟩ := N30_5Fin.n30_5 (r := r) (P := P) hl he
  obtain ⟨-, -, -, -, -, h2, h3, -⟩ := hM
  have hpos : P.restrict r.positive = P := Measure.restrict_eq_self_of_ae_mem (ae_of_all _ fun x =>
    ⟨0, by show RayCut.full ≠ .seed; simp⟩)
  rw [hpos] at h2 h3
  have hfield : r.field = id := funext fun x => by
    have ho : r.origin x = 0 := origin_zero N25_6Fin.hWin_ne_top _ _ _
    show shift x (-(r.origin x : ℝ) * _) = x
    rw [ho, Int.cast_zero, neg_zero, zero_mul, N21_2Fin.shift_zero]
  have hR : r.R = fun x => List.ofFn fun i : Fin n => ((i, .full, true, rays q w z θ x i) : N30_2Rec.Entry n) := funext fun x => by
    refine (reportH (z := z) (θ := θ) (w := w) (q := q) _ x).trans ?_
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    show ((i, RayCut.full, true, shown (rays q w z θ x i) .full) : N30_2Rec.Entry n) = _
    rw [shown, ite_eq_right (by simp)]
    rfl
  have hsig : readSigma P r.R = readSigma P (rays q w z θ) := by
    rw [hR]
    refine le_antisymm (N26_1Fin.readSigma_mono (f := fun g : Fin n → Ray => List.ofFn fun i : Fin n => ((i, .full, true, g i) : N30_2Rec.Entry n)) ?_
        (ae_of_all _ fun x => rfl))
      (N26_1Fin.readSigma_mono (f := fun L : Reports n => fun i : Fin n => (entry L i.val).2.2.2) ?_ (ae_of_all _ fun x => funext fun i => ?_))
    · exact measurable_ofFn fun i => measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk (measurable_pi_apply i)))
    · exact measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_entry i.val)))
    · simp [entry]
  rw [hfield, hsig] at h3
  have hcl := N30_5Fin.ae_rel (N30_5Fin.closedFull _ _) (r := r) (P := P) ⟨hl.1, adaptedH hq hz, he⟩
  have hpts : ∀ᵐ x ∂P, points (r.complement x) = H \ drawn z (rays q w z θ x) := hcl.mono fun x hx => hx.compl
  refine ⟨M, ⟨h3.1, h3.2.1, fun φ => (h3.2.2 φ).trans ?_⟩, ?_⟩
  · filter_upwards [hpts] with x hx
    show charGaussian _ (greenCov (points (r.complement x)) φ φ) = _
    rw [hx]
    rfl
  · filter_upwards [hpts, h2] with x hx h4
    rw [← hx]
    exact ⟨h4, (r.complement x).isOpen⟩

end IGBlueprint.Lib.N78_Mco
