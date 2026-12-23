import IGBlueprint.Lib.N44_2FinCtx
import IGBlueprint.Lib.N44_2FinWme
import IGBlueprint.Lib.N44_2FinTrl
import IGBlueprint.Lib.N44_2FinCpl

/-!
# Node 44.2, step `EdgeStep`: the law of the target field at the seeds

The path to the target `e`, observed at the seeds before `e`, with the target field: `Cx.lab`, `Cx.law`, `Cx.prj`. The input is a context `Cx` and the
values `Vals` of the means in the frames of the seeds.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_5Fin IGBlueprint.Lib.N44_1Fin
open IGBlueprint.Lib.N29_8Fin (bR)
open IGBlueprint.Lib.N29_4Fin (Nz tst tst_survives)

/-- The time of the seed `i`, read from its record. -/
def te (z : SeedList) (e : ℝ) (W : ℕ → HField → Rc) (i : ℕ) (h : HField) : ℝ≥0 := (ko (yq z e) {k | W i h ∈ Uo z k}).toNNReal

variable {K : ℝ} {w w' : Word} {e : ℝ} {G : HField → Curve} {z : SeedList} {W : ℕ → HField → Rc} {S : Set HField}

theorem Cx.time_eq (c : Cx K w e G z W S) {h : HField} (hh : h ∈ S) {t : ℕ → ℝ} (hv : Vst (tc (G h) e) (Jq (G h) z e) (yq z e) t)
    (ho : ∀ i ∈ Jq (G h) z e, ∀ j ∈ Jq (G h) z e, t j < t i ↔ vis (G h) z j < vis (G h) z i) {i : ℕ} (hi : i ∈ Jq (G h) z e) :
    {k | W i h ∈ Uo z k} = {j | j ∈ Jq (G h) z e ∧ t j < t i} ∧ te z e W i h = tm (G h) z e t i := by
  have h1 : {k | W i h ∈ Uo z k} = {j | j ∈ Jq (G h) z e ∧ t j < t i} := by
    ext j
    show W i h ∈ Uo z j ↔ _
    rw [c.uo_iff hh]
    constructor
    · intro h2
      have hj : j ∈ Jq (G h) z e := h2.trans hi
      exact ⟨hj, (ho i hi j hj).2 h2⟩
    · rintro ⟨hj, h2⟩; exact (ho i hi j hj).1 h2
  refine ⟨h1, ?_⟩
  unfold te tm
  rw [h1, hv.kc_eq hi]

/-- **The frames of the seeds before the target.** -/
theorem Cx.frame (c : Cx K w e G z W S) {h : HField} (hh : h ∈ S) {i : ℕ} (hi : i ∈ Jq (G h) z e) :
    (∃ p p', Frame (hz (G h) z e) (te z e W i h) e (z i) ((W i h).arm .left) ((W i h).arm .right) p p') ∧
      Ve (hz (G h) z e) (te z e W i h) e = Vw e W S i h ∧ te z e W i h ≠ 0 := by
  obtain ⟨t, hv, ho, hp⟩ := tc_vst (c.legs h hh) (c.fills h hh) c.ne
  have h1 := (c.time_eq hh hv ho hi).2
  rw [h1]
  refine ⟨frame_of (c.legs h hh) (c.fills h hh) c.ne hv hp hi, ?_, fun h0 => ?_⟩
  · rw [Cx.vw_eq hh]; exact ve_eq (c.fills h hh) c.ne hv hp hi
  · have h2 := (hv.at_seed hi).2
    have h3 : (hz (G h) z e).η 0 = yq z e i := by rw [← h2]; exact congrArg _ h0.symm
    rw [hv.follows.valid.2.1] at h3
    have h4 := hv.up i
    rw [← h3] at h4
    have h5 : (0:ℝ) < (0 : ℂ).im := h4
    simp at h5

/-- **All that is used of the seeds.** -/
structure Cv (K : ℝ) (w w' : Word) (e : ℝ) (G : HField → Curve) (z : SeedList) (W : ℕ → HField → Rc) (S : Set HField) : Prop where
  cx : Cx K w e G z W S
  pos : 0 < K
  moved : Moved K w w' e
  gff : GFF (w.field K) (targetField K e) (w'.mean K)
  vals : ∀ h ∈ S, ∀ i ∈ Jq (G h) z e, Vals K w (hz (G h) z e) (te z e W i h) e ((W i h).arm .left) ((W i h).arm .right) (W i h).2

/-- The observed σ-algebras. -/
@[instance_reducible] def Gs (K : ℝ) (w : Word) (z : SeedList) (W : ℕ → HField → Rc) (y₀ : Rc) (i : ℕ) : MeasurableSpace HField := readSigma (w.field K) (Qr W (Uo z) y₀ i)

/-- The seeds before the target. -/
def Be (e : ℝ) (G : HField → Curve) (z : SeedList) (S : Set HField) (h₀ : HField) (i : ℕ) : Set HField := {h | i ∈ Jq (G (gp S h₀ h)) z e}

/-- The path to the target. -/
def Xe (e : ℝ) (G : HField → Curve) (z : SeedList) (S : Set HField) (h₀ h : HField) : HalfPath := hz (G (gp S h₀ h)) z e

/-- The driving values. -/
def De (e : ℝ) (G : HField → Curve) (z : SeedList) (W : ℕ → HField → Rc) (S : Set HField) (h₀ : HField) (i : ℕ) (h : HField) : ℝ :=
  drv (hz (G (gp S h₀ h)) z e) (te z e W i (gp S h₀ h)) e ((W i (gp S h₀ h)).arm .left)

namespace Cv
variable (c : Cv K w w' e G z W S) (y₀ : Rc) {h₀ : HField} (hh₀ : h₀ ∈ S)
include c hh₀

theorem lab : Lab (w.field K) (Gs K w z W y₀) (Be e G z S h₀) (fun i h => te z e W i (gp S h₀ h)) (Xe e G z S h₀) := by
  have h1 : ∀ h, ∃ t : ℕ → ℝ, h ∈ S → Vst (tc (G h) e) (Jq (G h) z e) (yq z e) t ∧
      ∀ i ∈ Jq (G h) z e, ∀ j ∈ Jq (G h) z e, t j < t i ↔ vis (G h) z j < vis (G h) z i := fun h => by
    by_cases hh : h ∈ S
    · obtain ⟨t, a1, a2, -⟩ := tc_vst (c.cx.legs h hh) (c.cx.fills h hh) c.cx.ne
      exact ⟨t, fun _ => ⟨a1, a2⟩⟩
    · exact ⟨0, fun h => absurd h hh⟩
  choose t ht using h1
  refine lab_of (c.cx.rds y₀) c.cx.good c.cx.full (J := fun h => Jq (G h) z e) (a := fun h => tc (G h) e) (y := yq z e) (t := t) ?_ (fun h hh => (ht h hh).1)
    (fun h hh i hi => (c.cx.time_eq hh (ht h hh).1 (ht h hh).2 hi).1) (fun i => ?_) hh₀
  · intro i j h
    exact c.cx.seeds.2 (psi_inj (neg_ne_zero.2 c.cx.ne) (H_ne' (c.cx.seeds.1.1 ⟨i, rfl⟩)) (H_ne' (c.cx.seeds.1.1 ⟨j, rfl⟩)) h)
  · have e1 : {h | h ∈ S ∧ i ∈ Jq (G h) z e} = S ∩ W i ⁻¹' (Qe z e)ᶜ := by
      ext h; exact ⟨fun hh => ⟨hh.1, (c.cx.jq_iff hh.1 i).1 hh.2⟩, fun hh => ⟨hh.1, (c.cx.jq_iff hh.1 i).2 hh.2⟩⟩
    rw [e1]
    exact own_le i _ (@MeasurableSet.inter _ (readSigma (w.field K) (W i)) _ _ (c.cx.known i) (read_pre (c.cx.meas i) (meas_qe z e).compl))

theorem driven : ∀ i, Measurable[Gs K w z W y₀ i] ((Be e G z S h₀ i).indicator (De e G z W S h₀ i)) := fun i => by
  have hL := c.lab y₀ hh₀
  have hball : ∀ k : ℕ, closedBall (hk k) 1 ⊆ (hWin : Set ℂ) ∨ ¬ closedBall (hk k) 1 ⊆ (hWin : Set ℂ) := fun k => em _
  classical
  set N : ℕ → HField → ℝ := fun k h => if hk' : closedBall (hk k) 1 ⊆ (hWin : Set ℂ) then
    targetField K e (W i (gp S h₀ h)).2 (tst (hk k) hk') / N29_4Fin.mass else 0 with hN
  refine hL.wm_of i (fun h hi => pos_iff_ne_zero.2 (c.cx.frame (gp_mem hh₀ h) hi).2.2) (q := K) (b := bR K w') (w := w') c.moved.legal c.pos (N := N)
    (fun k => ?_) fun h hi k hk' => ?_
  · by_cases hk' : closedBall (hk k) 1 ⊆ (hWin : Set ℂ)
    · have e1 : N k = (fun h => targetField K e (W i h).2 (tst (hk k) hk') / N29_4Fin.mass) ∘ gp S h₀ := by funext h; exact dite_eq_left hk'
      rw [e1]
      have h1 : Measurable fun y : Rc => targetField K e y.2 (tst (hk k) hk') / N29_4Fin.mass :=
        ((N25_2.measurable_fld_iff.1 (N33_1FinBd.measurable_targetField c.cx.ne) _).comp measurable_snd).div_const _
      have h2 : Measurable[Gs K w z W y₀ i] fun h => targetField K e (W i h).2 (tst (hk k) hk') / N29_4Fin.mass := fun C hC =>
        own_le i _ (read_pre (c.cx.meas i) (h1 hC))
      exact h2.comp ((c.cx.rds y₀).fix c.cx.good c.cx.full h₀ i)
    · have e1 : N k = fun _ => 0 := by funext h; exact dite_eq_right hk'
      rw [e1]; exact @measurable_const _ _ _ (Gs K w z W y₀ i) _
  · obtain ⟨⟨p, p', F⟩, -, -⟩ := c.cx.frame (gp_mem hh₀ h) hi
    have hw : closedBall (hk k) 1 ⊆ (hWin : Set ℂ) := hk'.trans (N29_4Fin.ext_sub F.va _)
    have h1 := F.tested c.moved (c.vals _ (gp_mem hh₀ h) i hi) (φ := tst (hk k) hw) (tst_survives hw hk')
    rw [fm_tst F.va hw hk'] at h1
    show N k h = _
    have e1 : N k h = targetField K e (W i (gp S h₀ h)).2 (tst (hk k) hw) / N29_4Fin.mass := dite_eq_left hw
    rw [e1, h1, mul_div_cancel_right₀ _ N29_4Fin.mass_pos.ne']
    rfl

omit hh₀ in
theorem know (i : ℕ) : MeasurableSet[Gs K w z W y₀ i] S := own_le i _ (c.cx.known i)

omit c hh₀ in
theorem cis_target {T : HTest → HTest} {κ : HTest → ℝ} (hT : Tgt (targetField K e) T κ (psi e)) (φ : HTest) (m : MeasurableSpace HField) :
    condExp m (w.field K) (fun h => cis (targetField K e h φ)) =ᵐ[w.field K] fun h => cis (κ φ) * condExp m (w.field K) (fun h : HField => cis (h (T φ))) h := by
  have h1 : (fun h => cis (targetField K e h φ)) = cis (κ φ) • fun h : HField => cis (h (T φ)) := by
    funext h
    show cis (targetField K e h φ) = cis (κ φ) * cis (h (T φ))
    rw [hT.val]
    unfold cis
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h1]
  exact condExp_smul _ _ _

/-- **The law at the seeds.** -/
theorem law : Law (w.field K) (Gs K w z W y₀) (Be e G z S h₀) (fun i h => te z e W i (gp S h₀ h)) (Xe e G z S h₀) K w' (bR K w') (targetField K e)
    (De e G z W S h₀) where
  lab := c.lab y₀ hh₀
  gff := ⟨_, c.gff⟩
  wm := c.driven y₀ hh₀
  mem i h hi := by
    obtain ⟨⟨p, p', F⟩, -, -⟩ := c.cx.frame (gp_mem hh₀ h) hi
    exact F.drv_mem
  law i φ := by
    obtain ⟨T, hT⟩ := tgt K c.cx.ne
    filter_upwards [c.cx.tree.law (y₀ := y₀) i (T φ), cis_target hT φ (Gs K w z W y₀ i), c.cx.ae_good] with h a1 a2 hh hi hs
    have e0 : gp S h₀ h = h := gp_of hh
    unfold Xe De at *
    unfold Be at hi
    rw [mem_ofPred_eq, e0] at hi
    rw [e0] at hs ⊢
    obtain ⟨⟨p, p', F⟩, hV, -⟩ := c.cx.frame hh hi
    have h1 : tsupport (T φ : ℂ → ℝ) ⊆ Vw e W S i h := by
      rw [← hV, ← F.ext_eq]; exact (hT.supp φ).trans (image_mono hs)
    have h2 := F.tested c.moved (c.vals h hh i hi) hs
    rw [a2, show condExp (Gs K w z W y₀ i) (w.field K) (fun h : HField => cis (h (T φ))) h = _ from a1 h1, ← h2, hT.val, ← hV, ← F.ext_eq,
      hT.cov _ (N29_4Fin.isOpen_ext F.va _) (N29_4Fin.ext_sub F.va _)]
    unfold cis charGaussian
    rw [← Complex.exp_add]; congr 1; push_cast; ring

omit c hh₀ in
theorem psi_bij (he : e ≠ 0) : BijOn (psi e) H H := by
  refine ⟨fun z hz => psi_H he hz, psi_injOn he, fun v hv => ⟨psi (-e) v, psi_H (neg_ne_zero.2 he) hv, ?_⟩⟩
  have h1 := targ_inv' he (pt v)
  rw [target_pt (H_ne' hv), ← psi_val (H_ne' hv), target_pt (H_ne' (psi_H (neg_ne_zero.2 he) hv)), ← psi_val (H_ne' (psi_H (neg_ne_zero.2 he) hv))] at h1
  exact OnePoint.coe_injective h1

omit hh₀ in
/-- **The projection identities at the seeds.** -/
theorem prj : Prj (w.field K) (Gs K w z W y₀) (Be e G z S h₀) (fun i h => te z e W i (gp S h₀ h)) (Xe e G z S h₀) (targetField K e) := by
  intro i V hV g Ξ D hD hDB
  obtain ⟨T, hT⟩ := tgt K c.cx.ne
  have hDS : ∀ f : HField → ℂ, ∫ h in D, f h ∂w.field K = ∫ h in D ∩ S, f h ∂w.field K := fun f => by
    refine setIntegral_congr_set ?_
    filter_upwards [c.cx.ae_good] with h hh
    exact propext ⟨fun h1 => ⟨h1, hh⟩, fun h1 => h1.1⟩
  rw [hDS, hDS]
  refine c.cx.tree.prj (y₀ := y₀) hT (psi_bij c.cx.ne) (psi_diff e).continuousOn i V hV g Ξ
    (@MeasurableSet.inter _ (Gs K w z W y₀ i) _ _ hD (c.know y₀ i)) fun h ⟨h1, hh⟩ => ?_
  obtain ⟨hi, h2⟩ := hDB h h1
  have e0 : gp S h₀ h = h := gp_of hh
  unfold Xe at h2
  unfold Be at hi
  rw [mem_ofPred_eq, e0] at hi
  dsimp only at h2
  rw [e0] at h2
  obtain ⟨⟨p, p', F⟩, hV', -⟩ := c.cx.frame hh hi
  rw [← hV', ← F.ext_eq]
  exact image_mono h2

/-- **The projection to the target.** -/
theorem projects : ∀ᵐ h ∂w.field K, (G h).projectsTo half (realPt e) ((graphPath K w' (targetField K e h)).map (targetMap e)) := by
  have : IsProbabilityMeasure (w.field K) := (N11_1FinCap.gff_field w K).1
  filter_upwards [(c.law (W 0 h₀) hh₀).graph (c.prj (W 0 h₀)) c.moved.legal c.pos c.gff, c.cx.ae_good] with h ⟨Y, a1, a2, a3⟩ hh
  obtain ⟨t, hv, -, -⟩ := tc_vst (c.cx.legs h hh) (c.cx.fills h hh) c.cx.ne
  unfold Xe at a1
  rw [show gp S h₀ h = h from gp_of hh] at a1
  rw [a3]
  exact hq_back (c.cx.fills h hh) c.cx.ne hv a1 a2

end Cv

end IGBlueprint.Lib.N44_2Fin
