import IGBlueprint.Lib.N30_2PatchReplay
import IGBlueprint.Lib.N4_1FieldLimit
import IGBlueprint.S76WeldingData
import MoT.S03J1C
import MoT.S03A4
import MoT.S03S2A
import MoT.SrfGroup

/-!
# 3.J4, part D: similarities, marks and areas

In the chart `z ↦ a z + b` the area off the marks is the image under `w ↦ (w - b)/a` (3.A4a). Almost every chart may be composed with a
fixed one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03J1

open MoT.Anc MoT.Sk03

variable {n : ℕ}

/-- `w ↦ (w - b)/a`. -/
def inv (a b w : ℂ) : ℂ := (w - b) / a

theorem inv_simil {a : ℂ} (ha : a ≠ 0) (b z : ℂ) : inv a b (simil a b z) = z := by
  unfold inv simil; field_simp; ring

theorem simil_inv {a : ℂ} (ha : a ≠ 0) (b w : ℂ) : simil a b (inv a b w) = w := by
  unfold inv simil; field_simp; ring

theorem simil_comp (a b c d : ℂ) : simil a b ∘ simil c d = simil (a * c) (a * d + b) := by
  funext z; simp only [Function.comp, simil]; ring

theorem back_comp {a c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) (b d : ℂ) (p : Fin n → ℂ) :
    backMarks c d (backMarks a b p) = backMarks (a * c) (a * d + b) p := by
  funext i; unfold backMarks; field_simp; ring

theorem mem_off (p : Fin n → ℂ) (z : ℂ) : z ∈ points (offMarks p) ↔ ∀ i, p i ≠ z := by
  have h : interior (range p)ᶜ = (range p)ᶜ := (finite_range p).isClosed.isOpen_compl.interior_eq
  show z ∈ interior (range p)ᶜ ↔ _
  rw [h]; simp

theorem conf_simil {a : ℂ} (ha : a ≠ 0) (b : ℂ) {V U : Window} (h : MapsTo (simil a b) (points V) (points U)) :
    Conf (simil a b) V U :=
  ⟨by unfold simil; fun_prop, fun z _ w _ e => by rw [← inv_simil ha b z, e, inv_simil ha], h⟩

theorem conf_top {a : ℂ} (ha : a ≠ 0) (b : ℂ) : Conf (simil a b) ⊤ ⊤ := conf_simil ha b fun _ _ => trivial

theorem off_iff {a : ℂ} (ha : a ≠ 0) (b : ℂ) (p : Fin n → ℂ) (z : ℂ) :
    z ∈ points (offMarks (backMarks a b p)) ↔ simil a b z ∈ points (offMarks p) := by
  rw [mem_off, mem_off]
  refine forall_congr' fun i => not_congr ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h]; exact (simil_inv ha b _).symm
  · show inv a b (p i) = z
    rw [h, inv_simil ha]

theorem conf_off {a : ℂ} (ha : a ≠ 0) (b : ℂ) (p : Fin n → ℂ) :
    Conf (simil a b) (offMarks (backMarks a b p)) (offMarks p) :=
  conf_simil ha b fun z hz => (off_iff ha b p z).1 hz

theorem chg_simil (γ : ℝ) {a c : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) (b d : ℂ) (h : PlaneField) :
    chg γ ⊤ (simil c d) (chg γ ⊤ (simil a b) h) = chg γ ⊤ (simil (a * c) (a * d + b)) h := by
  rw [chg_comp γ (conf_top ha b) (conf_top hc d), simil_comp]

theorem chg_back (γ : ℝ) {a : ℂ} (ha : a ≠ 0) (b : ℂ) (h : PlaneField) :
    chg γ ⊤ (simil a⁻¹ (-b / a)) (chg γ ⊤ (simil a b) h) = h := by
  rw [chg_simil γ ha (inv_ne_zero ha), mul_inv_cancel₀ ha, show a * (-b / a) + b = 0 by field_simp; ring,
    show simil 1 0 = id from funext fun z => by simp [simil], chg_id]

/-- Off the marks the change of chart is the change of chart of the field off the marks. -/
theorem rest_chg (γ : ℝ) {a : ℂ} (ha : a ≠ 0) (b : ℂ) (p : Fin n → ℂ) (h : PlaneField) :
    restrictField (offMarks (backMarks a b p)) (chg γ ⊤ (simil a b) h) =
      chg γ (offMarks (backMarks a b p)) (simil a b) (restrictField (offMarks p) h) := by
  rw [← S03S2.chg_incl γ le_top, ← S03S2.chg_incl γ le_top, chg_comp γ (conf_top ha b) (S03S2.conf_incl le_top),
    chg_comp γ (S03S2.conf_incl le_top) (conf_off ha b p)]
  rfl

section Area
variable {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {a : ℂ} (ha : a ≠ 0) (b : ℂ) (p : Fin n → ℂ) (h : PlaneField)
  (H : AreaGood γ (restrictField (offMarks p) h))
include hγ ha H

theorem good_move : AreaGood γ (restrictField (offMarks (backMarks a b p)) (chg γ ⊤ (simil a b) h)) := by
  rw [rest_chg γ ha]
  exact (S03A4.area_chart hγ H (conf_off ha b p)).1

/-- The area off the marks is moved by the inverse chart. -/
theorem area_move : markedArea γ (backMarks a b p) (chg γ ⊤ (simil a b) h) =
    (backMarks a b p, (markedArea γ p h).2.map (inv a b)) := by
  have hG := good_move hγ ha b p h H
  have hr := (S03A4.area_chart hγ H (conf_off ha b p)).2
  rw [← rest_chg γ ha] at hr
  have mi : Measurable (inv a b) := by unfold inv; fun_prop
  refine Prod.ext rfl ?_
  show qArea γ (restrictField (offMarks (backMarks a b p)) (chg γ ⊤ (simil a b) h)) =
    (qArea γ (restrictField (offMarks p) h)).map (inv a b)
  set μ := qArea γ (restrictField (offMarks (backMarks a b p)) (chg γ ⊤ (simil a b) h))
  set μ₀ := qArea γ (restrictField (offMarks p) h)
  have mV : MeasurableSet (points (offMarks (backMarks a b p))) := (offMarks _).isOpen.measurableSet
  ext B hB
  have h1 : μ B = μ (B ∩ points (offMarks (backMarks a b p))) := (measure_inter_conull hG.lim.1).symm
  have h2 : μ₀ (inv a b ⁻¹' B) = μ₀ (inv a b ⁻¹' B ∩ points (offMarks p)) := (measure_inter_conull H.lim.1).symm
  rw [Measure.map_apply mi hB, h1, h2, hr _ inter_subset_right (hB.inter mV)]
  congr 1
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨by rw [mem_preimage, inv_simil ha]; exact hz, (off_iff ha b p z).1 hz'⟩
  · rintro ⟨hw, hw'⟩
    exact ⟨inv a b w, ⟨hw, (off_iff ha b p _).2 (by rwa [simil_inv ha])⟩, simil_inv ha b w⟩

end Area

/-- The area of a good field is finite near almost all of its points. -/
theorem fine_good {γ : ℝ} {U : Window} {h : Fld U} (H : AreaGood γ h) : fine (qArea γ h) = qArea γ h := by
  refine fine_eq ?_
  have h1 : ∀ᵐ x ∂(qArea γ h), x ∈ points U := by
    rw [ae_iff]; exact H.lim.1
  filter_upwards [h1] with x hx
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hx)
  exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    (measure_mono Metric.ball_subset_closedBall).trans_lt (H.lim.2.1 _ (isCompact_closedBall x r) hb)⟩

/-! ## The family of all similarities -/

/-- The similarities `z ↦ a z + b`, `a ≠ 0`. -/
abbrev Sim : Type := {q : ℂ × ℂ // q.1 ≠ 0}

/-- Lebesgue measure on them. -/
def sm : Measure Sim := volume.comap Subtype.val

theorem sim_set : MeasurableSet {q : ℂ × ℂ | q.1 ≠ 0} := (measurableSet_eq_fun measurable_fst measurable_const).compl

theorem sm_ae {p : ℂ × ℂ → Prop} : (∀ᵐ q : Sim ∂sm, p q.1) ↔ ∀ᵐ q : ℂ × ℂ, q.1 ≠ 0 → p q := by
  have h1 := ae_restrict_iff_subtype (μ := (volume : Measure (ℂ × ℂ))) sim_set (p := p)
  exact h1.symm.trans (ae_restrict_iff' sim_set)

instance : SFinite sm := by
  have hf : ∀ k, IsFiniteMeasure ((sfiniteSeq (volume : Measure (ℂ × ℂ)) k).comap (Subtype.val : Sim → ℂ × ℂ)) :=
    fun k => inferInstance
  refine ⟨fun k => (sfiniteSeq (volume : Measure (ℂ × ℂ)) k).comap Subtype.val, hf, ?_⟩
  ext s hs
  have me : MeasurableEmbedding (Subtype.val : Sim → ℂ × ℂ) := MeasurableEmbedding.subtype_coe sim_set
  rw [Measure.sum_apply _ hs, show sm s = volume (Subtype.val '' s) from me.comap_apply _ _]
  have e : ∀ k, (sfiniteSeq (volume : Measure (ℂ × ℂ)) k).comap (Subtype.val : Sim → ℂ × ℂ) s =
      sfiniteSeq volume k (Subtype.val '' s) := fun k => me.comap_apply _ _
  simp only [e]
  rw [← Measure.sum_apply _ (me.measurableSet_image' hs), sum_sfiniteSeq]

instance : NeZero sm := by
  refine ⟨fun h0 => ?_⟩
  have h1 : ∀ᵐ q : Sim ∂sm, (fun _ => False : ℂ × ℂ → Prop) q.1 := by rw [h0]; simp
  have h2 : ∀ᵐ q : ℂ × ℂ, q.1 = 0 := (sm_ae.1 h1).mono fun q hq => by_contra hq
  have h3 : IsOpen {q : ℂ × ℂ | q.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  exact (h3.measure_pos volume ⟨(1, 0), one_ne_zero⟩).ne' h2

/-- A property of almost every similarity holds for almost every similarity composed with a fixed one. -/
theorem sm_comp {a : ℂ} (ha : a ≠ 0) (b : ℂ) {p : ℂ × ℂ → Prop} (h : ∀ᵐ q : Sim ∂sm, p q.1) :
    ∀ᵐ q : Sim ∂sm, p (a * q.1.1, a * q.1.2 + b) := by
  refine sm_ae (p := fun q => p (a * q.1, a * q.2 + b)).2 ?_
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  let L : (ℂ × ℂ) ≃ₗ[ℝ] ℂ × ℂ := (LinearEquiv.smulOfNeZero ℂ (ℂ × ℂ) a ha).restrictScalars ℝ
  have hL : LinearMap.det (L : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ) ≠ 0 := L.isUnit_det'.ne_zero
  have q1 : Measure.QuasiMeasurePreserving (fun q : ℂ × ℂ => a • q) volume volume := by
    refine ⟨measurable_const_smul a, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
    rw [Measure.map_apply (measurable_const_smul a) hs]
    have := Measure.addHaar_preimage_linearMap (volume : Measure (ℂ × ℂ)) hL s
    rw [h0, mul_zero] at this
    exact this
  have q2 := (measurePreserving_add_right (volume : Measure (ℂ × ℂ)) (0, b)).quasiMeasurePreserving.comp q1
  filter_upwards [q2.ae (sm_ae.1 h)] with q hq h0
  have e : ((fun x : ℂ × ℂ => x + (0, b)) ∘ fun q => a • q) q = (a * q.1, a * q.2 + b) := by ext <;> simp
  rw [e] at hq
  exact hq (mul_ne_zero ha h0)

end MoT.S03J1
