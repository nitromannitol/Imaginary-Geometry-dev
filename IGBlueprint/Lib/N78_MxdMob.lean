import IGBlueprint.Lib.N78_MxdTgt
import IGBlueprint.Lib.N78_MugScl
import IGBlueprint.Lib.N78_MuaMob

/-!
# Node 78.1, `corr_cell`: `flowMean` under a Moebius map of the half plane

`mob_mean`: two ready words whose heights correspond under `z ↦ α z/(β z + 1)`, `0 < α`, `0 ≤ β`. The stopped lines have one law in the two coordinates and
`flowMean - mean` is almost surely one function in the two coordinates. `β < 0` is the same statement with the two words exchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N78_Mxd

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N15_8Fin (mv)
open IGBlueprint.Lib.N61_1 (wdil)
open IGBlueprint.Lib.N78_Mua (mob dag mean_change)

variable {k : ℝ} {w w' : Word} {S : Set Sph} {α β : ℝ}

/-- A property of almost every point holds at almost every image point of a map with a differentiable inverse. -/
theorem ae_move {M N : ℂ → ℂ} (hM : MapsTo M H H) (hN : DifferentiableOn ℂ N H) (h : ∀ z ∈ H, N (M z) = z) {P : ℂ → Prop}
    (hP : ∀ᵐ y ∂volume.restrict QuantumZipper.H, P y) : ∀ᵐ z ∂volume.restrict QuantumZipper.H, P (M z) := by
  have hH : MeasurableSet QuantumZipper.H := QuantumZipper.isOpen_H.measurableSet
  rw [ae_restrict_iff' hH, ae_iff] at hP ⊢
  refine measure_mono_null (t := N '' {z | ¬ (z ∈ QuantumZipper.H → P z)}) (fun x hx => ?_) ?_
  · obtain ⟨hxU, hxP⟩ := Classical.not_imp.1 hx
    exact ⟨M x, fun h' => hxP (h' (hM hxU)), h x hxU⟩
  · refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ hP
    exact (hN.restrictScalars ℝ).mono fun z hz => (Classical.not_imp.1 hz).1

/-! ### Dilations -/

theorem dil_c {a : ℝ} (ha : 0 < a) : Continuous (dilation a) := N1_1.continuous_dilation' ha.ne'

theorem dil_inv' {a : ℝ} (ha : 0 < a) (x : Sph) : dilation a⁻¹ (dilation a x) = x := by
  have h := QAbs.dil_inv (inv_ne_zero ha.ne') x
  rwa [inv_inv] at h

theorem dil_pre {a : ℝ} (ha : 0 < a) (S : Set Sph) : dilation a '' (dilation a ⁻¹' S) = S :=
  image_preimage_eq _ fun x => ⟨_, QAbs.dil_inv ha.ne' x⟩

/-- The law of the stopped line of a dilated word. -/
theorem stopLaw_dil (hk : flowing k) (hw : w.ready) {a : ℝ} (ha : 0 < a) (hS : IsClosed S) :
    stopLaw k (wdil a w) S = (stopLaw k w (dilation a ⁻¹' S)).map fun c => c.map (dilation a) := by
  have hc := dil_c ha
  have hS' := hS.preimage hc
  rw [stopLaw_chord hk (QAbs.ready_wdil ha hw) hS, stopLaw_chord hk hw hS', N61_1.chordal_wdil' hk.1 hw.1 ha,
    Measure.map_map (N37_3.measurable_through hS) (meas_map hc), Measure.map_map (meas_map hc) (N37_3.measurable_through hS')]
  congr 1
  funext c
  show (c.map (dilation a)).through S = (c.through (dilation a ⁻¹' S)).map (dilation a)
  conv_lhs => rw [← dil_pre ha S]
  exact N4_1.through_map_injective hc (QAbs.dil_inj ha.ne') hS' c

theorem scale (hk : flowing k) (hw : w.ready) (c : Curve) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    flowMean k (wdil a w) (c.map (dilation a)) ((a : ℂ) * z) = flowMean k w c z := N78_Mug.flowScale k hk.1 hk.2 w hw c a ha z

/-! ### The Moebius map -/

/-- The comparison at one curve. -/
def Rel (k : ℝ) (w w' : Word) (T : SphereMap) (α β : ℝ) (c : Curve) : Prop :=
  ∀ᵐ z ∂volume.restrict QuantumZipper.H, flowMean k w' c z - w'.mean k z = flowMean k w (c.map T) (mob α β z) - w.mean k (mob α β z)

/-- `T` is the map `z ↦ α z/(β z + 1)` of the sphere. -/
structure IsMob (α β : ℝ) (T T' : SphereMap) : Prop where
  cont : Continuous T
  cont' : Continuous T'
  left : ∀ x, T' (T x) = x
  right : ∀ x, T (T' x) = x
  val : ∀ ζ : ℂ, 0 ≤ ζ.im → (β : ℂ) * ζ + 1 ≠ 0 → T (pt ζ) = pt ((α : ℂ) * ζ / ((β : ℂ) * ζ + 1))

/-- Where the line may be stopped: far on the side of the new target, and at the places where the line may end. -/
structure Far (w : Word) (S : Set Sph) (α β : ℝ) : Prop where
  closed : IsClosed S
  pole : pole ∈ S
  zero : pt 0 ∉ S
  far : 0 < β → ∀ t : ℝ, 1 ≤ t → realPt (α / β * t) ∈ S
  bad : ∀ (s : Side) (r : ℝ), 0 ≤ r → w.cum s r ≤ -2 → realPt (s.sign * r) ∈ S

/-- The heights of the two words correspond. -/
def Hts (k : ℝ) (w w' : Word) (α β : ℝ) : Prop := ∃ B : Set ℝ, B.Countable ∧ ∀ x ∉ B, β * x + 1 ≠ 0 ∧
  w'.heights k x = w.heights k (α * x / (β * x + 1)) + chi k * (QAbs.τ (α * x / (β * x + 1)) - QAbs.τ x)

/-- The dilation alone. -/
theorem zero_mean (hk : flowing k) (hw : w.ready) (hw' : w'.ready) (hα : 0 < α) (hH : Hts k w w' α 0) (hS : IsClosed S) :
    stopLaw k w S = (stopLaw k w' (dilation α ⁻¹' S)).map (fun c => c.map (dilation α)) ∧
      ∀ᵐ c ∂stopLaw k w' (dilation α ⁻¹' S), ∀ᵐ z ∂volume.restrict QuantumZipper.H,
        flowMean k w' c z = flowMean k w (c.map (dilation α)) ((α : ℂ) * z) := by
  obtain ⟨B, hB, hH⟩ := hH
  have ha := inv_pos.2 hα
  have hu := QAbs.ready_wdil ha hw
  have hh : ∀ x ∉ B, w'.heights k x = (wdil α⁻¹ w).heights k x := by
    intro x hx
    obtain ⟨-, h⟩ := hH x hx
    rw [zero_mul, zero_add, div_one] at h
    have et : QAbs.τ (α * x) = QAbs.τ x := by unfold QAbs.τ; simp only [mul_pos_iff_of_pos_left hα]
    rw [h, et, sub_self, mul_zero, add_zero, QAbs.heights_wdil ha, div_inv_eq_mul, mul_comm]
  have hp : paired k w' = paired k (wdil α⁻¹ w) := N33_1FinBd.paired_eq_of_heights hk.1 hw'.1 hu.1 finite_empty fun y _ => by
    rw [N14_1.heights_eq_of_cum hw'.1 hu.1 fun s r hr => QAbs.cum_of_heights hk.1 hw'.1 hu.1 hB hh s hr]
  have hS' : IsClosed (dilation α ⁻¹' S) := hS.preimage (dil_c hα)
  have e0 : dilation α⁻¹ ⁻¹' (dilation α ⁻¹' S) = S := by
    ext x; show dilation α (dilation α⁻¹ x) ∈ S ↔ _; rw [QAbs.dil_inv hα.ne']
  have e1 : stopLaw k w' (dilation α ⁻¹' S) = (stopLaw k w S).map fun c => c.map (dilation α⁻¹) := by
    have : stopLaw k w' (dilation α ⁻¹' S) = stopLaw k (wdil α⁻¹ w) (dilation α ⁻¹' S) := by unfold stopLaw; rw [hp]
    rw [this, stopLaw_dil hk hw ha hS', e0]
  constructor
  · rw [e1, Measure.map_map (meas_map (dil_c hα)) (meas_map (dil_c ha))]
    have : (fun c : Curve => c.map (dilation α)) ∘ (fun c : Curve => c.map (dilation α⁻¹)) = id := funext fun c =>
      map_cancel (dil_c ha) (dil_c hα) (fun x => QAbs.dil_inv hα.ne' x) c
    rw [this, Measure.map_id]
  · have h1 := same_word hk hw' hu hp hS'
    have m1 := stp_meas hk hw' hS'
    have mR := meas_rel hk (wdil α⁻¹ w) w' continuous_id (m := id) measurable_id (b := fun _ => 0) measurable_const
    have h2 : ∀ᵐ c ∂stopLaw k w' (dilation α ⁻¹' S), ∀ᵐ z ∂volume.restrict QuantumZipper.H,
        flowMean k w' c z = flowMean k (wdil α⁻¹ w) (c.map id) (id z) + 0 := by
      have thin := ae_thin hk hw' hS'
      rw [stopLaw_eq hk hw' hS'] at thin ⊢
      refine (ae_map_iff m1.aemeasurable mR).2 ?_
      filter_upwards [h1, ae_of_ae_map m1.aemeasurable thin] with g a b
      filter_upwards [b] with z hz
      rw [N72_2Fin.map_id', add_zero]
      exact (a hz).symm
    filter_upwards [h2] with c hc
    filter_upwards [hc] with z hz
    rw [hz, N72_2Fin.map_id', add_zero]
    have h3 := scale hk hw (c.map (dilation α)) ha ((α : ℂ) * z)
    rw [map_cancel (dil_c hα) (dil_c ha) (dil_inv' hα), ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hα.ne', Complex.ofReal_one, one_mul] at h3
    exact h3

/-- The heights after the normalisation, `0 < β`; the computation is that of `QAbs.word_norm`. -/
theorem norm_heights (hα : 0 < α) (hβ : 0 < β) {B : Set ℝ} (hH : ∀ x ∉ B, β * x + 1 ≠ 0 ∧
    w'.heights k x = w.heights k (α * x / (β * x + 1)) + chi k * (QAbs.τ (α * x / (β * x + 1)) - QAbs.τ x)) (x : ℝ)
    (hx : x ∉ ((fun x => x / β) ⁻¹' B) ∪ {-1}) :
    (wdil β w').heights k x = (wdil (α / β)⁻¹ w).heights k (1 - (x + 1)⁻¹) + if x < -1 then 2 * π * chi k else 0 := by
  have ha0 : 0 < α / β := div_pos hα hβ
  simp only [mem_union, mem_preimage, mem_singleton_iff, not_or] at hx
  obtain ⟨hxB, hx1⟩ := hx
  have hx1' : x + 1 ≠ 0 := fun h => hx1 (by linarith)
  obtain ⟨-, hh⟩ := hH _ hxB
  have eg : α * (x / β) / (β * (x / β) + 1) = (1 - (x + 1)⁻¹) * (α / β) := by
    rw [mul_div_cancel₀ _ hβ.ne']
    field_simp
    ring
  rw [QAbs.heights_wdil hβ, QAbs.heights_wdil (inv_pos.2 ha0), div_inv_eq_mul, ← eg, hh]
  have et : QAbs.τ (α * (x / β) / (β * (x / β) + 1)) - QAbs.τ (x / β) = if x < -1 then 2 * π else 0 := by
    rw [eg]
    have s1 : 0 < x / β ↔ 0 < x := div_pos_iff_of_pos_right hβ
    have s2 : 0 < (1 - (x + 1)⁻¹) * (α / β) ↔ 0 < x ∨ x < -1 := by
      have e : 1 - (x + 1)⁻¹ = x / (x + 1) := by field_simp; ring
      rw [mul_pos_iff_of_pos_right ha0, e, div_pos_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr (by linarith)
      · rintro (h1 | h1)
        · exact Or.inl ⟨h1, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
    unfold QAbs.τ
    simp only [s1, s2]
    rcases lt_or_gt_of_ne hx1 with h | h
    · have h1 : ¬ 0 < x := by linarith
      rw [ite_eq_left (Or.inr h), ite_eq_right h1, ite_eq_left h]; ring
    · have h2 : (0 < x ∨ x < -1) ↔ 0 < x := ⟨fun h' => h'.resolve_right (by linarith), Or.inl⟩
      rw [ite_eq_right (not_lt.2 h.le)]
      simp only [h2, sub_self]
  rw [et]
  split_ifs <;> ring

/-- The map `z ↦ α z/(β z + 1)`, `0 < β`. -/
def bm (α β : ℝ) : SphereMap := dilation (α / β) ∘ N16_1Fin.mob 1 ∘ dilation β

theorem bm_isMob (hα : 0 < α) (hβ : 0 < β) : IsMob α β (bm α β) (dilation β⁻¹ ∘ N16_1Fin.mob (-1) ∘ dilation (α / β)⁻¹) := by
  have ha := div_pos hα hβ
  refine ⟨(dil_c ha).comp ((N16_1Fin.continuous_mob 1).comp (dil_c hβ)),
    (dil_c (inv_pos.2 hβ)).comp ((N16_1Fin.continuous_mob _).comp (dil_c (inv_pos.2 ha))), fun x => ?_, fun x => ?_, fun ζ _ h => ?_⟩
  · show dilation β⁻¹ (N16_1Fin.mob (-1) (dilation (α / β)⁻¹ (dilation (α / β) (N16_1Fin.mob 1 (dilation β x))))) = x
    rw [dil_inv' ha, mob_inv 1, dil_inv' hβ]
  · show dilation (α / β) (N16_1Fin.mob 1 (dilation β (dilation β⁻¹ (N16_1Fin.mob (-1) (dilation (α / β)⁻¹ x))))) = x
    rw [QAbs.dil_inv hβ.ne', mob_inv' 1, QAbs.dil_inv ha.ne']
  · show dilation (α / β) (N16_1Fin.mob 1 (pt ((β : ℂ) * ζ))) = _
    have hbc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
    rw [mob_pt (by rw [Complex.ofReal_one, one_mul, add_comm]; exact h)]
    show pt (((α / β : ℝ) : ℂ) * _) = _
    congr 1
    rw [Complex.ofReal_one, one_mul, Complex.ofReal_div, add_comm (1 : ℂ)]
    field_simp

/-- **`0 < β`.** -/
theorem pos_mean (hk : flowing k) (hw : w.ready) (hw' : w'.ready) (hα : 0 < α) (hβ : 0 < β) (hH : Hts k w w' α β) (hS : Far w S α β) :
    stopLaw k w S = (stopLaw k w' (bm α β ⁻¹' S)).map (fun c => c.map (bm α β)) ∧
      ∀ᵐ c ∂stopLaw k w' (bm α β ⁻¹' S), ∀ᵐ z ∂volume.restrict QuantumZipper.H,
        flowMean k w' c z = flowMean k w (c.map (bm α β)) (mob α β z) + 2 * chi k * dag β z := by
  obtain ⟨B, hB, hH⟩ := hH
  set a := α / β with ha
  have ha0 : 0 < a := div_pos hα hβ
  have hai := inv_pos.2 ha0
  have hur := QAbs.ready_wdil hai hw
  have hvr := QAbs.ready_wdil hβ hw'
  have hB' : (((fun x => x / β) ⁻¹' B) ∪ {-1}).Countable := (hB.preimage fun x y h => (div_left_inj' hβ.ne').1 h).union (countable_singleton _)
  have hSu : IsClosed (dilation a ⁻¹' S) := hS.closed.preimage (dil_c ha0)
  have hre : ∀ x : ℝ, dilation a (realPt x) = realPt (a * x) := QAbs.dil_realPt a
  obtain ⟨t1, t2⟩ := target_mean hk hur hvr hB' (norm_heights hα hβ hH) hSu (show dilation a pole ∈ S from hS.pole)
    (fun h => hS.zero (by have h : dilation a (pt 0) ∈ S := h; rwa [show dilation a (pt 0) = pt 0 by show pt ((a : ℂ) * 0) = _; rw [mul_zero]] at h))
    (fun t ht => by show dilation a _ ∈ S; rw [hre]; exact hS.far hβ t ht)
    fun s r hr h => by
      rw [QAbs.cum_wdil_div hai, div_inv_eq_mul] at h
      show dilation a _ ∈ S
      rw [hre, show a * (s.sign * r) = s.sign * (r * a) by ring]
      exact hS.bad s (r * a) (mul_nonneg hr ha0.le) h
  have hm1 := N16_1Fin.continuous_mob 1
  have hSv : IsClosed (N16_1Fin.mob 1 ⁻¹' (dilation a ⁻¹' S)) := hSu.preimage hm1
  have e2 : stopLaw k (wdil β w') (N16_1Fin.mob 1 ⁻¹' (dilation a ⁻¹' S)) = (stopLaw k w' (bm α β ⁻¹' S)).map fun c => c.map (dilation β) :=
    stopLaw_dil hk hw' hβ hSv
  have e0 : dilation a⁻¹ ⁻¹' (dilation a ⁻¹' S) = S := by
    ext x; show dilation a (dilation a⁻¹ x) ∈ S ↔ _; rw [QAbs.dil_inv ha0.ne']
  have e1 : stopLaw k (wdil a⁻¹ w) (dilation a ⁻¹' S) = (stopLaw k w S).map fun c => c.map (dilation a⁻¹) := by
    rw [stopLaw_dil hk hw hai hSu, e0]
  have emap : ∀ c : Curve, ((c.map (dilation β)).map (N16_1Fin.mob 1)).map (dilation a) = c.map (bm α β) := fun c => by
    rw [map_map' (dil_c hβ) hm1, map_map' (hm1.comp (dil_c hβ)) (dil_c ha0)]; rfl
  constructor
  · have h3 : ((stopLaw k w S).map fun c => c.map (dilation a⁻¹)).map (fun c => c.map (dilation a)) = stopLaw k w S := by
      rw [Measure.map_map (meas_map (dil_c ha0)) (meas_map (dil_c hai))]
      have : (fun c : Curve => c.map (dilation a)) ∘ (fun c : Curve => c.map (dilation a⁻¹)) = id := funext fun c =>
        map_cancel (dil_c hai) (dil_c ha0) (fun x => QAbs.dil_inv ha0.ne' x) c
      rw [this, Measure.map_id]
    rw [← h3, ← e1, t1, e2, Measure.map_map (meas_map hm1) (meas_map (dil_c hβ)), Measure.map_map (meas_map (dil_c ha0)) ((meas_map hm1).comp (meas_map (dil_c hβ)))]
    congr 1
    funext c
    exact emap c
  · rw [e2] at t2
    filter_upwards [ae_of_ae_map (meas_map (dil_c hβ)).aemeasurable t2] with c hc
    have hM : MapsTo (fun z : ℂ => (β : ℂ) * z) H H := fun z hz => (N78_Mug.mem_dil hβ z).2 hz
    have hbc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hβ.ne'
    have h4 := ae_move hM (N := fun z => (β : ℂ)⁻¹ * z) (by fun_prop) (fun z _ => by rw [inv_mul_cancel_left₀ hbc]) hc
    filter_upwards [h4, ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with z hz hzH
    rw [scale hk hw' c hβ z] at hz
    rw [hz]
    have hden : (β : ℂ) * z + 1 ≠ 0 := N78_Mua.den_ne hzH
    have e5 : (a : ℂ) * mv 1 1 ((β : ℂ) * z) = mob α β z := by
      unfold N15_8Fin.mv N78_Mua.mob
      rw [ha, Complex.ofReal_one, Complex.ofReal_div]
      field_simp; ring
    have h5 := scale hk hw (c.map (bm α β)) hai ((a : ℂ) * mv 1 1 ((β : ℂ) * z))
    rw [← emap c, map_cancel (dil_c ha0) (dil_c hai) (dil_inv' ha0), emap c, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ ha0.ne',
      Complex.ofReal_one, one_mul, e5] at h5
    rw [h5]; rfl

/-- **The Moebius map**, `0 ≤ β`: one law of the stopped lines, and `flowMean - mean` is one function in the two coordinates. -/
theorem mob_mean (hk : flowing k) (hw : w.ready) (hw' : w'.ready) (hα : 0 < α) (hβ : 0 ≤ β) (hH : Hts k w w' α β) (hS : Far w S α β) :
    ∃ T T' : SphereMap, IsMob α β T T' ∧ stopLaw k w S = (stopLaw k w' (T ⁻¹' S)).map (fun c => c.map T) ∧
      ∀ᵐ c ∂stopLaw k w' (T ⁻¹' S), Rel k w w' T α β c := by
  obtain ⟨B, hB, hh⟩ := id hH
  have hR : ∀ {T : SphereMap} {c : Curve}, (∀ᵐ z ∂volume.restrict QuantumZipper.H,
      flowMean k w' c z = flowMean k w (c.map T) (mob α β z) + 2 * chi k * dag β z) → Rel k w w' T α β c := fun {T c} h => by
    unfold Rel
    filter_upwards [h, ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with z hz hzH
    rw [hz, mean_change hα hB hh hzH]; ring
  rcases hβ.eq_or_lt with rfl | hβ
  · obtain ⟨h1, h2⟩ := zero_mean hk hw hw' hα hH hS.closed
    refine ⟨dilation α, dilation α⁻¹, ⟨dil_c hα, dil_c (inv_pos.2 hα), dil_inv' hα, QAbs.dil_inv hα.ne', fun ζ _ _ => ?_⟩, h1, h2.mono fun c hc => hR ?_⟩
    · show pt ((α : ℂ) * ζ) = _
      simp
    · filter_upwards [hc] with z hz
      rw [hz]
      simp [N78_Mua.mob, N78_Mua.dag]
  · obtain ⟨h1, h2⟩ := pos_mean hk hw hw' hα hβ hH hS
    exact ⟨_, _, bm_isMob hα hβ, h1, h2.mono fun c hc => hR hc⟩

end IGBlueprint.Lib.N78_Mxd
