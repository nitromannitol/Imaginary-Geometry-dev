import IGBlueprint.Lib.N53_2FinTra
import IGBlueprint.Lib.N79_1FedConCrv
import MoT.S12E2B

/-!
# 12-E2, part D: if the pasted map is a dilation, chord, measures and field are those of the dilated configuration

The dilation number is determined by the measure on the right ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S12E1
open scoped ENNReal

namespace MoT.S12E2

variable {γ : ℝ} {R R' : Measure ℂ → HField} {x y : Weld} {φ : SphereMap} {τ ρ : ℝ → ℝ} {ι : Type} {P Q : ι → Piece}

/-- The area has no mass outside of the domain. -/
theorem area_compl (γ : ℝ) {U : Window} (h : Fld U) : qArea γ h (points U)ᶜ = 0 := by
  unfold qArea
  split_ifs with H
  · exact H.choose_spec.1
  · rfl

/-- A configuration with its dilation number. -/
theorem dilate_inj (hx : Weldable γ R x) {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') (h : x.dilate γ a = x.dilate γ a') :
    a = a' := by
  have h2 : ∀ a > 0, (x.dilate γ a).ray (Ioc 0 1) = x.ray (Ioc 0 a) := fun a ha => by
    show (x.ray.map _) (Ioc 0 1) = _
    rw [Measure.map_apply (measurable_const_mul _) measurableSet_Ioc]
    congr 1; ext v
    simp only [mem_preimage, mem_Ioc, inv_mul_le_iff₀ ha, mul_one]
    refine and_congr_left fun _ => ?_
    simp [ha]
  have key : ∀ u v : ℝ, 0 < u → u < v → x.ray (Ioc 0 u) ≠ x.ray (Ioc 0 v) := by
    intro u v hu huv h
    have h3 : 0 < x.ray (Ioo u v) :=
      hx.ray_diffuse.2 _ (fun z hz => (hu.trans hz.1).ne') isOpen_Ioo (nonempty_Ioo.2 huv)
    have h4 : x.ray (Ioc 0 u) + x.ray (Ioo u v) ≤ x.ray (Ioc 0 v) := by
      rw [← measure_union (disjoint_left.2 fun z hz hz' => absurd hz.2 (not_le.2 hz'.1)) measurableSet_Ioo]
      exact measure_mono (union_subset (Ioc_subset_Ioc_right huv.le) fun z hz => ⟨hu.trans hz.1, hz.2.le⟩)
    have hfin : x.ray (Ioc 0 u) < ⊤ := by simpa [raySet, Side.sign] using hx.ray_fin .right u
    rw [← h] at h4
    exact absurd h4 (not_le.2 (ENNReal.lt_add_right hfin.ne h3.ne'))
  have e : x.ray (Ioc 0 a) = x.ray (Ioc 0 a') := by rw [← h2 a ha, ← h2 a' ha', h]
  rcases lt_trichotomy a a' with h | h | h
  · exact absurd e (key a a' ha h)
  · exact h
  · exact absurd e.symm (key a' a ha' h)

/-- A set in the image of a map which is continuous on an open set is the image of a measurable set. -/
theorem meas_pre {g : ℂ → ℂ} (hg : ContinuousOn g H) {B : Set ℂ} (hB : MeasurableSet B) :
    MeasurableSet (H ∩ g ⁻¹' B) := by
  have h1 : MeasurableSet (H.domRestrict g ⁻¹' B) := (continuousOn_iff_continuous_domRestrict.1 hg).measurable hB
  have h2 := MeasurableSet.subtype_image (s := H) QuantumZipper.isOpen_H.measurableSet h1
  convert h2 using 1
  ext z; simp [and_comm]

variable (hx : Weldable γ R x) (hy : Weldable γ R' y) (hφ : ArcMatch x y φ τ ρ) {b : ℝ} (hb : 0 < b)
  (hd : ∀ z ∈ arcs x, φ z = dilation b z)
include hx hy hφ hb hd

omit hx hy hb in
theorem trace_eq : y.c.trace = dilation b '' x.c.trace := by
  have h1 : y.c.trace = φ '' x.c.trace := by
    show y.c.run '' Icc 0 1 = φ '' (x.c.run '' Icc 0 1)
    rw [← hφ.time_onto, image_image, image_image, hφ.time_onto]
    exact image_congr fun t ht => (hφ.chord t ht).symm
  rw [h1]
  exact image_congr fun z hz => hd z (Or.inl hz)

theorem curve_eq : y.c = x.c.map (dilation b) := by
  refine Lib.N79_1FedCon.eq_of_trace hy.simple (Lib.N6_5.simple_map_dilation hx.simple hb) ?_ ?_
  · rw [trace_eq hφ hd, Lib.N6_5.trace_map_dilation _ hb]
  · have h1 : (x.c.map (dilation b)).start = dilation b x.c.start :=
      Lib.N53_2Fin.start_map_on (Lib.N17_2Rev.continuous_dilation hb).continuousOn
    refine (hy.chord.1).trans (Eq.trans ?_ h1.symm)
    rw [hx.chord.1]
    show pt 0 = pt ((b : ℂ) * 0)
    rw [mul_zero]

omit hx hy hb in
theorem ray_eq' : y.ray = x.ray.map fun v => b * v := by
  rw [← hφ.ray_map]
  congr 1; ext t
  have h := (hφ.real t).symm.trans (hd _ (Or.inr (Or.inr ⟨t, rfl⟩)))
  rw [dil_real] at h
  exact Lib.N4_5D.realPt_inj h

omit hy hb in
theorem seam_eq : y.seam = x.seam.map fun z => (b : ℂ) * z := by
  rw [← hφ.seam_map]
  refine Measure.map_congr ?_
  filter_upwards [mem_ae_iff.2 hx.seam_on] with z hz
  have hz' : pt z ∈ arcs x := Or.inl (image_mono Ioo_subset_Icc_self hz)
  show value (φ (pt z)) = _
  rw [hd _ hz']; rfl

variable [Countable ι] (hP : Paired γ x y φ P Q)
  (hc : ∀ i, ∀ w ∈ half, (Q i).F w = dilation b ((P i).F w))
include hP hc

/-- **The areas of `y` and of the dilated field are the same measure.** -/
theorem area_eq : qArea γ y.h = qArea γ (chg γ hWin (mulChart ((b⁻¹ : ℝ) : ℂ)) x.h) := by
  have hb' : 0 < b⁻¹ := inv_pos.2 hb
  have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have hconf := conf_mul_half hb'
  set h' := chg γ hWin (mulChart ((b⁻¹ : ℝ) : ℂ)) x.h with hh'
  have hO : ∀ i, IsOpen (pt ⁻¹' (Q i).U) := fun i => by
    obtain ⟨t, ht⟩ := hP.right i
    obtain ⟨_, _, c2⟩ := piece_chart ht
    exact c2.1.1.2.1.1.preimage OnePoint.continuous_coe
  have htr : MeasurableSet y.c.finiteTrace :=
    ((Lib.N19_2.isCompact_trace y.c).isClosed.preimage OnePoint.continuous_coe).measurableSet
  have hH : MeasurableSet H := QuantumZipper.isOpen_H.measurableSet
  -- both measures are carried by the components
  have carry : ∀ μ : Measure ℂ, μ Hᶜ = 0 → μ (H ∩ y.c.finiteTrace) = 0 → μ.restrict (⋃ i, pt ⁻¹' (Q i).U) = μ := by
    intro μ h1 h2
    refine Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (measure_mono_null (fun z hz => ?_) (measure_union_null h1 h2)))
    by_cases hzH : z ∈ H
    · refine Or.inr ⟨hzH, by_contra fun hn => hz ?_⟩
      obtain ⟨i, hi⟩ := in_piece' hP (S13C0.pt_mem.2 hzH) hn
      exact mem_iUnion.2 ⟨i, hi⟩
    · exact Or.inl hzH
  have n1 : qArea γ y.h (H ∩ y.c.finiteTrace) = 0 := measure_mono_null inter_subset_right hy.null
  have n2 : qArea γ h' (H ∩ y.c.finiteTrace) = 0 := by
    refine (hx.area hWin _ hconf (H ∩ y.c.finiteTrace) inter_subset_left (hH.inter htr)).trans ?_
    refine measure_mono_null ?_ hx.null
    rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
    have hz' : pt z ∈ y.c.trace := hz
    rw [trace_eq hφ hd] at hz'
    obtain ⟨u, hu, e⟩ := hz'
    induction u using OnePoint.rec with
    | infty => exact absurd e.symm (OnePoint.coe_ne_infty z)
    | coe u =>
      have e' : (b : ℂ) * u = z := OnePoint.coe_injective e
      have e2 : mulChart ((b⁻¹ : ℝ) : ℂ) z = u := by
        show ((b⁻¹ : ℝ) : ℂ) * z = u
        rw [← e', Complex.ofReal_inv, inv_mul_cancel_left₀ hbc]
      show pt _ ∈ x.c.trace
      rw [e2]; exact hu
  rw [← carry _ (area_compl γ y.h) n1, ← carry _ (area_compl γ h') n2, Measure.restrict_iUnion_congr]
  intro i
  obtain ⟨s, hs⟩ := hP.left i
  obtain ⟨t, ht⟩ := hP.right i
  obtain ⟨_, _, c1⟩ := piece_chart hs
  obtain ⟨_, _, c2⟩ := piece_chart ht
  obtain ⟨l1, d1, b1⟩ := S13C0.chart_fin c1 fun h => pole_not_half (piece_sub hs h).1
  obtain ⟨l2, d2, b2⟩ := S13C0.chart_fin c2 fun h => pole_not_half (piece_sub ht h).1
  have f1 : Conf (localCoord (P i).F) hWin hWin :=
    ⟨d1, b1.injOn, fun z hz => S13C0.pt_mem.1 (piece_sub hs (b1.mapsTo hz)).1⟩
  have f2 : Conf (localCoord (Q i).F) hWin hWin :=
    ⟨d2, b2.injOn, fun z hz => S13C0.pt_mem.1 (piece_sub ht (b2.mapsTo hz)).1⟩
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  have hBm := hB.inter (hO i).measurableSet
  set B' := H ∩ localCoord (Q i).F ⁻¹' (B ∩ pt ⁻¹' (Q i).U) with hB'
  have hm : MeasurableSet B' := meas_pre d2.continuousOn hBm
  have hi : localCoord (Q i).F '' B' = B ∩ pt ⁻¹' (Q i).U := by
    rw [hB', inter_comm, image_preimage_inter]
    refine inter_eq_left.2 fun z hz => ?_
    rw [b2.image_eq]; exact hz.2
  have hsub : B ∩ pt ⁻¹' (Q i).U ⊆ points hWin := fun z hz => S13C0.pt_mem.1 (piece_sub ht hz.2).1
  have e1 : qArea γ y.h (B ∩ pt ⁻¹' (Q i).U) = qArea γ x.h (localCoord (P i).F '' B') := by
    rw [← hi, ← hy.area hWin _ f2 B' inter_subset_left hm, ← hP.field i, hx.area hWin _ f1 B' inter_subset_left hm]
  have e2 : mulChart ((b⁻¹ : ℝ) : ℂ) '' (B ∩ pt ⁻¹' (Q i).U) = localCoord (P i).F '' B' := by
    rw [← hi, image_image]
    refine image_congr fun w hw => ?_
    have h1 := hc i (pt w) (S13C0.pt_mem.2 hw.1)
    rw [l1 w hw.1, l2 w hw.1] at h1
    have h2 : localCoord (Q i).F w = (b : ℂ) * localCoord (P i).F w := OnePoint.coe_injective h1
    show ((b⁻¹ : ℝ) : ℂ) * _ = _
    rw [h2, Complex.ofReal_inv, inv_mul_cancel_left₀ hbc]
  exact e1.trans (e2 ▸ (hx.area hWin _ hconf _ hsub hBm).symm)

end MoT.S12E2
