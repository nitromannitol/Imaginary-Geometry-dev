import IGBlueprint.Lib.N11_4FrGClear
import IGBlueprint.Lib.N11_4FrGGeo

/-!
# Node 11.4, the gate step: the assembly

The statement of the gate step in unfolded words (`gate_exists`): for a good chord, an interval about `0` with no
mark inside except possibly `0`, and a compact set `T` in the half plane with the interval, there is one gate and a
core whose closure contains `T`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric SupercriticalConformalCovariance

namespace IGBlueprint
namespace Lib.N11_4FrG

open Lib.N11_4

theorem side_params {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : ∃ α β : ℝ, 0 < α ∧ |β| < 2 ∧
    α / (2 - β) = p ∧ α / (2 + β) = q := by
  have hs : 0 < p + q := add_pos hp hq
  refine ⟨4 * p * q / (p + q), 2 * (p - q) / (p + q), by positivity, ?_, ?_, ?_⟩
  · rw [abs_lt, lt_div_iff₀ hs, div_lt_iff₀ hs]
    constructor <;> linarith
  · have e : 2 - 2 * (p - q) / (p + q) = 4 * q / (p + q) := by
      field_simp
      ring
    rw [e]
    field_simp
  · have e : 2 + 2 * (p - q) / (p + q) = 4 * p / (p + q) := by
      field_simp
      ring
    rw [e]
    field_simp

theorem radius_params {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : ∃ ρ a : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < a ∧ a ≤ 1 ∧
    ρ * Real.exp (4 * Real.pi * a) < 1 ∧ r < ρ * Real.exp (-(4 * Real.pi * a)) ∧ r < ρ := by
  have hL : Real.log r < 0 := Real.log_neg h0 h1
  have hpi := Real.pi_pos
  have ha : 0 < min 1 (-Real.log r / (16 * Real.pi)) :=
    lt_min one_pos (div_pos (neg_pos.2 hL) (by positivity))
  have h2 : 4 * Real.pi * min 1 (-Real.log r / (16 * Real.pi)) ≤ -Real.log r / 4 := by
    calc 4 * Real.pi * min 1 (-Real.log r / (16 * Real.pi))
        ≤ 4 * Real.pi * (-Real.log r / (16 * Real.pi)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = -Real.log r / 4 := by
          field_simp
          ring
  have hr : r = Real.exp (Real.log r) := (Real.exp_log h0).symm
  refine ⟨Real.exp (Real.log r / 2), _, Real.exp_pos _, ?_, ha, min_le_left _ _, ?_, ?_, ?_⟩
  · exact Real.exp_lt_one_iff.2 (by linarith)
  · rw [← Real.exp_add]
    exact Real.exp_lt_one_iff.2 (by linarith)
  · rw [← Real.exp_add]
    conv_lhs => rw [hr]
    exact Real.exp_lt_exp.2 (by linarith)
  · conv_lhs => rw [hr]
    exact Real.exp_lt_exp.2 (by linarith)

theorem gate_exists {d : ChordData} (hd : d.good) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hm : ∀ x ∈ Ioo (-q) p, x ≠ 0 → x ∉ d.w.marks) {T : Set Sph} (hT : IsCompact T)
    (hs : T ⊆ half ∪ realPt '' Ioo (-q) p) :
    ∃ (core : SphereMap) (gate : Fin 1 → Gate) (δ : ℝ), 0 < δ ∧
      let Q : Partition 1 := ⟨d, core, gate⟩
      (∀ N B, d.bounded N B → Partition.validW Q N B δ) ∧
      T ⊆ closure Q.common ∧ Disjoint T Q.excluded ∧ fitDom Q ⊆ half ∪ realPt '' Ioo (-q) p ∧
      pole ∉ closure Q.common ∧ Q.inCap 0 pole ∧
      ∃ C ⊆ half, IsPreconnected C ∧ gate 0 (1 + rCenter) ∈ C ∧ Disjoint C (gate 0 '' transverse) ∧
        realPt p ∈ closure C := by
  obtain ⟨α, β, hα, hβ, ep, eq⟩ := side_params hp hq
  rw [← ep, ← eq] at hs hm
  rw [← ep, ← eq]
  obtain ⟨r, hr0, hr1, hr⟩ := exists_radius hα hβ hT hs
  obtain ⟨ρ, a, hρ, hρ1, ha, ha1, hout, hin, hrρ⟩ := radius_params hr0 hr1
  obtain ⟨δ, hδ, hcl⟩ := exists_clear hα hβ hρ ha ha1 hout hd hm
  have hn : ∀ z ∈ withRails, ‖semiPt 0 ρ 1 a z‖ < 1 := fun z hz => (norm_gpt_mem hρ ha hz).2.trans hout
  have hchart := strip_gcore hα hβ hρ hρ1
  have hcom : (⟨d, gcore α β ρ, fun _ => ggate α β ρ a⟩ : Partition 1).common = gsph α β '' upd ρ :=
    hchart.1.1.1.2.2.1.image_eq
  have hwall : (⟨d, gcore α β ρ, fun _ => ggate α β ρ a⟩ : Partition 1).wall =
      ggate α β ρ a '' transverse := by
    show (⋃ _ : Fin 1, ggate α β ρ a '' transverse) = _
    exact iUnion_const _
  have hexc : (⟨d, gcore α β ρ, fun _ => ggate α β ρ a⟩ : Partition 1).excluded =
      ggate α β ρ a '' withRails := by
    show (⋃ _ : Fin 1, ggate α β ρ a '' withRails) = _
    exact iUnion_const _
  have hrw : ∀ z ∈ rect, z ∈ withRails := fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
  -- the outer side
  have hCh : gsph α β '' sec ρ 1 ⊆ half := by
    rw [half_eq hα hβ]
    exact image_mono sec_sub_upd
  have hCc : IsPreconnected (gsph α β '' sec ρ 1) :=
    (sec_preconnected hρ.le).image _ ((continuousOn_gsph hβ).mono fun w hw => mem_ball_zero_iff.2 hw.2.2)
  have hCw : Disjoint (gsph α β '' sec ρ 1) (ggate α β ρ a '' transverse) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ h
    obtain ⟨v, hv, e⟩ := norm_of_mem_wall hρ h
    have := gsph_inj hα hβ (hv ▸ hρ1) hw.2.2 e
    exact hw.2.1.ne (this ▸ hv.symm)
  have h1r : (1 + rCenter) ∈ rect := by
    have e1 : (1 + rCenter).re = 1 := by simp [rCenter]
    have e2 : (1 + rCenter).im = 1 / 2 := by simp [rCenter]
    refine ⟨?_, ?_⟩
    · rw [e1]
      norm_num
    · rw [e2]
      norm_num
  have hCg : ggate α β ρ a (1 + rCenter) ∈ gsph α β '' sec ρ 1 := by
    refine ⟨_, ⟨im_gpt_pos hρ h1r, ?_, hn _ (hrw _ h1r)⟩, rfl⟩
    have e1 : (1 + rCenter).re = 1 := by simp [rCenter]
    rw [norm_gpt hρ, e1, mul_one]
    exact lt_mul_of_one_lt_right hρ (Real.one_lt_exp_iff.2 (mul_pos Real.pi_pos ha))
  have hpole : pole ∉ ggate α β ρ a '' transverse := by
    rintro ⟨z, -, e⟩
    exact OnePoint.coe_ne_infty _ e
  have hpc := pole_mem hα hβ hρ.le hρ1
  refine ⟨gcore α β ρ, fun _ => ggate α β ρ a, δ, hδ, ?_⟩
  intro Q
  refine ⟨fun N B hb => ⟨hd, hb, fun _ => hcl, fun i j h => absurd (Subsingleton.elim i j) h, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, gsph α β '' sec ρ 1, hCh, hCc, hCg, hCw, end_mem hβ hρ.le hρ1⟩
  · rw [hcom]
    exact hchart
  · rw [hcom, hwall]
    exact isComp_upd hα hβ hρ hρ1
  · intro i z hz
    rw [hcom]
    have hk : 0 < Real.pi * a := mul_pos Real.pi_pos ha
    have h2 : ggate α β ρ a z ∈ gsph α β '' upd ρ ↔ ‖semiPt 0 ρ 1 a z‖ < ρ := by
      refine ⟨fun ⟨w, hw, e⟩ => ?_, fun h => ⟨_, ⟨im_gpt_pos hρ hz, h⟩, rfl⟩⟩
      have := gsph_inj hα hβ (hw.2.trans hρ1) (hn z (hrw z hz)) e
      exact this ▸ hw.2
    show ggate α β ρ a z ∈ gsph α β '' upd ρ ↔ z.re < 0
    rw [h2, norm_gpt hρ, mul_lt_iff_lt_one_right hρ, Real.exp_lt_one_iff, ← mul_assoc]
    exact ⟨fun h => neg_of_mul_neg_right h hk.le, fun h => mul_neg_of_pos_of_neg hk h⟩
  · intro x hx
    rw [hcom]
    obtain ⟨w, hw, hi, rfl⟩ := hr x hx
    refine gsph_mem_closure hβ (hw.trans hr1) ?_
    have h2 : sec 0 ρ ⊆ upd ρ := sec_sub_upd
    exact closure_mono h2 (mem_closure_sec le_rfl hρ hi ⟨norm_nonneg w, (hw.trans hrρ).le⟩)
  · rw [hexc]
    refine disjoint_left.2 fun x hx ⟨z, hz, e⟩ => ?_
    obtain ⟨w, hw, hi, e'⟩ := hr x hx
    have := gsph_inj hα hβ (hw.trans hr1) (hn z hz) (e'.trans e.symm)
    rw [this] at hw
    exact lt_asymm hw (hin.trans (norm_gpt_mem hρ ha hz).1)
  · refine union_subset ?_ (iUnion_subset fun i => ?_)
    · rw [hcom]
      refine (closure_common hβ hρ1).trans ?_
      rintro _ ⟨w, hw, rfl⟩
      exact gsph_mem hα hβ (hw.2.trans_lt hρ1) hw.1
    · rintro _ ⟨z, hz, rfl⟩
      exact gsph_mem hα hβ (hn z hz) (im_gpt_nonneg hρ hz)
  · rw [hcom]
    intro h
    obtain ⟨w, -, e⟩ := closure_common hβ hρ1 h
    exact OnePoint.coe_ne_infty _ e
  · have h2 : IsPreconnected (insert pole (gsph α β '' sec ρ 1)) :=
      hCc.subset_closure (subset_insert _ _) (insert_subset hpc subset_closure)
    refine h2.subset_connectedComponentIn (mem_insert_of_mem _ hCg) ?_ (mem_insert _ _)
    exact insert_subset ⟨closure_mono hCh hpc, hpole⟩ fun x hx =>
      ⟨subset_closure (hCh hx), fun h => disjoint_left.1 hCw hx h⟩

end Lib.N11_4FrG
end IGBlueprint
