import IGBlueprint.Lib.N61_1G
import IGBlueprint.Lib.N6_3UnzipPoint
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.StrongMarkovGood
import InteractingSLE.Spec.Supplement.CounterflowSeedGerm
import InteractingSLE.Foundations.SLE.SpaceFilling.SwallowReal

/-! Boundary continuation on an untouched half-ray. The endpoint may be
the original seed, where the forward map is undefined. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N1_3
open IGBlueprint N61_1 StrongMarkov

theorem boundary_inverse {x : ℝ} {B : ℝ → ℝ} {F : ℝ → ℂ}
    (hm : StrictMonoOn B (Ioi x)) (hc : ContinuousOn B (Ioi x))
    (hpos : ∀ y ∈ Ioi x, 0 < B y) (hf : Continuous F)
    (he : ∀ y ∈ Ioi x, F (B y) = (y : ℂ)) :
    ∃ v : ℝ, 0 ≤ v ∧ F v = (x : ℂ) ∧ BijOn B (Ioi x) (Ioi v) := by
  let S := B '' Ioi x
  let v := sInf S
  have hs : S.Nonempty := (nonempty_Ioi (a := x)).image B
  have hb : BddBelow S := ⟨0,by rintro _ ⟨y,hy,rfl⟩; exact (hpos y hy).le⟩
  have hv : 0 ≤ v := le_csInf hs (by rintro _ ⟨y,hy,rfl⟩; exact (hpos y hy).le)
  have hlo (y : ℝ) (hy : y ∈ Ioi x) : v < B y := by
    obtain ⟨z,hz,hzy⟩ := exists_between (show x < y from hy)
    exact (csInf_le hb (mem_image_of_mem B hz)).trans_lt (hm hz hy hzy)
  have hu : ¬ BddAbove S := by
    rintro ⟨M,hM⟩
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) M) hf.continuousOn
    obtain ⟨r,hr⟩ := exists_gt (max x C)
    have hxr : r ∈ Ioi x := (le_max_left _ _).trans_lt hr
    have h := hC (B r) ⟨(hpos r hxr).le,hM (mem_image_of_mem B hxr)⟩
    rw [he r hxr,Complex.norm_real,Real.norm_eq_abs] at h
    exact (not_lt_of_ge ((le_abs_self r).trans h)) ((le_max_right _ _).trans_lt hr)
  have hsur : SurjOn B (Ioi x) (Ioi v) := by
    intro z hz
    obtain ⟨l,hl,hlz⟩ := exists_lt_of_csInf_lt hs (show sInf S < z from hz)
    obtain ⟨r,hr,hzr⟩ := not_bddAbove_iff.mp hu z
    exact ((convex_Ioi x).isPreconnected.image _ hc).Icc_subset hl hr ⟨hlz.le,hzr.le⟩
  have hlim : Tendsto B (𝓝[>] x) (𝓝 v) := by
    apply tendsto_order.2
    constructor
    · intro l hl
      filter_upwards [self_mem_nhdsWithin] with y hy using hl.trans (hlo y hy)
    · intro r hr
      obtain ⟨_,⟨y,hy,rfl⟩,hyr⟩ := exists_lt_of_csInf_lt hs hr
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)]
        with z hz hzy using (hm hz hy hzy).trans hyr
  have h := (hf.continuousAt.tendsto.comp hlim)
  have he' : F ∘ B =ᶠ[𝓝[>] x] Complex.ofReal :=
    (show ∀ᶠ y in 𝓝[>] x, y ∈ Ioi x from self_mem_nhdsWithin).mono he
  exact ⟨v,hv,tendsto_nhds_unique (h.congr' he') Complex.continuous_ofReal.continuousWithinAt,
    hlo,hm.injOn,hsur⟩

theorem zip_ray {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t)
    {x : ℝ} (hx : 0 ≤ x)
    (havoid : ∀ y : ℝ, 0 < y → realPt y ∉ (a.segment t).trace) :
    ∃ v, 0 ≤ v ∧ segChart (a.segment t) (realPt v) = realPt x ∧
      BijOn (segChart (a.segment t) ∘ realPt) (Ioi v) (realPt '' Ioi x) := by
  let W := a.toDrive.realDriver
  have hW := continuous_realDriver ha
  have h0 := realDriver_zero ha
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := ha.2.1 ▸ ha.1.1
  have hη : InteractingSLE.IsLoewnerTrace W (fun s => a.η s.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  have hA : Ioi x ⊆ alive W t := by
    intro y hy
    by_contra hdead
    obtain ⟨u,hu,z,hz,he⟩ := InteractingSLE.CfNoReturn.exists_visit_of_isSwallowedBy
      hγ ha.2.2.1.1 ha.2.2.2 (hx.trans_lt hy) (T := t) hdead
    apply havoid z ((hx.trans_lt hy).trans_le hz)
    rw [trace_segment ha ht]
    exact ⟨z,⟨u,⟨bot_le,hu⟩,he⟩,rfl⟩
  let B := bmap W t
  let F := fun u : ℝ => N6_3Rest.ext W t (u : ℂ)
  have hf : Continuous F := (hη.hasBdryLimits hW h0 t.2).continuousOn.comp_continuous
    Complex.continuous_ofReal (fun u => show 0 ≤ (u : ℂ).im by simp)
  have hb (y : ℝ) (hy : y ∈ Ioi x) : 0 < B y := by
    obtain ⟨u,hu⟩ := hA hy
    exact InteractingSLE.re_fwdMap_pos hW h0 (hx.trans_lt hy) hu ⟨t.2,le_rfl⟩
  have he (y : ℝ) (hy : y ∈ Ioi x) : F (B y) = (y : ℂ) := by
    obtain ⟨u,hu⟩ := hA hy
    exact InteractingSLE.Theorem14.WalkNorm.extendFrom_fwdMap_real hη hW h0 t.2 hu
  have hz (u : ℝ) : segChart (a.segment t) (realPt u) = pt (F u) := by
    have hcl := N2_9.realPt_mem_closure_half u
    rw [segChart_spec ha ht hcl, LiftedFuture.zipChart_eq_uz ha ht hcl]
    exact N6_3Rest.uz_pt (u := (u : ℂ)) (by show 0 ≤ (u : ℂ).im; simp)
  obtain ⟨v,hv,hvx,hbij⟩ := boundary_inverse (B := B) (strictMonoOn_bmap hW t.coe_nonneg (convex_Ioi x) hA)
    ((continuousOn_bmap hW t.coe_nonneg).mono hA) hb hf he
  refine ⟨v,hv,by rw [hz,hvx]; rfl,?_,?_,?_⟩
  · intro z hz'
    obtain ⟨y,hy,rfl⟩ := hbij.2.2 hz'
    exact ⟨y,hy,by rw [Function.comp_apply,hz,he y hy]; rfl⟩
  · intro z hz' w hw heq
    obtain ⟨y,hy,rfl⟩ := hbij.2.2 hz'
    obtain ⟨r,hr,rfl⟩ := hbij.2.2 hw
    simp only [Function.comp_apply,hz,he y hy,he r hr] at heq
    exact congrArg B (Complex.ofReal_injective (OnePoint.coe_injective heq))
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨B y,hbij.1 hy,by rw [Function.comp_apply,hz,he y hy]; rfl⟩

end IGBlueprint.Lib.N1_3
