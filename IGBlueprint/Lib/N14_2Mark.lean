import IGBlueprint.Lib.N14_2Alive
import IGBlueprint.Lib.N61_1ForceSet

/-! A transported force coordinate is the correct prime end even at
collision. Its image on the slit boundary is fixed by the unused ray. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N14_2
open IGBlueprint N61_1 N1_3 StrongMarkov

theorem carried {a : Stage} (ha : a ∈ GoodSt) {t : ℝ≥0} (ht : 0 < t)
    {w : Word} (hw : w.ordered) (htr : a.toDrive.transports w) (i : Fin w.right.length) :
    CarriesMark (segChart (a.segment t)) (a.segment t) (w.xR i)
      (a.toDrive.right w i t - a.W t) := by
  let W := a.toDrive.realDriver
  have hW := continuous_realDriver ha
  have h0 := realDriver_zero ha
  have hγ : InteractingSLE.IsGeneratingTrace a.W ⊤ a.η := ha.2.1 ▸ ha.1.1
  have hη : InteractingSLE.IsLoewnerTrace W (fun s => a.η s.toNNReal) :=
    InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hγ
  let x := rayExtreme (a.segment t) (w.xR i)
  obtain ⟨hx',hset⟩ := alive_ray ha ht (hw.2.2.2 i)
  have hx : 0 ≤ x := (hw.2.2.2 i).trans hx'
  have hA : Ioi x ⊆ alive W t := hset.subset.trans inter_subset_right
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
  have hl : (t : ℝ≥0∞) < a.life := by rw [ha.2.1]; exact ENNReal.coe_lt_top
  obtain ⟨V,hV,hagree⟩ := (htr t hl).2 i
  have hh : a.toDrive.right w i t - a.W t = v := by
    rw [hagree (right_mem_Icc.mpr (show 0 ≤ t from bot_le)),hV.2.2.2 t,
      show a.toDrive.stopW t t = a.W t by simp [Drive.stopW]]
    have hread := force_read_set a t (Ioi (w.xR i))
    rw [← hset,hbij.image_eq] at hread
    simp only [mem_Ioi] at hread
    rw [hread,add_sub_cancel_left,csInf_Ioi]
  rw [hh]
  refine ⟨hv,by rw [hz,hvx]; rfl,?_,?_,?_⟩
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

end IGBlueprint.Lib.N14_2
