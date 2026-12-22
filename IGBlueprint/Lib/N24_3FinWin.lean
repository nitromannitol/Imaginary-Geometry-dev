import IGBlueprint.Lib.N24_3FinField
import IGBlueprint.S24Coordinate

/-! # Node 24.3: windows and proper data in the image chart -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib

theorem SC.exists_coll {U K : Set ℂ} (h : SC U) (h0 : 0 ∈ U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C O h, Collar U C O h ∧ K ⊆ C := by
  obtain ⟨C,hC,hKC⟩ := h.exists_level h0 hK hKU
  obtain ⟨O,hO,hCO,hOU,hOc⟩ := exists_open_between_and_isCompact_closure hC.hull.comp h.isOpen hC.sub
  obtain ⟨η,hη⟩ := hC.exists_collar' hO hOc subset_closure hOU hCO
  exact ⟨C,O,η,hη,hKC.trans interior_subset⟩

theorem exists_setup {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch U V f g a) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C O h C' O' h', Setup U V f g a C O h C' O' h' ∧ K ⊆ C ∧ f '' K ⊆ C' := by
  obtain ⟨C,O,h,h1,h2⟩ := c.scU.exists_coll c.zU hK hKU
  obtain ⟨C',O',h',h3,h4⟩ := c.scV.exists_coll c.zV (hK.image_of_continuousOn (c.fd.continuousOn.mono hKU)) (c.image_sub hKU)
  exact ⟨C,O,h,C',O',h',⟨c,h1,h3⟩,h2,h4⟩

theorem ch_of_good {c : InteriorChart} (hc : c.good) (h0 : (0 : ℂ) ∈ points c.U) :
    Ch (points c.U) (points c.V) c.f c.g c.a :=
  ⟨sc_of_scDomain hc.1,sc_of_scDomain hc.2.1,h0,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2.1,hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2⟩

/-- A plane domain with a disk chart is not the plane. -/
theorem SC.ne_univ {U : Set ℂ} (h : SC U) : U ≠ univ := by
  obtain ⟨φ,hd,hb⟩ := h
  rintro rfl
  have h1 : DifferentiableOn ℂ (Function.invFunOn φ D) (φ '' D) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_D hd hb.injOn fun z hz => hb.injOn.leftInvOn_invFunOn hz
  rw [hb.image_eq,differentiableOn_univ] at h1
  have h2 : ∀ z, Function.invFunOn φ D z ∈ D := fun z => Function.invFunOn_mem (hb.surjOn (mem_univ z))
  have hbd : Bornology.IsBounded (range (Function.invFunOn φ D)) :=
    isBounded_ball.subset (range_subset_iff.2 h2 : _ ⊆ D)
  have h3 : ∀ z, φ (Function.invFunOn φ D z) = z := fun z => Function.invFunOn_eq (hb.surjOn (mem_univ z))
  have h4 := h1.apply_eq_apply_of_bounded hbd 0 1
  have h5 := h3 1
  rw [← h4,h3 0] at h5
  exact zero_ne_one h5

variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch (points U) (points V) f g a)
include c

theorem img_open {O : Set ℂ} (hO : IsOpen O) (hOU : O ⊆ points U) : IsOpen (f '' O) :=
  isOpen_image hO (c.fd.mono hOU) (c.bij.injOn.mono hOU)

theorem img_points {O : Window} (hOU : O ≤ U) : points (win (f '' points O)) = f '' points O :=
  (img_open c O.isOpen hOU).interior_eq

theorem img_bij {O : Window} (hOU : O ≤ U) : BijOn g (points (win (f '' points O))) (points O) := by
  rw [img_points c hOU]
  refine ⟨?_,c.gbij.injOn.mono (c.image_sub hOU),fun z hz => ⟨f z,⟨z,hz,rfl⟩,c.gf (hOU hz)⟩⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [c.gf (hOU hz)]; exact hz

theorem img_le {O : Window} (hOU : O ≤ U) : win (f '' points O) ≤ V := by
  show points (win (f '' points O)) ⊆ points V
  rw [img_points c hOU]; exact c.image_sub hOU

theorem img_closure {B : Window} (hB : insideCompactly B U) : closure (f '' points B) = f '' closure (points B) := by
  have h1 := hB.1.image_of_continuousOn (c.fd.continuousOn.mono hB.2)
  refine (closure_minimal (image_mono subset_closure) h1.isClosed).antisymm ?_
  exact (c.fd.continuousOn.mono hB.2).image_closure

omit c in
theorem le_of_inside {B U : Window} (hB : insideCompactly B U) : B ≤ U := subset_closure.trans hB.2

theorem img_exit {B : Window} (hB : exitWindow B U) : exitWindow (win (f '' points B)) V := by
  have hBU := le_of_inside hB.2.2
  unfold exitWindow insideCompactly
  rw [img_points c hBU,img_closure c hB.2.2]
  exact ⟨⟨0,hB.1,c.f0⟩,hB.2.1.image _ (c.fd.continuousOn.mono hBU),
    hB.2.2.1.image_of_continuousOn (c.fd.continuousOn.mono hB.2.2.2),c.image_sub hB.2.2.2⟩

theorem img_data {m₀ : ℂ → ℝ} (hm : properData U m₀) (σ : ℝ) : properData V (meanI g a σ m₀) := by
  refine ⟨⟨⟨0,c.zV⟩,adm_img c hm.1.2⟩,⟨⟨0,c.zV⟩,c.scV.isPreconnected⟩,c.zV,?_,meanI_harm' c hm.2.2.2.2⟩
  intro h
  exact c.scV.ne_univ (by rw [h]; rfl)

end IGBlueprint.Lib.N24_3Fin
