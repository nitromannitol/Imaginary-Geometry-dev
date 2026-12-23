import IGBlueprint.Lib.N29_8PlaneMeasRel
import IGBlueprint.Lib.N49_1FinSur
import IGBlueprint.Lib.N51_1FinTst
import IGBlueprint.Lib.N38_1FinRef
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 50.2, `MeasStep`: charts of disks in the half-plane as continuous functions

A strip chart of a disk in the half-plane is a continuous function `G` on the compact space `Khf` (the closed half-plane), read in the disc through
`cvD`. `ChtG G`: the conditions on `G`, each of them closed or Borel. `ChtG.strip`: such a function gives a strip chart `mapG G`. `exists_G`: each
strip chart onto a disk in the half-plane is given by such a function.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_8Plane (Hs ext0 ext0_eq)
open IGBlueprint.Lib.N47_2Fin (dth_hd dth_one mem_chalf)
open IGBlueprint.Lib.N33_1Fin (hd)

/-- The closed half-plane as a space. -/
abbrev Khf := {y : Sph // y ∈ closure half}

instance compact_Khf : CompactSpace Khf := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

theorem I_memH : Complex.I ∈ H := by show 0 < Complex.I.im; simp

/-- The coordinate of the disc. -/
def cvD (z : ℂ) : Sph := diskToHalf Complex.I (pt z)

theorem cvD_emb : Topology.IsEmbedding cvD := N49_1Fin.isEmb I_memH

theorem cvD_half {z : ℂ} : cvD z ∈ half ↔ z ∈ D := by
  have h := N49_1Fin.toHalf_D I_memH
  constructor
  · intro hz
    rw [← h] at hz
    obtain ⟨w, hw, e⟩ := hz
    rwa [← cvD_emb.injective e]
  · intro hz; rw [← h]; exact ⟨z, hz, rfl⟩

theorem cvD_surj {y : Sph} (hy : y ∈ closure half) : ∃ z, cvD z = y := by
  induction y using OnePoint.rec with
  | infty => exact ⟨1, dth_one⟩
  | coe y => exact ⟨hd Complex.I y, dth_hd I_memH (mem_chalf.1 hy)⟩

/-- The points of the half-plane, the real points and infinity. -/
def inK : C(Hs, Khf) := ⟨fun z => ⟨pt z.1, subset_closure ⟨z.1, z.2, rfl⟩⟩, (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _⟩
def rlK (r : ℝ) : Khf := ⟨realPt r, (N4_5B.realPt_mem_frontier r).1⟩
def ifK : Khf := ⟨pole, N1_1.pole_mem_closure_half⟩

theorem rlK_cont : Continuous rlK := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).subtype_mk _

/-- **The conditions on the function of a chart.** -/
structure ChtG (G : C(Khf, ℂ)) : Prop where
  mem : ∀ y : Khf, y.1 ∈ half → cvD (G y) ∈ half
  inj : ∀ y y' : Khf, y ≠ y' → G y ≠ G y'
  hol : DifferentiableOn ℂ (ext0 (G.comp inK)) H

/-- The map of the sphere. -/
def mapG (G : C(Khf, ℂ)) : SphereMap := fun y => if h : y ∈ closure half then cvD (G ⟨y, h⟩) else pole

variable {G : C(Khf, ℂ)}

theorem mapG_eq (G : C(Khf, ℂ)) (y : Khf) : mapG G y = cvD (G y) := dite_eq_left y.2

theorem mapG_cont (G : C(Khf, ℂ)) : ContinuousOn (mapG G) (closure half) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (cvD_emb.continuous.comp G.continuous).congr fun y => (mapG_eq G y).symm

theorem mapG_inj (h : ChtG G) : InjOn (mapG G) (closure half) := fun a ha b hb e => by
  by_contra hn
  have e1 : cvD (G ⟨a, ha⟩) = cvD (G ⟨b, hb⟩) := by rw [← mapG_eq, ← mapG_eq]; exact e
  exact h.inj ⟨a, ha⟩ ⟨b, hb⟩ (fun e' => hn (congrArg Subtype.val e')) (cvD_emb.injective e1)

theorem mapG_half (h : ChtG G) : mapG G '' half ⊆ half := by
  rintro _ ⟨y, hy, rfl⟩
  rw [mapG_eq G ⟨y, subset_closure hy⟩]; exact h.mem ⟨y, subset_closure hy⟩ hy

theorem mapG_pt (h : ChtG G) {z : ℂ} (hz : z ∈ H) : ext0 (G.comp inK) z ∈ D ∧ mapG G (pt z) = cvD (ext0 (G.comp inK) z) := by
  have e : ext0 (G.comp inK) z = G (inK ⟨z, hz⟩) := ext0_eq _ hz
  rw [e]
  exact ⟨cvD_half.1 (h.mem _ ⟨z, hz, rfl⟩), mapG_eq G (inK ⟨z, hz⟩)⟩

theorem mapG_diff (h : ChtG G) : DifferentiableOn ℂ (localCoord (mapG G)) H := by
  have h1 := (N51_1Fin.dh_conf I_memH).1
  have h2 : DifferentiableOn ℂ (localCoord (diskToHalf Complex.I) ∘ ext0 (G.comp inK)) H :=
    h1.comp h.hol fun z hz => by
      show _ ∈ points dWin
      rw [N33_1Fin.points_dWin]; exact (mapG_pt h hz).1
  exact h2.congr fun z hz => congrArg value (mapG_pt h hz).2

/-- **The function gives a strip chart.** -/
theorem ChtG.strip (h : ChtG G) : StripChart (mapG G) (mapG G '' half) (mapG G (pt 0)) (mapG G pole) := by
  have ho : IsOpen half := N1_1.isOpen_half
  have hoH : IsOpen H := N29_8Plane.isOpen_Hp
  have hp : ∀ z ∈ H, mapG G (pt z) = pt (localCoord (mapG G) z) := fun z hz => by
    obtain ⟨w, -, e⟩ := mapG_half h ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
    show _ = pt (value (mapG G (pt z)))
    rw [← e]; rfl
  have hreg : IsConnected half := N1_2.isRegion_half.2
  refine ⟨⟨⟨⟨⟨ho, hreg⟩, ⟨?_, hreg.image _ ((mapG_cont G).mono subset_closure)⟩, ((mapG_inj h).mono subset_closure).bijOn_image,
    (mapG_cont G).mono subset_closure, ?_⟩, mapG_cont G⟩, rfl, rfl⟩, mapG_inj h⟩
  · have e : mapG G '' half = pt '' (localCoord (mapG G) '' H) := by
      ext y; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, ⟨z, hz, rfl⟩, (hp z hz).symm⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨pt z, ⟨z, hz, rfl⟩, hp z hz⟩
    rw [e]
    refine OnePoint.isOpenEmbedding_coe.isOpenMap _ (N24_3Fin.isOpen_image hoH (mapG_diff h) fun a ha b hb e1 => ?_)
    have e2 : mapG G (pt a) = mapG G (pt b) := by rw [hp a ha, hp b hb, e1]
    exact OnePoint.coe_injective (mapG_inj h (subset_closure ⟨a, ha, rfl⟩) (subset_closure ⟨b, hb, rfl⟩) e2)
  · rintro z ⟨w, hw, e⟩ -
    rw [← OnePoint.coe_injective e]
    exact (mapG_diff h).differentiableAt (hoH.mem_nhds hw)

/-- **Each strip chart onto a disk in the half-plane** is given by a function. -/
theorem exists_G {f : SphereMap} {U : Region} {x y : Sph} (hf : StripChart f U x y) (hU : U ⊆ half) :
    ∃ G : C(Khf, ℂ), ChtG G ∧ ∀ y : Khf, cvD (G y) = f y := by
  have hcl : ∀ y : Khf, f y ∈ closure half := fun y => by
    have h1 := (N38_1Fin.frontier_strip hf).2.1
    exact closure_mono hU (h1 ▸ mem_image_of_mem f y.2)
  choose g hg using fun y : Khf => cvD_surj (hcl y)
  have hc : Continuous g := by
    rw [cvD_emb.continuous_iff]
    exact (continuousOn_iff_continuous_domRestrict.1 hf.1.1.2).congr fun y => (hg y).symm
  have hb := hf.1.1.1.2.2.1
  refine ⟨⟨g, hc⟩, ⟨fun y hy => ?_, fun y y' hn e => hn (Subtype.ext (hf.2 y.2 y'.2 ?_)), ?_⟩, hg⟩
  · show cvD (g y) ∈ half
    rw [hg]; exact hU (hb.mapsTo hy)
  · have e' : g y = g y' := e
    rw [← hg, ← hg, e']
  · have hp : pole ∉ U := fun h => N17_2Comp.pole_not_mem_half (hU h)
    have hcf := N17_2Chart.conformal hp hf
    have hm : MapsTo (localCoord f) H H := fun z hz => by
      obtain ⟨w, hw, e⟩ := hU (hcf.2.1 hz)
      rwa [← OnePoint.coe_injective e]
    have h2 : DifferentiableOn ℂ (hd Complex.I ∘ localCoord f) H := (N51_1Fin.hd_conf I_memH).1.comp hcf.1 hm
    refine h2.congr fun z hz => ?_
    rw [ext0_eq _ hz]
    refine cvD_emb.injective ((hg _).trans ?_)
    show f (pt z) = diskToHalf Complex.I (pt (hd Complex.I (localCoord f z)))
    rw [dth_hd I_memH (le_of_lt (hm hz))]
    exact N17_2Chart.chart_pt hp hf hz

end IGBlueprint.Lib.N50_2Fin
