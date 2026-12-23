import IGBlueprint.Lib.N50_2FinNfd
import IGBlueprint.Lib.N50_2FinNvb
import IGBlueprint.Lib.N50_2FinGbn
import IGBlueprint.Lib.N50_2FinLkj

/-!
# Node 50.2: `InnerStep`

`gst_of`: a disk of the band with a fitting chart. `inner_strip`: the chart of an inner cell. `inner_det`: the four clauses for one host. `innerStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_1Fin (RT)
open IGBlueprint.Lib.N47_2FinLaw (Cod)
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

variable {d : Host} {F : SphereMap} {C T : Chamber} {Z : BankPair} {n : ℕ} {e : Cod} {f : SphereMap}

/-- A disk of the band with a fitting chart. -/
theorem gst_of (hZ : BandEq d F C Z) (hT : T ∈ Z.disks) (hf : Z.fits T f) : Gst Z (pth d) T f where
  ord := hZ.bnd.shape.2.2.2.2.1.1
  arc := fun s => (band_arc hZ s).1
  fin := fun s => (band_arc hZ s).2
  dsk := hT
  sub := hZ.bnd.shape.2.2.2.2.1.2.2.2 T hT
  fit := hf

/-- The chart of an inner cell. -/
theorem inner_strip (hF : Fra d F C) (he : Cde d n e) (e1 : T = e.cham.image (F ∘ exchange)) :
    StripChart (F ∘ exchange ∘ e.sp) T.U T.leave T.enter := by
  have hs := he.2.geom.strip
  have hst := hF.strip'
  have hV : pt '' (e.f '' H) ⊆ half := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨_, he.2.up z hz, rfl⟩
  have hU : pole ∉ C.U := fun h => N17_2Comp.pole_not_mem_half (hF.sub h)
  have h1 := N15_8Fin.strip_chord_comp hU hst hs.1 hV
  have hm : MapsTo e.sp (closure half) (closure half) := fun x hx => by
    refine closure_mono hV ?_
    exact (hs.1.1.1.2.2.1.mapsTo.closure_of_continuousOn hs.1.1.2) hx
  subst e1
  exact ⟨h1, fun x hx y hy e2 => hs.2 hx hy (hst.2 (hm hx) (hm hy) e2)⟩

/-- **An inner cell of one host.** -/
theorem inner_det (hK : narrow d.K) (hc : d.clean) (S : Site d) (R : resolved d) (hf : Fct d.K (depth d) (field d)) (hTa : Tame d) (hX : N63_1Fin.Sit d)
    (hA : N63_1Fin.Arcs d.K (depth d) (field d)) (hN : ∀ s e, boundaryValue (d.native s) e.ray (d.genuine s e)) (Rr : Rgd d.q (RT d.K d.q d.g))
    (hm : Mis (RT d.K d.q d.g)) (hcs : (closing d).trace ⊆ closure half) (hF : Fra d F C) (hC : Chd d F C) (hZ : BandEq d F C Z)
    (hL : ∃ Φ ζ j, Lat d F C Z Φ ζ j) (hT : T ∈ Z.disks) (he : Cde d n e) (e1 : T = e.cham.image (F ∘ exchange)) :
    ∃ (c : RoundCell) (a : ℝ) (ha : 0 < a), Val d Z T c ∧ EqOn c.f (F ∘ exchange ∘ e.sp ∘ dilation a) (closure half) ∧
      c.coverField d.K d.q d.g = dilField (inv_pos.2 (inv_pos.2 ha)) (e.act d.K (ofl d)) ∧
      T.piece (pth d) = (e.cham.piece ((closing d).map exchange)).map (F ∘ exchange) := by
  obtain ⟨Φ, ζ, j, hL⟩ := hL
  obtain ⟨t, hCt, -⟩ := ctr_of hc S hTa hF hZ hf hL
  obtain ⟨ρ, hρ⟩ := hCt.ground
  have hfld := disk_field hK hX hc S R hF hA hN hCt hρ
  obtain ⟨hM, -⟩ := disk_raw hK hc S R hF
  have hsub := hZ.bnd.shape.2.2.2.2.1.2.2.2 T hT
  have hG := gst_of hZ hT (fits_of_strip hT (fun h => N17_2Comp.pole_not_mem_half (hsub h)) (inner_strip hF he e1))
  obtain ⟨τ, hτ⟩ := hG.ground
  have hl := inner_lift hF hZ hf he hCt hρ hτ
  obtain ⟨c, a, ha, h1, h2, h3⟩ := val_of hK S.q_mem Rr hm hG hτ
  exact ⟨c, a, ha, h3, fun x _ => by rw [h1]; rfl, inner_field hF S hM he hρ.pair hfld hl ha h1 h2, inner_piece hF hC hZ hf hcs hT he e1⟩

/-- **The inner cells of the band.** -/
theorem innerStep : InnerStep := by
  intro I K z L R hK hR
  filter_upwards [siteStep I K z L R hK hR, resStep I K z L R hK hR, fct_host I hK hR, tame_ae I K z L R hK hR, N63_1Fin.sitStep I K z L R hK hR,
    N63_1Fin.arcsStep I K z L R hK hR, N63_1Fin.natStep I K z L R hK hR, rad_ae I K z L R hK hR, rmis_ae I K z L R hK hR, swi_ae I K z L R hK hR,
    latAe I K z L R hK hR] with h a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 i j hc F C Z hF hC hZ T hT n e he e1
  obtain ⟨Q, T₀, W⟩ := a10 i j hc
  exact inner_det hK hc (a1 i j hc) (a2 i j hc) (a3 i j hc) (a4 i j hc) (a5 i j hc) (a6 i j hc) (a7 i j hc) (a8 i j hc) (a9 i j hc) (clo_ends W).2.2
    hF hC hZ (a11 i j hc F C Z hF hC hZ) hT he e1

end IGBlueprint.Lib.N50_2Fin
