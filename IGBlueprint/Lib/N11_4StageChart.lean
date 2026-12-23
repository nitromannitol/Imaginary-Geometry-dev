import IGBlueprint.Lib.N11_4Frames
import IGBlueprint.Lib.N7_3FinRuns
import IGBlueprint.Lib.KoebeChartUnique

/-!
# 11.4: the chart of a stroke chord

At a running stage of a walk the chord of the next stroke is read in the chart of the pocket beside
the middle, composed with the chart of the stage.  It is good, it starts at the tip of what has been
drawn and it ends where the chart of the pocket ends.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib.N7_3Fin

/-- An extended chart of a region of the half-plane, after an embedding of the half-plane into
itself, is an extended chart of the image. -/
theorem extended_emb {f g : SphereMap} {V : Region} (hf : Extended f half V) (hV : V ⊆ half)
    (hg : Emb g) : Extended (f ∘ g) half ((f ∘ g) '' half) ∧ (f ∘ g) '' half ⊆ V := by
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hgm : MapsTo g half half := hg.up
  have hb : BijOn f half V := hf.1.2.2.1
  have hsub : (f ∘ g) '' half ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hb.mapsTo (hgm hx)
  have hinj : InjOn (f ∘ g) half := hb.injOn.comp (hg.inj.mono subset_closure) hgm
  have hcont : ContinuousOn (f ∘ g) (closure half) := hf.2.comp hg.cont hg.maps
  have hfin : ∀ x ∈ half, (f ∘ g) x ≠ pole := fun x hx e => by
    obtain ⟨w, -, hw⟩ := hV (hsub ⟨x, hx, rfl⟩)
    rw [e] at hw
    exact OnePoint.coe_ne_infty w hw
  have hdiff : ∀ z ∈ H, DifferentiableAt ℂ (localCoord (f ∘ g)) z := by
    intro z hz
    have hw : localCoord g z ∈ H := hg.mapsH hz
    have hgd : DifferentiableAt ℂ (localCoord g) z :=
      (hg.diff z hz).differentiableAt (hH.mem_nhds hz)
    have hfd : DifferentiableAt ℂ (localCoord f) (localCoord g z) := by
      refine hf.1.2.2.2.2 _ ⟨_, hw, rfl⟩ fun e => ?_
      obtain ⟨w, -, h1⟩ := hV (hb.mapsTo (show pt (localCoord g z) ∈ half from ⟨_, hw, rfl⟩))
      rw [e] at h1
      exact OnePoint.coe_ne_infty w h1
    refine (hfd.comp z hgd).congr_of_eventuallyEq ?_
    filter_upwards [hH.mem_nhds hz] with y hy
    show value (f (g (pt y))) = value (f (pt (localCoord g y)))
    rw [← hg.pt_eq hy]
  have hptf : ∀ z ∈ H, (f ∘ g) (pt z) = pt (localCoord (f ∘ g) z) := fun z hz =>
    (N17_2Chart.pt_value (hfin _ ⟨z, hz, rfl⟩)).symm
  have himg : (f ∘ g) '' half = pt '' (localCoord (f ∘ g) '' H) := by
    change (f ∘ g) '' (pt '' H) = _
    rw [image_image, image_image]
    exact image_congr hptf
  have hinjH : InjOn (localCoord (f ∘ g)) H := fun a ha b hb' e => by
    have h1 : (f ∘ g) (pt a) = (f ∘ g) (pt b) := by rw [hptf a ha, hptf b hb', e]
    exact OnePoint.coe_injective (hinj ⟨a, ha, rfl⟩ ⟨b, hb', rfl⟩ h1)
  have hopen : IsOpen ((f ∘ g) '' half) := by
    rw [himg]
    refine OnePoint.isOpenMap_coe _ (QuantumZipper.CA.isOpen_image_of_injOn' hH
      (fun z hz => (hdiff z hz).differentiableWithinAt) hinjH)
  have hconn : IsConnected ((f ∘ g) '' half) :=
    hf.1.1.2.image _ (hcont.mono subset_closure)
  refine ⟨⟨⟨hf.1.1, ⟨hopen, hconn⟩, hinj.bijOn_image, hcont.mono subset_closure,
    fun z hz _ => ?_⟩, hcont⟩, hsub⟩
  obtain ⟨w, hw, e⟩ := hz
  obtain rfl := OnePoint.coe_injective e
  exact hdiff w hw

/-- The chord of the stroke at a running stage. -/
theorem stroke_good {k : ℝ} {s : Side} {u : Wall} {h : HField} {c : Cursor}
    (hc : St k s u h c) (hr : c.w.ready) {φ : SphereMap} {V : Region} (hφ : Extended φ half V)
    (hV : V ⊆ half) (hpole : φ pole = pole) :
    (strokeData φ c).good ∧ (strokeData φ c).region ⊆ V ∧
      (strokeData φ c).launch = (strokePath φ c).finish ∧ (strokeData φ c).goal = pole := by
  have E := hc.trav.emb
  obtain ⟨h1, h2⟩ := extended_emb hφ hV E
  have hsub : c.past.trace ⊆ closure half := hc.trav.walk.sub
  refine ⟨⟨hr, h1, h2.trans hV⟩, h2, ?_, ?_⟩
  · show φ (c.chart (pt 0)) = (c.past.map φ).finish
    rw [(map_facts hsub hφ.2).2.1, hc.trav.tip]
  · show φ (c.chart pole) = pole
    rw [E.inf, hpole]

end IGBlueprint.Lib.N11_4
