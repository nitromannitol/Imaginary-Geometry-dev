import IGBlueprint.Lib.N25_6SlitProtection
import IGBlueprint.Lib.N25_6ExteriorTail
import IGBlueprint.Lib.N21_3Kern

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper

/-- The physical later trace is the old trace together with the
image of the initial slit in the original chart. -/
theorem trace_union_slit {e : PlaneRay} {s t : ℝ} (hst : s≤t)
    {F : ℂ→ℂ} {A : Set ℂ}
    (hArc : e.η '' Ioc s t=F '' A) :
    e.trace t=e.trace s∪F '' A := by
  have hSplit : Iic t=Iic s∪Ioc s t := by
    ext u
    simp only [mem_Iic,mem_union,mem_Ioc]
    constructor
    · intro h
      by_cases h' : u≤ s
      · exact Or.inl h'
      · exact Or.inr ⟨lt_of_not_ge h',h⟩
    · rintro (h|h)
      · exact h.trans hst
      · exact h.2
  rw [←hArc]
  unfold PlaneRay.trace
  rw [hSplit,image_union,insert_union]

/-- The surviving slit chart belongs to the true later exterior.
It is a connected set avoiding the enlarged trace, with an approach
to the original receiving boundary below the compact front. -/
theorem slit_image_exterior {e : PlaneRay} {s t : ℝ}
    {F : ℂ→ℂ} {A : Set ℂ} {a : ℝ}
    (hTrace : e.trace t=e.trace s∪F '' A)
    (hConn : IsPreconnected (H\A))
    (hF : ContinuousOn F H) (hFi : InjOn F H)
    (hFA : ∀ w∈H,F w∉e.trace s) (hAH : A⊆H)
    (hFront : ∀ w∈e.trace t,a<w.im)
    (hReach : ∃ w∈H\A,(F w).im≤a) :
    MapsTo F (H\A) (e.exterior t) := by
  let S := F '' (H\A)
  have hS : IsPreconnected S := hConn.image F (hF.mono diff_subset)
  have hD : Disjoint S (e.trace t) := by
    rw [hTrace]
    apply Set.disjoint_left.2
    rintro w ⟨v,hv,rfl⟩ (hw|⟨u,hu,he⟩)
    · exact hFA v hv.1 hw
    · exact hv.2 (hFi hv.1 (hAH hu) he.symm ▸ hu)
  obtain ⟨w,hw,hwa⟩ := hReach
  have hExt := exterior_of_connected_near_receiver hFront hS hD
    (show F w∈S from ⟨w,hw,rfl⟩) hwa
  exact fun v hv=>hExt ⟨F v,⟨v,hv,rfl⟩,rfl⟩

end IGBlueprint.Lib.N25_6
