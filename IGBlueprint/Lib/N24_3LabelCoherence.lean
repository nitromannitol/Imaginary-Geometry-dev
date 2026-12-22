import IGBlueprint.Lib.N24_3PhysicalClock
import IGBlueprint.Marks

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open IGBlueprint

/-- Both endpoints of a surviving old point belong to the open
cut-order interval. -/
theorem oldPoint_endpoints {e : PlaneRay} {s t x y : ℝ} (hst : s≤ t)
    (h : e.oldPoint s t x y) : x∈Ioo 0 fullTurn ∧ y∈Ioo 0 fullTurn := by
  obtain ⟨g,hx,hy,h⟩ := h
  exact ⟨hx ▸ (h s ⟨le_rfl,hst⟩).1,hy ▸ (h t ⟨hst,le_rfl⟩).1⟩

/-- Under the physical boundary diffeomorphisms, label coherence and
passive marking are preserved at all cuts. The input old-point
identity is the exact two-way transport of the boundary ODE. -/
theorem passive_chart_transport {e y : PlaneRay} {T : ℝ}
    (σ : ℝ ≃o ℝ) (hsource : e.passiveTo (σ T))
    (φ : ℝ → (ℝ ≃o ℝ))
    (hcut : ∀ t≤T,y.cut t=φ t (e.cut (σ t)))
    (hpoint : ∀ s t,s< t→ t≤T→∀ x z,
      y.oldPoint s t (φ s x) (φ t z) ↔ e.oldPoint (σ s) (σ t) x z) :
    y.passiveTo T := by
  refine ⟨?_,?_⟩
  · intro s t hst ht x z h
    let a := (φ s).symm x
    let b := (φ t).symm z
    have hpx : φ s a=x := (φ s).apply_symm_apply x
    have hpz : φ t b=z := (φ t).apply_symm_apply z
    have he : e.oldPoint (σ s) (σ t) a b := (hpoint s t hst ht a b).1 (by rwa [hpx,hpz])
    have hc := hsource.1 (σ s) (σ t) (σ.strictMono hst) (σ.monotone ht) a b he
    rw [hcut s (hst.le.trans ht),hcut t ht,←hpx,←hpz]
    exact ⟨fun h=> (φ t).strictMono (hc.1 ((φ s).lt_iff_lt.1 h)),
      fun h=>(φ t).strictMono (hc.2 ((φ s).lt_iff_lt.1 h))⟩
  · intro s t hst ht S hS
    let S₀ := {z : ℝ | ∃ x,e.oldPoint (σ s) (σ t) x z}
    have hEq : S=φ t '' S₀ := by
      ext z
      constructor
      · rintro ⟨x,hx⟩
        let a := (φ s).symm x
        let b := (φ t).symm z
        refine ⟨b,⟨a,(hpoint s t hst ht a b).1 ?_⟩,(φ t).apply_symm_apply z⟩
        simpa [a,b] using hx
      · rintro ⟨b,⟨a,hab⟩,rfl⟩
        exact ⟨φ s a,(hpoint s t hst ht a b).2 hab⟩
    have hS₀ : S₀.Nonempty := by
      obtain ⟨z,hz⟩ := hS
      rw [hEq] at hz
      obtain ⟨b,hb,_⟩ := hz
      exact ⟨b,hb⟩
    have hc := hsource.2 (σ s) (σ t) (σ.strictMono hst) (σ.monotone ht) hS₀
    refine ⟨?_,?_⟩
    · rw [hcut t ht,hEq]
      exact image_closure_subset_closure_image (φ t).continuous (mem_image_of_mem _ hc.1)
    · intro z hz
      let b := (φ t).symm z
      have he : e.oldPoint (σ s) (σ t) (e.cut (σ s)) b :=
        (hpoint s t hst ht _ b).1 (by simpa [b,hcut s (hst.le.trans ht)] using hz)
      rw [hcut t ht,hc.2 b he]
      exact (φ t).apply_symm_apply z

end IGBlueprint.Lib.N24_3
