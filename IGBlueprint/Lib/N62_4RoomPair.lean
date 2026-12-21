import IGBlueprint.Lib.N62_4RoomAvoid
import IGBlueprint.Lib.N62_4ChartLaunch

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric Complex
namespace IGBlueprint.Lib.N62_4
open N62_4ChartLaw N6_3Nest
open scoped ComplexConjugate

/-- Once two fixed samples lie on the Gaussian chart carrier, a matched
compact retained pair can be continued through one actual common launch.
The selected random room strictly encloses both retained prefixes. -/
theorem actual_room_pair {k : ℝ} {w₁ w₂ : Word} (hw₁ : w₁.ready) (hw₂ : w₂.ready)
    {c₁ c₂ : Curve} (hc₁ : c₁.start=pt 0) (hc₂ : c₂.start=pt 0)
    (ht₁ : c₁.trace⊆closure half) (ht₂ : c₂.trace⊆closure half)
    {h₁ h₂ : HField}
    {G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside}
    (hW : openingWord w₁=openingWord w₂)
    (hTest₁ : ∀ᵐ X ∂gauss,∀ i,(w₁,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord w₁,E i (X,h₁))=S i (X,c₁))
    (hTest₂ : ∀ᵐ X ∂gauss,∀ i,(w₂,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord w₂,E i (X,h₂))=S i (X,c₂))
    (hCode : ∀ i X (L : Launch), L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside), value z∈QuantumZipper.Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[QuantumZipper.H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
        ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h)
    {L₁ L₂ θ₁ θ₂ : ℂ→ℂ}
    (hL₁d : DifferentiableOn ℂ L₁ (ball 0 1)) (hL₂d : DifferentiableOn ℂ L₂ (ball 0 1))
    (hL₁i : InjOn L₁ (ball 0 1)) (hL₂i : InjOn L₂ (ball 0 1))
    (hL₁0 : L₁ 0=0) (hL₂0 : L₂ 0=0)
    (hL₁s : ∀ z∈ball (0:ℂ) 1,L₁ (conj z)=conj (L₁ z))
    (hL₂s : ∀ z∈ball (0:ℂ) 1,L₂ (conj z)=conj (L₂ z))
    (hL₁H : MapsTo L₁ (halfDisk 1) QuantumZipper.H)
    (hL₂H : MapsTo L₂ (halfDisk 1) QuantumZipper.H)
    (hθ₁d : DifferentiableOn ℂ θ₁ (ball 0 1))
    (hθ₂d : DifferentiableOn ℂ θ₂ (ball 0 1))
    (hθ₁e : ∀ z∈ball (0:ℂ) 1,exp (θ₁ z)=deriv L₁ z)
    (hθ₂e : ∀ z∈ball (0:ℂ) 1,exp (θ₂ z)=deriv L₂ z)
    (hθ₁r : ∀ n : ℕ,(iteratedDeriv n θ₁ 0).im=0)
    (hθ₂r : ∀ n : ℕ,(iteratedDeriv n θ₂ 0).im=0)
    (hclear₁ : ∀ s,∀ y∈w₁.sites s,∀ u∈Ioo (-1:ℝ) 1,y=(L₁ u).re → y=0)
    (hclear₂ : ∀ s,∀ y∈w₂.sites s,∀ u∈Ioo (-1:ℝ) 1,y=(L₂ u).re → y=0)
    (hfield : coordField (hCap 1) L₁ (fun z=>(θ₁ z).im) (chi k) h₁ =
      coordField (hCap 1) L₂ (fun z=>(θ₂ z).im) (chi k) h₂)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    {t u : ℝ} (ht : t<1) (hu : u<1)
    (hret₁ : (c₁.part 0 t).trace⊆pt '' (L₁ '' closedBall 0 r))
    (hret₂ : (c₂.part 0 u).trace⊆pt '' (L₂ '' closedBall 0 r))
    (ht0 : 0≤t) (hu0 : 0≤u) :
    ∃ i : DiskRadii,∃ X : ℕ→ℝ,∃ A B : Launch,
      A.valid (diskRadiiNest i) ∧ B.valid (diskRadiiNest i) ∧
      A.segment (diskRadiiNest i) c₁=B.segment (diskRadiiNest i) c₂ ∧
      EqOn A.embed (fun z=>pt (L₁ (primCode X (value z)))) (closure (onSphere (diskRadiiNest i).outer.inside)) ∧
      EqOn B.embed (fun z=>pt (L₂ (primCode X (value z)))) (closure (onSphere (diskRadiiNest i).outer.inside)) ∧
      (∀ v∈Icc 0 t,c₁.run v∉A.embed '' (diskRadiiNest i).inner.edge.trace) ∧
      (∀ v∈Icc 0 u,c₂.run v∉B.embed '' (diskRadiiNest i).inner.edge.trace) ∧ Good X ∧ X∈ChartCodeGood := by
  obtain ⟨i,X,A,B,hAv,hBv,hSeg,hAE,hBE,hRoom,hXGood⟩ := actual_common_chart_launch
    hw₁ hw₂ hc₁ hc₂ ht₁ ht₂ hW hTest₁ hTest₂ hCode
    hL₁d hL₂d hL₁i hL₂i hL₁0 hL₂0 hL₁H hL₂H
    hθ₁d hθ₂d hθ₁e hθ₂e hθ₁r hθ₂r hclear₁ hclear₂ hfield hr0 hr1
  have hRupper := chart_code_upper hXGood.2
  have hRmap := hXGood.1.mapsTo
  have hRsy : ∀ z∈ball (0:ℂ) 1,primCode X (conj z)=conj (primCode X z) :=
    fun z _=>primCode_conj X z
  refine ⟨i,X,A,B,hAv,hBv,hSeg,hAE,hBE,?_,?_,hXGood.1,hXGood.2⟩
  · intro v hv
    have hvT : c₁.run v∈(c₁.part 0 t).trace := by
      rw [N15_1.trace_part c₁ le_rfl ht0 ht.le]
      exact ⟨v,hv,rfl⟩
    obtain ⟨p,hp,he⟩ := hret₁ hvT
    have hpH : p∈QuantumZipper.Hbar := by
      have h := ht₁ ⟨v,⟨hv.1,hv.2.trans ht.le⟩,rfl⟩
      rw [←he] at h
      exact N1_1.mem_closure_half h
    rw [←he]
    exact room_point_avoids_edge hAv hL₁s (fun z hz=>hL₁H ⟨hz.2,hz.1⟩)
      hRsy (fun z hz=>hRupper ⟨hz.2,hz.1⟩) hRmap hAE hr1 hRoom hpH hp
  · intro v hv
    have hvT : c₂.run v∈(c₂.part 0 u).trace := by
      rw [N15_1.trace_part c₂ le_rfl hu0 hu.le]
      exact ⟨v,hv,rfl⟩
    obtain ⟨p,hp,he⟩ := hret₂ hvT
    have hpH : p∈QuantumZipper.Hbar := by
      have h := ht₂ ⟨v,⟨hv.1,hv.2.trans hu.le⟩,rfl⟩
      rw [←he] at h
      exact N1_1.mem_closure_half h
    rw [←he]
    exact room_point_avoids_edge hBv hL₂s (fun z hz=>hL₂H ⟨hz.2,hz.1⟩)
      hRsy (fun z hz=>hRupper ⟨hz.2,hz.1⟩) hRmap hBE hr1 hRoom hpH hp

end IGBlueprint.Lib.N62_4
