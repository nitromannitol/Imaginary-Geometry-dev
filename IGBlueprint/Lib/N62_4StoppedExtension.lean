import IGBlueprint.Lib.N62_4BufferedLaunch
import IGBlueprint.Lib.N62_4RoomExtendPair

set_option autoImplicit false
noncomputable section
open Set Topology Filter MeasureTheory Metric Complex
open scoped ComplexConjugate ComplexOrder
namespace IGBlueprint.Lib.N62_4
open N62_4ChartLaw
open QuantumZipper (H Hbar)

/-- Extend a matched full prefix through the actual common launch in its
buffered restart coordinates. The transition reads both original
comparison maps on the entire closed launch cap. -/
theorem stopped_buffered_extension {k : ℝ} {K U : Set ℂ}
    (hK : IsCompact K) (hKc : IsPreconnected K) (hK0 : (0:ℂ)∈K)
    (hKfull : IsPreconnected Kᶜ) (hKs : MapsTo conj K K)
    (hU : IsOpen U) (hKU : K⊆U)
    {P : ℂ→ℂ} (hPd : DifferentiableOn ℂ P U) (hPi : InjOn P U)
    (hP0 : P 0=0) (hPp : 0<deriv P 0) (hPs : ∀ z∈U,P (conj z)=conj (P z))
    (hPH : MapsTo P (U∩H) H)
    {μ : ℂ→ℝ} (hμ : Lift (U∩H) P μ)
    {w₁ w₂ : Word} (hw₁ : w₁.ready) (hw₂ : w₂.ready)
    (hm₁ : ∀ y∈w₁.marks,(y:ℂ)∈K → y=0)
    (hm₂ : ∀ y∈w₂.marks,(y:ℂ)∈P '' K → y=0)
    (hGround : ∀ V : Set ℂ,IsOpen V → (0:ℂ)∈V →
      ∃ p : ℝ,(p:ℂ)∈V ∧ Tendsto μ (𝓝[U∩H] (p:ℂ)) (𝓝 0))
    {h₁ h₂ : HField}
    (hField : let V : Window := ⟨U∩H,hU.inter QuantumZipper.isOpen_H⟩
      restrictField V h₁=coordField V P μ (chi k) h₂)
    {c d c₁ c₂ : Curve} (hc : c.Simple) (hd : d.Simple)
    (hc₁ : c₁.start=pt 0) (hc₂ : c₂.start=pt 0)
    (ht₁ : c₁.trace⊆closure half) (ht₂ : c₂.trace⊆closure half)
    {G : ∀ i : DiskRadii,Word × Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ) × Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ) × HField→Fld (diskRadiiNest i).middle.inside}
    (hW : openingWord w₁=openingWord w₂)
    (hTest₁ : ∀ᵐ X ∂gauss,∀ i,(w₁,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord w₁,E i (X,h₁))=S i (X,c₁))
    (hTest₂ : ∀ᵐ X ∂gauss,∀ i,(w₂,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord w₂,E i (X,h₂))=S i (X,c₂))
    (hCode : ∀ i X (L : Launch),L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
        ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h)
    {F G' : SphereMap} {K₁ K₂ : Set Sph} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hFc : ContinuousOn F K₁) (hGc : ContinuousOn G' K₂)
    (hcK : c₁.trace⊆K₁) (hdL : c₂.trace⊆K₂)
    (hFi : InjOn F c₁.trace) (hGi : InjOn G' c₂.trace)
    (hcN : ¬c₁.trace.Subsingleton) (hdN : ¬c₂.trace.Subsingleton)
    (hPhysical : ∀ z∈U∩Hbar,pt z∈K₁ ∧ pt (P z)∈K₂ ∧ F (pt z)=G' (pt (P z)))
    {s₁ s₂ p q : ℝ} (hs₁ : s₁∈Ioo (0:ℝ) 1) (hs₂ : s₂∈Ioo (0:ℝ) 1)
    (hp : p∈Ico s₁ 1) (hq : q∈Ico s₂ 1)
    (hpre : c.part 0 s₁=d.part 0 s₂)
    (hEq₁ : c₁.map F=c.part s₁ 1) (hEq₂ : c₂.map G'=d.part s₂ 1)
    {t u : ℝ} (ht : t∈Ico 0 1) (hu : u∈Ico 0 1)
    (hpoint₁ : F (c₁.run t)=c.run p) (hpoint₂ : G' (c₂.run u)=d.run q)
    (hRet₁ : (c₁.part 0 t).trace⊆pt '' K)
    (hRet₂ : (c₂.part 0 u).trace⊆pt '' (P '' K)) :
    ∃ v w,p<v ∧ v≤1 ∧ q<w ∧ w≤1 ∧ c.part 0 v=d.part 0 w := by
  obtain ⟨i,A,B,hAv,hBv,hSeg,hAm,hBm,hP,hAvoid₁,hAvoid₂⟩ :=
    buffered_common_launch hK hKc hK0 hKfull hKs hU hKU hPd hPi hP0 hPp hPs hPH hμ
      hw₁ hw₂ hm₁ hm₂ hGround hField hc₁ hc₂ ht₁ ht₂ hW hTest₁ hTest₂ hCode ht hu hRet₁ hRet₂
  have hAmap : MapsTo A.embed (closure (onSphere (diskRadiiNest i).outer.inside)) K₁ := by
    intro z hz
    obtain ⟨v,hv,he,he'⟩ := hP z hz
    rw [he]
    exact (hPhysical v hv).1
  have hBmap : MapsTo B.embed (closure (onSphere (diskRadiiNest i).outer.inside)) K₂ := by
    intro z hz
    obtain ⟨v,hv,he,he'⟩ := hP z hz
    rw [he']
    exact (hPhysical v hv).2.1
  have hEq : EqOn (F ∘ A.embed) (G' ∘ B.embed) (closure (onSphere (diskRadiiNest i).outer.inside)) := by
    intro z hz
    obtain ⟨v,hv,he,he'⟩ := hP z hz
    change F (A.embed z)=G' (B.embed z)
    rw [he,he']
    exact (hPhysical v hv).2.2
  exact extend_from_restart_launch (diskRadiiNest_valid i) hAv hBv hc hd hc₁ hc₂ ht₁ ht₂ hSeg
    hK₁ hK₂ hFc hGc hcK hdL hFi hGi hcN hdN hAmap hBmap hEq hs₁ hs₂ hp hq hpre hEq₁ hEq₂
    ht hu hpoint₁ hpoint₂ hAvoid₁ hAvoid₂

end IGBlueprint.Lib.N62_4
