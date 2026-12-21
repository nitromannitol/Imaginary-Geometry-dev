import IGBlueprint.Lib.N28_2ReRecruitArray

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_2 N20_0

/-- The short-helper theorem is usable at a receiver already
recruited by an absolutely continuous change of law. The receiver's
entire maximal sample is kept, and the new companion has its exact
full typicality sample and the required physical field restriction. -/
theorem rerecruit_short_helpers {X : Type*} [MeasurableSpace X]
    {V : Window} (hV : Greenian V) (hVtop : V≠⊤) (hConn : IsConnected (points V))
    {k β : ℝ} (hk : flowing k) (P : Measure X) [IsProbabilityMeasure P]
    (z : ℕ→ℂ) (hz : ∀ n,z n∈points V) (hdense : denseList V (fun n : ℕ => z (n+1)))
    (hW : ∀ n,Greenian (around V (z n))) (hWtop : ∀ n,around V (z n)≠⊤)
    (hWConn : ∀ n,IsConnected (points (around V (z n))))
    (F : X→MaxPair (around V (z 0))) (hF : Measurable F)
    (hAC : P.map F≪maximal (.flow k 0 0) (around V (z 0)) (fun _ => β*chi k))
    (B : (V : Window)→(w : ℂ)→ℝ→Set (MaxPair (around V w)))
    (hB : ∀ V w θ,w∈points V → Greenian V → IsConnected (points V) →
      ∀ᵐ y ∂maximal (.flow k 0 0) (around V w) (fun _ => θ*chi k),y∈B V w θ) :
    ∃ Q : Measure (X × (Fld V × (ℕ→ℕ→PlaneCode))),
      IsProbabilityMeasure Q ∧ Q.map Prod.fst=P ∧
      ∀ᵐ x ∂Q,∀ r u v,r<u → u<v → (Passage.ray V (z 0) (F x.1).1 k β).freshInterval r v →
        ∀ O : Window,O≤V → points O∈𝓝 ((Passage.ray V (z 0) (F x.1).1 k β).pos r) →
        ∃ n : ℕ,n≠0 ∧ ∃ y∈B V (z n) β,
          let a := Passage.ray V (z 0) (F x.1).1 k β
          let c := Passage.ray V (z n) y.1 k β
          moveField O (-(z n)) (-β*chi k) y.2 = moveField O (-(z 0)) (-β*chi k) (F x.1).2 ∧
          a.confinedHelper c k r u v (points O) := by
  obtain ⟨μ,Q,hFam,hQ,hQP,hQμ,hMatch⟩ := rerecruit_ordinary_array hV hVtop hConn hk P z hz hW hWtop hWConn F hF hAC
  have hShort := ae_short_helpers_with_sample hV hVtop hConn hk μ z Prod.fst
    (fun x n => rayDecode (x.2 n)) hFam hdense B hB
  have hShortQ := ae_of_ae_map measurable_snd.aemeasurable (hQμ.ae_le hShort)
  refine ⟨Q,hQ,hQP,?_⟩
  filter_upwards [hShortQ,hMatch] with x hx hFull
  intro r u v hru huv hFresh O hOV hO
  have hRay := congrArg Prod.fst hFull
  rw [hRay] at hFresh hO
  obtain ⟨n,hn,y,hy,hEq,hConf⟩ := hx r u v hru huv hFresh O hOV hO
  refine ⟨n,hn,y,hy,?_,?_⟩
  · rw [hEq,congrArg Prod.snd hFull]
    simpa only [neg_mul] using (moveField_back hVtop hOV (z 0) (β*chi k) x.2.1).symm
  · rwa [hRay]

end IGBlueprint.Lib.N28_2
