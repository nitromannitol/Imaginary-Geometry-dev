import IGBlueprint.Lib.N4_1AmbientActualProtectedMean
import IGBlueprint.Lib.N4_1AmbientActualPointLimit
import IGBlueprint.Lib.N4_1AmbientActualProtection
import IGBlueprint.Lib.N4_1AmbientStageSequenceLimits
import IGBlueprint.Lib.N4_1AmbientPointTargetRead
import IGBlueprint.Lib.N4_1AmbientDriftPointRead

/-! The actual closed-cap point comparison, using the common protection
sequence of the original and sampled reference evolutions. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper InteractingSLE InteractingSLE.Ito InteractingSLE.Ito.GenCont InteractingSLE.Coupling ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Adapt N2_2Integrand N2_2Green Classical
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P Q ν : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsFiniteMeasure ν]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] [Approximable F Q]
    {X Y : Ω → Stage} {σ : Ω → ℝ≥0} {β M B G D I C : ℝ≥0 → Ω → ℝ}
    {s a : ℝ≥0 → Ω → ℝ≥0} {q : ℝ} {w v : Word}
    {a₁ l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 1500000 in
theorem ambient_point_comparison
    (hQP : Q ≪ P) (hν : ν≤Q) (hF : usualAugmentation F P=F)
    (ha : ∀ u, IsStoppingTime F (fun ω => (a u ω:WithTop ℝ≥0)))
    (ham : ∀ ω, Monotone (a · ω)) (hs : ∀ ω, StrictMono (s · ω))
    (hInv : ∀ u ω, s (a u ω) ω=u) (hInv' : ∀ t ω, a (s t ω) ω=t)
    (hs0 : ∀ ω, s 0 ω=0) (hsc : ∀ ω, Continuous (s · ω)) (hac : ∀ ω, Continuous (a · ω))
    (hsm : ∀ t, Measurable[F t] (s t)) (hSb : ∀ u, ∃ R, ∀ ω, a u ω≤R)
    {T U N : ℝ≥0} (hT : ∀ ω, σ ω≤T) (hSN : ∀ ω, T≤a N ω) (hU : ∀ ω, s (σ ω) ω≤U)
    (hσ : IsStoppingTime F (stopE σ))
    (hM : IsFilteredBrownianReal F M Q) (hMc : ∀ ω, Continuous (M · ω))
    (hG : Martingale G F Q) (hGc : ∀ ω, Continuous (G · ω))
    (hGB : ∀ ω t, t≤σ ω → G t ω=B (s t ω) ω)
    (hDm : ∀ t, Measurable[F t] (D t)) (hDc : ∀ ω, Continuous (D · ω))
    (hcross : Martingale (fun t ω => G t ω*M (min t (σ ω)) ω-
      ∫ u in (0:ℝ)..((min t (σ ω):ℝ≥0):ℝ),D u.toNNReal ω) F Q)
    (hIe : ∀ ω t, t≤σ ω → I t ω=∫ u in (0:ℝ)..t,D u.toNNReal ω^2)
    (hsi : ∀ ω t, t≤σ ω → (s t ω:ℝ)=I t ω)
    {Kₘ L ε Kc : ℝ} (hKₘ : 0≤Kₘ) (hL : 0≤L) (hε : 0<ε) (hKc : 0≤Kc)
    (hMK : ∀ ω t, |M (min t (σ ω)) ω|≤Kₘ) (hDK : ∀ ω t, |D t ω|≤L)
    (hDpos : ∀ ω t, t≤σ ω → ε≤D t ω)
    (hMβ : ∀ ω t, t≤σ ω → M t ω=β t ω+∫ u in (0:ℝ)..t,C u.toNNReal ω)
    (hCm : ∀ t, Measurable (C t)) (hCc : ∀ ω, Continuous (C · ω)) (hCK : ∀ ω t, |C t ω|≤Kc)
    (hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F (drvW X) (drvL w X) (drvR w X) β (drvζ X))
    (hE' : IsIntegratedSLEEvolution q v.xL v.xR v.ρL v.ρR Q (samplingFiltration ha ham) (drvW Y) (drvL v Y) (drvR v Y) B (drvζ Y))
    (hF' : usualAugmentation (samplingFiltration ha ham) Q=samplingFiltration ha ham)
    (hq : 0<q) (hβc : ∀ ω, Continuous (β · ω)) (hBc : ∀ ω, Continuous (B · ω))
    (hW : ∀ t, Measurable[F t] (drvW X t)) (hV : ∀ t, Measurable[samplingFiltration ha ham t] (drvW Y t))
    (hWc : ∀ ω, Continuous (X ω).W) (hVc : ∀ ω, Continuous (Y ω).W)
    (hFc : ∀ᵐ ω ∂Q, (∀ i, Continuous ((X ω).toDrive.left w i)) ∧ (∀ i, Continuous ((X ω).toDrive.right w i)) ∧
      (∀ i, Continuous ((Y ω).toDrive.left v i)) ∧ (∀ i, Continuous ((Y ω).toDrive.right v i)))
    (p : ∀ ω, ProtectedChartGeometry (Ito.rpath (X ω).W) (σ ω) a₁ l r K φ) (hφ : IsMapOut K φ) (d₀ : ℝ)
    (hclock : ∀ ω t, t≤σ ω → (s t ω:ℝ)=(p ω).s ((p ω).C t))
    (hYp : ∀ ω u, u ≤ s (σ ω) ω → (Y ω).W u=(p ω).U u-d₀)
    {τ η : ℕ → Ω → ℝ≥0}
    (hτ : ∀ n, IsStoppingTime F (stopE (τ n))) (hη : ∀ n, IsStoppingTime (samplingFiltration ha ham) (stopE (η n)))
    (hτm : ∀ ω, Monotone (τ · ω)) (hηm : ∀ ω, Monotone (η · ω))
    (hτζ : ∀ n, ∀ᵐ ω ∂P, (τ n ω:ℝ≥0∞)<(X ω).life)
    (hηζ : ∀ n, ∀ᵐ ω ∂Q, (η n ω:ℝ≥0∞)<(Y ω).life)
    (hτle : ∀ n ω, τ n ω≤σ ω) (hηle : ∀ n ω, η n ω ≤ s (σ ω) ω)
    (hτlim : ∀ᵐ ω ∂P, Tendsto (fun n => (τ n ω:ℝ≥0∞)) atTop (𝓝 (σ ω:ℝ≥0∞)))
    (hηlim : ∀ᵐ ω ∂Q, Tendsto (fun n => (η n ω:ℝ≥0∞)) atTop (𝓝 (s (σ ω) ω:ℝ≥0∞)))
    {z : ℂ} (hz : z∈H) (hzK : Sec7.targetChange a₁ z∉K) {a₀ : ℂ → ℝ}
    {Lclip : ℝ} (hLclip : 0≤Lclip) :
    let J := H∩(Sec7.targetChange a₁) ⁻¹' Kᶜ
    let ψ := fun z => φ (Sec7.targetChange a₁ z)-(d₀:ℂ)
    let y := ψ z
    let g := fun ω u => ambientDiscrepancy (drvW X) (drvW Y) D s σ J ψ ω z u
    (∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _ (fun p => g p.2 (min p.1 (t:ℝ)))) →
    Measurable (fun p : Ω × ℝ => g p.1 p.2) →
    (∀ᵐ ω ∂ν, (fun u => ambientClip Lclip (g ω u))=ᵐ[volume.restrict (Ioi 0)] g ω) →
    (∀ᵐ ω ∂Q, z∈fwdHull (rpath (X ω).W) (σ ω) →
      Tendsto (fun t =>
        ((X ω).reword w t.toNNReal).mean q (fwdMap (rpath (X ω).W) t z)-
          chi q*(logDerivFwd (rpath (X ω).W) t z).im-
        (((Y ω).reword v (s t.toNNReal ω)).mean q (fwdMap (rpath (Y ω).W) (s t.toNNReal ω) y)-
          chi q*((logDerivFwd (rpath (Y ω).W) (s t.toNNReal ω) y).im+a₀ z)))
        (𝓝[<] (swallowTime (rpath (X ω).W) z).toReal) (𝓝 0)) →
    TendstoInMeasure ν (predSum (stoppedProcess M (stopE σ)) (fun ω u => ambientClip Lclip (g ω u))) atTop
      (fun ω => ambientPointTarget q w v (drvW X) (drvW Y) (drvL w X) (drvR w X) (drvL v Y) (drvR v Y)
        σ (fun ω => s (σ ω) ω) J ψ a₀ (ω,z)-(v.mean q y-w.mean q z-chi q*a₀ z)+
        ambientPointDrift (drvW X) C σ (ω,z)) := by
  intro J ψ y g hgs hgm hclip hLost
  have hy : y∈H := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
    have h := hφ.1.2.mapsTo ⟨Sec7.targetChange_mem_H (p ω).pull.pos hz,hzK⟩
    change 0<(φ (Sec7.targetChange a₁ z)-(d₀:ℂ)).im
    simpa using (show 0<(φ (Sec7.targetChange a₁ z)).im from h)
  obtain ⟨ρ,A,A',δ,R,N₀,δ',R',N₀',hρ,hρm,hρle,hδ,hA,hA',hρlim⟩ :=
    ambient_actual_common_protection (P:=P) (Q:=Q) (F:=F) (s:=s) (a:=a) (σ:=σ)
      (W:=drvW X) (V:=drvW Y) (β:=β) (B:=B) (q:=q) (w:=w) (v:=v)
      (WL:=drvL w X) (WR:=drvR w X) (VL:=drvL v Y) (VR:=drvR v Y) (ζ:=drvζ X) (ζ':=drvζ Y) hQP hF ha ham hs hInv hInv' hac hsc hF' hE hE' hWc hVc p hφ d₀ hclock hYp
      hτ hη hτm hηm hτζ hηζ hτle hηle hτlim hηlim hz hzK
  have hgood (n : ℕ) : ∀ᵐ ω ∂Q, IsGoodTest q w.xL w.xR w.ρL w.ρR (drvW X) (drvL w X) (drvR w X) β
      (drvζ X) (({z}:Set ℂ).indicator (fun _ => (1:ℝ))) (ρ n) (δ n) (R n) (N₀ n) ω ∧
      IsGoodTest q v.xL v.xR v.ρL v.ρR (drvW Y) (drvL v Y) (drvR v Y) B (drvζ Y)
        (({y}:Set ℂ).indicator (fun _ => (1:ℝ))) (fun ω => s (ρ n ω) ω) (δ' n) (R' n) (N₀' n) ω := by
    filter_upwards [hQP.ae_le (hA n).2.1,(hA' n).2.1] with ω ho hn
    exact ⟨(hA n).2.2 ω ho,(hA' n).2.2 ω hn⟩
  obtain ⟨hactive,hlost⟩ := ambient_stage_sequence_limits (q:=q) (w:=w) (v:=v) (X:=X) (Y:=Y) (β:=β) (B:=B)
    (hFc.mono fun ω hw => ⟨hWc ω,hVc ω,hw⟩) hs hsc p hφ d₀ hclock hYp hz hzK (a₀ z)
    (fun n => (hδ n).1) (fun n => (hδ n).2) hρle hρlim hgood hLost
  have hAall (n : ℕ) : ∀ᵐ ω ∂Q, ω∈A n ∧ ω∈A' n ∧ (ρ n ω:ℝ≥0∞)<(X ω).life ∧
      (s (ρ n ω) ω:ℝ≥0∞)<(Y ω).life := by
    filter_upwards [hQP.ae_le (hA n).2.1,(hA' n).2.1,hgood n] with ω ho hn hg
    exact ⟨ho,hn,hg.1.2.2.1,hg.2.2.2.1⟩
  have hprotected (n : ℕ) := ambient_actual_protected_mean (P:=P) (Q:=Q) (F:=F) (s:=s) (a:=a) (σ:=σ) (ρ:=ρ n)
    (β:=β) (M:=M) (B:=B) (G:=G) (D:=D) (I:=I) (C:=C) (W:=drvW X) (V:=drvW Y)
    (q:=q) (w:=w) (v:=v) (WL:=drvL w X) (WR:=drvR w X) (VL:=drvL v Y) (VR:=drvR v Y)
    (ζ:=drvζ X) (ζ':=drvζ Y) (A:=A n) (A':=A' n) hQP hF ha ham hs hInv hInv' hs0 hsc hac hsm hSb
    hT hSN hU (hρ n) (hρle n) hM hMc hG hGc hGB hDm hDc hcross hIe hsi hKₘ hL hε hKc hMK hDK hDpos
    hMβ hCc (fun ω t _ => hCK ω t) hE hE' hF' hq hβc hBc hz hy (hδ n).1 (hδ n).2
    (hA n).1 (hA n).2.1 (hA' n).1 (hA' n).2.1 (hA n).2.2 (hA' n).2.2
  have hgi := ambient_clipped_integrand (F:=F) (g:=g) (T:=T) hLclip (fun ω u hu => ambient_discrepancy_cut hT hs ω z u hu) hgs
  have hgj := (ambientClip_continuous Lclip).measurable.comp hgm
  have hb := ambient_actual_drift_joint (F:=F) (W:=drvW X) (C:=C) (σ:=σ) hW hWc hCm hCc hσ
  have hbj : Measurable (fun p : Ω × ℝ => ambientActualDrift (drvW X) C σ p.1 z p.2) :=
    hb.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hbi : ∀ᵐ ω ∂Q, IntegrableOn (ambientActualDrift (drvW X) C σ ω z) (Ioi 0) :=
    ae_of_all _ fun ω => (ambient_actual_drift_L1 ω (hWc ω) hKc (hCc ω) (hCK ω) hz).1
  let mₙ (n : ℕ) (ω : Ω) := couplingMean q (rpath (Y ω).W) (s (ρ n ω) ω)
    (ambientEvolutionMean q v (drvW Y) (drvL v Y) (drvR v Y) ω (s (ρ n ω) ω)) y-
    couplingMean q (rpath (X ω).W) (ρ n ω)
      (ambientEvolutionMean q w (drvW X) (drvL w X) (drvR w X) ω (ρ n ω)) z-chi q*a₀ z
  let d (ω : Ω) := ambientActiveMean q v (drvW Y) (drvL v Y) (drvR v Y) (fun ω => s (σ ω) ω) ω y-
    ambientActiveMean q w (drvW X) (drvL w X) (drvR w X) σ ω z-chi q*a₀ z
  have hactive' : ∀ᵐ ω ∂ν, z∉fwdHull (Ito.rpath (drvW X · ω)) (σ ω) →
      Tendsto (fun n => mₙ n ω) atTop (𝓝 (d ω)) := by
    exact (Measure.absolutelyContinuous_of_le hν).ae_le hactive
  have hlost' : ∀ᵐ ω ∂ν, z∈fwdHull (Ito.rpath (drvW X · ω)) (σ ω) →
      Tendsto (fun n => mₙ n ω) atTop (𝓝 0) := by
    exact (Measure.absolutelyContinuous_of_le hν).ae_le hlost
  let gLocal (n : ℕ) (ω : Ω) (u : ℝ) :=
    -ambientProtectedCoeff (drvW X) (drvζ X) (ρ n) (A n) z ω u+
      ambientProtectedCoeff (drvW Y) (drvζ Y) (fun ω => s (ρ n ω) ω) (A' n) y ω
        (ambientRealClock (s · ω) u)*D u.toNNReal ω
  have hprotected' (n : ℕ) : TendstoInMeasure Q (predSum (stoppedProcess M (stopE (ρ n))) (gLocal n)) atTop
      (fun ω => mₙ n ω-(v.mean q y-w.mean q z-chi q*a₀ z)+∫ u in below (stopE (ρ n)) ω∩Ioi 0,
        -ambientProtectedCoeff (drvW X) (drvζ X) (ρ n) (A n) z ω u*C u.toNNReal ω) := by
    let k (ω : Ω) (u : ℝ) := -ambientProtectedCoeff (drvW X) (drvζ X) (ρ n) (A n) z ω u-
      (-ambientProtectedCoeff (drvW Y) (drvζ Y) (fun ω => s (ρ n ω) ω) (A' n) y ω
        (ambientRealClock (s · ω) u))*D u.toNNReal ω
    have hk : TendstoInMeasure Q (predSum (stoppedProcess M (stopE (ρ n))) k) atTop
      (fun ω => couplingMean q (rpath (Y ω).W) (s (ρ n ω) ω)
        (ambientEvolutionMean q v (drvW Y) (drvL v Y) (drvR v Y) ω (s (ρ n ω) ω)) y-
        couplingMean q (rpath (X ω).W) (ρ n ω)
          (ambientEvolutionMean q w (drvW X) (drvL w X) (drvR w X) ω (ρ n ω)) z-
        (v.mean q y-w.mean q z)+∫ u in below (stopE (ρ n)) ω∩Ioi 0,
          -ambientProtectedCoeff (drvW X) (drvζ X) (ρ n) (A n) z ω u*C u.toNNReal ω) := hprotected n
    have he (ω : Ω) : k ω=ᵐ[volume.restrict (Ioi 0)] gLocal n ω :=
      ae_of_all _ fun u => by unfold k gLocal; ring
    refine (hk.congr_left (fun j => ae_of_all _ fun ω =>
      ambient_predSum_congr_ae_time ω (he ω) j)).congr_right ?_
    exact ae_of_all _ fun ω => by dsimp only [mₙ]; ring
  have hslab : ∀ t : ℝ≥0, @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _
      (fun p => ambientClip Lclip (g p.2 (min p.1 (t:ℝ)))) :=
    fun t => (ambientClip_continuous Lclip).measurable.comp (hgs t)
  have hp := ambient_actual_point_limit (P:=Q) (ν:=ν) (F:=F) (W:=drvW X) (V:=drvW Y) (D:=D) (C:=C) (M:=M)
    (s:=s) (σ:=σ) (ζ:=drvζ X) (ζ':=drvζ Y) (a:=a₁) (l:=l) (r:=r) (K:=K) (φ:=φ)
    (τ:=ρ) (A:=A) (A':=A') (L:=Lclip) (E:=Lclip^2*(T:ℝ)) (mₙ:=mₙ) (d:=d)
    (m:=v.mean q y-w.mean q z-chi q*a₀ z) hν hM hMc hσ hWc hVc hs p hφ d₀ hclock hYp hz hzK hLclip
    hρ hρm hρle hρlim hAall hactive' hlost' hgi hslab hgj hbj hbi hclip hprotected'
  refine hp.congr_right (ae_of_all _ fun ω => ?_)
  dsimp only []
  rw [ambient_point_target_read (q:=q) (w:=w) (v:=v) (W:=drvW X) (V:=drvW Y)
    (WL:=drvL w X) (WR:=drvR w X) (VL:=drvL v Y) (VR:=drvR v Y) (σ:=σ) (η:=fun ω => s (σ ω) ω)
    (J:=J) (ψ:=ψ) (a₀:=a₀) ω (hWc ω) ⟨hz,hzK⟩ hz]
  rfl

end IGBlueprint.Lib.N4_1
