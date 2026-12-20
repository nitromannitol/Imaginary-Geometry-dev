import IGBlueprint.Lib.N4_1AmbientPointComparison

/-! The actual closed point comparison holds for the spatial probability
used by the tested field integral, on every bounded coefficient event. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex QuantumZipper InteractingSLE InteractingSLE.Ito InteractingSLE.Ito.GenCont InteractingSLE.Coupling ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Adapt N2_2Integrand N2_2Green Classical
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} [F.IsRightContinuous] [Approximable F Q]
    {X Y : Ω → Stage} {σ : Ω → ℝ≥0} {β M B G D I C : ℝ≥0 → Ω → ℝ}
    {s a : ℝ≥0 → Ω → ℝ≥0} {q : ℝ} {w v : Word}
    {a₁ l r : ℝ} {K : Set ℂ} {φ : ℂ → ℂ}

set_option maxHeartbeats 1500000 in
theorem ambient_one_launch_point_family
    (hQP : Q ≪ P) (hF : usualAugmentation F P=F)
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
    {a₀ : ℂ → ℝ} {μ : Measure ℂ} [IsProbabilityMeasure μ] :
    let J := H∩(Sec7.targetChange a₁) ⁻¹' Kᶜ
    let ψ := fun z => φ (Sec7.targetChange a₁ z)-(d₀:ℂ)
    let g := fun p : Ω × ℂ => ambientDiscrepancy (drvW X) (drvW Y) D s σ J ψ p.1 p.2
    let m := J.indicator (fun z => v.mean q (ψ z)-w.mean q z-chi q*a₀ z)
    let d := ambientPointTarget q w v (drvW X) (drvW Y) (drvL w X) (drvR w X) (drvL v Y) (drvR v Y)
      σ (fun ω => s (σ ω) ω) J ψ a₀
    Measurable (fun p : Ω × (ℂ × ℝ) => g (p.1,p.2.1) p.2.2) →
    (∀ t : ℝ≥0, @Measurable (ℝ × (Ω × ℂ)) ℝ
      ((borel ℝ).prod (WholeField.prodFiltration F (⊤ : Filtration ℝ≥0 (borel ℂ)) t)) _
      (fun p => g p.2 (min p.1 (t:ℝ)))) →
    (∀ z∈J, ∀ᵐ ω ∂Q, z∈fwdHull (rpath (X ω).W) (σ ω) →
      Tendsto (fun t =>
        ((X ω).reword w t.toNNReal).mean q (fwdMap (rpath (X ω).W) t z)-
          chi q*(logDerivFwd (rpath (X ω).W) t z).im-
        (((Y ω).reword v (s t.toNNReal ω)).mean q (fwdMap (rpath (Y ω).W) (s t.toNNReal ω) (ψ z))-
          chi q*((logDerivFwd (rpath (Y ω).W) (s t.toNNReal ω) (ψ z)).im+a₀ z)))
        (𝓝[<] (swallowTime (rpath (X ω).W) z).toReal) (𝓝 0)) →
    ∀ n : ℕ, ∀ᵐ z ∂μ, TendstoInMeasure (Q.restrict (ambientCoeffEvent μ g n))
      (predSum (stoppedProcess M (stopE σ)) (fun ω u => ambientClip n (g (ω,z) u))) atTop
      (fun ω => d (ω,z)-m z+J.indicator (fun z => ambientPointDrift (drvW X) C σ (ω,z)) z) := by
  intro J ψ g m d hgm hgs hLost n
  filter_upwards [ambientCoeffEvent_ae_clip (P:=Q) (Q:=μ) hgm n] with z hclip
  by_cases hz : z∈J
  · have hslab (t : ℝ≥0) : @Measurable (ℝ × Ω) ℝ ((borel ℝ).prod (F t)) _ (fun p => g (p.2,z) (min p.1 (t:ℝ))) := by
      letI : MeasurableSpace Ω := F t
      exact (hgs t).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
    have hjoint : Measurable (fun p : Ω × ℝ => g (p.1,z) p.2) :=
      hgm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have h := ambient_point_comparison (P:=P) (Q:=Q) (ν:=Q.restrict (ambientCoeffEvent μ g n)) (F:=F)
      (X:=X) (Y:=Y) (σ:=σ) (β:=β) (M:=M) (B:=B) (G:=G) (D:=D) (I:=I) (C:=C) (s:=s) (a:=a)
      (q:=q) (w:=w) (v:=v) hQP Measure.restrict_le_self hF ha ham hs hInv hInv' hs0 hsc hac hsm hSb
      hT hSN hU hσ hM hMc hG hGc hGB hDm hDc hcross hIe hsi hKₘ hL hε hKc hMK hDK hDpos
      hMβ hCm hCc hCK hE hE' hF' hq hβc hBc hW hV hWc hVc hFc p hφ d₀ hclock hYp
      hτ hη hτm hηm hτζ hηζ hτle hηle hτlim hηlim hz.1 hz.2 (a₀:=a₀) (Lclip:=n) (Nat.cast_nonneg n)
      hslab hjoint hclip (hLost z hz)
    exact h.congr_right (ae_of_all _ fun ω => by simp only [m,d,indicator_of_mem hz]; rfl)
  · have hg0 : ∀ ω u, g (ω,z) u=0 := fun ω u => by simp [g,ambientDiscrepancy,hz]
    have hsum0 : predSum (stoppedProcess M (stopE σ)) (fun ω u => ambientClip (n:ℝ) (g (ω,z) u))=
        (fun _ : ℕ => fun _ : Ω => (0:ℝ)) := by
      funext k ω
      simp [predSum,elemSum,coef,N2_2Avg.avgB,hg0,ambientClip_zero (Nat.cast_nonneg n)]
    rw [hsum0]
    have he : (fun ω => d (ω,z)-m z+J.indicator (fun z => ambientPointDrift (drvW X) C σ (ω,z)) z)=fun _ => 0 := by
      funext ω
      simp [d,m,ambientPointTarget,hz]
    rw [he]
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const) (ae_of_all _ fun _ => tendsto_const_nhds)

end IGBlueprint.Lib.N4_1
