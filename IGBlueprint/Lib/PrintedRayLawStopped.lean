import IGBlueprint.Lib.PrintedWall
import IGBlueprint.Lib.PrintedR4A
import IGBlueprint.Lib.IGBWallAB
import IGBlueprint.Lib.PrintedAfterLandingLaw
import IGBlueprint.Lib.PrintedAfterLandingArc
import IGBlueprint.Lib.PrintedAfterLandingMatch
import IGBlueprint.Lib.ArcRayAll
import IGBlueprint.Lib.N23_1Final
import IGBlueprint.Lib.N7_3ActiveStep
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N22_1FinMeas
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.N27_3_LandingAC
import IGBlueprint.Lib.N27_6FinFbA
import IGBlueprint.Lib.N4_5ZR

/-!
# IG IV (arXiv 1302.4738): the line of `h_{αβ}` from the singularity itself

For the line from the singularity `z` in the half plane: the rule at its landing on the real line, and the law of the
field given the line up to a stopping time.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.AfterLanding

/-! ## The lines of `h_{αβ}` at the landing

The field is the regular one, with the mean `mirrorMean`, so that the full field has the data of `b`. -/

theorem mirror_proper {k : ℝ} {z : ℂ} (θ α β : ℝ) {b : Steps} (hb : b.valid) (hz : z ∈ points hWin) :
    properData (around hWin z) (fun w => mirrorMean b α β z (w + z) + θ * chi k) := by
  have hG : Greenian hWin := ⟨⟨z, hz⟩, LQGMetric.zbAdmissible_of_subset_H subset_rfl⟩
  have htop : hWin ≠ ⊤ := by
    intro h
    have h0 : (0 : ℂ) ∈ points hWin := by rw [h]; trivial
    change 0 < (0 : ℂ).im at h0
    simp at h0
  have hc : IsConnected (points hWin) := InteractingSLE.convex_H.isConnected ⟨z, hz⟩
  have hm : Harmonic (points hWin) (mirrorMean b α β z) := by
    intro w hw
    have hw' : 0 < w.im := hw
    have hz' : 0 < z.im := hz
    have hs : w - conj z ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt ?_))
      simp only [Complex.sub_im, Complex.conj_im]
      linarith
    have ha : AnalyticAt ℂ (fun u => Complex.log (u - conj z)) w :=
      (analyticAt_id.sub analyticAt_const).clog hs
    have h1 : InnerProductSpace.HarmonicAt b.mean w :=
      (Lib.N42_1WordField.steps_mean_spec hb).1 w hw
    have h2 := (ha.harmonicAt_im.const_smul (c := -α)).add (ha.harmonicAt_re.const_smul (c := β))
    have e : mirrorMean b α β z = b.mean + ((-α) • (fun u => (Complex.log (u - conj z)).im)
        + β • fun u => (Complex.log (u - conj z)).re) := by
      funext u
      simp [mirrorMean, mirrorPart, Complex.log_im, Complex.log_re]
    rw [e]
    exact h1.add h2
  exact Lib.N30_2Around.properData_around (θ * chi k) hG htop hc hm hz

/-- **Stop or bounce, for `h_{αβ}`.** -/
theorem wall_rule_interior_ab {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k α β θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin (mirrorMean b α β z)) (.flow k α β) P z θ h γ)
    (y r : ℝ) (hr : 0 < r) (hrz : r ≤ z.im) (hy : Disjoint (Ioo (y - r) (y + r)) (b.changes : Set ℝ)) :
    let V := around hWin z
    let m : ℂ → ℝ := fun w => mirrorMean b α β z (w + z) + θ * chi k
    (flatCollar k θ b z y r).good (.flow k α β) V m ∧
    Conditional P γ (fun ω => moveField V z (θ * chi k) (h ω))
      ((flatCollar k θ b z y r).landingRule (.flow k α β)) := by
  exact IGBlueprint.PrintedIV.WallAB.wall_rule_interior_ab P k α β θ z hk hα b hb h γ hγ y r hr hrz hy

/-- **The range of the gap at a landing, for `h_{αβ}`.** `Λ` is the limit of the argument of the line seen from `z`,
on the branch which the line carries; it differs from `arg (y - z)` by a multiple of `2 π`. The value on the wall
is `b y - α (Λ - arg (y - z))`. -/
theorem wall_range_interior_ab {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k α β θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin (mirrorMean b α β z)) (.flow k α β) P z θ h γ) :
    ∀ᵐ ω ∂P, ∀ y : ℝ, y ∉ b.changes → Ray.lands hWin z (γ ω) (realPt y) →
      let A := Passage.fromRay hWin z (γ ω) (.flow k α β) θ 0
      ∃ Λ : ℝ, Tendsto (fun t => (Ray.logPath (around hWin z) (γ ω) t).im) (late A.I) (𝓝 Λ) ∧
        ∀ e : Side,
          let w := b.value y - α * (Λ - ((y : ℂ) - z).arg)
          (∃ d, A.wallGap k y w e d) ∧
            ∀ d, A.wallGap k y w e d → e.sign * d ∈ Ioo (-π * chi k) (2 * lam k - π * chi k) := by
  exact IGBlueprint.PrintedIV.WallAB.wall_range_interior_ab P k α β θ z hk hα b hb h γ hγ

/-! ## The line from the singularity itself, at its stopping times -/

/-- Across the arc of the line over the times `[s, r]`, `M` minus the values of the ray `E` and the two singular
terms is odd. `G` is the logarithm of `w - z` which the line carries. -/
def bankArc (z₀ : ℂ) (p : Seed) (A : Passage) (lg : ℝ → ℂ) (s r : ℝ) (E : PlaneRay) (T d : ℝ) (V : Set ℂ)
    (M : HField) : Prop :=
  ∀ (f G : ℂ → ℂ) (R : ℝ), 0 < R →
    ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
    DifferentiableOn ℂ f (halfDisk R) → MapsTo f (halfDisk R) V →
    ContinuousOn G (closure (halfDisk R)) →
    (∀ w ∈ closure (halfDisk R), Complex.exp (G w) = f w - z₀) →
    (∀ y ∈ Ioo (-R) R, ∃ t ∈ Ioo s r, G y = lg t) →
    ∀ ρ ∈ Ioo 0 R, oddAcross ρ (fun w => hvalue M (f w) -
      (E.mean (Seed.flow p.q 0 0) T (f w - A.pos s) + p.A * (G w).im + p.b * (G w).re + d))

/-- **The field given the line from `z` up to a stopping time of the line.** The mean is harmonic off the line so
far; on the real line it has the data of the regular field; on every simple arc of the line it has the flow line
values with the two singular terms. -/
theorem ray_law_stopped {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k α β θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin (mirrorMean b α β z)) (.flow k α β) P z θ h γ)
    (T : Ω → ℝ) (hT : Ray.individual (around hWin z) P γ T) :
    let K : Ω → Set ℂ := fun ω => closure (Ray.front hWin z (γ ω) (T ω)).finiteTrace
    let rest : Ω → Set ℂ := fun ω => points hWin \ K ω
    ∃ M : Ω → HField,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧
      GreenGiven P (readSigma P (Ray.markedRecord (around hWin z) γ T)) h M rest ∧
      ∀ᵐ ω ∂P,
        (∀ y : ℝ, (y : ℂ) ∉ K ω → y ∉ b.changes →
          Tendsto (hvalue (M ω)) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y + mirrorPart α β z y))) ∧
        let A := Passage.fromRay hWin z (γ ω) (.flow k α β) θ 0
        ∀ s r : ℝ, s < r → r ≤ T ω → InjOn A.pos (Icc s r) →
          ∃ (E : PlaneRay) (T' : ℝ) (n : ℤ),
            E.canonicalTo T' ∧ E.hasBanks (Seed.flow k 0 0) T' ∧
            E.prefixTo T' = (A.piece s r).map (translate (-A.pos s)) ∧
            bankArc z (.flow k α β) A (Ray.logPath (around hWin z) (γ ω)) s r E T' (n * period k - θ * chi k)
              (rest ω) (M ω) := by
  intro K rest
  have hz : z ∈ points hWin := hγ.1
  obtain ⟨M, hH, hG, hlim, hB⟩ := AfterLaw.half_plane k α β θ z hk hα b hb h γ hγ
    (mirror_proper θ α β hb hγ.1) T hT
  refine ⟨M, hH, hG, ?_⟩
  have hfine : ∀ᵐ ω ∂P, Lib.N28_2Fin.Fine (around hWin z) (γ ω) := by
    obtain ⟨hp, hq, -, -⟩ := AfterLaw.seed_facts k α β hk hα
    have hmm : Harmonic (points hWin) (mirrorMean b α β z) := fun w hw =>
      ((Lib.N42_1WordField.steps_mean_spec hb).1 w hw).add (AfterLaw.mirrorPart_harmonic α β hz w hw)
    have hfits : (Background.proper hWin (mirrorMean b α β z)).fits (.flow k α β) :=
      ⟨Or.inl ⟨⟨⟨z, hz⟩, LQGMetric.zbAdmissible_of_subset_H subset_rfl⟩, Lib.N25_6Fin.hWin_ne_top, hmm, rfl⟩,
        InteractingSLE.convex_H.isConnected ⟨z, hz⟩, fun e => absurd e Lib.N25_6Fin.hWin_ne_top⟩
    exact Lib.N28_2Fin.ae_fine Lib.N22_1Fin.n22_1_of Lib.N23_1Fin.n23_1 hp hq hfits hγ
  filter_upwards [hlim, hB, hfine, hT.2, ray_arc_match P k α β θ z hk hα b hb h γ hγ T hT]
    with ω h1 h2 hF hL hM
  refine ⟨h1, ?_⟩
  intro A s r hsr hrT hinj
  have w := hF.walks
  have hr : Ray.live (around hWin z) (γ ω) r := by
    obtain ⟨n, hn⟩ := hL
    exact ⟨n, hrT.trans hn⟩
  have halive : ∀ t ∈ Icc s r, t ∈ Lib.N25_6Fin.Alive (around hWin z) (γ ω) := by
    intro t ht
    obtain ⟨n, hn⟩ := hr
    exact ⟨n, ht.2.trans hn⟩
  have hne : ∀ t ∈ Icc s r, Lib.N25_6Fin.posAt (around hWin z) (γ ω) t ≠ 0 := by
    intro t ht
    obtain ⟨n, hn⟩ := w.level (halive t ht)
    rw [(w.read hn.le).2]
    exact ((hF.ord n).2.2 t hn.le).1
  have hpos : ∀ t ∈ Icc s r, A.pos t = Lib.N25_6Fin.posAt (around hWin z) (γ ω) t + z := by
    intro t ht
    show Complex.exp (deck 0 (Ray.logPath (around hWin z) (γ ω) t)) + z = _
    rw [Lib.N29_1.exp_deck, w.exp_logPath (halive t ht) (hne t ht)]
  have hpinj : InjOn (Lib.N25_6Fin.posAt (around hWin z) (γ ω)) (Icc s r) := by
    intro x hx y hy e
    exact hinj hx hy (by rw [hpos x hx, hpos y hy, e])
  have hA : ∀ (a : OffRay) (s r : ℝ), s < r → ContinuousOn a.pos (Icc s r) → InjOn a.pos (Icc s r) →
      ∃ (E : PlaneRay) (T : ℝ), E.canonicalTo T ∧ E.hasBanks (Seed.flow k 0 0) T ∧
        E.prefixTo T = (a.piece s r).map (translate (-a.pos s)) := by
    intro a s r h3 h4 h5
    obtain ⟨E, T, e1, e2, e3⟩ := Lib.ArcRay.s6bLine a s r h3 h4 h5
    exact ⟨E, T, e1, e2 k hk.1, e3⟩
  obtain ⟨E, T', e1, e2, e3⟩ :=
    AfterArc.arc_ray (U := hWin) (k := k) (θ := θ) (α := α) (β := β) hF hsr hrT hL hinj hA
  obtain ⟨n, hn⟩ := hM s r hsr hrT hinj E T' e1 e2 e3
  refine ⟨E, T', n, e1, e2, e3, ?_⟩
  intro f G R hR f1 f2 f3 f4 g1 g2 g3
  have key := AfterArc.bank_odd hF hsr hr hpinj hne (z := z) hR f1 f2 f3 f4 g1 g2 g3 (hvalue (M ω))
    (fun v => E.mean (Seed.flow k 0 0) T' (f v - A.pos s) + α * (G v).im + β * (G v).re + n * period k
      - θ * chi k)
    (fun q v => (Ray.atClock (around hWin z) (γ ω) q).mean (.flow k α β) q (v - z) - θ * chi k)
    (fun q hq => h2 q (hq.trans hrT)) (by
      intro q q1 q2 hfr ρ hρ hGq
      have m := hn f G R hR f1 f2 f3 f4 g1 g2 g3 q q1 q2 hfr ρ hρ hGq
      dsimp only at m ⊢
      have e : (fun v => ((Ray.atClock (around hWin z) (γ ω) q).mean (.flow k α β) q (f v - z) - θ * chi k)
          - (E.mean (Seed.flow k 0 0) T' (f v - A.pos s) + α * (G v).im + β * (G v).re + n * period k
            - θ * chi k))
          = fun v => (Ray.atClock (around hWin z) (γ ω) q).mean (.flow k α β) q (f v - z)
            - (E.mean (Seed.flow k 0 0) T' (f v - A.pos s) + α * (G v).im + β * (G v).re + n * period k) := by
        funext v
        ring
      rw [e]
      exact m)
  have hpA : (Seed.flow k α β).A = α := by
    have h3 : fullTurn ≠ 0 := by
      unfold fullTurn
      positivity
    show (Seed.flow k α β).r / fullTurn - chi k = α
    rw [Lib.N28_3.flow_r k α β hk.1, mul_div_cancel_left₀ _ h3]
    ring
  have hpb : (Seed.flow k α β).b = β := rfl
  have hpq : (Seed.flow k α β).q = k := rfl
  intro ρ hρ
  refine Lib.N30_2Fin.oddAcross_congr (fun v _ => ?_) (key ρ hρ)
  simp only [hpA, hpb, hpq]
  ring

end IGBlueprint.PrintedIV.AfterLanding
