import IGBlueprint.Lib.PrintedWall
import IGBlueprint.Lib.PrintedR4A
import IGBlueprint.S29BanksData
import IGBlueprint.Lib.PrintedRayPassive
import IGBlueprint.Lib.PrintedRayBanks
import IGBlueprint.Lib.PrintedAfterLandingArc
import IGBlueprint.Lib.PrintedAfterLandingLaw
import IGBlueprint.Lib.N30_1RayPrefix
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N23_1Final
import IGBlueprint.Lib.IGBWallAB
import IGBlueprint.Lib.ArcRayAll
import IGBlueprint.Lib.N29_6FinStop

/-!
# From a ray sampled in the half plane to one plane ray

`ray_arc_match_of` reduces the statement about a sampled stopped ray to `RayArcCoreStmt`, which speaks of a single
plane ray up to a finite time and has no probability in it.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.AfterLanding

/-- The statement about one ray. -/
def RayArcCoreStmt : Prop :=
  ∀ (k α β : ℝ), flowing k → -chi k < α → ∀ (e : PlaneRay) (Tm : ℝ), e.geometricTo Tm → e.canonicalTo Tm →
    (∀ t ≤ Tm, (e.absolute t).hasBanks (Seed.flow k α β) t) →
    ∀ (s r : ℝ), s < r → r ≤ Tm → InjOn e.η (Icc s r) → (∀ t ≤ r, e.η t ≠ 0) →
    ∀ (E : PlaneRay) (T' : ℝ), E.canonicalTo T' → E.hasBanks (Seed.flow k 0 0) T' →
      E.prefixTo T' = Lib.N28_2Fin.arc (fun m => e.η m + -(e.η s)) s r →
    ∃ n : ℤ, ∀ (z0 : ℂ) (f G : ℂ → ℂ) (R : ℝ), 0 < R →
      ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
      DifferentiableOn ℂ f (halfDisk R) → (∀ w ∈ halfDisk R, f w - z0 ∉ e.trace r) →
      ContinuousOn G (closure (halfDisk R)) → (∀ w ∈ closure (halfDisk R), Complex.exp (G w) = f w - z0) →
      (∀ y ∈ Ioo (-R) R, ∃ t ∈ Ioo s r, G y = e.tipLog t) →
      ∀ q : ℚ, s < q → (q : ℝ) < r → e.freshTip q → ∀ ρ ∈ Ioo 0 R,
        (∀ y ∈ Ioo (-ρ) ρ, ∃ t ∈ Ioo s (q : ℝ), G y = e.tipLog t) →
        let D : ℂ → ℝ := fun w => (e.absolute q).mean (.flow k α β) q (f w - z0)
          - (E.mean (Seed.flow k 0 0) T' (f w - (e.η s + z0)) + α * (G w).im + β * (G w).re + n * period k)
        Harmonic (halfDisk ρ) D ∧ ∀ x ∈ Ioo (-ρ) ρ, Tendsto D (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0)

/-- Before the exit of an earlier level, stopping the ray of that level or of a later one is the same. -/
theorem absolute_level {V : Window} {γ : Ray} (w : Lib.N25_6Fin.Walks V γ) {i n : ℕ} (hin : i ≤ n) {t : ℝ}
    (ht : t ≤ Ray.endTime V γ i) : (γ i).absolute t = (γ n).absolute t := by
  induction n, hin using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    refine ih.trans ?_
    have htn : t ≤ Ray.endTime V γ n := ht.trans (w.past hn).1
    set τ := (γ (n+1)).exitTime (exhauster V n) with hτdef
    have he : (γ (n+1)).absolute τ = γ n := (w.cons n).2
    have hτ : Ray.endTime V γ n ≤ τ := by
      by_contra! hlt
      have h1 := (w.cons n).1.2.1 τ hlt
      have h2 : ∀ u, (γ n).η u = (γ (n+1)).η (min τ u) := fun u =>
        (congrArg (fun a : PlaneRay => a.η u) he).symm
      apply (w.cons n).1.1
      change (γ n).η (Ray.endTime V γ n) ∈ _
      rw [h2, min_eq_left hlt.le, ← min_self τ, ← h2]
      exact h1
    have htτ : t ≤ τ := htn.trans hτ
    have hmin : ∀ x, min τ (min t x) = min t x := fun x => min_eq_right ((min_le_left _ _).trans htτ)
    rw [← he]
    show (⟨_, _, _⟩ : PlaneRay) = ⟨_, _, _⟩
    congr 1 <;> funext x <;> exact congrArg _ (hmin x)

theorem ray_arc_match_of (hC : RayArcCoreStmt) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (k α β θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α) (b : Steps) (hb : b.valid) (h : Ω → HField)
    (γ : Ω → Ray)
    (hγ : RaySample (Background.proper hWin (mirrorMean b α β z)) (.flow k α β) P z θ h γ)
    (T : Ω → ℝ) (hT : Ray.individual (around hWin z) P γ T) :
    ∀ᵐ ω ∂P,
      let V := around hWin z
      let A := Passage.fromRay hWin z (γ ω) (.flow k α β) θ 0
      let S := points hWin \ closure (Ray.front hWin z (γ ω) (T ω)).finiteTrace
      ∀ s r : ℝ, s < r → r ≤ T ω → InjOn A.pos (Icc s r) →
        ∀ (E : PlaneRay) (T' : ℝ), E.canonicalTo T' → E.hasBanks (Seed.flow k 0 0) T' →
          E.prefixTo T' = (A.piece s r).map (translate (-A.pos s)) →
        ∃ n : ℤ, ∀ (f G : ℂ → ℂ) (R : ℝ), 0 < R →
          ContinuousOn f (closure (halfDisk R)) → InjOn f (closure (halfDisk R)) →
          DifferentiableOn ℂ f (halfDisk R) → MapsTo f (halfDisk R) S →
          ContinuousOn G (closure (halfDisk R)) → (∀ w ∈ closure (halfDisk R), Complex.exp (G w) = f w - z) →
          (∀ y ∈ Ioo (-R) R, ∃ t ∈ Ioo s r, G y = Ray.logPath V (γ ω) t) →
          ∀ q : ℚ, s < q → (q : ℝ) < r → (Ray.atClock V (γ ω) q).freshTip q → ∀ ρ ∈ Ioo 0 R,
            (∀ y ∈ Ioo (-ρ) ρ, ∃ t ∈ Ioo s (q : ℝ), G y = Ray.logPath V (γ ω) t) →
            let D : ℂ → ℝ := fun w => (Ray.atClock V (γ ω) q).mean (.flow k α β) q (f w - z)
              - (E.mean (Seed.flow k 0 0) T' (f w - A.pos s) + α * (G w).im + β * (G w).re
                  + n * period k)
            Harmonic (halfDisk ρ) D ∧ ∀ x ∈ Ioo (-ρ) ρ, Tendsto D (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 0) := by
  have hz : z ∈ points hWin := hγ.1
  obtain ⟨hp, hq, -, -⟩ := AfterLaw.seed_facts k α β hk hα
  have hmm : Harmonic (points hWin) (mirrorMean b α β z) := fun w hw =>
    ((Lib.N42_1WordField.steps_mean_spec hb).1 w hw).add (AfterLaw.mirrorPart_harmonic α β hz w hw)
  have hfits : (Background.proper hWin (mirrorMean b α β z)).fits (.flow k α β) :=
    ⟨Or.inl ⟨⟨⟨z, hz⟩, LQGMetric.zbAdmissible_of_subset_H subset_rfl⟩, Lib.N25_6Fin.hWin_ne_top, hmm, rfl⟩,
      InteractingSLE.convex_H.isConnected ⟨z, hz⟩, fun e => absurd e Lib.N25_6Fin.hWin_ne_top⟩
  have hfine : ∀ᵐ ω ∂P, Lib.N28_2Fin.Fine (around hWin z) (γ ω) :=
    Lib.N28_2Fin.ae_fine Lib.N22_1Fin.n22_1_of Lib.N23_1Fin.n23_1 hp hq hfits hγ
  have hpas : ∀ᵐ ω ∂P, ∀ n, (γ ω n).passiveTo (Ray.endTime (around hWin z) (γ ω) n) :=
    IGBlueprint.PrintedP5.ae_sample_passive hp hfits Lib.N25_6Fin.hWin_ne_top hγ
  have hbanks : ∀ᵐ ω ∂P, ∀ n, ∀ t ≤ Ray.endTime (around hWin z) (γ ω) n, (γ ω n).hasBanks (.flow k α β) t :=
    IGBlueprint.PrintedP5.ae_sample_banks hp hfits Lib.N25_6Fin.hWin_ne_top hγ
  filter_upwards [hfine, hpas, hT.2, hbanks] with ω hF hP hL hB
  intro V A S s r hsr hrT hinj E T' hE hEb hpre
  have w := hF.walks
  obtain ⟨n, hn⟩ := hL
  set e := γ ω n with hedef
  set Tm := Ray.endTime (around hWin z) (γ ω) n with hTm
  have hrTm : r ≤ Tm := hrT.trans hn
  have hg : e.geometricTo Tm := w.geo n
  have hcan : e.canonicalTo Tm := ⟨hg, hP n⟩
  have hbk : ∀ t ≤ Tm, (e.absolute t).hasBanks (.flow k α β) t := fun t ht =>
    (Lib.N22_1Fin.SamePast.absolute e t).hasBanks hg.1 (hg.2.2.1.mono (Iic_subset_Iic.2 ht)) le_rfl _ (hB n t ht)
  have hne : ∀ t ≤ r, e.η t ≠ 0 := fun t ht => ((hF.ord n).2.2 t (ht.trans hrTm)).1
  have hpos : ∀ t ≤ Tm, A.pos t = e.η t + z := by
    intro t ht
    have h0 : e.η t ≠ 0 := ((hF.ord n).2.2 t ht).1
    have h1 := w.read ht
    have halive : t ∈ Lib.N25_6Fin.Alive (around hWin z) (γ ω) := ⟨n, ht⟩
    have hp0 : Lib.N25_6Fin.posAt (around hWin z) (γ ω) t ≠ 0 := by rw [h1.2]; exact h0
    show Complex.exp (deck 0 (Ray.logPath (around hWin z) (γ ω) t)) + z = _
    rw [Lib.N29_1.exp_deck, w.exp_logPath halive hp0, h1.2]
  have hIcc : ∀ t ∈ Icc s r, t ≤ Tm := fun t ht => ht.2.trans hrTm
  have hinj' : InjOn e.η (Icc s r) := by
    intro x hx y hy hxy
    exact hinj hx hy (by rw [hpos x (hIcc x hx), hpos y (hIcc y hy), hxy])
  have hs : s ∈ Icc s r := left_mem_Icc.2 hsr.le
  have hpre' : E.prefixTo T' = Lib.N28_2Fin.arc (fun m => e.η m + -(e.η s)) s r := by
    have hmem : ∀ u ∈ unitInterval, s + (r - s) * u ∈ Icc s r := fun u hu =>
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    have hAc : ContinuousOn A.pos (Icc s r) := by
      refine ContinuousOn.congr (f := fun t => e.η t + z) ?_ fun t ht => hpos t (hIcc t ht)
      exact ((w.continuous_η n).add continuous_const).continuousOn
    have hc : ContinuousOn (fun u => pt (A.pos (s + (r - s) * u))) unitInterval :=
      (OnePoint.continuous_coe.comp_continuousOn (hAc.comp (by fun_prop) hmem) :)
    refine hpre.trans ?_
    show (Curve.ofFun fun u => pt (A.pos (s + (r - s) * u))).map (translate (-A.pos s)) = _
    rw [Lib.N4_1.map_ofFun_closed isCompact_univ
      (Lib.N30_2Trace.continuous_translate _).continuousOn hc (mapsTo_univ _ _)]
    refine Lib.N1_2.ofFun_congr fun u hu => ?_
    show pt (A.pos (s + (r - s) * u) + -A.pos s) = pt (e.η (s + (r - s) * u) + -(e.η s))
    rw [hpos _ (hIcc _ (hmem u hu)), hpos s (hIcc s hs)]
    congr 1
    ring
  obtain ⟨m, hm⟩ := hC k α β hk hα e Tm hg hcan hbk s r hsr hrTm hinj' hne E T' hE hEb hpre'
  refine ⟨m, ?_⟩
  intro f G R hR f1 f2 f3 f4 g1 g2 g3 q q1 q2 hfr ρ hρ hGq
  have hqT : (q : ℝ) ≤ Tm := q2.le.trans hrTm
  have hat : Ray.atClock (around hWin z) (γ ω) q = e.absolute q := by
    have hlv : (q : ℝ) ≤ Ray.endTime (around hWin z) (γ ω) (sInf {n | (q : ℝ) ≤ Ray.endTime (around hWin z) (γ ω) n}) :=
      Lib.N30_1SelectedCut.selected_level_live ⟨n, hqT⟩
    exact absolute_level w (Nat.sInf_le hqT) hlv
  have hfr' : e.freshTip q := by
    rw [hat] at hfr
    refine Lib.N29_6Fin.freshTip_congr (e' := e.absolute q) (T := q) (fun u hu => ?_) le_rfl hfr
    show e.η (min q u) = e.η u
    rw [min_eq_right hu]
  have htip : ∀ t ≤ Tm, Ray.logPath (around hWin z) (γ ω) t = e.tipLog t := fun t ht => (w.read ht).1
  have hoff : ∀ v ∈ halfDisk R, f v - z ∉ e.trace r := by
    intro v hv
    have h1 := (f4 hv).2
    have hcont : Continuous ((Ray.atClock (around hWin z) (γ ω) (T ω)).η) := by
      set i := sInf {m | T ω ≤ Ray.endTime (around hWin z) (γ ω) m}
      exact (w.continuous_η i).comp (by fun_prop : Continuous fun x : ℝ => min (T ω) x)
    have hlim : Tendsto ((Ray.atClock (around hWin z) (γ ω) (T ω)).η) atBot (𝓝 0) := by
      set i := sInf {m | T ω ≤ Ray.endTime (around hWin z) (γ ω) m}
      refine (w.geo i).1.congr' ?_
      filter_upwards [eventually_le_atBot (T ω)] with x hx
      show (γ ω i).η x = (γ ω i).η (min (T ω) x)
      rw [min_eq_right hx]
    have htr := Lib.N25_1.finiteTrace_prefixTo_map_of_cont (s := T ω) hcont hlim z
    have hfront : f v ∉ insert z ((fun t => (Ray.atClock (around hWin z) (γ ω) (T ω)).η t + z) '' Iic (T ω)) := by
      intro hin
      exact h1 (subset_closure (htr.symm ▸ hin))
    have hTe : Ray.atClock (around hWin z) (γ ω) (T ω) = e.absolute (T ω) :=
      absolute_level w (Nat.sInf_le hn) (Lib.N30_1SelectedCut.selected_level_live ⟨n, hn⟩)
    intro hin
    rcases mem_insert_iff.1 hin with h0 | ⟨t, ht, hte⟩
    · exact hfront (mem_insert_iff.2 (Or.inl (sub_eq_zero.1 h0)))
    · refine hfront (mem_insert_iff.2 (Or.inr ⟨t, (mem_Iic.1 ht).trans hrT, ?_⟩))
      rw [hTe]
      show e.η (min (T ω) t) + z = f v
      rw [min_eq_right ((mem_Iic.1 ht).trans hrT), hte, sub_add_cancel]
  have hGe : ∀ y ∈ Ioo (-R) R, ∃ t ∈ Ioo s r, G y = e.tipLog t := by
    intro y hy
    obtain ⟨t, ht, hGt⟩ := g3 y hy
    exact ⟨t, ht, hGt.trans (htip t (ht.2.le.trans hrTm))⟩
  have hGqe : ∀ y ∈ Ioo (-ρ) ρ, ∃ t ∈ Ioo s (q : ℝ), G y = e.tipLog t := by
    intro y hy
    obtain ⟨t, ht, hGt⟩ := hGq y hy
    exact ⟨t, ht, hGt.trans (htip t (ht.2.le.trans hqT))⟩
  have key := hm z f G R hR f1 f2 f3 hoff g1 g2 hGe q q1 q2 hfr' ρ hρ hGqe
  rw [hat, hpos s (hIcc s hs)]
  exact key

end IGBlueprint.PrintedIV.AfterLanding
