import IGBlueprint.Lib.N27_3ReportPast
import IGBlueprint.Lib.N27_3TipFiber
import IGBlueprint.Lib.N27_3StartMobius
import IGBlueprint.Lib.N27_3ChartLifts

/-! The half plane chart of the launch domain read from the two reports: the two tips are
the values at `0` and `1` and the pole is the value at infinity. -/

namespace IGBlueprint.Lib.N27_3

open Set Filter Topology Metric MeasureTheory

variable {U : Window} (z : Fin 2 → ℂ) (c : CutCode)

/-- The final position of the reported tip. -/
noncomputable def tip (i : Fin 2) (r : Store U) : ℂ :=
  ((liminf (fun n : ℕ => (pastRun z c i r n).re) atTop : ℝ) : ℂ) +
    ((liminf (fun n : ℕ => (pastRun z c i r n).im) atTop : ℝ) : ℂ) * Complex.I

theorem measurable_tip (i : Fin 2) : Measurable (tip (U := U) z c i) := by
  have hm : ∀ n : ℕ, Measurable fun r : Store U => pastRun z c i r n :=
    fun n => measurable_pastRun z c i n
  have h1 : Measurable fun r : Store U =>
      liminf (fun n : ℕ => (pastRun z c i r n).re) atTop :=
    Measurable.liminf fun n => Complex.measurable_re.comp (hm n)
  have h2 : Measurable fun r : Store U =>
      liminf (fun n : ℕ => (pastRun z c i r n).im) atTop :=
    Measurable.liminf fun n => Complex.measurable_im.comp (hm n)
  exact (Complex.measurable_ofReal.comp h1).add
    ((Complex.measurable_ofReal.comp h2).mul_const _)

theorem tip_eq {i : Fin 2} {r : Store U} {N : ℕ}
    (hN : ∀ q : ℚ, pastRun z c i r q = pastRun z c i r (min (q : ℝ) N)) :
    tip z c i r = pastRun z c i r N := by
  have he : ∀ᶠ n : ℕ in atTop, pastRun z c i r n = pastRun z c i r N := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have h := hN (n : ℚ)
    rwa [Rat.cast_natCast, min_eq_right (Nat.cast_le.2 hn)] at h
  have h1 : liminf (fun n : ℕ => (pastRun z c i r n).re) atTop = (pastRun z c i r N).re :=
    (tendsto_const_nhds.congr' (he.mono fun n hn => by rw [hn])).liminf_eq
  have h2 : liminf (fun n : ℕ => (pastRun z c i r n).im) atTop = (pastRun z c i r N).im :=
    (tendsto_const_nhds.congr' (he.mono fun n hn => by rw [hn])).liminf_eq
  rw [tip, h1, h2, Complex.re_add_im]

variable (V : Window) (a : ℂ)

/-- The reports whose two tips are read by the chart. -/
def TipReports : Set (Store U) :=
  {r | GoodReport z c V a r ∧ ∀ i : Fin 2,
    tip z c i r ∈ points V ∧ tip z c i r ∉ past z c (1 - i) r ∧
      IsPreconnected (past z c i r \ {tip z c i r}) ∧
      tip z c i r ∈ closure (connectedComponentIn
        (points V \ (past z c 0 r ∪ past z c 1 r)) a)}

/-- The disk chart of the launch domain together with the measurable tip preimages. -/
theorem exists_reportStarts (hc : ChartCodes) (hV : ConformalDisk V) {ρ : ℝ}
    (hρ : 0 < ρ) (ha : ball a ρ ⊆ points V) :
    ∃ (F : Store U → ℂ → ℂ) (x : Fin 2 → Store U → ℂ),
      Measurable (fun p : Store U × ℂ => F p.1 p.2) ∧ (∀ i, Measurable (x i)) ∧
      (∀ r, DifferentiableOn ℂ (F r) D ∧ BijOn (F r) D (reportDomain z c V a ρ r)) ∧
      ∀ r ∈ TipReports z c V a,
        ContinuousOn (extendFrom D (F r)) (closedBall 0 1) ∧
        EqOn (extendFrom D (F r)) (F r) D ∧
        MapsTo (extendFrom D (F r)) (sphere 0 1) (frontier (reportDomain z c V a ρ r)) ∧
        extendFrom D (F r) '' closedBall 0 1 = closure (reportDomain z c V a ρ r) ∧
        x 0 r ≠ x 1 r ∧ ∀ i, x i r ∈ sphere (0 : ℂ) 1 ∧
          extendFrom D (F r) (x i r) = tip z c i r := by
  obtain ⟨F, G, hF, -, hFG⟩ := exists_reportChart z c hc hV hρ ha
  have haV : a ∈ points V := ha (mem_ball_self hρ)
  -- the facts on a tip report
  have key : ∀ r ∈ TipReports (U := U) z c V a,
      ContinuousOn (extendFrom D (F r)) (closedBall 0 1) ∧
        EqOn (extendFrom D (F r)) (F r) D ∧
        MapsTo (extendFrom D (F r)) (sphere 0 1) (frontier (reportDomain z c V a ρ r)) ∧
        extendFrom D (F r) '' closedBall 0 1 = closure (reportDomain z c V a ρ r) ∧
        (∀ i, ∃ x ∈ closedBall (0 : ℂ) 1, extendFrom D (F r) x = tip z c i r) ∧
        (∀ i, ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
          extendFrom D (F r) x = tip z c i r → extendFrom D (F r) y = tip z c i r →
            x = y) := by
    rintro r ⟨hg, ht⟩
    have hdom : reportDomain z c V a ρ r =
        connectedComponentIn (points V \ (past z c 0 r ∪ past z c 1 r)) a := if_pos hg
    obtain ⟨hg0, hg1, ha0, ha1⟩ := hg
    have hgi : ∀ i : Fin 2, GoodRun z c V i r := by
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
    have harm : ∀ i, Arm V (past z c i r) := fun i => goodRun_arm z c hV.1 (hgi i)
    have hloc : ∀ i, Lib.SphereRiemann.LocConn (past z c i r) := by
      intro i
      obtain ⟨hη, -, ⟨N, hN⟩, ht', -⟩ := hgi i
      rw [past_eq_image z c hη hN ht']
      have hf : Continuous (fun t => ((reported i r).2.2.2 (c i).2).η t + z (reported i r).1) :=
        hη.add continuous_const
      have hl : Tendsto (fun t => ((reported i r).2.2.2 (c i).2).η t + z (reported i r).1)
          atBot (𝓝 (z (reported i r).1)) := by
        simpa only [zero_add] using
          (tendsto_eta_atBot hη ht').add_const (z (reported i r).1)
      exact locConn_insert_Iic hf hl N
    have htip : ∀ i, tip z c i r ∈ past z c i r := by
      intro i
      obtain ⟨-, -, ⟨N, hN⟩, -⟩ := hgi i
      rw [tip_eq z c hN]
      exact subset_closure ⟨(N : ℚ), by simp⟩
    have haP : a ∈ points V \ (past z c 0 r ∪ past z c 1 r) :=
      ⟨haV, fun h => h.elim ha0 ha1⟩
    obtain ⟨hFd, hFb⟩ := hFG r
    have hFb' := hFb.1
    rw [hdom] at hFb' ⊢
    obtain ⟨heq, hcont, hfr, himg⟩ := chart_extension hV (harm 0) (harm 1) (hloc 0)
      (hloc 1) haP hFd hFb'
    refine ⟨hcont, heq, hfr, himg, fun i => ?_, fun i => ?_⟩
    · have h := (ht i).2.2.2
      rw [← himg] at h
      exact h
    · have h := ht i
      fin_cases i
      · exact tip_unique hV (harm 0) (harm 1) (hloc 0) (hloc 1) haP hFd hFb' (htip 0)
          h.1 h.2.1 h.2.2.1
      · have he : past z c 0 r ∪ past z c 1 r = past z c 1 r ∪ past z c 0 r :=
          union_comm _ _
        rw [he] at haP hFb'
        exact tip_unique hV (harm 1) (harm 0) (hloc 1) (hloc 0) haP hFd hFb' (htip 1)
          h.1 h.2.1 h.2.2.1
  have hsel : ∀ i : Fin 2, ∃ x : Store U → ℂ, Measurable x ∧
      ∀ r ∈ TipReports (U := U) z c V a,
        x r ∈ closedBall (0 : ℂ) 1 ∧ extendFrom D (F r) (x r) = tip z c i r := by
    intro i
    refine exists_measurable_preimage (F := F) (ψ := fun r => extendFrom D (F r))
      (p := tip z c i) (fun w => hF.comp (measurable_id.prodMk measurable_const))
      (measurable_tip z c i) (fun r hr => (key r hr).2.1) (fun r hr => (key r hr).1)
      (fun r hr => (key r hr).2.2.2.2.1 i) (fun r hr => (key r hr).2.2.2.2.2 i)
  choose x hxm hx using hsel
  refine ⟨F, x, hF, hxm, fun r => ⟨(hFG r).1, (hFG r).2.1⟩, fun r hr => ?_⟩
  obtain ⟨hcont, heq, hfr, himg, -, -⟩ := key r hr
  have hsph : ∀ i, x i r ∈ sphere (0 : ℂ) 1 := by
    intro i
    obtain ⟨hmem, hv⟩ := hx i r hr
    rcases (mem_closedBall_zero_iff.1 hmem).lt_or_eq with h | h
    · exfalso
      have hD : x i r ∈ D := mem_ball_zero_iff.2 h
      have h1 := (hFG r).2.1.mapsTo hD
      rw [← heq hD, hv] at h1
      have hg := hr.1
      rw [reportDomain, if_pos hg] at h1
      have h2 := (connectedComponentIn_subset _ _ h1).2
      have htip : tip z c i r ∈ past z c i r := by
        have hgi : GoodRun z c V i r := by
          fin_cases i
          · exact hg.1
          · exact hg.2.1
        obtain ⟨-, -, ⟨N, hN⟩, -⟩ := hgi
        rw [tip_eq z c hN]
        exact subset_closure ⟨(N : ℚ), by simp⟩
      apply h2
      fin_cases i
      · exact Or.inl htip
      · exact Or.inr htip
    · exact mem_sphere_zero_iff_norm.2 h
  refine ⟨hcont, heq, hfr, himg, fun h => ?_, fun i => ⟨hsph i, (hx i r hr).2⟩⟩
  have h01 : tip z c 0 r = tip z c 1 r := by
    rw [← (hx 0 r hr).2, ← (hx 1 r hr).2, h]
  have htip1 : tip z c 1 r ∈ past z c 1 r := by
    obtain ⟨-, -, ⟨N, hN⟩, -⟩ := hr.1.2.1
    rw [tip_eq z c hN]
    exact subset_closure ⟨(N : ℚ), by simp⟩
  have h0 := (hr.2 0).2.1
  rw [h01] at h0
  exact h0 htip1

/-- The half plane chart and its angle lifts for one order of the starts and one pole. -/
theorem exists_halfChart (F : Store U → ℂ → ℂ) (x y : Store U → ℂ)
    (hF : Measurable fun p : Store U × ℂ => F p.1 p.2) (hx : Measurable x)
    (hy : Measurable y) {pole : ℂ} (hp : ‖pole‖ = 1) (ρ : ℝ)
    (hFa : ∀ r, DifferentiableOn ℂ (F r) D ∧ BijOn (F r) D (reportDomain z c V a ρ r))
    (hV : ConformalDisk V) (hρ : 0 < ρ) (ha : ball a ρ ⊆ points V) :
    ∃ (m : Store U × ℂ → ℂ) (arg : Store U × ℂ → ℝ) (turn : Store U × ℂ × ℂ → ℝ),
      Measurable m ∧ Measurable arg ∧ Measurable turn ∧
      (∀ r w, m (r, w) = F r (startMob pole (startTau (x r) (y r) pole) w)) ∧
      ∀ r, DifferentiableOn ℂ (fun w => m (r, w)) H ∧
        BijOn (fun w => m (r, w)) H (reportDomain z c V a ρ r) ∧
        Lift H (fun w => m (r, w)) (fun w => arg (r, w)) ∧
        PairLift H (fun w => m (r, w)) (fun w w' => turn (r, w, w')) ∧
        ∀ w ∈ H, Tendsto (fun w' => turn (r, w, w')) (𝓝[≠] w) (𝓝 (arg (r, w))) := by
  obtain ⟨m, hm⟩ : ∃ m : Store U × ℂ → ℂ, ∀ p,
      m p = F p.1 (startMob pole (startTau (x p.1) (y p.1) pole) p.2) := ⟨_, fun _ => rfl⟩
  have hτ : Measurable fun p : Store U × ℂ => startTau (x p.1) (y p.1) pole :=
    (measurable_startTau hx hy pole).comp measurable_fst
  have h2 : Measurable fun p : Store U × ℂ =>
      startMob pole (startTau (x p.1) (y p.1) pole) p.2 := by
    unfold startMob
    exact (measurable_const.mul (measurable_snd.sub hτ)).div
      (measurable_snd.sub (Complex.continuous_conj.measurable.comp hτ))
  have hmm : Measurable m := by
    rw [funext hm]
    exact Measurable.comp (g := fun q : Store U × ℂ => F q.1 q.2) hF (measurable_fst.prodMk h2)
  obtain ⟨arg, turn, hargm, hturnm, hl⟩ := exists_chart_lifts (F := fun r w => m (r, w)) hmm
  refine ⟨m, arg, turn, hmm, hargm, hturnm, fun r w => hm (r, w), fun r => ?_⟩
  have hb := bijOn_startMob hp (startTau_im_pos (x r) (y r) pole)
  have he : (fun w => m (r, w)) = F r ∘ startMob pole (startTau (x r) (y r) pole) :=
    funext fun w => hm (r, w)
  have hd : DifferentiableOn ℂ (fun w => m (r, w)) H := by
    rw [he]
    exact (hFa r).1.comp (differentiableOn_startMob (startTau_im_pos _ _ _)) hb.mapsTo
  have hbij : BijOn (fun w => m (r, w)) H (reportDomain z c V a ρ r) := by
    rw [he]
    exact (hFa r).2.comp hb
  obtain ⟨h1, h2, h3⟩ := hl r hd hbij.injOn
  exact ⟨hd, hbij, h1, h2, h3⟩

end IGBlueprint.Lib.N27_3
