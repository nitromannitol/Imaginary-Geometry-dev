import IGBlueprint.Lib.PrintedP8bRule
import IGBlueprint.Lib.PrintedP4ConeBoundary
import IGBlueprint.Lib.PrintedP4CleanCone
import IGBlueprint.Lib.PrintedP4Domain
import IGBlueprint.Lib.N27_5Transfer

/-!
Theorem 1.7 of Imaginary Geometry IV (arXiv 1302.4738) in the field `h - α arg - β log`, for a line from a
point of the real line against a line from inside.

The line from the boundary is followed, on each stretch of times off the real line and before the cut-off,
by a line from an interior point (`CoveredBeforeCut`), the interior rule `conic_off_rule_every` is applied
to that line and to the second line, and the rule is carried back along the change of clock.

Differences from the statement for two lines from interior points:
the integer `J`, which names the sheet of the argument of the boundary line, is chosen for each stretch;
the second line starts outside a countable set of points;
only common points at which the boundary line is off the real line and before the cut-off are covered.
`CoveredBeforeCut` is a hypothesis here.

Further limits against the printed theorem:
only the local rule at a common point is concluded: there is no count of crossings, and it is not concluded that
the lines do not cross back;
the clause on what comes after a crossing is read only at the time of the hit, as in `conic_off_rule_every`;
the second line starts neither at the singular point `z` nor on the real line;
it is the canonical line of the field (`offGraph`), not an arbitrary coupled sample;
two lines from the real line, and a line from the real line against the line from `z`, are not covered;
only the upper half plane, with boundary data given by `Steps`, is treated.

`η` and `ζ` are tied to the line only through `CoveredBeforeCut`: with `ζ = 0` the conclusion says nothing,
and the content comes when the theorem is applied to a singular line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N27_5 IGBlueprint.PrintedIV.Domain

/-- The rule at one common point passes to two other readings of the same two arcs. -/
private theorem meets_of_germs {k s r t w : ℝ} {a u b v : Passage} (g : Germ k a u s r)
    (h : Germ k b v t w) (hf : a.pairedAt b s t) (huv : u.pairedAt v r w)
    (hm : Domain.Meets k u v r w) : Domain.Meets k a b s t := by
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨h1, h2⟩ := hm.1 (g.sameIn h hs)
    exact ⟨g.symm.matchedIn h.symm h1, g.symm.matchedOut h.symm h2⟩
  · obtain ⟨⟨e0, d0, hs0⟩, hall, hcr⟩ := hm.2 fun hs' => hs (g.symm.sameIn h.symm hs')
    refine ⟨⟨e0, d0, g.symm.signed h.symm hf hs0⟩, fun e d hsg => ?_, fun e hx => ?_⟩
    · obtain ⟨hΔ, hrd, hlt, heq, hgt⟩ := hall e d (g.signed h huv hsg)
      refine ⟨hΔ, g.symm.raises h.symm hrd, ?_, ?_, ?_⟩
      · exact hlt.trans ⟨g.symm.crossesAt h.symm hf, g.crossesAt h huv⟩
      · exact heq.trans ⟨g.symm.matchedOut h.symm, g.matchedOut h⟩
      · exact hgt.trans (and_congr ⟨g.symm.onSide h.symm hf, g.onSide h huv⟩
          ⟨g.symm.noCommonNear h.symm, g.noCommonNear h⟩)
    · obtain ⟨d, hd1, hd2⟩ := hcr e (g.crossesAt h huv hx)
      exact ⟨d, g.symm.signed h.symm hf hd1, hd2⟩

/-- A continuous function on a connected set whose values are whole turns is constant. -/
private theorem turns_const {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g S) (hint : ∀ p ∈ S, ∃ n : ℤ, g p = n * fullTurn)
    {p p' : ℝ × ℝ} (hp : p ∈ S) (hp' : p' ∈ S) : g p = g p' := by
  have hft : (0 : ℝ) < fullTurn := by
    unfold fullTurn
    positivity
  have key : ∀ p ∈ S, ∀ p' ∈ S, ¬ g p < g p' := by
    intro p hp p' hp' hlt
    obtain ⟨n, hn⟩ := hint p hp
    obtain ⟨n', hn'⟩ := hint p' hp'
    rw [hn, hn'] at hlt
    have h1 : n < n' := by exact_mod_cast lt_of_mul_lt_mul_right hlt hft.le
    have h2 : (n : ℝ) + 1 ≤ n' := by exact_mod_cast h1
    have hv : ((n : ℝ) + 1 / 2) * fullTurn ∈ Icc (g p) (g p') := by
      rw [hn, hn']
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) hft.le,
        mul_le_mul_of_nonneg_right (by linarith) hft.le⟩
    obtain ⟨q, hq, e⟩ := hS.intermediate_value hp hp' hg hv
    obtain ⟨m, hm⟩ := hint q hq
    have h3 : (m : ℝ) = n + 1 / 2 := mul_right_cancel₀ hft.ne' (hm.symm.trans e)
    have h4 : (2 * m : ℝ) = 2 * n + 1 := by linarith
    have h5 : 2 * m = 2 * n + 1 := by exact_mod_cast h4
    omega
  exact le_antisymm (not_lt.1 (key p' hp' p hp)) (not_lt.1 (key p hp p' hp'))

private theorem secantDomain_Icc_preconnected (c d : ℝ) : IsPreconnected (secantDomain (Icc c d)) := by
  have e : secantDomain (Icc c d) = (Icc c d ×ˢ Icc c d) ∩ {p : ℝ × ℝ | p.1 - p.2 < 0} := by
    ext p
    simp only [secantDomain, mem_setOf_eq, mem_inter_iff, mem_prod, sub_neg, and_assoc]
  rw [e]
  refine (((convex_Icc c d).prod (convex_Icc c d)).inter ?_).isPreconnected
  exact convex_halfSpace_lt (f := fun p : ℝ × ℝ => p.1 - p.2)
    ⟨fun x y => by simp only [Prod.fst_add, Prod.snd_add]; ring,
      fun c x => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩ 0

/-- The law of the field moved to the singular point. -/
private theorem moved_law {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k α β : ℝ) (z : ℂ) (hz : 0 < z.im) (m : ℂ → ℝ) (hm : Harmonic (points hWin) m)
    (h : Ω → HField) (hlaw : HasLawOn P h (gffLaw hWin m)) :
    let p := Seed.flow k α β
    let V := around hWin z
    let moved : Background := .proper V (fun w => m (w + z))
    moved.fits p ∧ (0 : ℂ) ∈ points V ∧ HasLawOn P (fun x => moveField V z 0 (h x)) moved.law := by
  intro p V moved
  have hzH : z ∈ points hWin := hz
  have hbg : (Background.proper hWin m).valid :=
    .inl ⟨IGBlueprint.Lib.N6_4Fin.greenian_hWin, IGBlueprint.Lib.N25_6Fin.hWin_ne_top, hm, rfl⟩
  have hconn : IsConnected (points (Background.proper hWin m).U) :=
    (convex_halfSpace_im_gt 0).isConnected ⟨z, hzH⟩
  have hU := IGBlueprint.Lib.N25_1.properData_around hbg hconn
    IGBlueprint.Lib.N25_6Fin.hWin_ne_top hzH 0
  rw [show (fun w => (Background.proper hWin m).m (w + z) + 0) =
    (fun w => m (w + z)) from funext fun w => add_zero _] at hU
  have hfit : moved.fits p := ⟨.inl ⟨hU.1, hU.2.2.2.1, hU.2.2.2.2, rfl⟩, hU.2.1,
    fun h => absurd h hU.2.2.2.1⟩
  have hmaps : MapsTo (fun w : ℂ => w + z) (points V) (points hWin) := fun w hw =>
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.1 hw
  have h0 : (0 : ℂ) ∈ points V :=
    IGBlueprint.Lib.N25_6Fin.mem_around_hWin.2 (by rw [zero_add]; exact hz)
  refine ⟨hfit, h0, ?_⟩
  have hmeas : Measurable (moveField (U := hWin) V z 0) :=
    IGBlueprint.Lib.N25_1.measurable_moveField z 0 hmaps
  refine ⟨hmeas.comp_aemeasurable hlaw.1, ?_⟩
  have h1 : moved.law = gffLaw V (fun w => m (w + z)) := by
    unfold Background.law
    exact ite_eq_right hU.2.2.2.1
  have h2 : P.map (fun x => moveField V z 0 (h x))
      = (P.map h).map (moveField (U := hWin) V z 0) :=
    (AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hlaw.1).symm
  have h3 := IGBlueprint.Lib.N28_2Fin.moveField_law (U := hWin) (z := z) (c := 0)
    (m := m) IGBlueprint.Lib.N6_4Fin.greenian_hWin
    (fun x hx => (hm x hx).1.continuousAt.continuousWithinAt)
  refine (h2.trans ?_).trans h1.symm
  rw [hlaw.2]
  refine h3.trans ?_
  congr 1
  funext w
  exact add_zero _

/-- **The interaction rule of Theorem 1.7 for a line from a boundary point of `h - α arg - β log` against a
line from inside.** `L` is a continuous logarithm of the boundary line seen from `z`; `B₁` reads the
boundary line on a stretch `[s, t]` off the real line, `B₂` is the second line, and the rule holds at each
point inside the stretch which lies on the second line. -/
theorem theorem_1_7_cone_boundary_line {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k α β x θ : ℝ) (z : ℂ) (hk : flowing k) (hα : -chi k < α)
    (hz : 0 < z.im) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hlaw : HasLawOn P h (gffLaw hWin (mirrorMean b α β z)))
    (η : Ω → ℝ≥0 → ℂ) (ζ : Ω → ℝ≥0∞)
    (hcovered : CoveredBeforeCut k α β b x θ z P h η ζ) :
    ∃ S : Set ℂ, S.Countable ∧ ∀ (u' : ℂ) (θ' : ℝ),
      Complex.exp u' ∈ points (around hWin z) → Complex.exp u' ∉ S →
      let p := Seed.flow k α β
      let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
      ∀ᵐ ω ∂P, ∃ L : ℝ → ℂ,
        let G := offGraph moved p u' (θ' * chi k) (moveField (around hWin z) z 0 (h ω))
        let B₂ : Passage := { G.passage with offset := -(θ' * chi k) }
        ContinuousOn L {q | 0 ≤ q ∧ ENNReal.ofReal q < ζ ω} ∧
        L 0 = Complex.log ((x : ℂ) - z) ∧
        (∀ q : ℝ, 0 ≤ q → ENNReal.ofReal q < ζ ω → Complex.exp (L q) = η ω q.toNNReal - z) ∧
        (∀ q : ℝ, 0 < q → ENNReal.ofReal q < ζ ω → 0 < (η ω q.toNNReal).im →
          ∃ (s t : ℝ) (a : ℝ → ℝ → ℝ), 0 < s ∧ s < q ∧ q < t ∧ ENNReal.ofReal t < ζ ω ∧
            (∀ r ∈ Icc s t, 0 < (η ω r.toNNReal).im) ∧
            liftedSecants (Icc s t) (fun r => η ω r.toNNReal - z) a) ∧
        ∀ (s t : ℝ) (a : ℝ → ℝ → ℝ), 0 < s → s < t → ENNReal.ofReal t < ζ ω →
          (∀ r ∈ Icc s t, 0 < (η ω r.toNNReal).im) →
          liftedSecants (Icc s t) (fun r => η ω r.toNNReal - z) a →
          ∃ J : ℤ, ∀ m : ℤ,
            let B₁ : Passage := ⟨Icc s t, fun r => η ω r.toNNReal - z, a,
              -(θ * chi k) - m * (p.r - period p.q) + J * period p.q⟩
            ∀ q ∈ Ioo s t, ∀ t' : ℝ, 0 < t' → deck m (L q) = G.u t' →
              B₁.pairedAt B₂ q t' ∧ Domain.Meets k B₁ B₂ q t' := by
  have hgood := IGBlueprint.Lib.N28_3.flow_good k α β hk hα
  obtain ⟨hfit, h0, hlaw'⟩ := moved_law P k α β z hz _ (harmonic_mirrorMean hb α β hz) h hlaw
  obtain ⟨u, hu, hcov⟩ := hcovered
  refine ⟨range (fun i => Complex.exp (u i)), countable_range _, ?_⟩
  intro u' θ' hu' hS p moved
  have hpk : p.q < 4 := hk.2
  have hne : ∀ i, Complex.exp (u i) ≠ Complex.exp u' := fun i e => hS ⟨i, e⟩
  have hrule : ∀ᵐ ω ∂P, ∀ i, ∃ j : ℤ, ∀ m : ℤ,
      let F := offGraph moved p (u i) (θ * chi k) (moveField (around hWin z) z 0 (h ω))
      let G := offGraph moved p u' (θ' * chi k) (moveField (around hWin z) z 0 (h ω))
      let A : Passage := { F.passage with
        offset := -(θ * chi k) - m * (p.r - period p.q) + j * period p.q }
      let B : Passage := { G.passage with offset := -(θ' * chi k) }
      ∀ s t, 0 < s → 0 < t → deck m (F.u s) = G.u t →
        (A.sameIn B s t → A.matchedIn B p.q s t ∧ A.matchedOut B p.q s t) ∧
        (¬ A.sameIn B s t → A.rule B p.q s t) := by
    rw [ae_all_iff]
    intro i
    have key := conic_off_rule_every moved p (u i) u' (θ * chi k) (θ' * chi k) hgood hpk hfit h0
      (hu i) hu' (hne i)
    rw [← hlaw'.2] at key
    exact ae_of_ae_map hlaw'.1 key
  have hF : ∀ᵐ ω ∂P, ∀ i,
      let F := offGraph moved p (u i) (θ * chi k) (moveField (around hWin z) z 0 (h ω))
      Continuous F.u ∧ Arcs F.passage :=
    ae_all_iff.2 fun i => ae_offGraph_line moved p (u i) (θ * chi k) hgood hpk hfit (hu i)
      (fun ω => moveField (around hWin z) z 0 (h ω)) hlaw'
  have hG := ae_offGraph_line moved p u' (θ' * chi k) hgood hpk hfit hu'
    (fun ω => moveField (around hWin z) z 0 (h ω)) hlaw'
  filter_upwards [hrule, hF, hG, hcov] with ω hr hFω hGω hcω
  obtain ⟨L, hLc, hL0, hLexp, hLcov⟩ := hcω
  refine ⟨L, ?_⟩
  intro G B₂
  set Bpos : ℝ → ℂ := fun r => η ω r.toNNReal - z with hBpos
  -- before the cut-off the position is continuous
  have hBc : ∀ c d : ℝ, 0 ≤ c → ENNReal.ofReal d < ζ ω → ContinuousOn Bpos (Icc c d) := by
    intro c d hc hd
    have hsub : Icc c d ⊆ {q | 0 ≤ q ∧ ENNReal.ofReal q < ζ ω} := fun r hr =>
      ⟨hc.trans hr.1, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hr.2) hd⟩
    exact (Complex.continuous_exp.comp_continuousOn (hLc.mono hsub)).congr fun r hr =>
      (hLexp r (hsub hr).1 (hsub hr).2).symm
  -- the covering line of a stretch, and its windows
  have cover : ∀ s t : ℝ, 0 < s → s < t → ENNReal.ofReal t < ζ ω →
      (∀ r ∈ Icc s t, 0 < (η ω r.toNNReal).im) →
      ∃ (i : ℕ) (ψ : ℝ → ℝ), StrictMonoOn ψ (Icc s t) ∧ ContinuousOn ψ (Icc s t) ∧
        (∀ r ∈ Icc s t, 0 < ψ r) ∧
        (∀ r ∈ Icc s t, (offGraph moved p (u i) (θ * chi k)
          (moveField (around hWin z) z 0 (h ω))).u (ψ r) = L r) ∧
        (∀ r ∈ Icc s t, (offGraph moved p (u i) (θ * chi k)
          (moveField (around hWin z) z 0 (h ω))).passage.pos (ψ r) = Bpos r) ∧
        ∀ q ∈ Ioo s t, ∃ e d : ℝ, 0 < e ∧ 0 < d ∧ s < q - e ∧ q + e < t ∧
          let A := (offGraph moved p (u i) (θ * chi k)
            (moveField (around hWin z) z 0 (h ω))).passage
          MapsTo ψ (Icc (q - e) (q + e)) (Icc (ψ q - d) (ψ q + d)) ∧
          InjOn A.pos (Icc (ψ q - d) (ψ q + d)) ∧
          liftedSecants (Icc (ψ q - d) (ψ q + d)) A.pos A.arg := by
    intro s t hs hst ht him
    obtain ⟨i, ψ, hψm, hψc, hψ0, hψL⟩ := hLcov s t hs hst ht him
    have hpos : ∀ r ∈ Icc s t, 0 < ψ r := fun r hr =>
      lt_of_lt_of_le hψ0 (hψm.monotoneOn (left_mem_Icc.2 hst.le) hr hr.1)
    have hAB : ∀ r ∈ Icc s t, (offGraph moved p (u i) (θ * chi k)
        (moveField (around hWin z) z 0 (h ω))).passage.pos (ψ r) = Bpos r := by
      intro r hr
      show Complex.exp ((offGraph moved p (u i) (θ * chi k)
        (moveField (around hWin z) z 0 (h ω))).u (ψ r)) = Bpos r
      rw [hψL r hr]
      exact hLexp r (hs.le.trans hr.1) (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hr.2) ht)
    refine ⟨i, ψ, hψm, hψc, hpos, hψL, hAB, fun q hq => ?_⟩
    obtain ⟨d, hd, -, -, hinj, hls⟩ := (hFω i).2 (ψ q) (hpos q (Ioo_subset_Icc_self hq))
    have hca : ContinuousAt ψ q := hψc.continuousAt (Icc_mem_nhds hq.1 hq.2)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hca d hd
    have hm0 : 0 < min δ (min (q - s) (t - q)) :=
      lt_min hδ (lt_min (sub_pos.2 hq.1) (sub_pos.2 hq.2))
    have hm1 := min_le_left δ (min (q - s) (t - q))
    have hm2 := (min_le_right δ (min (q - s) (t - q))).trans (min_le_left _ _)
    have hm3 := (min_le_right δ (min (q - s) (t - q))).trans (min_le_right _ _)
    refine ⟨min δ (min (q - s) (t - q)) / 2, d, by linarith, hd, by linarith, by linarith,
      ?_, hinj, hls⟩
    intro y hy
    have hyq : dist y q < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h1 := hδ' hyq
    rw [Real.dist_eq, abs_lt] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  -- the argument of the covering line read in the clock of the boundary line
  have pull : ∀ (A : Passage) (ψ : ℝ → ℝ) (s t c d c' d' : ℝ), StrictMonoOn ψ (Icc s t) →
      ContinuousOn ψ (Icc s t) → (∀ r ∈ Icc s t, A.pos (ψ r) = Bpos r) →
      Icc c d ⊆ Icc s t → MapsTo ψ (Icc c d) (Icc c' d') →
      liftedSecants (Icc c' d') A.pos A.arg →
      liftedSecants (Icc c d) Bpos (fun x y => A.arg (ψ x) (ψ y)) := by
    intro A ψ s t c d c' d' hψm hψc hAB hsub hmaps hls
    have hmap : MapsTo (fun p : ℝ × ℝ => (ψ p.1, ψ p.2)) (secantDomain (Icc c d))
        (secantDomain (Icc c' d')) := fun p hp =>
      ⟨hmaps hp.1, hmaps hp.2.1, hψm (hsub hp.1) (hsub hp.2.1) hp.2.2⟩
    refine ⟨?_, fun p hp => ?_⟩
    · have hc : ContinuousOn (fun p : ℝ × ℝ => (ψ p.1, ψ p.2)) (secantDomain (Icc c d)) :=
        ((hψc.mono hsub).comp continuousOn_fst fun p hp => hp.1).prodMk
          ((hψc.mono hsub).comp continuousOn_snd fun p hp => hp.2.1)
      exact hls.1.comp hc hmap
    · have h1 := hls.2 _ (hmap hp)
      rwa [hAB _ (hsub hp.1), hAB _ (hsub hp.2.1)] at h1
  refine ⟨hLc, hL0, hLexp, ?_, ?_⟩
  · -- every time off the real line lies in a stretch with a lifted argument
    intro q hq hqζ hqim
    obtain ⟨T, hqT, hTζ⟩ := exists_between hqζ
    have hTtop : T ≠ ⊤ := ne_top_of_lt hTζ
    have hTc : ENNReal.ofReal T.toReal = T := ENNReal.ofReal_toReal hTtop
    have hqT' : q < T.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hTtop).2 hqT
      rwa [ENNReal.toReal_ofReal hq.le] at this
    have hc0 : ContinuousOn Bpos (Icc 0 T.toReal) := hBc 0 _ le_rfl (by rw [hTc]; exact hTζ)
    have hca : ContinuousAt Bpos q := hc0.continuousAt (Icc_mem_nhds hq hqT')
    have hbq : 0 < (Bpos q).im + z.im := by
      simpa [hBpos] using hqim
    have hev : ∀ᶠ r in 𝓝 q, 0 < (Bpos r).im + z.im ∧ r ∈ Ioo 0 T.toReal :=
      (((Complex.continuous_im.continuousAt.comp hca).add continuousAt_const).eventually
        (lt_mem_nhds hbq)).and (Ioo_mem_nhds hq hqT')
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hmem : ∀ r ∈ Icc (q - e / 2) (q + e / 2), 0 < (Bpos r).im + z.im ∧ r ∈ Ioo 0 T.toReal := by
      intro r hr
      refine hball ?_
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hs0 : 0 < q - e / 2 := (hmem _ (left_mem_Icc.2 (by linarith))).2.1
    have htT : q + e / 2 < T.toReal := (hmem _ (right_mem_Icc.2 (by linarith))).2.2
    have htζ : ENNReal.ofReal (q + e / 2) < ζ ω :=
      lt_of_le_of_lt ((ENNReal.ofReal_le_ofReal htT.le).trans_eq hTc) hTζ
    have him : ∀ r ∈ Icc (q - e / 2) (q + e / 2), 0 < (η ω r.toNNReal).im := by
      intro r hr
      simpa [hBpos] using (hmem r hr).1
    obtain ⟨i, ψ, hψm, hψc, -, -, hAB, hwin⟩ :=
      cover _ _ hs0 (by linarith) htζ him
    obtain ⟨e', d, he', -, h1, h2, hmaps, -, hls⟩ := hwin q ⟨by linarith, by linarith⟩
    refine ⟨q - e', q + e', _, by linarith, by linarith, by linarith,
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h2.le) htζ,
      fun r hr => him r ⟨h1.le.trans hr.1, hr.2.trans h2.le⟩,
      pull _ ψ _ _ _ _ _ _ hψm hψc hAB (Icc_subset_Icc h1.le h2.le) hmaps hls⟩
  · intro s t a hs hst ht him ha
    obtain ⟨i, ψ, hψm, hψc, hψpos, hψL, hAB, hwin⟩ := cover s t hs hst ht him
    obtain ⟨j, hj⟩ := hr i
    set F := offGraph moved p (u i) (θ * chi k) (moveField (around hWin z) z 0 (h ω)) with hFdef
    -- the two arguments differ by a whole number of turns, the same on the whole stretch
    set Q : ℝ → ℤ → Prop := fun q n => ∃ e : ℝ, 0 < e ∧ s < q - e ∧ q + e < t ∧
      ∀ x ∈ Icc (q - e) (q + e), ∀ y ∈ Icc (q - e) (q + e), x < y →
        F.passage.arg (ψ x) (ψ y) = a x y + n * fullTurn with hQ
    have hex : ∀ q ∈ Ioo s t, ∃ n, Q q n := by
      intro q hq
      obtain ⟨e, d, he, -, h1, h2, hmaps, -, hls⟩ := hwin q hq
      have hsub : Icc (q - e) (q + e) ⊆ Icc s t := Icc_subset_Icc h1.le h2.le
      have hp := pull _ ψ _ _ _ _ _ _ hψm hψc hAB hsub hmaps hls
      have hsd : secantDomain (Icc (q - e) (q + e)) ⊆ secantDomain (Icc s t) := fun p hp =>
        ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩
      set g : ℝ × ℝ → ℝ := fun p => F.passage.arg (ψ p.1) (ψ p.2) - a p.1 p.2 with hg
      have hgc : ContinuousOn g (secantDomain (Icc (q - e) (q + e))) := hp.1.sub (ha.1.mono hsd)
      have hint : ∀ p ∈ secantDomain (Icc (q - e) (q + e)), ∃ n : ℤ, g p = n * fullTurn := by
        intro p hpm
        obtain ⟨n, hn⟩ := argOf_sub (hp.2 p hpm) (ha.2 p (hsd hpm))
        have h' : F.passage.arg (ψ p.1) (ψ p.2) = a p.1 p.2 + n * fullTurn := hn
        refine ⟨n, ?_⟩
        show F.passage.arg (ψ p.1) (ψ p.2) - a p.1 p.2 = n * fullTurn
        linarith
      have hp0 : (q - e, q + e) ∈ secantDomain (Icc (q - e) (q + e)) :=
        ⟨left_mem_Icc.2 (by linarith), right_mem_Icc.2 (by linarith), by
          show q - e < q + e
          linarith⟩
      obtain ⟨n, hn⟩ := hint _ hp0
      refine ⟨n, e, he, h1, h2, fun x hx y hy hxy => ?_⟩
      have := turns_const (secantDomain_Icc_preconnected _ _) hgc hint
        (p := (x, y)) ⟨hx, hy, hxy⟩ hp0
      rw [hn] at this
      simp only [hg] at this
      linarith
    have huniq : ∀ q n q' n', Q q n → Q q' n' → ∀ e : ℝ, 0 < e →
        (∀ x ∈ Icc (q - e) (q + e), ∀ y ∈ Icc (q - e) (q + e), x < y →
          F.passage.arg (ψ x) (ψ y) = a x y + n * fullTurn) → q' ∈ Ioo (q - e) (q + e) →
        n = n' := by
      intro q n q' n' _ h' e _ heq hq'
      obtain ⟨e', he', -, -, heq'⟩ := h'
      have hy : q' < min (q' + e') (q + e) := lt_min (by linarith) hq'.2
      have m1 := min_le_left (q' + e') (q + e)
      have m2 := min_le_right (q' + e') (q + e)
      have E1 := heq q' ⟨hq'.1.le, hq'.2.le⟩ (min (q' + e') (q + e))
        ⟨by linarith [hq'.1], m2⟩ hy
      have E2 := heq' q' ⟨by linarith, by linarith⟩ (min (q' + e') (q + e))
        ⟨by linarith, m1⟩ hy
      have hft : fullTurn ≠ 0 := by
        unfold fullTurn
        positivity
      have : (n : ℝ) = n' := mul_right_cancel₀ hft (by linarith)
      exact_mod_cast this
    set N : ℝ → ℤ := fun q => Classical.epsilon (Q q) with hN
    have hNQ : ∀ q ∈ Ioo s t, Q q (N q) := fun q hq => Classical.epsilon_spec (hex q hq)
    have hNc : ContinuousOn N (Ioo s t) := by
      intro q hq
      obtain ⟨e, he, h1, h2, heq⟩ := hNQ q hq
      have hev : ∀ᶠ q' in 𝓝[Ioo s t] q, N q' = N q := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (show q - e < q by linarith)
            (show q < q + e by linarith))] with q' hq' hq''
        exact (huniq q (N q) q' (N q') (hNQ q hq) (hNQ q' hq') e he heq hq'').symm
      exact (continuousWithinAt_const (b := N q)).congr_of_eventuallyEq hev rfl
    have hmid : (s + t) / 2 ∈ Ioo s t := ⟨by linarith, by linarith⟩
    refine ⟨j + N ((s + t) / 2), fun m => ?_⟩
    intro B₁ q hq t' ht' hdeck
    have hn : N q = N ((s + t) / 2) := isPreconnected_Ioo.constant hNc hq hmid
    obtain ⟨e₁, he₁, -, -, heq⟩ := hNQ q hq
    obtain ⟨e₂, d, he₂, -, h1, h2, hmaps, hinj, -⟩ := hwin q hq
    set e := min e₁ e₂ with he
    have he0 : 0 < e := lt_min he₁ he₂
    have hee1 : e ≤ e₁ := min_le_left _ _
    have hee2 : e ≤ e₂ := min_le_right _ _
    have hsub : Icc (q - e) (q + e) ⊆ Icc s t :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hsub2 : Icc (q - e) (q + e) ⊆ Icc (q - e₂) (q + e₂) :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hqI : q ∈ Icc s t := Ioo_subset_Icc_self hq
    have hct : ContinuousOn Bpos (Icc s t) := hBc s t hs.le ht
    have hBloc : B₁.localArc q := by
      refine ⟨e, he0, hsub, hct.mono hsub, fun y hy y' hy' hyy => ?_, ?_⟩
      · refine hψm.injOn (hsub hy) (hsub hy') (hinj (hmaps (hsub2 hy)) (hmaps (hsub2 hy')) ?_)
        rw [hAB y (hsub hy), hAB y' (hsub hy')]
        exact hyy
      · have hsd : secantDomain (Icc (q - e) (q + e)) ⊆ secantDomain (Icc s t) := fun p hp =>
          ⟨hsub hp.1, hsub hp.2.1, hp.2.2⟩
        exact ⟨ha.1.mono hsd, fun p hp => ha.2 p (hsd hp)⟩
    set A : Passage := { F.passage with
      offset := -(θ * chi k) - m * (p.r - period p.q) + j * period p.q } with hA
    have hAloc : A.localArc (ψ q) := (hFω i).2 (ψ q) (hψpos q hqI)
    have hGloc : B₂.localArc t' := hGω.2 t' ht'
    have hGc : ContinuousOn B₂.pos (Ioi 0) :=
      (Complex.continuous_exp.comp hGω.1).continuousOn
    have hexp : Complex.exp (deck m (L q)) = Complex.exp (L q) := by
      have e1 : deck m (L q) = L q + m * (2 * π * Complex.I) := by
        unfold deck fullTurn
        push_cast
        ring
      rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hposA : A.pos (ψ q) = B₂.pos t' := by
      show F.passage.pos (ψ q) = Complex.exp (G.u t')
      rw [hAB q hqI, ← hdeck, hexp]
      exact (hLexp q (hs.le.trans hqI.1)
        (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hqI.2) ht)).symm
    have hposB : B₁.pos q = B₂.pos t' := (hAB q hqI).symm.trans hposA
    have same : SameRead k B₁ A q (ψ q) := by
      refine ⟨ordConnected_Icc, hct, ordConnected_Ioi,
        (Complex.continuous_exp.comp (hFω i).1).continuousOn,
        Icc (q - e) (q + e), Icc_mem_nhds (by linarith) (by linarith), hsub, ψ, rfl,
        fun y hy => hψpos y (hsub hy), hψm.mono hsub, hψc.mono hsub,
        fun y hy => hAB y (hsub hy), fun y hy y' hy' hyy => ?_⟩
      have h3 := heq y (Icc_subset_Icc (by linarith) (by linarith) hy)
        y' (Icc_subset_Icc (by linarith) (by linarith) hy') hyy
      show -(θ * chi k) - m * (p.r - period p.q) + ((j + N ((s + t) / 2) : ℤ) : ℝ) * period p.q
          + chi k * a y y'
        = -(θ * chi k) - m * (p.r - period p.q) + (j : ℝ) * period p.q
          + chi k * F.passage.arg (ψ y) (ψ y')
      have hper : period p.q = fullTurn * chi k := rfl
      rw [h3, hn, hper]
      push_cast
      ring
    have sameG : SameRead k B₂ B₂ t' t' :=
      ⟨ordConnected_Ioi, hGc, ordConnected_Ioi, hGc, Ioi 0, Ioi_mem_nhds ht', Subset.rfl, id, rfl,
        mapsTo_id _, strictMonoOn_id, continuousOn_id, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    obtain ⟨g⟩ := Germ.nonempty hk same hBloc hAloc
    obtain ⟨g'⟩ := Germ.nonempty hk sameG hGloc hGloc
    have hdk : deck m (F.u (ψ q)) = G.u t' := by rw [hψL q hqI]; exact hdeck
    have hrl : Domain.Meets k A B₂ (ψ q) t' := hj m (ψ q) t' (hψpos q hqI) ht' hdk
    exact ⟨⟨hBloc, hGloc, hposB⟩,
      meets_of_germs g g' ⟨hBloc, hGloc, hposB⟩ ⟨hAloc, hGloc, hposA⟩ hrl⟩

end IGBlueprint.PrintedIV
