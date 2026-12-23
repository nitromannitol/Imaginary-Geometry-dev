import HitRoot

/-!
# `FirstStart` from the samples (no `SelfSample`, no new stated lemma)

A moved force mark with an easy image: `hitMoved_of_samples` restricted to the case where the image is on the edge on the
first turn, so only `EdgeSample`, `ArcTouch` and `PocketSampleFirst` occur. An unmoved mark: by `force_null` it is an old
force mark almost surely, and there the branch of `startFree_of` without `StartHit` applies.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory
open Set Topology Filter Metric Complex
open scoped NNReal ENNReal Real Classical ComplexConjugate ComplexOrder
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open N62_4ChartLaw StrongMarkov N4_6ClockAlive N4_6PrefixGeom N4_6LandingDensity
open QuantumZipper (H Hbar)

theorem startEasy_of_samples (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (h1 : EdgeSample p) (h2 : ArcTouch p) (h3 : PocketSampleFirst p) :
    AtGrown p fun I J h Φ => ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc → Easy I J Φc →
      Φc ((J.force:ℂ)*Complex.I) ≠ (I.force:ℂ)*Complex.I →
      ∀ A, I.lineBefore p h true A → ∀ H, IsStoppedTail I J Φc A H →
        StartsOnEdge p J (restrictField J.window h) H := by
  have hk : 0 < p.q := hp.1.1
  have h41 : N4_6.Launch41 p.q := (IGBlueprint.n4_1 p.q hk).1
  obtain ⟨G,S,E,U,hUm,hReady,hFull,hTest,hCode⟩ := exists_chart_uniform hk h41
  intro I good s hs K hKg
  haveI : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hKg.2.2.2.1
  filter_upwards [prob, h2 I good s hs K hKg, h3 U hUm hFull I good s hs K hKg]
    with J hprob e2 e3
  intro hm hs' hlaw hsep
  haveI := hprob
  have lJ := hL J hm hsep
  have hm0 : 0 < J.modulus := hs' ▸ hs.1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hm0
  have other : ∀ᵐ h ∂K J,
      (∀ i, EdgeOk p J true i → (lineOf p J (restrictField J.window h) true (.inr i)).Simple) ∧
      (∀ c ε c' ε' : ℚ, EdgeOk p J true (c,ε,J.force) → EdgeOk p J true (c',ε',J.force) →
        (forceLine p J (restrictField J.window h) c ε).run 0 = J.start true ∧
          ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
            (forceLine p J (restrictField J.window h) c ε).run '' Icc 0 u =
              (forceLine p J (restrictField J.window h) c' ε').run '' Icc 0 v) ∧
      (∃ B, J.lineBefore p (restrictField J.window h) true B) ∧
      ∀ c ε : ℚ, EdgeOk p J true (c,ε,J.force) → ∀ ρ : ℝ, 0 < ρ → ρ + |J.force - c| ≤ ε →
        ∃ (b : Stage) (h₂ : HField), Usual U b (eword p J c ε) h₂ ∧
          restrictField (VW ρ) h₂ = eField p J (restrictField J.window h) c ε ρ ∧
          ∀ t : ℝ≥0, 0 < t → b.track t ⊆ ball (0:ℂ) ρ → ∃ v ∈ Ioc (0 : ℝ) 1,
            (forceLine p J (restrictField J.window h) c ε).run '' Icc 0 v = (fun z => pt (chartE J z)) '' b.track t := by
    have b1 := edgesNest_of p hp J hm hsep
    have b2 := edgeStart_of p hp J hm hsep
    have b3 := lJ.2.1 true n hn
    have b4 := h1 U hUm hFull J hm hsep
    rw [← hlaw.2] at b1 b2 b3 b4
    filter_upwards [ae_of_ae_map hlaw.1 b1, ae_of_ae_map hlaw.1 b2, ae_of_ae_map hlaw.1 b3,
      ae_of_ae_map hlaw.1 b4] with h u v w z
    obtain ⟨B, hB, -⟩ := w
    exact ⟨u.1, v, ⟨B, hB⟩, z⟩
  filter_upwards [other, e2 hm hs' hlaw hsep, e3 hm hs' hlaw hsep] with h oth r2 r3
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc hez hmoved A hA C hC
  set h' := restrictField J.window h with hh'
  obtain ⟨B, hB⟩ := oth.2.2.1
  obtain ⟨c, ε, -, ok, -⟩ := startsOnEdge_of_lineBefore hB
  have hls : LineSample p U J h' C c ε := by
    have touch := r2 A1 T hA1 hg Φ hΦ l0 l1 Φc hc hmoved hez.1
    exact r3 A1 T hA1 hg Φ hΦ l0 l1 Φc hc hmoved hez.1 hez.2 touch A hA C hC c ε ok
  obtain ⟨u, hu, v, hv, huv⟩ := begin_of_samples p hk hReady hTest hCode J h' C (forceLine p J h' c ε) c ε hls
    (oth.2.2.2 c ε ok)
  have sE := oth.1 _ ok
  have e0 : (forceLine p J h' c ε).run 0 = J.start true := (oth.2.1 c ε c ε ok ok).1
  have start : C.run 0 = (forceLine p J h' c ε).run 0 := hC.2.2.1.trans e0.symm
  have eq := part_eq_part hC.2.1 sE hu hv huv start
  exact ⟨c, ε, u, ok, hu.1, hu.2, 0, unitInterval.zero_mem, v, ⟨hv.1.le, hv.2⟩, eq.symm⟩

/-- `StartFreeStopped` at the cuts whose force mark is old (the proved branch of `startFree_of`). -/
theorem startFreeOld_of (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p) :
    AtGrown p fun I J h Φ => OldForce I J Φ → ∀ Φc, IGBlueprint.Root79Tail.Closes I J Φ Φc →
      ∀ A, I.lineBefore p h true A → ∀ H, IsStoppedTail I J Φc A H → phys J H = phys I A →
        StartsOnEdge p J (restrictField J.window h) H := by
  intro I good s hs K hK
  by_cases hw : (IGBlueprint.StartFree.word p).ready
  swap
  · refine Filter.Eventually.of_forall fun J _ _ _ _ => Filter.Eventually.of_forall fun h => ?_
    intro A1 T _ _ Φ _ _ _ _ Φc _ A hA H _ _
    exfalso
    have hbase : A.run 0 ∈ I.base := by
      rw [show A.run 0 = I.start true from hA.2.1]
      refine ⟨(I.force:ℂ)*Complex.I, ?_, rfl⟩
      show ((I.force:ℂ)*Complex.I).re = 0
      simp
    obtain ⟨c1, ε1, y, a1, b1, hε1p, -, hyc, hcase, hready, hab, -, -⟩ :=
      hA.2.2.2.2.2 0 ⟨le_rfl, zero_lt_one⟩ hbase
    have hy : y = I.force := by
      rcases hcase with ⟨-, -, e2⟩ | ⟨h1, h2, -⟩
      · simpa using e2
      · linarith
    rw [hy] at hyc hready
    exact hw (IGBlueprint.StartFree.word_ready p hp.1.1 I good.2.1 (show (0:ℝ) < ε1 by exact_mod_cast hε1p) hyc hready)
  obtain ⟨R, -, hR, hFR⟩ := read_I p hp I good.1 good.2.1 hw
  have lI := hL I good.1 good.2.1
  have grows : I.grows p s (I.unselectedGrowth p s) := lI.2.2.2.2.2 s hs
  haveI : Nonempty AnnularCut := ⟨I⟩
  have prob : ∀ᵐ J ∂(I.gaussian p).map (I.unselectedGrowth p s), IsProbabilityMeasure (K J) := hK.2.2.2.1
  filter_upwards [prob, fiber_given hK, ae_given hK grows.2.1, ae_given hK hFR,
    ae_given hK (ae_trace p hp I good.1)] with J hprob feq fgrow f1 f2
  intro hm hs' hlaw hsep
  haveI := hprob
  have fib : ∀ᵐ h ∂K J, I.grownIn p h s J := by
    filter_upwards [feq, fgrow] with h e g
    rwa [e] at g
  obtain ⟨houter, hpre⟩ : J.outer = I.outer ∧ I.stub.Prefix J.stub := by
    obtain ⟨h, A, -, hc⟩ := fib.exists
    exact ⟨hc.1, hc.2.2.2.2.1.1⟩
  by_cases hex : ∃ (Φ0 Φc0 : ℂ → ℂ) (A0 : Curve), Reads I A0 J Φ0 ∧ IGBlueprint.Root79Tail.Closes I J Φ0 Φc0 ∧
      Φc0 ((J.force:ℂ)*Complex.I) = (I.force:ℂ)*Complex.I ∧
      ∃ ρ > 0, ∀ y : ℝ, |y - J.force| < ρ → (Φc0 (y*Complex.I)).re = 0
  swap
  · refine Filter.Eventually.of_forall fun h => ?_
    intro A1 T _ _ Φ hΦ _ _ hO Φc hc A _ H _ _
    exact (hex ⟨Φ, Φc, _, hΦ, hc, (hO Φc hc).1, (hO Φc hc).2⟩).elim
  obtain ⟨Φ0, Φc0, A0, hΦ0, hc0, hfm, ρ, hρ, hre⟩ := hex
  have base := start_pair p hp I J good.1 good.2.1 hm hsep houter hpre hw R hR hΦ0 hc0 hfm hρ hre
  rw [← hlaw.2] at base
  have pulled := ae_of_ae_map hlaw.1 base
  filter_upwards [pulled, f1, f2] with h u v1 v2
  intro A1 T hA1 hg Φ hΦ _ _ _ Φc hc A hA H hH _
  exact u h rfl v1 v2 Φ Φc _ hΦ hc A hA H hH

/-- **`FirstStart`.** -/
theorem firstStart_of (p : PairParameters) (hp : p.good)
    (hL : ∀ J : AnnularCut, J.marked → J.separated → J.linesGiven p)
    (h1 : EdgeSample p) (h2 : ArcTouch p) (h3 : PocketSampleFirst p) : FirstStart p := by
  intro I good s hs K hKg
  filter_upwards [startEasy_of_samples p hp hL h1 h2 h3 I good s hs K hKg, startFreeOld_of p hp hL I good s hs K hKg,
    force_null p hp I good s hs K hKg] with J e1 e2 e3
  intro hm hs' hlaw hsep
  filter_upwards [e1 hm hs' hlaw hsep, e2 hm hs' hlaw hsep, e3 hm hs' hlaw hsep] with h r1 r2 r3
  intro A1 T hA1 hg Φ hΦ l0 l1 Φc hc hez A hA H hH
  by_cases hkeep : Φc ((J.force:ℂ)*Complex.I) = (I.force:ℂ)*Complex.I
  · have old : OldForce I J Φ := by
      by_contra hn
      exact r3 A1 T hA1 hg Φ hΦ l0 l1 hn Φc hc hkeep
    exact r2 A1 T hA1 hg Φ hΦ l0 l1 old Φc hc A hA H hH
      (phys_eq_of_kept I J good.1 hm.2.2.2.1 p h Φ Φc hc A H hA hH hkeep)
  · exact r1 A1 T hA1 hg Φ hΦ l0 l1 Φc hc hez hkeep A hA H hH

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.firstStart_of
