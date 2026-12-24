import IGBlueprint.Lib.N80_5FinStbRun

/-!
# Node 80.5, `LevelStubs`: the order of the level cuts

`next_eq`: the growth of the listed cut `n + 1` to a level below `s n` is the growth of the listed cut `n`.
`own_facts`, `same_order`, `step_order`: what the level cuts of one listed cut are, and the order of their stubs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinStb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5

variable {p : PairParameters} {M : OuterObservation} {s : ℕ → ℝ} {P : Measure (markedHistory M)}

/-- `K` is the growth of the listed cut `n` to the level `r`, on the fibres. -/
structure Cut (p : PairParameters) (M : OuterObservation) (P : Measure (markedHistory M)) (n : ℕ) (r : ℝ) (K : markedHistory M → AnnularCut) : Prop where
  meas : Measurable K
  eq : ∀ κ : AnnularCut → Measure (markedHistory M), Given P (fun x => x.1 n) id κ →
    (∀ᵐ J ∂P.map (fun x => x.1 n), HasLawOn (κ J) (fun x => restrictField J.window x.2) (J.gaussian p)) →
    ∀ᵐ J ∂P.map (fun x => x.1 n), ∀ᵐ x ∂κ J, K x = J.unselectedGrowth p r (restrictField J.window x.2)

theorem Fib.nonempty (F : Fib p M s P) : Nonempty AnnularCut := by
  have := F.prob
  exact (Measure.nonempty_of_neZero P).map fun x => x.1 0

/-- All levels of a good cut have a growth (79.1). -/
theorem grows79 (hp : p.good) (h79 : N79_1) {I : AnnularCut} (hI : Good p I) :
    ∀ u ∈ Ioo 0 I.modulus, I.grows p u (I.unselectedGrowth p u) :=
  fun u hu => ((h79 p I hp hI.1 hI.2.1 hI.2.2).2.2.2.2.2.2.2 u hu).1

theorem measurable_pre {K K' : markedHistory M → AnnularCut} (h : Measurable K) (h' : Measurable K') :
    MeasurableSet {x | (K x).stub.Prefix (K' x).stub} :=
  ((meas_stub.comp h).prodMk (meas_stub.comp h')) N64_3Fin.measurableSet_prefix

/-- **What a level cut is**: its outer lines, its modulus, and a stub which continues the one of the listed cut. -/
theorem Fib.own_facts (F : Fib p M s P) (hp : p.good) (h79 : N79_1) {n : ℕ} {r : ℝ} (hr : r ∈ Ioo 0 (s n)) {K : markedHistory M → AnnularCut}
    (hK : Cut p M P n r K) : ∀ᵐ x ∂P, (K x).outer = M ∧ (K x).modulus = r ∧ (x.1 n).stub.Prefix (K x).stub := by
  have := F.nonempty
  obtain ⟨κ, hκ, hl⟩ := F.field n
  have hQ : MeasurableSet {x | (K x).outer = M ∧ (K x).modulus = r ∧ (x.1 n).stub.Prefix (K x).stub} := by
    have : StandardBorelSpace OuterObservation := QMeas.outer_standard
    exact ((measurableSet_singleton M).preimage (meas_outer.comp hK.meas)).inter
      (((measurableSet_singleton r).preimage (QMeas.cut_modulus.comp hK.meas)).inter (measurable_pre (meas_cut n) hK.meas))
  refine ae_mix hκ hQ.nullMeasurableSet ?_
  have hin : ∀ᵐ J ∂P.map (fun x => x.1 n), ∀ᵐ h ∂J.gaussian p, J.grownIn p h r (J.unselectedGrowth p r h) :=
    (F.law n).mono fun J hJ => (grows79 hp h79 hJ.1 r (hJ.2.2.1 ▸ hr)).2.1
  filter_upwards [F.law n, hK.eq κ hκ hl, Root79Transport.fiber_given hκ,
    lift (R := fun J h => J.grownIn p h r (J.unselectedGrowth p r h)) hl hin] with J h1 h2 h3 h4
  filter_upwards [h2, h3, h4] with x h2 h3 ⟨A, _, hc⟩
  rw [h2, h3]
  exact ⟨hc.1.trans h1.2.1, hc.2.2.1, hc.2.2.2.2.1.1⟩

/-- **Two levels over one listed cut.** -/
theorem Fib.same_order (F : Fib p M s P) (hp : p.good) (h79 : N79_1) (hN : QMeas.Nested p) (hD : QMeas.DrivenLines p) {n : ℕ} {r r' : ℝ}
    (hr : 0 < r) (hrr : r ≤ r') (hr' : r' < s n) {K K' : markedHistory M → AnnularCut} (hK : Cut p M P n r K) (hK' : Cut p M P n r' K') :
    ∀ᵐ x ∂P, (K' x).stub.Prefix (K x).stub := by
  obtain ⟨κ, hκ, hl⟩ := F.field n
  refine ae_mix hκ (measurable_pre hK'.meas hK.meas).nullMeasurableSet ?_
  have ho : ∀ᵐ J ∂P.map (fun x => x.1 n), ∀ᵐ h ∂J.gaussian p, (J.unselectedGrowth p r' h).stub.Prefix (J.unselectedGrowth p r h).stub :=
    (F.law n).mono fun J hJ => stub_order hN hD hJ.1.1 hJ.1.2.1 hJ.1.2.2 (grows79 hp h79 hJ.1) hr hrr (hJ.2.2.1 ▸ hr')
  filter_upwards [hK.eq κ hκ hl, hK'.eq κ hκ hl,
    lift (R := fun J h => (J.unselectedGrowth p r' h).stub.Prefix (J.unselectedGrowth p r h).stub) hl ho] with J h1 h2 h3
  filter_upwards [h1, h2, h3] with x h1 h2 h3
  rwa [h1, h2]

/-- **A level between two listed cuts**: the lower listed cut continues the level cut. -/
theorem Fib.step_order (F : Fib p M s P) (hp : p.good) (h79 : N79_1) (hN : QMeas.Nested p) (hD : QMeas.DrivenLines p) (hV : GrowthVersion p)
    (hs : ∀ n, 0 < s n) {n : ℕ} {r : ℝ} (hrr : s n ≤ r) (hr : r < s (n + 1)) {K : markedHistory M → AnnularCut} (hK : Cut p M P (n + 1) r K) :
    ∀ᵐ x ∂P, (K x).stub.Prefix (x.1 n).stub := by
  obtain ⟨κ, hκ, hl⟩ := F.field (n + 1)
  refine ae_mix hκ (measurable_pre hK.meas (meas_cut n)).nullMeasurableSet ?_
  have ho : ∀ᵐ J ∂P.map (fun x => x.1 (n + 1)), ∀ᵐ h ∂J.gaussian p, (J.unselectedGrowth p r h).stub.Prefix (J.unselectedGrowth p (s n) h).stub :=
    (F.law (n + 1)).mono fun J hJ => stub_order hN hD hJ.1.1 hJ.1.2.1 hJ.1.2.2 (grows79 hp h79 hJ.1) (hs n) hrr (hJ.2.2.1 ▸ hr)
  filter_upwards [hK.eq κ hκ hl, F.tail_fib hp h79 hV hs n hκ hl,
    lift (R := fun J h => (J.unselectedGrowth p r h).stub.Prefix (J.unselectedGrowth p (s n) h).stub) hl ho] with J h1 h2 h3
  filter_upwards [h1, h2, h3] with x h1 h2 h3
  rwa [h1, h2.2]

/-- A level cut, read from its listed cut through the version. -/
theorem Fib.own_read (F : Fib p M s P) {n : ℕ} {r : ℝ} {K : markedHistory M → AnnularCut} (hK : Cut p M P n r K)
    {G : AnnularCut × FieldCode → AnnularCut} (hG : Measurable G) (hR : ∀ᵐ J ∂P.map (fun x => x.1 n), Reads p r G J) :
    ∀ᵐ x ∂P, K x = G (x.1 n, cd n x) := by
  have := F.nonempty
  obtain ⟨κ, hκ, hl⟩ := F.field n
  refine ae_mix hκ (nullMeasurableSet_eq_fun hK.meas.aemeasurable (hG.comp_aemeasurable ((meas_cut n).aemeasurable.prodMk (F.cd_ae n)))) ?_
  filter_upwards [hK.eq κ hκ hl, Root79Transport.fiber_given hκ,
    lift (R := fun J h => G (J, code J.window h) = J.unselectedGrowth p r h) hl hR] with J h1 h2 h3
  filter_upwards [h1, h2, h3] with x h1 h2 h3
  show K x = G (x.1 n, cd n x)
  rw [h1, ← h3, ← h2]

/-- **The growths of neighbouring listed cuts to one level agree.** -/
theorem Fib.next_eq (F : Fib p M s P) (hp : p.good) (h79 : N79_1) (hV : GrowthVersion p) (hs : ∀ n, 0 < s n) {n : ℕ} {r : ℝ}
    (hr : r ∈ Ioo 0 (s n)) {K K' : markedHistory M → AnnularCut} (hK : Cut p M P n r K) (hK' : Cut p M P (n + 1) r K') : ∀ᵐ x ∂P, K' x = K x := by
  have := F.nonempty
  have := F.prob
  obtain ⟨G, hG, hR⟩ := F.version hV n hr.1 hr.2
  suffices h : ∀ᵐ x ∂P, K' x = G (x.1 n, cd n x) by
    filter_upwards [h, F.own_read hK hG hR] with x h1 h2
    rw [h1, h2]
  obtain ⟨κ, hκ, hl⟩ := F.field (n + 1)
  refine ae_mix hκ (nullMeasurableSet_eq_fun hK'.meas.aemeasurable (hG.comp_aemeasurable ((meas_cut n).aemeasurable.prodMk (F.cd_ae n)))) ?_
  have hn : s n < s (n + 1) := F.mono (Nat.lt_succ_self n)
  have hq : ∀ᵐ x ∂P, (x.1 n).separated ∧ Reads p r G (x.1 n) := by
    filter_upwards [F.good, ae_of_ae_map (meas_cut n).aemeasurable hR] with x h1 h2
    exact ⟨(h1 n).1.2.1, h2⟩
  have hw : ∀ᵐ x ∂P, (x.1 n).window ≤ (x.1 (n + 1)).window ∧ (x.1 (n + 1)).window ≤ big M := by
    filter_upwards [F.good, F.nest] with x h1 h2
    exact ⟨window_le ((h1 n).2.1.trans (h1 (n + 1)).2.1.symm) (h2 n (n + 1) (Nat.lt_succ_self n)).1, (h1 (n + 1)).2.2.2⟩
  have hre : ∀ᵐ J ∂P.map (fun x => x.1 (n + 1)), ∀ᵐ x ∂κ J, J.unselectedGrowth p r (restrictField J.window x.2) =
      G (J.unselectedGrowth p (s n) (restrictField J.window x.2), code (J.unselectedGrowth p (s n) (restrictField J.window x.2)).window
        (restrictField (J.unselectedGrowth p (s n) (restrictField J.window x.2)).window (restrictField J.window x.2))) := by
    refine lift (R := fun J h => J.unselectedGrowth p r h = G (J.unselectedGrowth p (s n) h, code (J.unselectedGrowth p (s n) h).window
      (restrictField (J.unselectedGrowth p (s n) h).window h))) hl ?_
    filter_upwards [F.law (n + 1), hl, hκ.2.2.2.1, Root79Transport.ae_given hκ hq, F.tail_fib hp h79 hV hs n hκ hl] with J h1 h2 h3 h4 h5
    refine restart_code hp h79 h1.1 hr.1 hr.2 (h1.2.2.1 ▸ hn) hG ?_
    have hF := (grows79 hp h79 h1.1 (s n) ⟨hs n, h1.2.2.1 ▸ hn⟩).1
    have hF' : AEMeasurable (J.unselectedGrowth p (s n)) ((κ J).map fun x => restrictField J.window x.2) := by rw [h2.2]; exact hF
    have e : (J.gaussian p).map (J.unselectedGrowth p (s n)) = (κ J).map (J.unselectedGrowth p (s n) ∘ fun x => restrictField J.window x.2) := by
      rw [← AEMeasurable.map_map_of_aemeasurable hF' h2.1, h2.2]
    rw [e]
    refine QMeas.cut_ae_of_law (P := fun J => J.separated ∧ Reads p r G J) (hF'.comp_aemeasurable h2.1) ?_
    filter_upwards [h4, h5] with x h4 h5
    rw [h5.2] at h4
    exact h4
  filter_upwards [hK'.eq κ hκ hl, F.tail_fib hp h79 hV hs n hκ hl, hre, Root79Transport.ae_given hκ hw] with J h1 h2 h3 h4
  filter_upwards [h1, h2, h3, h4] with x h1 h2 h3 h4
  show K' x = G (x.1 n, cd n x)
  obtain ⟨h5, h6⟩ := h2
  rw [h1, h3, ← h6]
  rw [h5] at h4
  rw [N21_2.restrictField_trans h4.1 h4.2]

end IGBlueprint.Lib.N80_5FinStb
