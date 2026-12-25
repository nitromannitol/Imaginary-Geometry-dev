import IGBlueprint.S76LimitData
import IGBlueprint.S73ChangesData
import IGBlueprint.Lib.N76_5Facts
import IGBlueprint.Lib.N76_1Readings
import IGBlueprint.Lib.N76_5SeamGeom
import IGBlueprint.Lib.N76_5SeamShores

/-! Lemma 76.5, the deterministic part of the limit: a diagonal weld with exhausting loops, and cone
seams which have the same beads up to times tending to the duration, converge after normalizing at
the mark. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N76_5Seam

open IGBlueprint IGBlueprint.N765

instance : StandardBorelSpace (Fld quantumStrip) := LQGMetric.standardBorelSpace_distOn _

/-- Equal prefixes have the same beads. -/
theorem exists_bead {t : ℝ} {D D' : BeadSequence}
    (h : bridgeConfiguration t D = bridgeConfiguration t D') {m : ℕ} (hm : (D m).1 ∈ Ioo 0 t) :
    ∃ i, (D' i).1 = (D m).1 ∧ (D' i).2.field = (D m).2.field := by
  set p : ℝ × Fld quantumStrip := ((D m).1, (D m).2.field) with hp
  have h1 : bridgeConfiguration t D {p} ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le zero_lt_one ?_)
    rw [bridgeConfiguration, Measure.sum_apply _ (measurableSet_singleton p)]
    refine le_trans ?_ (ENNReal.le_tsum m)
    rw [ite_eq_left hm, Measure.dirac_apply_of_mem (show ((D m).1, (D m).2.field) ∈ ({p} : Set _)
      from rfl)]
  rw [h, bridgeConfiguration, Measure.sum_apply _ (measurableSet_singleton p)] at h1
  obtain ⟨i, hi⟩ : ∃ i, (if (D' i).1 ∈ Ioo 0 t then
      Measure.dirac ((D' i).1, (D' i).2.field) else 0) {p} ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h1 (ENNReal.tsum_eq_zero.2 hc)
  split_ifs at hi with hit
  swap
  · exact absurd rfl hi
  rw [Measure.dirac_apply' _ (measurableSet_singleton p)] at hi
  have hmem : ((D' i).1, (D' i).2.field) ∈ ({p} : Set _) := by
    by_contra hc
    exact hi (indicator_of_notMem hc _)
  have hmem' : ((D' i).1, (D' i).2.field) = p := hmem
  rw [hp, Prod.mk.injEq] at hmem'
  exact ⟨i, hmem'.1, hmem'.2⟩

/-- Equal prefixes give equal shore totals. -/
theorem sideMass_congr (γ : ℝ) (s : Side) {t : ℝ} {D D' : BeadSequence}
    (h : bridgeConfiguration t D = bridgeConfiguration t D') {S : Set ℝ} (hS : MeasurableSet S)
    (hSt : S ⊆ Ioo 0 t) : sideMass γ D s S = sideMass γ D' s S := by
  set len : Fld quantumStrip → ℝ≥0∞ := fun g => stripLengthLimit γ (stripShore g s) univ with hlen
  have hlm : Measurable len := (Measure.measurable_coe .univ).comp
    ((Lib.N76_1Readings.measurable_stripLengthLimit γ).comp
      ((Lib.N76_1Readings.quantumReadingsMeasurable γ).2.2.1 s))
  set g : ℝ × Fld quantumStrip → ℝ≥0∞ := (Prod.fst ⁻¹' S).indicator (fun p => len p.2) with hg
  have hgm : Measurable g := (hlm.comp measurable_snd).indicator (measurable_fst hS)
  have key : ∀ D : BeadSequence, sideMass γ D s S = ∫⁻ p, g p ∂(bridgeConfiguration t D) := by
    intro D
    rw [bridgeConfiguration, lintegral_sum_measure]
    unfold sideMass
    refine tsum_congr fun n => ?_
    by_cases hn : (D n).1 ∈ Ioo 0 t
    · rw [ite_eq_left hn, lintegral_dirac' _ hgm]
      simp only [hg, indicator_apply, mem_preimage]
      split_ifs <;> rfl
    · rw [ite_eq_right hn, lintegral_zero_measure]
      split_ifs with h1
      · exact absurd (hSt h1) hn
      · rfl
  rw [key D, key D', h]

/-- The shore totals as a measure of the times. -/
theorem sideMass_eq_measure (γ : ℝ) (D : BeadSequence) (s : Side) {S : Set ℝ}
    (hS : MeasurableSet S) : sideMass γ D s S =
      (Measure.sum fun n => (D n).2.length γ s univ • Measure.dirac (D n).1) S := by
  rw [Measure.sum_apply _ hS]
  unfold sideMass
  refine tsum_congr fun n => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  by_cases h : (D n).1 ∈ S
  · rw [ite_eq_left h, indicator_of_mem h, Pi.one_apply, mul_one]
  · rw [ite_eq_right h, indicator_of_notMem h, mul_zero]

theorem sideMass_mono (γ : ℝ) (D : BeadSequence) (s : Side) {S S' : Set ℝ} (h : S ⊆ S') :
    sideMass γ D s S ≤ sideMass γ D s S' := by
  unfold sideMass
  refine ENNReal.tsum_le_tsum fun n => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h h1) h2
  all_goals exact zero_le

/-- The earlier beads and one bead at time `t` are among the beads up to `t`. -/
theorem sideMass_add_le (γ : ℝ) (D : BeadSequence) (s : Side) {i : ℕ} (hi : 0 < (D i).1)
    (S : Set ℝ) : sideMass γ D s (Ioo 0 (D i).1) + (D i).2.length γ s S ≤
      sideMass γ D s (Ioc 0 (D i).1) := by
  have e : (D i).2.length γ s S ≤ ∑' n, if n = i then (D i).2.length γ s univ else 0 := by
    rw [tsum_eq_single i (fun n hn => ite_eq_right hn), ite_eq_left rfl]
    exact measure_mono (subset_univ _)
  refine (add_le_add le_rfl e).trans ?_
  unfold sideMass
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun n => ?_
  by_cases hn : n = i
  · subst hn
    rw [ite_eq_right (fun h : (D n).1 ∈ Ioo 0 (D n).1 => lt_irrefl _ h.2), ite_eq_left rfl,
      ite_eq_left (show (D n).1 ∈ Ioc 0 (D n).1 from ⟨hi, le_rfl⟩), zero_add]
  · rw [ite_eq_right hn, add_zero]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (Ioo_subset_Ioc_self h1) h2
    all_goals exact zero_le

theorem strip_shore_mem_closure {e : QuantumBead} {A : Curve} (h : BeadChart e A) (s : Side)
    (y : ℝ) : e.strip (pt (shorePt s y)) ∈ closure e.openDisk := by
  rw [h.image]
  exact ((h.cont _ (shorePt_mem s y)).mono subset_closure).mem_closure_image (shorePt_mem s y)

theorem isOpen_openDisk_compl {e : QuantumBead} {A : Curve} (h : BeadChart e A) :
    Disjoint e.openDisk A.trace := by
  obtain ⟨z, _, hz⟩ := h.disk
  rw [hz]
  exact disjoint_left.2 fun p hp => connectedComponentIn_subset _ _ hp

/-- Bead disks which meet belong to beads with the same disk. -/
theorem disk_eq_of_mem {e e' : QuantumBead} {A : Curve} (h : BeadChart e A) (h' : BeadChart e' A)
    {p : Sph} (hp : p ∈ e.openDisk) (hp' : p ∈ e'.openDisk) : e.openDisk = e'.openDisk := by
  obtain ⟨z, _, hz⟩ := h.disk
  obtain ⟨z', _, hz'⟩ := h'.disk
  rw [hz] at hp ⊢
  rw [hz'] at hp' ⊢
  rw [connectedComponentIn_eq hp, connectedComponentIn_eq hp']

theorem tendsto_markNormalized (γ T ℓ : ℝ) (hℓ : 0 < ℓ)
    (D : BeadSequence) (E : ℕ → QuantumBead) (A : Curve) (hweld : weldsWith γ ℓ D T A E)
    (hAp : A ∈ properCurves)
    (hinj : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T})
    (hfin : sideMass γ D .left (Ioo 0 T) = ENNReal.ofReal ℓ)
    (nk : ℕ → ℕ) (x yL yR : ℕ → ℝ) (hnk : ∀ k, (D (nk k)).1 ∈ Ioo 0 T)
    (hmono : StrictMono fun k => (D (nk k)).1)
    (htend : Tendsto (fun k => (D (nk k)).1) atTop (𝓝 T))
    (hov : ∀ k, OverlapAt γ D (nk k) (x k) (yL k) (yR k))
    (hloop : let U := fun k => connectedComponentIn (overlapLoop (E (nk k)) (yL k) (yR k))ᶜ (pt 0)
      (∀ k, closure (U k) ⊆ U (k+1)) ∧ (⋃ k, U k) = {pole}ᶜ ∧
      ∀ k m, (D m).1 ∈ Ioo 0 T →
        ((D m).1 < (D (nk k)).1 → (E m).openDisk ⊆ U k) ∧
        ((D (nk k)).1 < (D m).1 → Disjoint (E m).openDisk (closure (U k))))
    (B : ℕ → Curve) (Dc : ℕ → BeadSequence)
    (hW : ∀ j, weldedSeam γ (Dc j) (B j)) (hgeo : ∀ j n, ((Dc j n).2).geometry (B j))
    (htimes : ∀ j, Function.Injective (fun n => (Dc j n).1) ∧ ∀ n, 0 < (Dc j n).1)
    (s : ℕ → ℝ) (hsT : ∀ j, s j < T) (hs : Tendsto s atTop (𝓝 T))
    (hpre : ∀ j, bridgeConfiguration (s j) (Dc j) = bridgeConfiguration (s j) D)
    (hagree : ∀ j (m n : ℕ) (x₀ yL yR : ℝ), (D m).1 < s j → (Dc j n).1 = (D m).1 →
      OverlapAt γ D m x₀ yL yR →
      let U' := connectedComponentIn (overlapLoop (E m) yL yR)ᶜ (pt 0)
      let U := connectedComponentIn (overlapLoop (Dc j n).2 yL yR)ᶜ (pt 0)
      ∃ f : SphereMap, IsUniformization f U' U ∧ f (pt 0) = pt 0 ∧
        ∀ k i, (D k).1 = (Dc j i).1 → (D k).1 ≤ (D m).1 → ∀ z ∈ closure stripArea,
          (E k).strip (pt z) ∈ closure U' → f ((E k).strip (pt z)) = (Dc j i).2.strip (pt z)) :
    Tendsto (fun j => Curve.fd (markNormalized γ (Dc j) (B j) ℓ) A) atTop (𝓝 0) := by
  obtain ⟨hbeads, hord, hLR, huniv, hccont, hcmono, hc0, hc1, _, th, hth, hAth, hcth⟩ := hweld
  -- the diagonal side
  have hA0 : A.run 0 = pt 0 := hAp.1
  have hA1 : A.run 1 = pole := hAp.2.1
  have hAne : ∀ u ∈ Ico (0:ℝ) 1, A.run u ≠ pole := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h, hA0]
      exact OnePoint.coe_ne_infty _
    · intro hc
      exact disjoint_left.1 hAp.2.2 ⟨u, ⟨h, hu.2⟩, rfl⟩ (by rw [hc]; exact Or.inr rfl)
  have hAc : Continuous A.run := N59_2Fin.continuous_run A
  set P : ℕ → Prop := fun n => (D n).1 ∈ Ioo 0 T with hP
  have hch : ∀ n, P n → BeadChart (E n) A := fun n hn => beadChart (hbeads n hn).2
  have hlen : ∀ (sd : Side) n, P n → (E n).length γ sd = (D n).2.length γ sd := by
    intro sd n hn
    unfold QuantumBead.length QuantumBead.shoreField
    rw [(hbeads n hn).1]
  set μ : Measure ℝ := shoreSum γ E P .left with hμ
  have hbs : bridgeShore γ D E T .left = μ := by
    unfold bridgeShore
    rw [hμ, shoreSum]
  set c : ℝ → ℝ := fun t => (μ (Icc 0 t)).toReal with hc
  rw [hbs] at huniv hccont hcmono hc0 hc1 hcth
  have hμfin : ∀ S : Set ℝ, μ S ≠ ⊤ := fun S =>
    ne_top_of_le_ne_top (by rw [huniv]; exact ENNReal.ofReal_ne_top) (measure_mono (subset_univ S))
  have hccont' : ContinuousOn c unitInterval := hccont
  have hcmono' : StrictMonoOn c unitInterval := hcmono
  have hc0' : c 0 = 0 := hc0
  have hc1' : c 1 = ℓ := hc1
  have hcth' : c th = ℓ/2 := hcth
  have hcnn : ∀ u, 0 ≤ c u := fun u => ENNReal.toReal_nonneg
  have hcle : ∀ u, c u ≤ ℓ := fun u => by
    have := ENNReal.toReal_mono (hμfin univ) (measure_mono (μ := μ) (subset_univ (Icc 0 u)))
    rwa [huniv, ENNReal.toReal_ofReal hℓ.le] at this
  have hdval : ∀ n, P n → ∀ y, μ (Icc 0 ((E n).bank .left y)) =
      sideMass γ D .left (Ioo 0 (D n).1) + (D n).2.length γ .left (upTo .left y) := by
    intro n hn y
    refine shoreSum_bank γ D E P .left A 0 hch (hlen .left) hinj
      (fun a b ha hb h y z => hord.2 a b ha hb h .left y z) hn (fun a => ?_) y
    exact ⟨fun h => ⟨⟨h.1, h.2.trans hn.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hddense : ∀ t u, 0 ≤ t → t < u → u ≤ 1 → ∃ n, P n ∧ ∃ y, (E n).bank .left y ∈ Ioo t u := by
    intro t u ht htu hu
    set v := (t + u) / 2 with hv
    have htv : t < v := by rw [hv]; linarith
    have hvu : v < u := by rw [hv]; linarith
    have htI : t ∈ unitInterval := ⟨ht, by linarith⟩
    have hvI : v ∈ unitInterval := ⟨by linarith, by linarith⟩
    obtain ⟨n, hn, y, hy⟩ := exists_bank_mem γ E P .left (fun n hn => (hch n hn).bank_cont .left)
      ht htv (hcmono' htI hvI htv) (hμfin _)
    exact ⟨n, hn, y, hy.1, lt_of_le_of_lt hy.2 hvu⟩
  -- the totals through the loop beads
  set τ : ℕ → ℝ := fun k => (D (nk k)).1 with hτ
  have hIoc : ∀ k, sideMass γ D .left (Ioc 0 (τ k)) ≤ ENNReal.ofReal ℓ := fun k =>
    hfin ▸ sideMass_mono γ D .left fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 (hnk k).2⟩
  have hIocfin : ∀ k, sideMass γ D .left (Ioc 0 (τ k)) ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hIoc k)
  set L : ℕ → ℝ := fun k => (sideMass γ D .left (Ioc 0 (τ k))).toReal with hL
  have hLℓ : ∀ k, L k ≤ ℓ := fun k =>
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hIoc k)).trans_eq (ENNReal.toReal_ofReal hℓ.le)
  have hLt : Tendsto L atTop (𝓝 ℓ) := by
    set ν : Measure ℝ := Measure.sum fun n => (D n).2.length γ .left univ • Measure.dirac (D n).1
    have hU : (⋃ k, Ioc 0 (τ k)) = Ioo 0 T := by
      apply Subset.antisymm
      · exact iUnion_subset fun k t ht => ⟨ht.1, lt_of_le_of_lt ht.2 (hnk k).2⟩
      · intro t ht
        obtain ⟨k, hk⟩ := (htend.eventually_const_lt ht.2).exists
        exact mem_iUnion.2 ⟨k, ht.1, hk.le⟩
    have h1 : Tendsto (fun k => ν (Ioc 0 (τ k))) atTop (𝓝 (ν (⋃ k, Ioc 0 (τ k)))) :=
      tendsto_measure_iUnion_atTop fun a b hab => Ioc_subset_Ioc_right (hmono.monotone hab)
    rw [hU, ← sideMass_eq_measure γ D .left measurableSet_Ioo, hfin] at h1
    have h2 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
    rw [ENNReal.toReal_ofReal hℓ.le] at h2
    refine h2.congr fun k => ?_
    rw [Function.comp, ← sideMass_eq_measure γ D .left measurableSet_Ioc]
  -- the cone side
  set cj : ℕ → ℝ → ℝ := fun j => shoreClock γ (Dc j) .left with hcj
  set ν : ℕ → Measure ℝ := fun j => shoreSum γ (fun n => (Dc j n).2) (fun _ => True) .left with hν
  have hνa : ∀ j, alongShore γ (fun n => (Dc j n).2) .left = ν j := by
    intro j
    rw [hν]
    unfold alongShore shoreSum
    congr 1
  have hcjν : ∀ j t, cj j t = (ν j (Icc 0 t)).toReal := fun j t => by
    show (alongShore γ (fun n => (Dc j n).2) .left (Icc 0 t)).toReal = _
    rw [hνa]
  have hνfin : ∀ j, ∀ t ∈ Ico (0:ℝ) 1, ν j (Icc 0 t) ≠ ⊤ := fun j t ht => by
    rw [← hνa]
    exact (((hW j).1 .left).2.2.2.1 t ht).ne
  have hcjc : ∀ j, ContinuousOn (cj j) (Ico 0 1) := fun j => ((hW j).1 .left).1
  have hcjm : ∀ j, StrictMonoOn (cj j) (Ico 0 1) := fun j => ((hW j).1 .left).2.1
  have hcj0 : ∀ j, cj j 0 = 0 := fun j => ((hW j).1 .left).2.2.1
  have hcjs : ∀ j v, 0 ≤ v → ∃ t ∈ Ico (0:ℝ) 1, cj j t = v := by
    intro j v hv
    have h := ((hW j).1 .left).2.2.2.2
    obtain ⟨t1, ht1, ht1v⟩ : ∃ t1 ∈ Ioo (0:ℝ) 1, v < cj j t1 :=
      (Filter.Eventually.and (show ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo (0:ℝ) 1 from
        Ioo_mem_nhdsLT zero_lt_one) (h.eventually_gt_atTop v)).exists
    have hsub : Icc 0 t1 ⊆ Ico (0:ℝ) 1 := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 ht1.2⟩
    obtain ⟨t, ht, htv⟩ := intermediate_value_Icc ht1.1.le ((hcjc j).mono hsub)
      (show v ∈ Icc (cj j 0) (cj j t1) by rw [hcj0]; exact ⟨hv, ht1v.le⟩)
    exact ⟨t, hsub ht, htv⟩
  have hcch : ∀ j n, BeadChart (Dc j n).2 (B j) := fun j n => beadChart (hgeo j n)
  have hcord := fun j => (hW j).2.2.1
  have hcdisk : ∀ j a b, (Dc j a).2.openDisk = (Dc j b).2.openDisk → a = b := fun j a b h =>
    (hcord j).1.injOn ((htimes j).2 a) ((htimes j).2 b) h
  have hcval : ∀ j n y, ν j (Icc 0 ((Dc j n).2.bank .left y)) =
      sideMass γ (Dc j) .left (Ioo 0 (Dc j n).1) +
        (Dc j n).2.length γ .left (upTo .left y) := by
    intro j n y
    refine shoreSum_bank γ (Dc j) (fun m => (Dc j m).2) (fun _ => True) .left (B j) 0
      (fun m _ => hcch j m) (fun m _ => rfl) (htimes j).1.injOn
      (fun a b _ _ h y z => (hcord j).2 a b ((htimes j).2 a) ((htimes j).2 b) h .left y z)
      (i := n) trivial (fun a => ?_) y
    exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨(htimes j).2 a, h.2⟩⟩
  have hcdense : ∀ j t u, 0 ≤ t → t < u → u < 1 → ∃ n y, (Dc j n).2.bank .left y ∈ Ioo t u := by
    intro j t u ht htu hu
    set v := (t + u) / 2 with hv
    have htv : t < v := by rw [hv]; linarith
    have hvu : v < u := by rw [hv]; linarith
    have htI : t ∈ Ico (0:ℝ) 1 := ⟨ht, by linarith⟩
    have hvI : v ∈ Ico (0:ℝ) 1 := ⟨by linarith, by linarith⟩
    have hlt := hcjm j htI hvI htv
    rw [hcjν, hcjν] at hlt
    obtain ⟨n, _, y, hy⟩ := exists_bank_mem γ (fun n => (Dc j n).2) (fun _ => True) .left
      (fun n _ => (hcch j n).bank_cont .left) ht htv hlt (hνfin j t htI)
    exact ⟨n, y, hy.1, lt_of_le_of_lt hy.2 hvu⟩
  -- the change of clock
  set φ : ℕ → ℝ → ℝ := fun j u => Function.invFunOn (cj j) (Ico 0 1) (c u) with hφ
  have hφmem : ∀ j u, φ j u ∈ Ico (0:ℝ) 1 := fun j u =>
    Function.invFunOn_mem (hcjs j (c u) (hcnn u))
  have hφc : ∀ j u, cj j (φ j u) = c u := fun j u => Function.invFunOn_eq (hcjs j (c u) (hcnn u))
  have hφeq : ∀ j u t, t ∈ Ico (0:ℝ) 1 → cj j t = c u → φ j u = t := fun j u t ht h =>
    (hcjm j).injOn (hφmem j u) ht ((hφc j u).trans h.symm)
  have hφ0 : ∀ j, φ j 0 = 0 := fun j =>
    hφeq j 0 0 ⟨le_rfl, one_pos⟩ ((hcj0 j).trans hc0'.symm)
  have hφlt : ∀ j, ∀ u ∈ unitInterval, ∀ u' ∈ unitInterval, u < u' → φ j u < φ j u' := by
    intro j u hu u' hu' h
    refine ((hcjm j).lt_iff_lt (hφmem j u) (hφmem j u')).1 ?_
    rw [hφc, hφc]
    exact hcmono' hu hu' h
  have hφcont : ∀ j, ∀ b < (1:ℝ), ContinuousOn (φ j) (Icc 0 b) := by
    intro j b hb
    rcases lt_or_ge b 0 with hb0 | hb0
    · rw [Icc_eq_empty (not_le.2 hb0)]
      exact continuousOn_empty _
    have hI : Icc 0 b ⊆ unitInterval := fun u hu => ⟨hu.1, hu.2.trans hb.le⟩
    set g : Icc (0:ℝ) b → Icc (0:ℝ) (φ j b) := fun u => ⟨φ j u, (hφmem j _).1, by
      rcases eq_or_lt_of_le u.2.2 with h | h
      · rw [h]
      · exact (hφlt j u (hI u.2) b (hI ⟨hb0, le_rfl⟩) h).le⟩ with hg
    have hgm : StrictMono g := fun u u' h => hφlt j u (hI u.2) u' (hI u'.2) h
    have hgs : Function.Surjective g := by
      intro t
      have htI : (t:ℝ) ∈ Ico (0:ℝ) 1 := ⟨t.2.1, lt_of_le_of_lt t.2.2 (hφmem j b).2⟩
      have h1 : cj j t ≤ c b :=
        le_of_le_of_eq ((hcjm j).monotoneOn htI (hφmem j b) t.2.2) (hφc j b)
      have h2 : 0 ≤ cj j t :=
        le_of_eq_of_le (hcj0 j).symm ((hcjm j).monotoneOn ⟨le_rfl, one_pos⟩ htI t.2.1)
      obtain ⟨u, hu, hcu⟩ := intermediate_value_Icc hb0 (hccont'.mono hI)
        (show cj j t ∈ Icc (c 0) (c b) by rw [hc0']; exact ⟨h2, h1⟩)
      exact ⟨⟨u, hu⟩, Subtype.ext (hφeq j u t htI hcu.symm)⟩
    have hgc : Continuous g := (StrictMono.orderIsoOfSurjective g hgm hgs).continuous
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hgc)
  -- the mark
  have hmark : ∀ j, markClock γ (Dc j) (ℓ/2) = φ j th := by
    intro j
    have hφth : cj j (φ j th) = ℓ/2 := (hφc j th).trans hcth'
    refine IsLeast.csInf_eq ⟨⟨⟨(hφmem j th).1, (hφmem j th).2.le⟩, hφth.ge⟩, fun t ht => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have htI : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.1, hlt.trans (hφmem j th).2⟩
    have h := hcjm j htI (hφmem j th) hlt
    rw [hφth] at h
    exact absurd ht.2 (not_le.2 h)
  unfold markNormalized
  simp only [hmark]
  refine tendsto_fd_of_univalent A hA1 hAne th hth hAth B φ
    (fun b hb => Eventually.of_forall fun j => ⟨hφcont j b hb,
      fun u hu u' hu' h => hφlt j u ⟨hu.1, hu.2.trans hb.le⟩ u' ⟨hu'.1, hu'.2.trans hb.le⟩ h,
      hφ0 j, (hφmem j b).2⟩) ?_
  -- the univalent maps
  intro R₀ b hb
  set R : ℝ := max R₀ 1 with hR
  have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  set U : ℕ → Set Sph := fun k =>
    connectedComponentIn (overlapLoop (E (nk k)) (yL k) (yR k))ᶜ (pt 0) with hU
  obtain ⟨hUsucc, hUunion, hUbeads⟩ := hloop
  have hUmono : Monotone U := monotone_nat_of_le_succ fun k => subset_closure.trans (hUsucc k)
  have hUpole : ∀ k, pole ∉ U k := fun k h => by
    have : pole ∈ ⋃ k, U k := mem_iUnion.2 ⟨k, h⟩
    rw [hUunion] at this
    exact this rfl
  have hUopen : ∀ k, IsOpen (U k) := by
    intro k
    obtain ⟨j, hj⟩ := (hs.eventually_const_lt (hnk k).2).exists
    obtain ⟨i, hi, _⟩ := exists_bead (hpre j).symm (m := nk k) ⟨(hnk k).1, hj⟩
    obtain ⟨f, hf, _⟩ := hagree j (nk k) i (x k) (yL k) (yR k) hj hi (hov k)
    exact hf.1.1
  obtain ⟨k, hKU, hbL⟩ : ∃ k, pt '' closedBall (0:ℂ) R ⊆ U k ∧ c b < L k := by
    have hK : IsCompact (pt '' closedBall (0:ℂ) R) :=
      (isCompact_closedBall _ _).image OnePoint.continuous_coe
    obtain ⟨k0, hk0⟩ := hK.elim_directed_cover U hUopen (by
      rw [hUunion]
      rintro _ ⟨z, _, rfl⟩
      exact OnePoint.coe_ne_infty z) (directed_of_isDirected_le hUmono)
    have hcb : c b < ℓ := by
      rcases lt_or_ge b 0 with h | h
      · have : c b = 0 := by
          simp only [hc, Icc_eq_empty (not_le.2 h), measure_empty, ENNReal.toReal_zero]
        rw [this]; exact hℓ
      · rw [← hc1']
        exact hcmono' ⟨h, hb.le⟩ ⟨zero_le_one, le_rfl⟩ hb
    obtain ⟨k, hk1, hk2⟩ := ((hLt.eventually_const_lt hcb).and (eventually_ge_atTop k0)).exists
    exact ⟨k, hk0.trans (hUmono hk2), hk1⟩
  filter_upwards [hs.eventually_const_lt (hnk k).2] with j hj
  obtain ⟨i0, hi0, _⟩ := exists_bead (hpre j).symm (m := nk k) ⟨(hnk k).1, hj⟩
  obtain ⟨f, hf, hf0, hfid⟩ := hagree j (nk k) i0 (x k) (yL k) (yR k) hj hi0 (hov k)
  set V' : Set Sph := U k with hV'
  set V : Set Sph := connectedComponentIn (overlapLoop (Dc j i0).2 (yL k) (yR k))ᶜ (pt 0) with hV
  have hVopen : IsOpen V := hf.2.1.1
  have hbij : BijOn f V' V := hf.2.2.1
  have hfc : ContinuousOn f V' := hf.2.2.2.1
  have h0V' : pt 0 ∈ V' := hKU ⟨0, mem_closedBall_self hR0.le, rfl⟩
  -- beads of the two sides
  have htτ : τ k < s j := hj
  have hmatch : ∀ m, (D m).1 ∈ Ioo 0 (s j) → ∃ i, (Dc j i).1 = (D m).1 ∧
      (Dc j i).2.field = (D m).2.field := fun m hm => exists_bead (hpre j).symm hm
  have hmatch' : ∀ i, (Dc j i).1 ∈ Ioo 0 (s j) → ∃ m, (D m).1 = (Dc j i).1 ∧
      (D m).2.field = (Dc j i).2.field := fun i hi => exists_bead (hpre j) hi
  have hPτ : ∀ m, (D m).1 ∈ Ioo 0 T → (D m).1 ≤ τ k → (D m).1 ∈ Ioo 0 (s j) := fun m hm h =>
    ⟨hm.1, lt_of_le_of_lt h htτ⟩
  have hmass : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Ioo 0 (s j) →
      sideMass γ (Dc j) .left S = sideMass γ D .left S := fun S hS h =>
    sideMass_congr γ .left (hpre j) hS h
  have hclock : ∀ m i, P m → (D m).1 ≤ τ k → (Dc j i).1 = (D m).1 →
      (Dc j i).2.field = (D m).2.field → ∀ y,
      cj j ((Dc j i).2.bank .left y) = c ((E m).bank .left y) := by
    intro m i hm hmτ h1 h2 y
    rw [hcjν, hc]
    dsimp only
    rw [hcval, hdval m hm, h1, hmass _ measurableSet_Ioo (fun t ht =>
      ⟨ht.1, ht.2.trans (hPτ m hm hmτ).2⟩)]
    unfold QuantumBead.length QuantumBead.shoreField
    rw [h2]
  have hφbank : ∀ m i, P m → (D m).1 ≤ τ k → (Dc j i).1 = (D m).1 →
      (Dc j i).2.field = (D m).2.field → ∀ y,
      φ j ((E m).bank .left y) = (Dc j i).2.bank .left y := fun m i hm hmτ h1 h2 y =>
    hφeq j _ _ (Ioo_subset_Ico_self ((hcch j i).bank_mem _ _)) (hclock m i hm hmτ h1 h2 y)
  -- order of the clocks at the loop bead
  have hle : ∀ m, P m → (D m).1 ≤ τ k → ∀ y, c ((E m).bank .left y) ≤ L k := by
    intro m hm hmτ y
    simp only [hc, hdval m hm]
    refine ENNReal.toReal_mono (hIocfin k) ((sideMass_add_le γ D .left hm.1 _).trans ?_)
    exact sideMass_mono γ D .left (Ioc_subset_Ioc_right hmτ)
  have hge : ∀ m, P m → τ k < (D m).1 → ∀ y, L k ≤ c ((E m).bank .left y) := by
    intro m hm hmτ y
    simp only [hc, hL]
    refine ENNReal.toReal_mono (hμfin _) ?_
    rw [hdval m hm]
    exact le_add_right (sideMass_mono γ D .left fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hmτ⟩)
  have hcge : ∀ i, (Dc j i).1 ≤ τ k → ∀ y, cj j ((Dc j i).2.bank .left y) ≤ L k := by
    intro i hi y
    have hmem : (Dc j i).1 ∈ Ioo 0 (s j) := ⟨(htimes j).2 i, lt_of_le_of_lt hi htτ⟩
    obtain ⟨m, h1, h2⟩ := hmatch' i hmem
    have hm : P m := by
      refine ⟨?_, ?_⟩ <;> rw [h1]
      exacts [hmem.1, hmem.2.trans (hsT j)]
    rw [hclock m i hm (h1 ▸ hi) h1.symm h2.symm]
    exact hle m hm (h1 ▸ hi) y
  -- the point of the diagonal seam at the loop bead
  obtain ⟨bL, hbLI, hbLc⟩ : ∃ bL ∈ unitInterval, c bL = L k := by
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc zero_le_one hccont'
      (show L k ∈ Icc (c 0) (c 1) by
        rw [hc0', hc1']; exact ⟨ENNReal.toReal_nonneg, hLℓ k⟩)
    exact ⟨t, ht, h⟩
  have hbbL : b < bL := by
    by_contra h
    rw [not_lt] at h
    have : c bL ≤ c b := by
      refine ENNReal.toReal_mono (hμfin _) (measure_mono (Icc_subset_Icc_right h))
    rw [hbLc] at this
    exact absurd hbL (not_lt.2 this)
  have hbL0 : 0 < bL := by
    rcases eq_or_lt_of_le hbLI.1 with h | h
    · exfalso
      rw [← h, hc0'] at hbLc
      exact absurd hbL (not_lt.2 (hbLc ▸ hcnn b))
    · exact h
  have hsmall : ∀ m, P m → ∀ y, (E m).bank .left y < bL → (D m).1 ≤ τ k := by
    intro m hm y h
    by_contra h'
    rw [not_le] at h'
    have h1 := hge m hm h' y
    have h2 := hcmono' (Ioo_subset_Icc_self ((hch m hm).bank_mem .left y)) hbLI h
    rw [hbLc] at h2
    exact absurd h1 (not_le.2 h2)
  have hbig : ∀ m, P m → ∀ y, bL < (E m).bank .left y → τ k < (D m).1 := by
    intro m hm y h
    by_contra h'
    rw [not_lt] at h'
    have h1 := hle m hm h' y
    have h2 := hcmono' hbLI (Ioo_subset_Icc_self ((hch m hm).bank_mem .left y)) h
    rw [hbLc] at h2
    exact absurd h1 (not_le.2 h2)
  -- the identification on the diagonal seam
  have hident : ∀ u ∈ Icc 0 bL, u < 1 → A.run u ∈ V' → f (A.run u) = (B j).run (φ j u) := by
    intro u hu hu1 huV
    set b' : ℝ := (u + 1) / 2 with hb'
    have hub' : u < b' := by rw [hb']; linarith
    have hb'1 : b' < 1 := by rw [hb']; linarith
    set S : Set ℝ := {t | t ∈ Ioo 0 (min bL b') ∧ A.run t ∈ V' ∧ f (A.run t) = (B j).run (φ j t)}
      with hS
    have hucl : u ∈ closure S := by
      rw [mem_closure_iff_nhds]
      intro N hN
      have hN' : N ∩ A.run ⁻¹' V' ∈ 𝓝 u :=
        inter_mem hN (hAc.continuousAt.preimage_mem_nhds ((hUopen k).mem_nhds huV))
      obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 hN'
      have hm0 : 0 < min bL b' := lt_min hbL0 (lt_of_le_of_lt hu.1 hub')
      have hum : u ≤ min bL b' := le_min hu.2 hub'.le
      have h1 : max 0 (u - d) < min (min bL b') (u + d) :=
        max_lt (lt_min hm0 (by linarith [hu.1])) (lt_min (by linarith) (by linarith))
      obtain ⟨m, hm, y, hy⟩ := hddense _ _ (le_max_left _ _) h1
        ((min_le_left _ _).trans ((min_le_left _ _).trans hbLI.2))
      set t := (E m).bank .left y with ht
      have htm : t < min bL b' := lt_of_lt_of_le hy.2 (min_le_left _ _)
      have ht0 : 0 < t := lt_of_le_of_lt (le_max_left _ _) hy.1
      have htb : t ∈ ball u d := by
        rw [Real.ball_eq_Ioo]
        exact ⟨lt_of_le_of_lt (le_max_right _ _) hy.1, lt_of_lt_of_le hy.2 (min_le_right _ _)⟩
      obtain ⟨htN, htV⟩ := hball htb
      have hmτ := hsmall m hm y (lt_of_lt_of_le htm (min_le_left _ _))
      obtain ⟨i, h1i, h2i⟩ := hmatch m (hPτ m hm hmτ)
      refine ⟨t, htN, ⟨ht0, htm⟩, htV, ?_⟩
      have hrun : A.run t = (E m).strip (pt (shorePt .left y)) := (hch m hm).run_bank .left y
      rw [hrun, hfid m i h1i.symm hmτ _ (shorePt_mem .left y) (subset_closure (hrun ▸ htV)),
        hφbank m i hm hmτ h1i h2i y]
      exact ((hcch j i).run_bank .left y).symm
    have h1 : ContinuousWithinAt (fun t => f (A.run t)) S u := by
      have : ContinuousAt f (A.run u) := hfc.continuousAt ((hUopen k).mem_nhds huV)
      exact (this.comp hAc.continuousAt).continuousWithinAt
    have h2 : ContinuousWithinAt (fun t => (B j).run (φ j t)) S u := by
      have h3 : ContinuousWithinAt (φ j) (Icc 0 b') u := hφcont j b' hb'1 u ⟨hu.1, hub'.le⟩
      have hSI : S ⊆ Icc 0 b' := fun t ht =>
        ⟨ht.1.1.le, (lt_of_lt_of_le ht.1.2 (min_le_right _ _)).le⟩
      have h4 := h3.mono hSI
      exact (N59_2Fin.continuous_run (B j)).continuousAt.comp_continuousWithinAt h4
    haveI : (𝓝[S] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hucl
    refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
    exact eventually_nhdsWithin_of_forall fun t ht => ht.2.2
  -- seam points of the domain are before the loop bead
  have htrace : ∀ u ∈ unitInterval, A.run u ∈ V' → u ≤ bL ∧ u < 1 := by
    intro u hu huV
    have hu1 : u < 1 := by
      refine lt_of_le_of_ne hu.2 fun h => hUpole k ?_
      rw [h, hA1] at huV
      exact huV
    refine ⟨?_, hu1⟩
    by_contra h
    rw [not_le] at h
    have hN : A.run ⁻¹' V' ∈ 𝓝 u := hAc.continuousAt.preimage_mem_nhds ((hUopen k).mem_nhds huV)
    obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 hN
    have h1 : max bL (u - d) < min 1 u :=
      max_lt (lt_min (lt_trans h hu1) h) (lt_min (by linarith) (by linarith))
    obtain ⟨m, hm, y, hy⟩ := hddense _ _ (le_trans hbLI.1 (le_max_left _ _)) h1 (min_le_left _ _)
    set t := (E m).bank .left y with ht
    have htV : A.run t ∈ V' := by
      refine hball ?_
      rw [Real.ball_eq_Ioo]
      exact ⟨lt_of_le_of_lt (le_max_right _ _) hy.1,
        lt_trans (lt_of_lt_of_le hy.2 (min_le_right _ _)) (by linarith)⟩
    have hmτ := hbig m hm y (lt_of_le_of_lt (le_max_left _ _) hy.1)
    rw [(hch m hm).run_bank .left y] at htV
    have hdis := (hUbeads k m hm).2 hmτ
    obtain ⟨p, hp1, hp2⟩ := mem_closure_iff.1 (strip_shore_mem_closure (hch m hm) .left y) V'
      (hUopen k) htV
    exact disjoint_left.1 hdis hp2 (subset_closure hp1)
  have hcases : ∀ w ∈ V', (∃ u ∈ unitInterval, A.run u = w) ∨
      ∃ m, P m ∧ (D m).1 ≤ τ k ∧ w ∈ (E m).openDisk := by
    intro w hw
    by_cases hwA : w ∈ A.trace
    · exact Or.inl hwA
    right
    have hcomp : connectedComponentIn A.traceᶜ w ∈ componentsOf A.traceᶜ := ⟨w, hwA, rfl⟩
    obtain ⟨m, hm, hmw⟩ := hord.1.surjOn hcomp
    have hwm : w ∈ (E m).openDisk := by
      change (E m).openDisk = _ at hmw
      rw [hmw]
      exact mem_connectedComponentIn hwA
    refine ⟨m, hm, ?_, hwm⟩
    by_contra h
    exact disjoint_left.1 ((hUbeads k m hm).2 (not_le.1 h)) hwm (subset_closure hw)
  -- images of bead disks and seam points
  have hfdisk : ∀ m i, P m → (D m).1 ≤ τ k → (Dc j i).1 = (D m).1 → ∀ z ∈ stripArea,
      (E m).strip (pt z) ∈ V' → f ((E m).strip (pt z)) = (Dc j i).2.strip (pt z) := fun m i _ hmτ h1 z hz hV =>
    hfid m i h1.symm hmτ z (subset_closure hz) (subset_closure hV)
  have hftrace : ∀ u ∈ unitInterval, A.run u ∈ V' → f (A.run u) ∈ (B j).trace := by
    intro u hu huV
    obtain ⟨h1, h2⟩ := htrace u hu huV
    rw [hident u ⟨hu.1, h1⟩ h2 huV]
    exact ⟨_, ⟨(hφmem j u).1, (hφmem j u).2.le⟩, rfl⟩
  have hmemdisk : ∀ i z, z ∈ stripArea → (Dc j i).2.strip (pt z) ∈ (Dc j i).2.openDisk :=
    fun i z hz => by
      rw [(hcch j i).image]
      exact ⟨z, hz, rfl⟩
  -- a point of a bead disk in the image comes from the matching disk
  have hpre' : ∀ w ∈ V', ∀ i, f w ∈ (Dc j i).2.openDisk → ∃ m, P m ∧ (D m).1 ≤ τ k ∧
      (Dc j i).1 = (D m).1 ∧ ∃ z ∈ stripArea, w = (E m).strip (pt z) ∧
        f w = (Dc j i).2.strip (pt z) := by
    intro w hw i hi
    rcases hcases w hw with ⟨u, hu, rfl⟩ | ⟨m, hm, hmτ, hwm⟩
    · exact absurd (hftrace u hu hw)
        (disjoint_left.1 (isOpen_openDisk_compl (hcch j i)) hi)
    rw [(hch m hm).image] at hwm
    obtain ⟨z, hz, rfl⟩ := hwm
    obtain ⟨i', h1i, _⟩ := hmatch m (hPτ m hm hmτ)
    have hfz := hfdisk m i' hm hmτ h1i z hz hw
    have : i' = i := by
      refine hcdisk j _ _ (disk_eq_of_mem (hcch j i') (hcch j i) (hmemdisk i' z hz) ?_)
      rwa [← hfz]
    subst this
    exact ⟨m, hm, hmτ, h1i, z, hz, rfl, hfz⟩
  have hlater : ∀ i, τ k < (Dc j i).1 → ∀ y, (B j).run ((Dc j i).2.bank .left y) ∉ V := by
    intro i hi y hc'
    have hdis : Disjoint (Dc j i).2.openDisk V := by
      refine disjoint_left.2 fun p hp hpV => ?_
      obtain ⟨w, hw, rfl⟩ := hbij.surjOn hpV
      obtain ⟨m, _, hmτ, h1, _⟩ := hpre' w hw i hp
      exact absurd hi (not_lt.2 (h1 ▸ hmτ))
    rw [(hcch j i).run_bank .left y] at hc'
    obtain ⟨p, hp1, hp2⟩ := mem_closure_iff.1 (strip_shore_mem_closure (hcch j i) .left y) V
      hVopen hc'
    exact disjoint_left.1 hdis hp2 hp1
  -- the cone seam runs from zero to infinity
  have hB0 : (B j).run 0 = pt 0 := by
    have h := hident 0 ⟨le_rfl, hbL0.le⟩ one_pos (by rw [hA0]; exact h0V')
    rw [hA0, hf0, hφ0] at h
    exact h.symm
  have hB1 : (B j).run 1 = pole := by
    rcases (hcch j i0).ends with h | h
    · exact h.2
    · exact absurd (h.1.symm.trans hB0) (OnePoint.infty_ne_coe _)
  -- the later part of the cone seam misses the image
  have hdense_closed : ∀ (s0 : ℝ), 0 ≤ s0 → s0 < 1 → ∀ O : Set Sph, IsOpen O →
      (∀ i y, (Dc j i).2.bank .left y ∈ Ioo s0 1 →
        (B j).run ((Dc j i).2.bank .left y) ∉ O) → ∀ t ∈ Icc s0 1, (B j).run t ∉ O := by
    intro s0 hs0 hs01 O hO h t ht
    have hC : IsClosed ((B j).run ⁻¹' Oᶜ) :=
      hO.isClosed_compl.preimage (N59_2Fin.continuous_run (B j))
    have hsub : Ioo s0 1 ⊆ closure ((B j).run ⁻¹' Oᶜ ∩ Ioo s0 1) := by
      intro u hu
      rw [Metric.mem_closure_iff]
      intro d hd
      have h1 : max s0 (u - d) < min u 1 :=
        max_lt (lt_min hu.1 hs01) (lt_min (by linarith) (by linarith [hu.2]))
      obtain ⟨i, y, hy⟩ := hcdense j _ (min u ((u + 1) / 2)) (hs0.trans (le_max_left _ _))
        (lt_min (lt_of_lt_of_le h1 (min_le_left _ _))
          (lt_of_lt_of_le h1 (by
            rw [min_eq_left hu.2.le]; linarith [hu.2])))
        (lt_of_le_of_lt (min_le_left _ _) hu.2)
      have hy1 : s0 < (Dc j i).2.bank .left y := lt_of_le_of_lt (le_max_left _ _) hy.1
      have hy2 : (Dc j i).2.bank .left y < u := lt_of_lt_of_le hy.2 (min_le_left _ _)
      refine ⟨_, ⟨h i y ⟨hy1, hy2.trans hu.2⟩, hy1, hy2.trans hu.2⟩, ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hy2)]
      linarith [lt_of_le_of_lt (le_max_right s0 (u - d)) hy.1]
    have h2 : Icc s0 1 ⊆ (B j).run ⁻¹' Oᶜ := by
      rw [← closure_Ioo hs01.ne]
      exact closure_minimal (hsub.trans (closure_minimal inter_subset_left hC)) hC
    exact h2 ht
  have hpoleV : pole ∉ V := by
    obtain ⟨s0, hs0, hs0c⟩ := hcjs j (L k) ENNReal.toReal_nonneg
    rw [← hB1]
    refine hdense_closed s0 hs0.1 hs0.2 V hVopen (fun i y hy => hlater i ?_ y) 1
      ⟨hs0.2.le, le_rfl⟩
    by_contra h
    have h1 := hcge i (not_lt.1 h) y
    have h2 := hcjm j hs0 (Ioo_subset_Ico_self ((hcch j i).bank_mem .left y)) hy.1
    rw [hs0c] at h2
    exact absurd h1 (not_le.2 h2)
  -- the univalent map
  set F : ℂ → ℂ := localCoord f with hF
  have hRV' : ∀ w ∈ ball (0:ℂ) R, pt w ∈ V' := fun w hw =>
    hKU ⟨w, ball_subset_closedBall hw, rfl⟩
  have hfF : ∀ w, pt w ∈ V' → f (pt w) = pt (F w) := by
    intro w hw
    have : f (pt w) ≠ pole := fun h => hpoleV (h ▸ hbij.mapsTo hw)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 this
    show f (pt w) = pt (value (f (pt w)))
    rw [← hz]
    rfl
  have hFd : DifferentiableOn ℂ F (ball 0 R) := fun w hw =>
    (hf.2.2.2.2 w (hRV' w hw) fun h =>
      hpoleV (h ▸ hbij.mapsTo (hRV' w hw))).differentiableWithinAt
  have hFi : InjOn F (ball 0 R) := by
    intro w hw w' hw' h
    refine OnePoint.coe_injective (hbij.injOn (hRV' w hw) (hRV' w' hw') ?_)
    change f (pt w) = f (pt w')
    rw [hfF w (hRV' w hw), hfF w' (hRV' w' hw'), h]
  have hF0 : F 0 = 0 := by
    show value (f (pt 0)) = 0
    rw [hf0]
    rfl
  have hFopen : ∀ N : Set ℂ, N ⊆ ball 0 R → IsOpen N → IsOpen (F '' N) := by
    rcases (hFd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0:ℂ) R).isPreconnected with ⟨a, ha⟩ | h
    · have h1 : ((R / 2 : ℝ) : ℂ) ∈ ball (0:ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
      have h2 := hFi h1 (mem_ball_self hR0) (by rw [ha _ h1, ha _ (mem_ball_self hR0)])
      have h3 : R / 2 = 0 := by exact_mod_cast h2
      linarith
    · exact h
  have hRR : R₀ ≤ R := le_max_left _ _
  refine ⟨F, hFd.mono (ball_subset_ball hRR), hFi.mono (ball_subset_ball hRR), hF0, ?_, ?_⟩
  · intro u hu w hw hwR
    have hwV : pt w ∈ V' := hRV' w (mem_ball_zero_iff.2 (lt_of_lt_of_le hwR hRR))
    have h := hident u ⟨hu.1, hu.2.trans hbbL.le⟩ (lt_of_le_of_lt hu.2 hb) (by rw [hw]; exact hwV)
    rw [← h, hw, hfF w hwV]
  · intro M hMR htail t ht w hwM heq
    have hM0 : 0 < M := lt_of_le_of_lt (norm_nonneg _) hwM
    have hMR' : ball (0:ℂ) M ⊆ ball 0 R := ball_subset_ball (hMR.le.trans hRR)
    set O : Set Sph := pt '' (F '' ball 0 M) with hO
    have hOo : IsOpen O := OnePoint.isOpenEmbedding_coe.isOpenMap _ (hFopen _ hMR' isOpen_ball)
    have hOV : O ⊆ V := by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      rw [← hfF a (hRV' a (hMR' ha))]
      exact hbij.mapsTo (hRV' a (hMR' ha))
    refine hdense_closed (φ j b) (hφmem j b).1 (hφmem j b).2 O hOo (fun i y hy => ?_) t ht
      (heq ▸ ⟨_, ⟨w, mem_ball_zero_iff.2 hwM, rfl⟩, rfl⟩)
    rcases lt_or_ge (τ k) (Dc j i).1 with hi | hi
    · exact fun h => hlater i hi y (hOV h)
    intro hcon
    obtain ⟨_, ⟨w0, hw0, rfl⟩, hw0eq⟩ := hcon
    have himem : (Dc j i).1 ∈ Ioo 0 (s j) := ⟨(htimes j).2 i, lt_of_le_of_lt hi htτ⟩
    obtain ⟨m, h1m, h2m⟩ := hmatch' i himem
    have hm : P m := by
      refine ⟨?_, ?_⟩ <;> rw [h1m]
      exacts [himem.1, himem.2.trans (hsT j)]
    have hmτ : (D m).1 ≤ τ k := h1m ▸ hi
    set u := (E m).bank .left y with hu
    have huI : u ∈ Ioo (0:ℝ) 1 := (hch m hm).bank_mem .left y
    have hφu : φ j u = (Dc j i).2.bank .left y := hφbank m i hm hmτ h1m.symm h2m.symm y
    have hbu : b < u := by
      by_contra h
      rw [not_lt] at h
      have h1 : φ j u ≤ φ j b := by
        rcases eq_or_lt_of_le h with h | h
        · rw [h]
        · exact (hφlt j u (Ioo_subset_Icc_self huI) b ⟨huI.1.le.trans h.le, hb.le⟩ h).le
      rw [hφu] at h1
      exact absurd hy.1 (not_lt.2 h1)
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 (hAne u ⟨huI.1.le, huI.2⟩)
    have haM : M ≤ ‖a‖ := htail u ⟨hbu.le, huI.2⟩ a ha.symm
    -- the chart points near the bank point
    set z := shorePt .left y with hz
    have hzcl : z ∈ closure stripArea := shorePt_mem .left y
    haveI : (𝓝[stripArea] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzcl
    have h1 : Tendsto (fun z' => (E m).strip (pt z')) (𝓝[stripArea] z) (𝓝 (pt a)) := by
      have h := ((hch m hm).cont z hzcl).mono (subset_closure (s := stripArea))
      have e : (E m).strip (pt z) = pt a := by
        rw [← (hch m hm).run_bank .left y]
        exact ha.symm
      rw [← e]
      exact h
    have h2 : Tendsto (fun z' => (E m).strip (pt z')) (𝓝[stripArea] z) (𝓝 (pt w0)) := by
      intro W hW'
      obtain ⟨N, hNW, hNo, hN0⟩ := _root_.mem_nhds_iff.1
        (OnePoint.continuous_coe.continuousAt.preimage_mem_nhds hW')
      set N' := N ∩ ball (0:ℂ) M with hN'
      have hN'o : IsOpen (pt '' (F '' N')) := OnePoint.isOpenEmbedding_coe.isOpenMap _
        (hFopen _ (inter_subset_right.trans hMR') (hNo.inter isOpen_ball))
      have h3 := ((hcch j i).cont z hzcl).mono (subset_closure (s := stripArea))
      have h4 : (Dc j i).2.strip (pt z) ∈ pt '' (F '' N') := by
        rw [← (hcch j i).run_bank .left y, ← hw0eq]
        exact ⟨_, ⟨w0, ⟨hN0, hw0⟩, rfl⟩, rfl⟩
      have h5 := h3.tendsto.eventually (hN'o.mem_nhds h4)
      refine mem_map.2 ?_
      filter_upwards [h5, self_mem_nhdsWithin] with z' hz' hz's
      obtain ⟨_, ⟨w', hw', rfl⟩, hw'eq⟩ := hz'
      have hw'V : pt w' ∈ V' := hRV' w' (hMR' hw'.2)
      have hfw' : f (pt w') = (Dc j i).2.strip (pt z') := (hfF w' hw'V).trans hw'eq
      obtain ⟨m', hm', _, h1', z'', hz'', hw'z, hfz⟩ := hpre' (pt w') hw'V i
        (by rw [hfw']; exact hmemdisk i z' hz's)
      have hzz : z'' = z' := (hcch j i).inj hz'' hz's (hfz.symm.trans hfw')
      have hmm : m' = m := hinj hm' hm (h1'.symm.trans h1m.symm)
      show (E m).strip (pt z') ∈ W
      rw [← hmm, ← hzz, ← hw'z]
      exact hNW hw'.1
    have h3 := OnePoint.coe_injective (tendsto_nhds_unique h1 h2)
    rw [h3] at haM
    exact absurd (mem_ball_zero_iff.1 hw0) (not_lt.2 haM)

end IGBlueprint.Lib.N76_5Seam
