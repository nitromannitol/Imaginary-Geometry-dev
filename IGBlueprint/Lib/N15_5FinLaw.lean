import IGBlueprint.Lib.N15_5FinJoin
import IGBlueprint.Lib.N15_5FinWeight
import IGBlueprint.Lib.N5_3FinPair
import IGBlueprint.Arms
import IGBlueprint.S03Data
import IGBlueprint.Lib.N17_2Rev

/-!
# Node 15.5: the pair law as a product of two chords

* `glued s P Q`: draw `c` from `P` and `y` from `Q`, independently, and read `y` in the pocket of `c` on
  the side `s`;
* `glued_of_comp`: a joint law whose conditional laws are these readings;
* `arms_kernel`: the kernel in `PlaneArms`, by reversal (node 3.2);
* **`plane_iff`**: `PlaneArms k r μ` says exactly that the swapped law is `glued`;
* `exists_glued`: the pair of chords from the resampling theorem, read in both orders.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace IGBlueprint.Lib.N15_5Fin

open IGBlueprint IGBlueprint.Lib.N3_2 IGBlueprint.Lib.N5_3Fin

/-- The pair `(c,y)` read in the pocket of `c` on the side `s`. -/
def glued (s : Side) (P Q : Measure Curve) : Measure (Curve × Curve) :=
  (P.prod Q).map fun x => (x.1, join s x)

variable {s : Side} {P Q : Measure Curve} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem measurable_pair (s : Side) : Measurable fun x : Curve × Curve => (x.1, join s x) :=
  measurable_fst.prodMk (measurable_join s)

theorem measurable_read (s : Side) (c : Curve) : Measurable fun y => join s (c, y) :=
  (measurable_join s).comp measurable_prodMk_left

omit [IsProbabilityMeasure P] in
theorem measurable_law (s : Side) (Q : Measure Curve) [IsProbabilityMeasure Q] :
    Measurable fun c => Q.map fun y => join s (c, y) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have h := measurable_measure_prodMk_left (ν := Q) (measurable_join s hB)
  convert h using 2 with c
  exact Measure.map_apply (measurable_read s c) hB

theorem prob_glued : IsProbabilityMeasure (glued s P Q) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_pair s).aemeasurable).2 inferInstance

omit [IsProbabilityMeasure P] in
theorem glued_fst : (glued s P Q).map Prod.fst = P := by
  rw [glued, Measure.map_map measurable_fst (measurable_pair s)]
  exact Measure.fst_prod

omit [IsProbabilityMeasure P] in
theorem glued_rect {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    glued s P Q (A ×ˢ B) = ∫⁻ c in A, (Q.map fun y => join s (c, y)) B ∂P := by
  rw [glued, Measure.map_apply (measurable_pair s) (hA.prod hB),
    Measure.prod_apply (measurable_pair s (hA.prod hB)), ← lintegral_indicator hA]
  refine lintegral_congr fun c => ?_
  by_cases hc : c ∈ A
  · rw [indicator_of_mem hc, Measure.map_apply (measurable_read s c) hB]
    congr 1
    ext y
    simp [hc]
  · rw [indicator_of_notMem hc]
    refine (congrArg Q ?_).trans measure_empty
    ext y
    simp [hc]

theorem glued_of_comp {κ : Kernel Curve Curve} [IsMarkovKernel κ]
    (h : ∀ᵐ c ∂P, κ c = Q.map fun y => join s (c, y)) : P ⊗ₘ κ = glued s P Q := by
  have := prob_glued (s := s) (P := P) (Q := Q)
  refine Measure.ext_prod fun {A B} hA hB => ?_
  rw [Measure.compProd_apply_prod hA hB, glued_rect hA hB]
  exact lintegral_congr_ae (ae_restrict_of_ae (h.mono fun c hc => by simp only [hc]))

/-! ### The kernel of `PlaneArms` -/

section Plane

variable {k r : ℝ}

theorem adj_open {a b : ℝ} (hk : ordinary k) (ha : -2 < a) (hb : -2 < b) (s : Side)
    (hs : avoid k ≤ s.select a b) : ∀ᵐ c ∂adjLaw k a b, Open s c := by
  have hleg : (Word.adjacent a b).legal := N7_1.legal_adj ha hb
  have hr : IsConnected s.ray := by
    refine ⟨⟨_, sign_mem s⟩, (N4_5ZE.convex_ray s).isPreconnected⟩
  have hJ : OpenReading (Word.adjacent a b) s s.ray (s.select a b) :=
    ⟨isOpen_lt continuous_const (continuous_const.mul continuous_id), hr, Subset.rfl,
      fun _ _ => cum_adjacent_side _ _ _ (abs_nonneg _)⟩
  filter_upwards [good_adjacent hk ha hb,
    N5_1Full.n5_1_full _ _ _ _ _ hk (N5_2.ready_of_legal hleg) hJ hs] with c hc he
  exact ⟨hc.1, hc.2, he⟩

/-- The conditional law in `PlaneArms`, read from `0` to `∞`. -/
theorem arms_kernel (hk : flowing k) (hk2 : 2 < k)
    (h32 : backwards (adjLaw k (k - 4) r) = inChart exchange (adjLaw k r (k - 4)))
    (hr : -2 < r) {c : Curve} (hc : Open .left c) :
    (inChart ((incident c (-1)).chart ∘ exchange) (adjLaw k (k - 4) r)).map Curve.rev =
      (adjLaw k r (k - 4)).map fun y => join .left (c, y) := by
  have hp := hc.spec
  have hcont : ContinuousOn (incident c (-1)).chart (closure half) := hp.1.2.2.2.2.1.1.1.2
  have hexc : Continuous exchange := N17_2Rev.continuous_exchange
  have hf : ContinuousOn ((incident c (-1)).chart ∘ exchange) (closure half) :=
    hcont.comp hexc.continuousOn mapsTo_exchange
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have ht : ∀ᵐ y ∂adjLaw k r (k - 4), (y.map exchange).trace ⊆ closure half := by
    filter_upwards [ae_trace hk.1 (ordered_adj _ _)] with y hy
    rw [N6_3Fin.map_trace_of hexc]
    exact (mapsTo_exchange.mono_left hy).image_subset
  have hm : AEMeasurable (fun y : Curve => y.map exchange) (adjLaw k r (k - 4)) :=
    (N61_1.measurable_cmap hexc).aemeasurable
  rw [rev_inChart (P := adjLaw k (k - 4) r) isClosed_closure (ae_trace hk.1 (ordered_adj _ _)) hf]
  change inChart _ (backwards _) = _
  rw [h32, inChart, inChart, AEMeasurable.map_map_of_aemeasurable
    (N17_2Chart.aemeasurable_map hK hf ((ae_map_iff hm
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet).2 ht)) hm]
  refine Measure.map_congr ?_
  filter_upwards [good_adjacent ⟨hk.1, hk.2.le⟩ hr (show -2 < k - 4 by linarith)]
    with y hy
  change (y.map exchange).map ((incident c (-1)).chart ∘ exchange) = _
  rw [show join .left (c, y) = _ from join_eq (s := .left) hp hy.2,
    N17_2Chart.map_map hK hK hy.2.2.2 hexc.continuousOn mapsTo_exchange hf]
  exact N17_2Chart.map_congr hy.2.2.2 fun z _ => by
    simp only [Function.comp_apply, exchange_exchange]
    rfl

theorem open_ae (hk : flowing k) (hr : r ∈ Ioc (-2) (-k / 2)) :
    ∀ᵐ c ∂adjLaw k (-2 - r) r, Open .left c :=
  adj_open ⟨hk.1, hk.2.le⟩ (by linarith [hr.2, hk.1]) hr.1 .left (by
    show k / 2 - 2 ≤ -2 - r
    linarith [hr.2])

/-- **`PlaneArms` is the independent reading of the second arm in the pocket of the first.** -/
theorem plane_iff (hk : flowing k) (hk2 : 2 < k)
    (h32 : backwards (adjLaw k (k - 4) r) = inChart exchange (adjLaw k r (k - 4)))
    (hr : r ∈ Ioc (-2) (-k / 2)) {μ : Measure Arms} : PlaneArms k r μ ↔
      μ.map Prod.swap = glued .left (adjLaw k (-2 - r) r) (adjLaw k r (k - 4)) := by
  have p1 := prob_adj hk.1 (-2 - r) r
  have p2 := prob_adj hk.1 r (k - 4)
  have p3 := prob_glued (s := .left) (P := adjLaw k (-2 - r) r) (Q := adjLaw k r (k - 4))
  have hK : (fun c => (inChart ((incident c (-1)).chart ∘ exchange) (adjLaw k (k - 4) r)).map
      Curve.rev) =ᵐ[adjLaw k (-2 - r) r] fun c => (adjLaw k r (k - 4)).map
        fun y => join .left (c, y) := by
    filter_upwards [open_ae hk hr] with c hc
    exact arms_kernel hk hk2 h32 hr.1 hc
  have hL := measurable_law .left (adjLaw k r (k - 4))
  have key : ∀ μ : Measure Arms, μ.map Prod.snd = adjLaw k (-2 - r) r → ∀ A B : Set Curve,
      MeasurableSet A → MeasurableSet B →
      ∫⁻ ω in Prod.snd ⁻¹' A, ((inChart ((incident ω.2 (-1)).chart ∘ exchange)
        (adjLaw k (k - 4) r)).map Curve.rev) B ∂μ =
        glued .left (adjLaw k (-2 - r) r) (adjLaw k r (k - 4)) (A ×ˢ B) := by
    intro μ hμ A B hA hB
    rw [glued_rect hA hB, ← hμ]
    refine Eq.trans ?_ (setLIntegral_map (g := Prod.snd) hA
      ((Measure.measurable_coe hB).comp hL) measurable_snd).symm
    rw [← hμ] at hK
    exact lintegral_congr_ae (ae_restrict_of_ae
      ((ae_of_ae_map measurable_snd.aemeasurable hK).mono fun ω hω => congrArg (fun ν => ν B) hω))
  constructor
  · rintro ⟨h1, h2, h3⟩
    have : IsProbabilityMeasure (μ.map Prod.swap) :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 inferInstance
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply measurable_swap (hA.prod hB), ← key μ h2.2 A B hA hB]
    exact h3.2.2.2.2 A B hA hB
  · intro h
    have hp : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).1 (h ▸ p3)
    have hs : μ.map Prod.snd = adjLaw k (-2 - r) r := by
      have e : μ.map Prod.snd = (μ.map Prod.swap).map Prod.fst := by
        rw [Measure.map_map measurable_fst measurable_swap]
        rfl
      rw [e, h, glued_fst]
    refine ⟨hp, ⟨measurable_snd.aemeasurable, hs⟩, measurable_snd.aemeasurable,
      measurable_fst.aemeasurable, ?_, ?_, fun A B hA hB => ?_⟩
    · rw [hs]
      exact hL.aemeasurable.congr hK.symm
    · rw [hs]
      filter_upwards [hK] with c hc
      rw [hc]
      exact (Measure.isProbabilityMeasure_map_iff (measurable_read .left c).aemeasurable).2
        inferInstance
    · refine Eq.trans ?_ (key μ hs A B hA hB).symm
      rw [← h, Measure.map_apply measurable_swap (hA.prod hB)]
      rfl

end Plane

/-! ### The pair of chords in both orders -/

/-- **The resampling theorem for two adjacent words, as two products.** -/
theorem exists_glued (hYu : YuStatement) {k a b m : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b)
    (hm : -2 < m) (h1 : avoid k ≤ a + m + 2) :
    ∃ J : Measure (Curve × Curve), J.map Prod.fst = adjLaw k a (b + m + 2) ∧
      J.map Prod.swap = glued .left (adjLaw k (a + m + 2) b) (adjLaw k a m) ∧
      (avoid k ≤ b + m + 2 → J = glued .right (adjLaw k a (b + m + 2)) (adjLaw k m b)) := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have hlam := N4_3.lam_pos hk.1
  have hd : 0 < (m + 2) * lam k := mul_pos (by linarith) hlam
  have hw : DiffBy k ((m + 2) * lam k) (Word.adjacent a (b + m + 2))
      (Word.adjacent (a + m + 2) b) := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => hx (Or.inl (h ▸ mem_insert _ _))
    rw [heights_adjacent k _ _ hx0, heights_adjacent k _ _ hx0]
    split_ifs <;> ring
  obtain ⟨J, hJ⟩ := exists_pair_flowing (pair_of_yu hYu) hk hd
    (N7_1.legal_adj ha (by linarith)) (N7_1.legal_adj (by linarith) hb) hw
  rw [show (m + 2) * lam k / lam k - 2 = m by field_simp; ring] at hJ
  have p1 := prob_adj hk.1 a (b + m + 2)
  have p2 := prob_adj hk.1 (a + m + 2) b
  have p3 := prob_adj hk.1 a m
  have p4 := prob_adj hk.1 m b
  obtain ⟨κ, i1, e1, l1⟩ := hJ.one
  obtain ⟨η, i2, e2, l2⟩ := hJ.two
  refine ⟨J, ?_, ?_, fun h2 => ?_⟩
  · rw [e1]
    exact Measure.fst_compProd (adjLaw k a (b + m + 2)) κ
  · rw [e2]
    refine glued_of_comp (P := adjLaw k (a + m + 2) b) ?_
    filter_upwards [l2, adj_open ho (show -2 < a + m + 2 by linarith) hb .left h1] with c hc hoc
    exact holder_join (s := .left) (a := a) (b := m) ho ha hm
      (fun r hr => cum_adjacent_side _ _ _ hr) hoc hc
  · rw [e1]
    refine glued_of_comp (P := adjLaw k a (b + m + 2)) ?_
    filter_upwards [l1, adj_open ho ha (show -2 < b + m + 2 by linarith) .right h2] with c hc hoc
    exact holder_join (s := .right) (a := b) (b := m) ho hm hb
      (fun r hr => cum_adjacent_side _ _ _ hr) hoc hc

/-- **The reflection of a reading.** -/
theorem glued_mirror {k a b a' b' : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b)
    (hs : avoid k ≤ b) (ha' : -2 < a') (hb' : -2 < b') :
    (glued .right (adjLaw k a b) (adjLaw k a' b')).map
        (fun z => (z.1.map mirror, z.2.map mirror)) =
      glued .left (adjLaw k b a) (adjLaw k b' a') := by
  have ho : ordinary k := ⟨hk.1, hk.2.le⟩
  have p1 := prob_adj hk.1 a b
  have p2 := prob_adj hk.1 a' b'
  have hm : Measurable fun c : Curve => c.map mirror := N61_1.measurable_cmap continuous_mirror
  have hz : Measurable fun z : Curve × Curve => (z.1.map mirror, z.2.map mirror) :=
    (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  have e1 : (adjLaw k a b).map (fun c : Curve => c.map mirror) = adjLaw k b a :=
    adj_mirror k b a hk.1
  have e2 : (adjLaw k a' b').map (fun c : Curve => c.map mirror) = adjLaw k b' a' :=
    adj_mirror k b' a' hk.1
  rw [glued, glued, ← e1, ← e2, Measure.map_prod_map _ _ hm hm,
    Measure.map_map (measurable_pair .left) (hm.prodMap hm),
    Measure.map_map hz (measurable_pair .right)]
  refine Measure.map_congr ?_
  have h1 : ∀ᵐ x ∂(adjLaw k a b).prod (adjLaw k a' b'), Open .right x.1 :=
    Measure.quasiMeasurePreserving_fst.ae (adj_open ho ha hb .right hs)
  have h2 : ∀ᵐ x ∂(adjLaw k a b).prod (adjLaw k a' b'), halfChord x.2 :=
    Measure.quasiMeasurePreserving_snd.ae ((good_adjacent ho ha' hb').mono fun _ h => h.2)
  filter_upwards [h1, h2] with x hx hy
  exact Prod.ext rfl (join_mirror hx hy)

end IGBlueprint.Lib.N15_5Fin
