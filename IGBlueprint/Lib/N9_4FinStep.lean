import IGBlueprint.Lib.N9_4FinStat
import IGBlueprint.Lib.N7_3Fin

/-!
# Node 9.4: the update as a composition of measurable families

`wk_aem`, `rd_aem`: the two families of the update are almost everywhere measurable. `exists_step`: every
law of middle paths has an update. `stat_iff`: stationarity is an identity of iterated means.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal ProbabilityTheory

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N8_1Fin (CC Base)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The critical redraw between two shields. -/
def rd (k : ℝ) (S : Shields) : Measure Curve := betweenLaw S.1 S.2 (adjLaw k (avoid k) (avoid k))

/-- The walks on both sides. -/
def wk (k : ℝ) (p : Profile) (M : Curve) : Measure Walks :=
  (bufferedWalks k .left (p.wall .left) M).prod (bufferedWalks k .right (p.wall .right) M)

theorem K_eq {k : ℝ} {p : Profile} (h : p.one = none) (M : Curve) : p.K k M = wk k p M := by
  unfold Profile.K Profile.sideKernel
  rw [ite_eq_left (show p.required .left from Or.inl h), ite_eq_left (show p.required .right from Or.inl h)]
  rfl

theorem redraw_eq {k : ℝ} {p : Profile} (h : p.one = none) (S : Shields) : p.redraw k S = rd k S := by
  unfold Profile.redraw Profile.redrawWeight
  rw [ite_eq_left (show p.required .left from Or.inl h), ite_eq_left (show p.required .right from Or.inl h)]
  rfl

theorem isMiddle_iff {p : Profile} (h : p.one = none) {M : Curve} : p.isMiddle M ↔ Middle M := by
  refine ⟨fun hM => middle_of h hM, fun hM => ⟨hM.1, hM.2.1, hM.1.2.1, fun s _ => ?_⟩⟩
  exact disjoint_left.2 fun p hp hr => ray_not_middle hM s hr hp

/-- A middle path between two shields. -/
def GP : Set (Curve × Shields) := {z | (z.1, z.2.1) ∈ GS .left ∧ (z.1, z.2.2) ∈ GS .right}

theorem measurableSet_gp : MeasurableSet GP :=
  ((measurableSet_gs .left).preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
    ((measurableSet_gs .right).preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

variable {k : ℝ}

/-- The facts on the passes hold, by node 7.3. -/
theorem fam (hk : ordinary k) : Fam k := fam_of hk N7_3Fin.n7_3_of

theorem adj_prob (hk : ordinary k) : IsProbabilityMeasure (adjLaw k (avoid k) (avoid k)) :=
  StageLaw.isProbabilityMeasure_chordal hk.1 (N3_2.ordered_adj _ _)

theorem adj_sub (hk : ordinary k) : ∀ᵐ c ∂adjLaw k (avoid k) (avoid k), c.trace ⊆ closure half :=
  (N3_2.good_adjacent hk (avoid_low hk) (avoid_low hk)).mono fun _ hc => hc.2.2.2

/-- The redraw is the critical chord in a chart. -/
theorem rd_form (hk : ordinary k) {z : Curve × Shields} (hz : z ∈ GP) :
    ∃ f : SphereMap, Emb f ∧ f (pt 0) = pt 0 ∧ bank f .left = z.2.1.openTrace ∧
      bank f .right = z.2.2.openTrace ∧ rd k z.2 = inChart f (adjLaw k (avoid k) (avoid k)) :=
  betweenLaw_shields hk hz.1.1 hz.1.2 hz.2.2 _ _ (adj_sub hk)

theorem rd_prob (hk : ordinary k) {z : Curve × Shields} (hz : z ∈ GP) : IsProbabilityMeasure (rd k z.2) := by
  obtain ⟨f, hf, -, -, -, h⟩ := rd_form hk hz
  have := adj_prob hk
  rw [h]
  exact (Measure.isProbabilityMeasure_map_iff (N17_2Chart.aemeasurable_map isClosed_closure.isCompact hf.cont (adj_sub hk))).2 this

theorem rd_tendsto (hk : ordinary k) {z : ℕ → Curve × Shields} {z' : Curve × Shields} (hz : ∀ n, z n ∈ GP)
    (hz' : z' ∈ GP) (h : Tendsto z atTop (𝓝 z')) {F : Curve → ℝ} (hF : Continuous F) {C : ℝ}
    (hC : ∀ c, |F c| ≤ C) :
    Tendsto (fun n => ∫ c, F c ∂rd k (z n).2) atTop (𝓝 (∫ c, F c ∂rd k z'.2)) :=
  redraw_lim hk (avoid_low hk) (avoid_low hk) ((continuous_fst.tendsto _).comp h)
    (((continuous_fst.comp continuous_snd).tendsto _).comp h)
    (((continuous_snd.comp continuous_snd).tendsto _).comp h) (fun n => (hz n).1.1) hz'.1.1
    (fun n => (hz n).1.2) hz'.1.2 (fun n => (hz n).2.2) hz'.2.2 hF hC

/-- **The redraw is measurable.** -/
theorem rd_aem (hk : ordinary k) {L : Measure (Curve × Shields)} (hL : ∀ᵐ z ∂L, z ∈ GP) :
    AEMeasurable (fun z => rd k z.2) L :=
  aem_of_weak (G := GP) (κ := fun z : Curve × Shields => rd k z.2) (fun z hz => rd_prob hk hz)
    (fun _ _ hx ha hl _ hg => by
      obtain ⟨⟨K, hK⟩, C, hC⟩ := hg
      exact rd_tendsto hk hx ha hl hK.continuous hC) hL

/-- **The walks on one side are measurable.** -/
theorem buf_aem (hk : ordinary k) (H : Fam k) (s : Side) {u : Wall} (hu : u.valid) {μ : Measure Curve}
    (hμ : ∀ᵐ M ∂μ, Middle M) : AEMeasurable (bufferedWalks k s u) μ :=
  aem_of_weak (G := {M | Middle M}) (fun M hM => (H.safe s u M hu hM).1)
    (fun _ _ hx ha hl _ hg => buf_lim (H.base s) hk hu hl hx ha hg) hμ

theorem wk_prob (H : Fam k) {p : Profile} (hp : p.valid) {M : Curve} (hM : Middle M) :
    IsProbabilityMeasure (wk k p M) := by
  have := (H.safe .left (p.wall .left) M (hp.1 _) hM).1
  have := (H.safe .right (p.wall .right) M (hp.1 _) hM).1
  unfold wk; infer_instance

/-- **The walks on both sides are measurable.** -/
theorem wk_aem (hk : ordinary k) (H : Fam k) {p : Profile} (hp : p.valid) {μ : Measure Curve}
    (hμ : ∀ᵐ M ∂μ, Middle M) : AEMeasurable (wk k p) μ := by
  obtain ⟨κ₁, h1, e1⟩ := exists_markov (buf_aem hk H .left (hp.1 _) hμ)
    (hμ.mono fun M hM => (H.safe .left (p.wall .left) M (hp.1 _) hM).1)
  obtain ⟨κ₂, h2, e2⟩ := exists_markov (buf_aem hk H .right (hp.1 _) hμ)
    (hμ.mono fun M hM => (H.safe .right (p.wall .right) M (hp.1 _) hM).1)
  refine ⟨fun M => (κ₁ ×ₖ κ₂) M, (κ₁ ×ₖ κ₂).measurable, ?_⟩
  filter_upwards [e1, e2] with M h3 h4
  rw [ProbabilityTheory.Kernel.prod_apply]
  unfold wk
  rw [h3, h4]

theorem wk_safe (H : Fam k) {p : Profile} (hp : p.valid) {M : Curve} (hM : Middle M) :
    ∀ᵐ W ∂wk k p M, (M, shields W) ∈ GP := by
  obtain ⟨p1, q1⟩ := H.safe .left (p.wall .left) M (hp.1 _) hM
  obtain ⟨p2, q2⟩ := H.safe .right (p.wall .right) M (hp.1 _) hM
  have a1 := Measure.quasiMeasurePreserving_fst (μ := bufferedWalks k .left (p.wall .left) M)
    (ν := bufferedWalks k .right (p.wall .right) M) |>.ae q1
  have a2 := Measure.quasiMeasurePreserving_snd (μ := bufferedWalks k .left (p.wall .left) M)
    (ν := bufferedWalks k .right (p.wall .right) M) |>.ae q2
  filter_upwards [a1, a2] with W b1 b2 using ⟨⟨hM, shield_of b1⟩, ⟨hM, shield_of b2⟩⟩

theorem measurable_shields : Measurable shields :=
  (N8_1Fin.measurable_shield.comp measurable_fst).prodMk (N8_1Fin.measurable_shield.comp measurable_snd)

theorem measurable_old : Measurable Update.old := measurable_fst
theorem measurable_draws : Measurable Update.draws := measurable_fst.comp measurable_snd
theorem measurable_new : Measurable Update.new := measurable_snd.comp measurable_snd

/-- An input, its walks and the new path as an update. -/
def mkU (z : (Curve × Walks) × Curve) : Update := (z.1.1, z.1.2, z.2)

theorem measurable_mkU : Measurable mkU :=
  (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

theorem measurable_msh : Measurable fun z : Curve × Walks => (z.1, shields z.2) :=
  measurable_fst.prodMk (measurable_shields.comp measurable_snd)

/-- The law of the input and its walks. -/
theorem exists_first (hk : ordinary k) (H : Fam k) {p : Profile} (hp : p.valid) {μ : Measure Curve}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ M ∂μ, Middle M) : ∃ L : Measure (Curve × Walks),
      IsProbabilityMeasure L ∧ L.map Prod.fst = μ ∧ Given L Prod.fst Prod.snd (wk k p) ∧
      ∀ᵐ z ∂L, (z.1, shields z.2) ∈ GP := by
  obtain ⟨L, hL, hLμ, hLG⟩ := exists_joint (wk_aem hk H hp hμ) (hμ.mono fun M hM => wk_prob H hp hM)
  refine ⟨L, hL, hLμ, hLG, ?_⟩
  exact joint_ae (G := {z : Curve × Walks | (z.1, shields z.2) ∈ GP}) hLμ hLG
    (measurableSet_gp.preimage measurable_msh) (hμ.mono fun M hM => wk_safe H hp hM)

/-- The input with the shields of its walks. -/
def msh (z : Curve × Walks) : Curve × Shields := (z.1, shields z.2)

theorem rd_aem' (hk : ordinary k) {L : Measure (Curve × Walks)} (hG : ∀ᵐ z ∂L, msh z ∈ GP) :
    AEMeasurable (fun z : Curve × Walks => rd k (msh z).2) L := by
  have hm : Measurable msh := measurable_msh
  have hG' : ∀ᵐ z ∂L.map msh, z ∈ GP :=
    (ae_map_iff (p := fun z => z ∈ GP) hm.aemeasurable measurableSet_gp).2 hG
  exact AEMeasurable.comp_measurable (rd_aem hk hG') hm

/-- The new path drawn from the shields. -/
theorem exists_second (hk : ordinary k) {L : Measure (Curve × Walks)} [IsProbabilityMeasure L]
    (hG : ∀ᵐ z ∂L, (z.1, shields z.2) ∈ GP) : ∃ J : Measure ((Curve × Walks) × Curve),
      IsProbabilityMeasure J ∧ J.map Prod.fst = L ∧
      Given J Prod.fst Prod.snd (fun z : Curve × Walks => rd k (shields z.2)) := by
  have hp : ∀ᵐ z ∂L, IsProbabilityMeasure (rd k (shields z.2)) := by
    filter_upwards [hG] with z hz
    exact rd_prob (z := (z.1, shields z.2)) hk hz
  exact exists_joint (K := fun z : Curve × Walks => rd k (shields z.2)) (rd_aem' hk hG) hp

/-- **Every law of middle paths has an update.** -/
theorem exists_step (hk : ordinary k) (H : Fam k) {p : Profile} (hp : p.valid) (h1 : p.one = none)
    {μ : Measure Curve} [IsProbabilityMeasure μ] (hμ : ∀ᵐ M ∂μ, Middle M) : ∃ J, p.stepLaw k μ J := by
  have hKe : p.K k = wk k p := funext fun M => K_eq h1 M
  have hRe : (fun xs : Curve × Walks => p.redraw k (shields xs.2)) = fun z => rd k (shields z.2) :=
    funext fun z => redraw_eq h1 _
  obtain ⟨L, hL, hLμ, hLG, hG⟩ := exists_first hk H hp hμ
  obtain ⟨J, hJ, hJL, hJG⟩ := exists_second hk hG
  refine ⟨J.map mkU, (Measure.isProbabilityMeasure_map_iff measurable_mkU.aemeasurable).2 hJ, ?_,
    hμ.mono fun M hM => (isMiddle_iff h1).2 hM, ?_, ?_⟩
  · rw [Measure.map_map measurable_old measurable_mkU, ← hLμ, ← hJL,
      Measure.map_map measurable_fst measurable_fst]
    rfl
  · rw [hKe, given_map measurable_mkU measurable_old measurable_draws]
    rw [← hJL] at hLG
    exact (given_map measurable_fst measurable_fst measurable_snd).1 hLG
  · rw [hRe, given_map measurable_mkU (measurable_old.prodMk measurable_draws) measurable_new]
    exact hJG

/-- The mean of a test of the new path. -/
theorem step_lint {p : Profile} (h1 : p.one = none) {μ : Measure Curve} {J : Measure Update}
    (hJ : p.stepLaw k μ J) {F : Curve → ℝ≥0∞} (hF : Measurable F) :
    AEMeasurable (fun M => ∫⁻ W, ∫⁻ c, F c ∂rd k (shields W) ∂wk k p M) μ ∧
    ∫⁻ c, F c ∂J.map Update.new = ∫⁻ M, ∫⁻ W, ∫⁻ c, F c ∂rd k (shields W) ∂wk k p M ∂μ := by
  obtain ⟨hJp, hold, -, hG1, hG2⟩ := hJ
  have m3 : Measurable Update.new := measurable_snd.comp measurable_snd
  have h2 := N8_1Fin.given_lint hG2 (Λ := fun z => F z.2) (hF.comp m3).aemeasurable
  have h3 := N8_1Fin.given_lint hG1
    (Λ := fun z : Curve × Walks => ∫⁻ c, F c ∂p.redraw k (shields z.2)) h2.2.1
  have hRe : ∀ S, p.redraw k S = rd k S := redraw_eq h1
  have hKe : ∀ M, p.K k M = wk k p M := K_eq h1
  simp only [hRe, hKe] at h3 h2
  have h4 : AEMeasurable (fun M => ∫⁻ W, ∫⁻ c, F c ∂rd k (shields W) ∂wk k p M) μ := by
    rw [← hold]
    exact AeFactor.aemeasurable_of_factor measurable_fst (φ := h3.2.1.mk _) h3.2.1.measurable_mk
      (h3.2.1.ae_eq_mk.mono fun ω h => h.symm)
  refine ⟨h4, ?_⟩
  rw [lintegral_map hF m3, ← h2.2.2, ← h3.2.2]
  rw [← hold] at h4 ⊢
  exact (lintegral_map' h4 (measurable_fst (α := Curve) (β := Walks × Curve)).aemeasurable).symm

/-- **Stationarity as an identity of iterated means.** -/
theorem stat_iff (hk : ordinary k) (H : Fam k) {p : Profile} (hp : p.valid) (h1 : p.one = none)
    {μ : Measure Curve} : p.stationary k μ ↔ IsProbabilityMeasure μ ∧ (∀ᵐ M ∂μ, Middle M) ∧
      ∀ F : Curve → ℝ≥0∞, Measurable F →
        ∫⁻ c, F c ∂μ = ∫⁻ M, ∫⁻ W, ∫⁻ c, F c ∂rd k (shields W) ∂wk k p M ∂μ := by
  constructor
  · rintro ⟨J, hJ, hnew⟩
    have hJ' := hJ
    obtain ⟨hJp, hold, hmid, hG1, hG2⟩ := hJ
    refine ⟨hold ▸ (Measure.isProbabilityMeasure_map_iff hG1.1).2 hJp, hmid.mono fun M hM => (isMiddle_iff h1).1 hM,
      fun F hF => ?_⟩
    rw [← (step_lint h1 hJ' hF).2, hnew]
  · rintro ⟨hμ, hmid, hF⟩
    obtain ⟨J, hJ⟩ := exists_step hk H hp h1 hmid
    refine ⟨J, hJ, Measure.ext fun B hB => ?_⟩
    have h2 := (step_lint h1 hJ (measurable_one.indicator hB)).2
    rw [← hF _ (measurable_one.indicator hB), lintegral_indicator_one hB, lintegral_indicator_one hB] at h2
    exact h2

end IGBlueprint.Lib.N9_4Fin
