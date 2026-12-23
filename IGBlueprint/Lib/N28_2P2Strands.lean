import IGBlueprint.Lib.N28_2P2Goal
import IGBlueprint.Lib.N28_2P2Two

/-!
# Node 28.2, piece P2: the strand behind every landing of the second line of a gate

`gate_strands_of`: the parts (a), (b), (c), (d) of `N28_2P2Goal` and the law at the first contact (`exists_pasts`)
give one countable family of fresh strands which serves every landing that ends an excursion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P2

/-- The chart behind a landing may be replaced by one with the same values on the closed half-plane. -/
theorem Behind.congr {W : Set ℂ} {p : ℝ → ℂ} {τ : ℝ} {f g : ℂ → ℂ} {c c' : Curve} (h : Behind W p τ f c)
    (hg : EqOn g f (closure H)) (hc : c' = c) : Behind W p τ g c' := by
  subst hc
  have hs : H ⊆ closure H := subset_closure
  have hr : ∀ x : ℝ, (x : ℂ) ∈ closure H := fun x => by
    have : (x : ℂ) ∈ QuantumZipper.Hbar := N27_4Fin.real_mem_Hbar x
    rwa [← N27_4Fin.closure_upper] at this
  refine ⟨h.closed, h.holo.congr fun z hz => hg (hs hz), h.cont.congr hg, h.inj.congr hg.symm, ?_, fun z hz => ?_,
    fun z hz => ?_, fun x => ?_, h.chord, ?_⟩
  · refine h.far.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self (closure H))] with z hz
    rw [hg hz]
  · rw [hg (hs hz)]; exact h.maps hz
  · rw [hg (hs hz)]; exact h.off z hz
  · rw [hg (hr x)]; exact h.rim x
  · obtain ⟨ρ, h1, h2, h3, h4, h5, h6⟩ := h.clock
    refine ⟨ρ, h1, h2, h3, h4, h5, fun t ht => ?_⟩
    rw [hg ?_]
    · exact h6 t ht
    · have h7 : c'.run (ρ t) ∈ closure half := h.chord.2.2.2 (N9_8.run_mem_trace c' _)
      generalize c'.run (ρ t) = z at h7 ⊢
      induction z using OnePoint.rec with
      | infty => exact hr 0
      | coe z =>
        have h8 : z ∈ QuantumZipper.Hbar := N1_1.mem_closure_half h7
        rwa [← N27_4Fin.closure_upper] at h8

/-- The whole passage of a proper ray fills the ray. -/
theorem earlier_one {A : Passage} {Γ : ℝ≥0 → ℂ} {τ : ℝ → ℝ≥0} (h : N27_4Fin.Rides A Γ ⊤ τ)
    (hf : Tendsto (fun s => ‖Γ s‖) atTop atTop) : A.earlier 1 = range Γ := by
  have hΓ : Continuous Γ := by
    have h1 := h.path
    simp only [ENNReal.coe_lt_top, ofPred_true] at h1
    exact continuousOn_univ.1 h1
  have hcl : IsClosed (range Γ) := by
    refine (Topology.IsClosedEmbedding.isClosedMap ?_).isClosed_range
    refine .of_continuous_injective_isClosedMap hΓ ?_ ?_
    · have h1 := h.inj
      simp only [ENNReal.coe_lt_top, ofPred_true] at h1
      exact injOn_univ.1 h1
    · refine (isProperMap_iff_tendsto_cocompact.2 ⟨hΓ, ?_⟩).isClosedMap
      rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded]
      refine hf.mono_left ?_
      exact cocompact_le_atTop
  refine Subset.antisymm (closure_minimal ?_ hcl) ?_
  · rintro _ ⟨u, ⟨hu, -⟩, rfl⟩
    rw [h.I] at hu
    exact ⟨τ u, (h.pos u ⟨hu.1.le, hu.2⟩).symm⟩
  · have h1 : Γ '' Ioi 0 ⊆ A.pos '' (A.I ∩ Iic 1) := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨u, hu, hut⟩ := h.surj t ENNReal.coe_lt_top
      have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun h2 => by
        rw [← h2, h.zero] at hut
        exact (show (0 : ℝ≥0) < t from ht).ne hut
      refine ⟨u, ⟨by rw [h.I]; exact ⟨hu0, hu.2⟩, hu.2.le⟩, by rw [h.pos u hu, hut]⟩
    refine Subset.trans ?_ (closure_mono h1)
    rintro _ ⟨t, rfl⟩
    refine image_closure_subset_closure_image hΓ ⟨t, ?_, rfl⟩
    rw [closure_Ioi]
    exact mem_Ici.2 bot_le

/-- Every chord of a fresh family is good. -/
theorem Fresh.good {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsFiniteMeasure P] {k m : ℝ}
    {s : Side} {c₀ : ℝ} {h : Ω → HField} {E : Set Ω} {z : Ω → Z} {f : Z → ℂ → ℂ} {α : Z → ℂ → ℝ}
    {x : Ω → Curve × HField} (hk : flowing k) (hm : -2 < m) (hF : Fresh P k m s c₀ h E z f α x) :
    ∀ᵐ ω ∂P, ω ∈ E → (x ω).1.Simple ∧ halfChord (x ω).1 := by
  have hl : (Word.one s 0 m).legal := N27_4Fin.one_legal hm
  have hr := N5_2.ready_of_legal hl
  have hP := N4_1.isProbabilityMeasure_paired hk.1 hr.1
  have h1 := N5_3Fin.legal_good ⟨hk.1, hk.2.le⟩ hl
  rw [← N15_6.paired_fst hk.1 hr.1] at h1
  have h2 : ∀ᵐ p ∂paired k (.one s 0 m), N5_3Fin.Good p.1 := ae_of_ae_map measurable_fst.aemeasurable h1
  have h3 : ∀ᵐ q ∂((P.restrict E).map z).prod (paired k (.one s 0 m)), N5_3Fin.Good q.2.1 :=
    Measure.quasiMeasurePreserving_snd.ae h2
  exact (ae_restrict_iff'₀ hF.me).1 (ae_of_ae_map (hF.mz.prodMk hF.mx) (hF.law.ae_le h3))

/-- The first contact of the lines of a gate, for both orders of the roots. -/
theorem gate_pasts {k : ℝ} (hk : flowing k) {α β : ℝ} {e : Side} (hg : (gateOf k 0 e.sign α β).ordered k e)
    (hw : ((gateOf k 0 e.sign α β).steps.word k 0 α).legal)
    (hw' : ((gateOf k 0 e.sign α β).steps.word k e.sign β).legal) {Γ Δ : HField → ℝ≥0 → ℂ} {ζ ξ : HField → ℝ≥0∞}
    (hL : N27_4Fin.OrderedLines k e (gateOf k 0 e.sign α β) Γ Δ ζ ξ) :
    ∃ m : ℝ, -2 < m ∧ ∃ (E : Set HField) (W : HField → ℂ → ℂ) (φ : HField → ℂ → ℝ) (s₀ t₀ : HField → ℝ≥0)
      (a : HField → Stage),
      N27_4Fin.World k e m (gateOf k 0 e.sign α β).steps.law id Γ Δ e.sign β E W φ s₀ t₀ a ∧
      (∀ᵐ ω ∂(gateOf k 0 e.sign α β).steps.law, ω ∈ E → ∃ (ψ : ℂ → ℂ) (φ' : ℂ → ℝ) (A B : Curve),
        N27_4Fin.Raw e (Γ ω) (Δ ω) 0 e.sign ψ φ' (s₀ ω) (t₀ ω) A B (Word.one e.opp 0 m) (a ω) ∧
          W ω = ψ ∘ N27_4Fin.markCoord e A) ∧
      ∃ (Y : Type) (_ : MeasurableSpace Y) (y : HField → Y) (F : Y → ℂ → ℂ) (b : Y → ℂ → ℝ),
        Past (gateOf k 0 e.sign α β).steps.law k β m e id E W φ a y F b := by
  have hP : IsProbabilityMeasure (gateOf k 0 e.sign α β).steps.law := N42_1Fin.prob_law hk hg.1.1
  have hχ : 0 < chi k := InteractingSLE.Sec4.chiC_pos hk.1 hk.2
  have hlam : 0 < lam k := N4_3.lam_pos hk.1
  have hgff := N27_4Fin.gff_law hg.1.1
  obtain ⟨s1, s2⟩ := N27_4Fin.side_cases hk hg
  cases e with
  | left =>
    have hs : Side.left.sign = -1 := rfl
    have h1 : β > α := (s1 rfl).2
    have hm : -2 < (β - α) * chi k / lam k - 2 := by
      linarith [div_pos (mul_pos (sub_pos.2 h1) hχ) hlam]
    have e1 : ∀ y < (-1 : ℝ), (gateOf k 0 Side.left.sign α β).steps.value y = -lam k - β * chi k := fun y hy => by
      exact (ite_eq_left (show 0 < (y - (0 + Side.left.sign) / 2) * (Side.left.sign - 0) by rw [hs]; linarith)).trans
        (by rw [ite_eq_left (show y < Side.left.sign by rw [hs]; exact hy)])
    have e2 : ∀ y > (0 : ℝ), (gateOf k 0 Side.left.sign α β).steps.value y = lam k - α * chi k := fun y hy => by
      exact (ite_eq_right (show ¬ 0 < (y - (0 + Side.left.sign) / 2) * (Side.left.sign - 0) by rw [hs]; linarith)).trans
        (by rw [ite_eq_right (show ¬ y < 0 by linarith)])
    obtain ⟨-, E, W, φ, s₀, t₀, a, H1, H2, H3⟩ := exists_pasts hk hg.1.1 (x₂ := -1) (x₁ := 0) (θ₁ := α) (θ₂ := β)
      (by norm_num) h1 e1 e2 hw' hw hgff hL.first hL.second
    exact ⟨_, hm, E, W, φ, s₀, t₀, a, H1, H2.mono fun ω h h' => by
        obtain ⟨ψ, φ', A, B, h3, h4, -⟩ := h h'; exact ⟨ψ, φ', A, B, h3, h4⟩, H3⟩
  | right =>
    have hs : Side.right.sign = 1 := rfl
    have h1 : β < α := (s2 rfl).2
    have hm : -2 < (α - β) * chi k / lam k - 2 := by
      linarith [div_pos (mul_pos (sub_pos.2 h1) hχ) hlam]
    have e1 : ∀ y < (0 : ℝ), (gateOf k 0 Side.right.sign α β).steps.value y = -lam k - α * chi k := fun y hy => by
      exact (ite_eq_right (show ¬ 0 < (y - (0 + Side.right.sign) / 2) * (Side.right.sign - 0) by rw [hs]; linarith)).trans
        (by rw [ite_eq_left (show y < 0 from hy)])
    have e2 : ∀ y > (1 : ℝ), (gateOf k 0 Side.right.sign α β).steps.value y = lam k - β * chi k := fun y hy => by
      exact (ite_eq_left (show 0 < (y - (0 + Side.right.sign) / 2) * (Side.right.sign - 0) by rw [hs]; linarith)).trans
        (by rw [ite_eq_right (show ¬ y < Side.right.sign by rw [hs]; linarith)])
    obtain ⟨⟨E, W, φ, s₀, t₀, a, H1, H2, H3⟩, -⟩ := exists_pasts hk hg.1.1 (x₂ := 0) (x₁ := 1) (θ₁ := β) (θ₂ := α)
      (by norm_num) h1 e1 e2 hw hw' hgff hL.second hL.first
    exact ⟨_, hm, E, W, φ, s₀, t₀, a, H1, H2.mono fun ω h h' => by
        obtain ⟨ψ, φ', A, B, h3, h4, -⟩ := h h'; exact ⟨ψ, φ', A, B, h3, h4⟩, H3⟩

/-- **The strands behind the landings of a gate**, from the four parts. -/
theorem gate_strands_of (hA : SceneGoal) (hB : StepGoal) (hC : FamilyGoal) (hD : GateGoal) {k : ℝ} (hk : flowing k)
    {α β : ℝ} {e : Side} (hg : (gateOf k 0 e.sign α β).ordered k e) :
    ∃ (m : ℝ) (Z : Type) (_ : MeasurableSpace Z) (E : ℕ → Set HField) (z : ℕ → HField → Z) (f : ℕ → Z → ℂ → ℂ)
      (a : ℕ → Z → ℂ → ℝ) (x : ℕ → HField → Curve × HField), -2 < m ∧
      (∀ i, Fresh (gateOf k 0 e.sign α β).steps.law k m e.opp (β * chi k) id (E i) (z i) (f i) (a i) (x i)) ∧
      ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law,
        let a := (gateOf k 0 e.sign α β).first k h; let b := (gateOf k 0 e.sign α β).second k h
        ∀ τ ∈ Ioo (0 : ℝ) 1, b.pos τ ∈ a.earlier 1 → (∃ r ∈ Ioo 0 τ, ∀ v ∈ Ioo r τ, b.pos v ∉ a.earlier 1) →
          ∃ i, h ∈ E i ∧ Behind (a.earlier 1 ∪ b.earlier τ) b.pos τ (f i (z i h)) (x i h).1 := by
  have hP : IsProbabilityMeasure (gateOf k 0 e.sign α β).steps.law := N42_1Fin.prob_law hk hg.1.1
  have hgff := N27_4Fin.gff_law hg.1.1
  obtain ⟨hw, hw', hbtw⟩ := hD k α β e hk hg
  obtain ⟨Γ, Δ, ζ, ξ, hL⟩ := N27_4Fin.exists_orderedLines hk hg
  obtain ⟨m, hm, E, W, φ, s₀, t₀, a, hW, hR, Y, _, y, F, b, hY⟩ := gate_pasts hk hg hw hw' hL
  obtain ⟨Z, _, E', z, f, γ, x, hF, hS⟩ := hC HField Y _ k β m e id E W φ a y F b hk hm hW.mE.nullMeasurableSet
    hW.plate hY
  refine ⟨m, Z, inferInstance, E', z, f, γ, x, hm, hF, ?_⟩
  have fΓ := N27_4Fin.ae_full hk hg.1.1 hgff hw hL.first
  have fΔ := N27_4Fin.ae_full hk hg.1.1 hgff hw' hL.second
  filter_upwards [fΓ, fΔ, hbtw Γ Δ ζ ξ hL, hL.rides, hL.start, hW.hit, hR, hW.futures, hS,
    ae_all_iff.2 fun i => (hF i).good hk hm] with h g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 A B τ hτ hc hex
  obtain ⟨⟨τa, ra⟩, τb, rb⟩ := g4
  rw [g1.1] at ra
  rw [g2.1] at rb
  have hΓf : Tendsto (fun s => ‖Γ h s‖) atTop atTop := g1.2.1.2.2.2
  have hEA : A.earlier 1 = range (Γ h) := earlier_one ra hΓf
  have hτ' : τ ∈ Ico (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have hpos : B.pos τ = Δ h (τb τ) := rb.pos τ hτ'
  obtain ⟨s, hs⟩ : B.pos τ ∈ range (Γ h) := hEA ▸ hc
  rw [hpos] at hs
  have hE : h ∈ E := g6 ⟨s, _, hs⟩
  obtain ⟨ψ, φ', A₀, B₀, h1, h2⟩ := g7 hE
  have hexc : ∃ r < τb τ, ∀ v ∈ Ioo r (τb τ), Δ h v ∉ range (Γ h) := by
    obtain ⟨r, hr, h3⟩ := hex
    have hr' : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans hτ.2⟩
    refine ⟨τb r, rb.mono hr' hτ' hr.2, fun v hv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := rb.surj v ENNReal.coe_lt_top
    have h4 : u ∈ Ioo r τ := ⟨(rb.mono.lt_iff_lt hr' hu).1 hv.1, (rb.mono.lt_iff_lt hu hτ').1 hv.2⟩
    rw [← rb.pos u hu, ← hEA]
    exact h3 u h4
  obtain ⟨g11, g12⟩ := g9 hE
  rcases hA e _ _ _ _ _ _ _ _ _ _ _ _ h1 g3.1 g3.2 s _ hs hexc with ⟨β', s₁, κ, hv⟩ | ⟨q, hq, hv⟩
  · obtain ⟨i, hi, h3, h4⟩ := g11
    have hgood := g10 i hi
    rw [h4] at hgood
    refine ⟨i, hi, ?_⟩
    rw [← h2] at hv
    exact (hB e _ _ _ _ _ _ _ _ _ A B τa τb τ hv g5.2.1 hΓf h1.reg.gen h1.life hgood.1 hgood.2 ra rb hτ rfl).congr
      h3 h4
  · obtain ⟨i, hi, h3, h4⟩ := g12 q hq
    have hgood := g10 i hi
    obtain ⟨b', hb'⟩ := g8 hE _ (N27_4Fin.lands_end (m := m) h1.reg.cont h1.life hq)
    rw [h4, ← hb'.path] at hgood
    obtain ⟨β', s₁, κ, hv⟩ := hv b' hb'
    refine ⟨i, hi, ?_⟩
    rw [← h2] at hv
    have hl : b'.life = ⊤ := by rw [hb'.life, h1.life]; exact ENNReal.top_sub_coe
    exact (hB e _ _ _ _ _ _ _ _ _ A B τa τb τ hv g5.2.1 hΓf hb'.gen hl hgood.1 hgood.2 ra rb hτ rfl).congr
      h3 (h4.trans hb'.path.symm)

end IGBlueprint.Lib.N28_2P2
