import IGBlueprint.Lib.N7_4FinAV

/-!
# Node 7.4: the balance of the line and its shields

`bi_one`, `bi_two`: given the shields, the line has the law of the redraw, as an identity of means over the
restricted law, for one and for two required sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical ProbabilityTheory

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Emb Side1 realPt_mem sign_ne sign_opp realPt_zero)
open IGBlueprint.Lib.N9_4Fin (Btw measurable_shields)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {q : Profile} {D : Set Shields} {Λ : Kernel Shields Curve}

/-- The payoff on the good shields. -/
def GD (D : Set Shields) (G : Curve × Walks → ℝ≥0∞) (z : Curve × Walks) : ℝ≥0∞ :=
  if shields z.2 ∈ D then G z else 0

/-- The payoff after the redraw. -/
def RG (Λ : Kernel Shields Curve) (G : Curve × Walks → ℝ≥0∞) (z : Curve × Walks) : ℝ≥0∞ :=
  ∫⁻ c, G (c, z.2) ∂Λ (shields z.2)

theorem measurable_GD (hD : MeasurableSet D) {G : Curve × Walks → ℝ≥0∞} (hG : Measurable G) : Measurable (GD D G) :=
  Measurable.ite ((measurable_shields.comp measurable_snd) hD) hG measurable_const

theorem measurable_RG (hR : IsFiniteKernel Λ) {G : Curve × Walks → ℝ≥0∞} (hG : Measurable G) : Measurable (RG Λ G) := by
  have hm : Measurable fun z : Curve × Walks => shields z.2 := measurable_shields.comp measurable_snd
  exact Measurable.lintegral_kernel_prod_right' (κ := Λ.comap _ hm)
    (f := fun x : (Curve × Walks) × Curve => G (x.2, x.1.2))
    (hG.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))

/-- **In the last region the line has the law of the redraw.** -/
theorem last_eq (hk : ordinary k) (hq : q.valid) (h : Rdk k q D Λ) {f g : SphereMap} (hf : Emb f) (hg : Emb g)
    (h0 : g (pt 0) = pt 0) {G : Curve × Walks → ℝ≥0∞} (hG : Measurable G) {W : Walks}
    (hW : Btw (shields W).1 (shields W).2 (Uc f g)) :
    ∫⁻ m, GD D G (imgB (bk f, changeEnds (m.map g)), W) ∂(ZP (q.one.map Side.opp) q.r).restricted k =
      ∫⁻ m, GD D (RG Λ G) (imgB (bk f, changeEnds (m.map g)), W) ∂(ZP (q.one.map Side.opp) q.r).restricted k := by
  by_cases hD : shields W ∈ D
  · have e1 : ∀ (G : Curve × Walks → ℝ≥0∞) c, GD D G (c, W) = G (c, W) := fun G c => ite_eq_left hD
    simp only [e1]
    obtain ⟨a, ha⟩ := last_mean hk hq
    have hp := (redraw_prob hk hq (shields W))
    have e2 : q.redraw k (shields W) = inChart (Uc f g) (adjLaw k (q.redrawWeight k .left) (q.redrawWeight k .right)) :=
      btw_redraw hk hq (h.left _ hD) (h.right _ hD) hW
    rw [ha f g hf hg h0 (fun c => G (c, W)) (hG.comp measurable_prodMk_right), ← e2]
    have e3 : ∀ c, RG Λ G (c, W) = ∫⁻ c, G (c, W) ∂q.redraw k (shields W) := fun c => by rw [h.eq _ hD]; rfl
    simp only [e3]
    have h4 := ha f g hf hg h0 (fun _ => ∫⁻ c, G (c, W) ∂q.redraw k (shields W)) measurable_const
    rw [h4, ← e2, lintegral_const, measure_univ, mul_one]
  · have e1 : ∀ (G : Curve × Walks → ℝ≥0∞) c, GD D G (c, W) = 0 := fun G c => ite_eq_right hD
    simp only [e1]

/-- The balance on the good shields gives the balance. -/
theorem bi_of (hAE : ∀ᵐ M ∂q.restricted k, ∀ᵐ W ∂q.K k M, shields W ∈ D) {G : Curve × Walks → ℝ≥0∞}
    (h : ∫⁻ M, ∫⁻ W, GD D G (M, W) ∂q.K k M ∂q.restricted k =
      ∫⁻ M, ∫⁻ W, GD D (RG Λ G) (M, W) ∂q.K k M ∂q.restricted k) :
    ∫⁻ M, ∫⁻ W, G (M, W) ∂q.K k M ∂q.restricted k = ∫⁻ M, ∫⁻ W, RG Λ G (M, W) ∂q.K k M ∂q.restricted k := by
  have e : ∀ G : Curve × Walks → ℝ≥0∞, ∫⁻ M, ∫⁻ W, GD D G (M, W) ∂q.K k M ∂q.restricted k =
      ∫⁻ M, ∫⁻ W, G (M, W) ∂q.K k M ∂q.restricted k := fun G =>
    lintegral_congr_ae (hAE.mono fun M hM => lintegral_congr_ae (hM.mono fun W hW => ite_eq_left hW))
  rw [← e G, ← e (RG Λ G), h]

instance : IsFiniteKernel (KK k q) := by unfold KK; infer_instance

/-- The indicator of the bad shields. -/
def bad (D : Set Shields) (z : Curve × Walks) : ℝ≥0∞ := if shields z.2 ∈ D then 0 else 1

theorem measurable_bad (hD : MeasurableSet D) : Measurable (bad D) :=
  Measurable.ite ((measurable_shields.comp measurable_snd) hD) measurable_const measurable_const

theorem ae_good (hk : ordinary k) (hq : q.valid) (he : q.endsOK)
    (hz : ∀ d, q.required d → ∀ i, (q.wall d).diff i ≠ 0) (hD : MeasurableSet D)
    (h2 : ∫⁻ M, ∫⁻ W, bad D (M, W) ∂q.K k M ∂q.restricted k = 0) :
    ∀ᵐ M ∂q.restricted k, ∀ᵐ W ∂q.K k M, shields W ∈ D := by
  have h4 : Measurable fun M => ∫⁻ W, bad D (M, W) ∂KK k q M :=
    Measurable.lintegral_kernel_prod_right' (κ := KK k q) (measurable_bad hD)
  have hae := K_ae hk hq he hz
  have h5 : ∫⁻ M, ∫⁻ W, bad D (M, W) ∂KK k q M ∂q.restricted k = 0 :=
    (lintegral_congr_ae (hae.mono fun M hM => by simp only [hM])).trans h2
  have h3 := (lintegral_eq_zero_iff h4).1 h5
  filter_upwards [h3, hae] with M h4 h5
  rw [h5]
  have h6 : Measurable fun W => bad D (M, W) := (measurable_bad hD).comp measurable_prodMk_left
  filter_upwards [(lintegral_eq_zero_iff h6).1 h4] with W hW
  by_contra h6
  have h7 : bad D (M, W) = 1 := ite_eq_right h6
  exact one_ne_zero (h7.symm.trans hW)

/-! ### One required side -/

/-- The arcs on a side without a wall. -/
def ρ (s : Side) : WalkPair := (alongRay s, (alongRay s).rev)

theorem K_one (h1 : ∀ d, q.required d ↔ d = s) {F : Walks → ℝ≥0∞} (hF : Measurable F) (M : Curve) :
    ∫⁻ W, F W ∂q.K k M = ∫⁻ x, F (mkS s x (ρ s.opp)) ∂bufferedWalks k s (q.wall s) M := by
  have e1 : q.sideKernel k s M = bufferedWalks k s (q.wall s) M := ite_eq_left ((h1 s).2 rfl)
  have e2 : q.sideKernel k s.opp M = Measure.dirac (ρ s.opp) :=
    ite_eq_right fun h => N7_3Fin.sign_ne s (by have := (h1 _).1 h; cases s <;> cases this)
  have p1 : IsProbabilityMeasure (bufferedWalks k s (q.wall s) M) := e1 ▸ sidek_prob M
  unfold Profile.K
  rw [lintegral_prod _ hF.aemeasurable]
  cases s
  · rw [e1]
    refine lintegral_congr fun x => ?_
    rw [show q.sideKernel k .right M = _ from e2]
    exact lintegral_dirac' _ (hF.comp measurable_prodMk_left)
  · rw [e1, show q.sideKernel k .left M = _ from e2]
    exact lintegral_dirac' _ hF.lintegral_prod_right'

theorem shields_mk (x y : WalkPair) : shields (mkS s x y) = mkS s (shield x) (shield y) := by cases s <;> rfl

theorem shield_ρ (d : Side) : shield (ρ d) = alongRay d := N6_5Fin.rev_rev _

theorem ray_base {A : Curve} (h : Side1 s A (incident A s.opp.sign)) :
    ret s A '' s.opp.physicalRay = s.opp.physicalRay := by
  have := h.base
  rwa [Pocket.base, h.side] at this

theorem arc_bank {A : Curve} (h : Side1 s A (incident A s.opp.sign)) : ret s A '' s.physicalRay = A.openTrace :=
  N9_3Fin.S1.bank_opp h

/-- The shields of the last region, one side. -/
theorem btw_one {A C : Curve} (hA : Side1 s A (incident A s.opp.sign))
    (hC : Side1 s.opp C (incident C s.opp.opp.sign)) :
    Btw (shields (mkS s (A, imgB (bk (ret s A ∘ exchange), C)) (ρ s.opp))).1
      (shields (mkS s (A, imgB (bk (ret s A ∘ exchange), C)) (ρ s.opp))).2 (Uc (ret s A) (ret s.opp C)) ∧
    shields (mkS s (A, imgB (bk (ret s A ∘ exchange), C)) (ρ s.opp)) ∈ D1 s := by
  have hf : Emb (ret s A) := hA.emb
  have hg : Emb (ret s.opp C) := hC.emb
  have hC' := hC.walk.sub
  have hL : shield (A, imgB (bk (ret s A ∘ exchange), C)) = (changeEnds C).map (ret s A) := shield_form hf hC'
  rw [shields_mk, hL, shield_ρ]
  constructor
  · refine btw_mk (uc_emb hf hg hC.ends.1) (uc_zero hA.ends.1 hg) (bank_shield hf hC' hC.simple (arc_bank hC)) ?_
    rw [uc_bank, ray_base hC, N9_4Fin.exch_ray, N9_4Fin.opp2, N9_4Fin.ray_open_trace]
    exact ray_base hA
  · obtain ⟨l1, l2⟩ := line_side hC
    rw [opp_opp] at l2
    obtain ⟨l3, l4⟩ := ends_line l1 l2
    obtain ⟨l5, l6⟩ := (kp_ret hA).line l3 l4
    unfold D1
    rw [mem_ofPred_eq, sel_mk]
    exact ⟨⟨⟨l5.zero, l6.1, l5.sub⟩, l6.2.1⟩, l6, rfl⟩

theorem measurable_mk (s : Side) : Measurable fun p : Curve × WalkPair => ((p.1, mkS s p.2 (ρ s.opp)) : Curve × Walks) := by
  cases s
  · exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  · exact measurable_fst.prodMk (measurable_const.prodMk measurable_snd)

/-- One required side: from the last region to the walks. -/
theorem one_form (hk : ordinary k) (hPL : ∀ s, HasPair k s) (hq : q.valid) (he : q.endsOK)
    (h1 : ∀ d, q.required d ↔ d = s) (hz : ∀ d, q.required d → ∀ i, (q.wall d).diff i ≠ 0)
    {G G' : Curve × Walks → ℝ≥0∞} (hG : Measurable G) (hG' : Measurable G')
    (h : ∀ A C, Side1 s A (incident A s.opp.sign) → Side1 s.opp C (incident C s.opp.opp.sign) →
      ∫⁻ m, G (imgB (bk (ret s A), changeEnds (m.map (ret s.opp C))),
          mkS s (A, imgB (bk (ret s A ∘ exchange), C)) (ρ s.opp)) ∂(ZP (q.one.map Side.opp) q.r).restricted k =
      ∫⁻ m, G' (imgB (bk (ret s A), changeEnds (m.map (ret s.opp C))),
          mkS s (A, imgB (bk (ret s A ∘ exchange), C)) (ρ s.opp)) ∂(ZP (q.one.map Side.opp) q.r).restricted k) :
    ∫⁻ M, ∫⁻ W, G (M, W) ∂q.K k M ∂q.restricted k = ∫⁻ M, ∫⁻ W, G' (M, W) ∂q.K k M ∂q.restricted k := by
  have form : ∀ {G : Curve × Walks → ℝ≥0∞}, Measurable G → ∫⁻ M, ∫⁻ W, G (M, W) ∂q.K k M ∂q.restricted k =
      ∫⁻ M, ∫⁻ x, G (M, mkS s x (ρ s.opp)) ∂bufferedWalks k s (q.wall s) M ∂q.restricted k := fun {G} hG =>
    lintegral_congr fun M => K_one h1 (hG.comp measurable_prodMk_left) M
  rw [form hG, form hG']
  have m1 : Measurable fun p : Curve × WalkPair => G (p.1, mkS s p.2 (ρ s.opp)) := hG.comp (measurable_mk s)
  have m2 : Measurable fun p : Curve × WalkPair => G' (p.1, mkS s p.2 (ρ s.opp)) := hG'.comp (measurable_mk s)
  exact one_core hk hPL hq he h1 (hz s ((h1 s).2 rfl)) m1 m2 h

theorem one_ae (hk : ordinary k) (hPL : ∀ s, HasPair k s) (hq : q.valid) (he : q.endsOK)
    (h1 : ∀ d, q.required d ↔ d = s) (hz : ∀ d, q.required d → ∀ i, (q.wall d).diff i ≠ 0)
    (hD : MeasurableSet (D1 s)) : ∀ᵐ M ∂q.restricted k, ∀ᵐ W ∂q.K k M, shields W ∈ D1 s := by
  refine ae_good hk hq he hz hD ?_
  have h2 := one_form hk hPL hq he h1 hz (measurable_bad hD) (G' := fun _ => 0) measurable_const
    fun A C hA hC => lintegral_congr fun m => ite_eq_left (btw_one hA hC).2
  rw [h2]
  simp only [lintegral_zero]

/-- **The balance with one required side.** -/
theorem bi_one (hk : ordinary k) (hPL : ∀ s, HasPair k s) (hq : q.valid) (he : q.endsOK)
    (h1 : ∀ d, q.required d ↔ d = s) (hz : ∀ d, q.required d → ∀ i, (q.wall d).diff i ≠ 0) (hR : Rdk k q (D1 s) Λ)
    {G : Curve × Walks → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ M, ∫⁻ W, G (M, W) ∂q.K k M ∂q.restricted k = ∫⁻ M, ∫⁻ W, RG Λ G (M, W) ∂q.K k M ∂q.restricted k := by
  refine bi_of (one_ae hk hPL hq he h1 hz hR.meas) ?_
  have m1 := measurable_GD hR.meas hG
  have m2 := measurable_GD hR.meas (measurable_RG hR.fin hG)
  exact one_form hk hPL hq he h1 hz m1 m2 fun A C hA hC =>
    last_eq hk hq hR hA.emb hC.emb hC.ends.1 hG (btw_one hA hC).1

end IGBlueprint.Lib.N7_4Fin
