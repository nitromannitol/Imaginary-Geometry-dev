import IGBlueprint.Lib.N48_2FinRsp
import IGBlueprint.Lib.N48_2FinBnk
import IGBlueprint.Lib.N48_2FinLaw
import IGBlueprint.Lib.N48_3FinKrc
import IGBlueprint.Lib.N30_4FinEneLim

/-!
# Node 48.2: the boundary values of the mean in the chart of a disk

`pre_win`: the preimage of a random open set by a random chart is measurable. `bnd_fib`: let the field in the chart of a disk have the plain law. Then the
mean in this chart has the plain boundary values off the rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function Metric
open scoped Real Classical ENNReal
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N32_3Fin (Ker)

theorem pre_win {Ω : Type} [MeasurableSpace Ω] {ψ : Ω → ℂ → ℂ} {O : Ω → Window} (hc : ∀ x, ContinuousOn (ψ x) H)
    (hψ : ∀ w ∈ H, Measurable fun x => ψ x w) (hO : Measurable O) : Measurable fun x => win {w | w ∈ H ∧ ψ x w ∈ points (O x)} := by
  have ho : ∀ x, IsOpen {w | w ∈ H ∧ ψ x w ∈ points (O x)} := fun x => (hc x).isOpen_inter_preimage isOpen_H (O x).isOpen
  refine N34_5FinPrj.meas_of_sub fun C hC => ?_
  have e0 : ∀ x, points (win {w | w ∈ H ∧ ψ x w ∈ points (O x)}) = {w | w ∈ H ∧ ψ x w ∈ points (O x)} := fun x => (ho x).interior_eq
  simp only [e0]
  by_cases hCH : C ⊆ H
  swap
  · have : {x : Ω | C ⊆ {w | w ∈ H ∧ ψ x w ∈ points (O x)}} = ∅ := eq_empty_of_forall_notMem fun x hx => hCH fun w hw => (hx hw).1
    rw [this]; exact .empty
  obtain ⟨D, hDC, hDc, hCD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace C).exists_countable_dense_subset
  set a : ℕ → ℂ := TopologicalSpace.denseSeq ℂ with ha
  have pos : ∀ e : ℕ, (0 : ℝ) < 1 / ((e : ℝ) + 1) := pos_j
  have e1 : {x : Ω | C ⊆ {w | w ∈ H ∧ ψ x w ∈ points (O x)}} =
      ⋃ e : ℕ, ⋂ c ∈ D, ⋃ n : ℕ, {x | ‖ψ x c - a n‖ < 1 / ((e : ℝ) + 1)} ∩ O ⁻¹' {V : Window | closedBall (a n) (2 * (1 / ((e : ℝ) + 1))) ⊆ points V} := by
    ext x
    simp only [mem_iUnion, mem_iInter, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    constructor
    · intro h
      have h1 : ψ x '' C ⊆ points (O x) := by rintro _ ⟨w, hw, rfl⟩; exact (h hw).2
      obtain ⟨δ, hδ, h2⟩ := (hC.image_of_continuousOn ((hc x).mono hCH)).exists_cthickening_subset_open (O x).isOpen h1
      obtain ⟨e, he⟩ := exists_nat_one_div_lt (show 0 < δ / 3 by linarith)
      refine ⟨e, fun c hcD => ?_⟩
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open isOpen_ball ⟨_, mem_ball_self (x := ψ x c) (pos e)⟩
      have h3 : ‖ψ x c - a n‖ < 1 / ((e : ℝ) + 1) := by rw [← dist_eq_norm, dist_comm]; exact mem_ball.1 hn
      refine ⟨n, h3, fun p hp => h2 (mem_cthickening_of_dist_le p _ δ _ (mem_image_of_mem _ (hDC hcD)) ?_)⟩
      rw [dist_eq_norm]
      have h4 := mem_closedBall_iff_norm.1 hp
      have h5 : p - ψ x c = (p - a n) - (ψ x c - a n) := by ring
      rw [h5]
      exact (norm_sub_le _ _).trans (by linarith)
    · rintro ⟨e, h⟩ w hw
      refine ⟨hCH hw, ?_⟩
      have h1 : ContinuousWithinAt (ψ x) D w := ((hc x) w (hCH hw)).mono (hDC.trans hCH)
      have : (𝓝[D] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hCD hw)
      obtain ⟨c, h2, hcD⟩ := ((h1.eventually (ball_mem_nhds _ (pos e))).and self_mem_nhdsWithin).exists
      obtain ⟨n, h3, h4⟩ := h c hcD
      refine h4 (mem_closedBall_iff_norm.2 ?_)
      have h5 : ψ x w - a n = (ψ x c - a n) - (ψ x c - ψ x w) := by ring
      rw [h5]
      exact (norm_sub_le _ _).trans (by have := mem_ball_iff_norm.1 h2; linarith)
  rw [e1]
  refine .iUnion fun e => .biInter hDc fun c hcD => .iUnion fun n => .inter ?_ (hO (N4_7Inv.measurableSet_compact_sub (isCompact_closedBall _ _)))
  exact measurableSet_lt ((hψ c (hCH (hDC hcD))).sub_const _).norm measurable_const

theorem plain_mean' (K : ℝ) : N43_5Fin.Mean (plainHeights K).mean := by
  have hv : (plainHeights K).valid := fun x hx => by
    have hx0 : x ≠ 0 := by simpa [plainHeights] using hx
    rcases lt_or_gt_of_ne hx0 with h | h
    · filter_upwards [gt_mem_nhds h] with z hz; simp [plainHeights, h, hz]
    · filter_upwards [lt_mem_nhds h] with z hz; simp [plainHeights, not_lt.2 h.le, not_lt.2 (le_of_lt hz)]
  have h1 := N25_6Fin.mean_spec hv
  exact ⟨h1.1, h1.2.1⟩

section
variable {Ω Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
variable {r : Ω → Y} {H₀ M : Ω → PlaneField} {O : Ω → Window} {ψ : Y → ℂ → ℂ} {β : Y → ℂ → ℝ} {V : Y → Window} {E : Set Y}

theorem harm_cont {b : ℂ → ℝ} (hb : Harmonic H b) : ContinuousOn b H := fun w hw => (hb w hw).1.continuousAt.continuousWithinAt

omit [IsProbabilityMeasure P] in
/-- A field in a chart which is read from the record. -/
theorem pull_aem (hr : Measurable r) (g1 : ∀ y, IsConformalBijection (ψ y) (hWin : Set ℂ) (V y : Set ℂ)) (g2 : ∀ y, Harmonic H (β y))
    (m1 : ∀ w ∈ H, Measurable fun y => ψ y w) (m2 : ∀ w ∈ H, Measurable fun y => β y w) {T : Ω → PlaneField} (hT : AEMeasurable T P) :
    AEMeasurable (fun x => pullAdd hWin (ψ (r x)) (β (r x)) (T x)) P :=
  (pull_meas (fun y => ⟨(g1 y).1, (g1 y).2.injOn, harm_cont (g2 y)⟩) m1 m2).comp_aemeasurable (hr.aemeasurable.prodMk hT)

/-- The conditional law in the chart. -/
theorem green_core (hr : Measurable r) (hH : AEMeasurable H₀ P) (hK : Ker P r H₀ M O) (hE : MeasurableSet E)
    (g1 : ∀ y, IsConformalBijection (ψ y) (hWin : Set ℂ) (V y : Set ℂ)) (g2 : ∀ y, Harmonic H (β y))
    (m1 : ∀ w ∈ H, Measurable fun y => ψ y w) (m2 : ∀ w ∈ H, Measurable fun y => β y w)
    (hcl : ∀ᵐ x ∂P, r x ∈ E → ∀ p ∈ points (O x), p ∈ closure (points (V (r x))) → p ∈ points (V (r x))) :
    GreenGiven (P.restrict (r ⁻¹' E)) (readSigma P r) (fun x => pullAdd hWin (ψ (r x)) (β (r x)) (H₀ x))
      (fun x => pullAdd hWin (ψ (r x)) (β (r x)) (M x)) fun x => {w | w ∈ H ∧ ψ (r x) w ∈ points (O x)} := by
  have hac : P.restrict (r ⁻¹' E) ≪ P := Measure.restrict_le_self.absolutelyContinuous
  have hle : readSigma P r ≤ mΩ := N30_2Ker.readSigma_le r
  refine ⟨(pull_aem hr g1 g2 m1 m2 hK.law.1).mono_ac hac, fun B hB => ?_, fun φ => ?_⟩
  · obtain ⟨-, f, hf, hfe⟩ := hK.mean
    have mF := pull_meas (fun y => ⟨(g1 y).1, (g1 y).2.injOn, harm_cont (g2 y)⟩) m1 m2
    have hm : Measurable fun y => pullAdd hWin (ψ y) (β y) (f y) := mF.comp (measurable_id.prodMk hf)
    refine ⟨r ⁻¹' ((fun y => pullAdd hWin (ψ y) (β y) (f y)) ⁻¹' B), N22_1Fin.mem_readSigma.2 ⟨hr (hm hB), _, hm hB, ae_of_all _ fun _ => Iff.rfl⟩, ?_⟩
    filter_upwards [hac.ae_le hfe] with x hx
    show pullAdd hWin (ψ (r x)) (β (r x)) (M x) ∈ B ↔ pullAdd hWin (ψ (r x)) (β (r x)) (f (r x)) ∈ B
    rw [hx]
  · have hEG : MeasurableSet[readSigma P r] (r ⁻¹' E) := N22_1Fin.mem_readSigma.2 ⟨hr hE, E, hE, ae_of_all _ fun _ => Iff.rfl⟩
    have hint : Integrable (fun x => cis (pullAdd hWin (ψ (r x)) (β (r x)) (H₀ x) φ)) P :=
      Integrable.of_bound ((meas_cis_apply φ).comp_aemeasurable (pull_aem hr g1 g2 m1 m2 hH)).aestronglyMeasurable 1
        (ae_of_all _ fun _ => (N27_1Fin.norm_cis_one _).le)
    refine (condExp_restrict_ae_eq_restrict hle hEG hint).trans ((ae_restrict_iff' (hr hE)).2 ?_)
    exact pull_green hH hr.aemeasurable hK.adm hK.law g1 m1 (fun y => harm_cont (g2 y)) m2 hcl φ

/-- **The boundary values**, for charts which are read from the record. -/
theorem bnd_core (hr : Measurable r) (hH : AEMeasurable H₀ P) (hK : Ker P r H₀ M O) (hharm : ∀ᵐ x ∂P, HarmonicDist (M x) (points (O x)))
    (hE : MeasurableSet E) (g1 : ∀ y, IsConformalBijection (ψ y) (hWin : Set ℂ) (V y : Set ℂ)) (g2 : ∀ y, Harmonic H (β y))
    (m1 : ∀ w ∈ H, Measurable fun y => ψ y w) (m2 : ∀ w ∈ H, Measurable fun y => β y w)
    (hcl : ∀ᵐ x ∂P, r x ∈ E → ∀ p ∈ points (O x), p ∈ closure (points (V (r x))) → p ∈ points (V (r x))) {K : ℝ}
    (hlaw : (P.restrict (r ⁻¹' E)).map (fun x => pullAdd hWin (ψ (r x)) (β (r x)) (H₀ x)) = P (r ⁻¹' E) • (plainHeights K).law) :
    ∀ᵐ x ∂P, r x ∈ E → Bnd K {w | ψ (r x) w ∉ points (O x)} (pullAdd hWin (ψ (r x)) (β (r x)) (M x)) := by
  by_cases h0 : P (r ⁻¹' E) = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxE using absurd hxE hx
  have hne : P (r ⁻¹' E) ≠ ∞ := measure_ne_top _ _
  have hle : readSigma P r ≤ mΩ := N30_2Ker.readSigma_le r
  set P' : Measure Ω := (P (r ⁻¹' E))⁻¹ • P.restrict (r ⁻¹' E) with hP'
  have hprob : IsProbabilityMeasure P' := ⟨by
    rw [hP', Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 hne]⟩
  have hac0 : P' ≪ P.restrict (r ⁻¹' E) := Measure.smul_absolutelyContinuous
  have hac : P' ≪ P := hac0.trans Measure.restrict_le_self.absolutelyContinuous
  have hback : ∀ {p : Ω → Prop}, (∀ᵐ x ∂P', p x) → ∀ᵐ x ∂P, r x ∈ E → p x := fun {p} h => by
    have h2 : ∀ᵐ x ∂P.restrict (r ⁻¹' E), p x := by
      rw [hP'] at h
      exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 hne)).1 h
    exact (ae_restrict_iff' (hr hE)).1 h2
  have hD0 := (pull_aem hr g1 g2 m1 m2 hH).mono_ac (ν := P.restrict (r ⁻¹' E)) Measure.restrict_le_self.absolutelyContinuous
  have hDm := hD0.mono_ac hac0
  have hN := green_core hr hH hK hE g1 g2 m1 m2 hcl
  have hN' := N30_4FinEne.green_scale hle hD0 hN
    (ENNReal.inv_ne_zero.2 hne) (ENNReal.inv_ne_top.2 h0)
  -- the field with a measurable version
  have hm := plain_mean' K
  have hloc := N37_3Cy.locInt_harmH hm.1
  have hgff : GFF P' (hDm.mk _) (plainHeights K).mean := by
    refine N22_1Fin.gff_map (h := id) (P := gffLaw hWin (plainHeights K).mean) hloc (N25_2.gff_gffLaw N7_1F.hWin_adm hloc) hprob hDm.measurable_mk ?_
    rw [Measure.map_id, ← Measure.map_congr hDm.ae_eq_mk, hP', Measure.map_smul, hlaw, smul_smul, ENNReal.inv_mul_cancel h0 hne, one_smul]
    · rfl
    · exact hD0
  have hset : ∀ x, H \ {w | ψ (r x) w ∉ points (O x)} = {w | w ∈ H ∧ ψ (r x) w ∈ points (O x)} := fun x => by
    ext w; exact and_congr_right fun _ => not_not
  have hG : GreenGiven P' (readSigma P r) (hDm.mk _) (fun x => pullAdd hWin (ψ (r x)) (β (r x)) (M x)) fun x => H \ {w | ψ (r x) w ∉ points (O x)} := by
    simp only [hset]
    refine ⟨hN'.1, hN'.2.1, fun φ => (condExp_congr_ae ?_).trans (hN'.2.2 φ)⟩
    filter_upwards [hDm.ae_eq_mk] with x hx
    rw [← hx]
  have hrec : Recorded P' (readSigma P r) fun x => N43_5Fin.wdw {w | ψ (r x) w ∉ points (O x)} := by
    obtain ⟨-, f, hf, hfe⟩ := hK.dom
    have h2 : Measurable fun y => win {w | w ∈ H ∧ ψ y w ∈ points (f y)} := pre_win (fun y => (g1 y).1.continuousOn) m1 hf
    have h3 : ∀ᵐ x ∂P', N43_5Fin.wdw {w | ψ (r x) w ∉ points (O x)} = win {w | w ∈ H ∧ ψ (r x) w ∈ points (f (r x))} := by
      filter_upwards [hac.ae_le hfe] with x hx
      unfold N43_5Fin.wdw
      rw [hset, hx]
    refine ⟨((h2.comp hr).aemeasurable).congr (h3.mono fun _ h => h.symm), fun B hB => ?_⟩
    refine ⟨r ⁻¹' ((fun y => win {w | w ∈ H ∧ ψ y w ∈ points (f y)}) ⁻¹' B), N22_1Fin.mem_readSigma.2 ⟨hr (h2 hB), _, h2 hB, ae_of_all _ fun _ => Iff.rfl⟩, ?_⟩
    filter_upwards [h3] with x hx
    show N43_5Fin.wdw {w | ψ (r x) w ∉ points (O x)} ∈ B ↔ _ ∈ B
    rw [hx]
  have hop : ∀ x, IsOpen (H \ {w | ψ (r x) w ∉ points (O x)}) := fun x => by
    rw [hset]; exact (g1 (r x)).1.continuousOn.isOpen_inter_preimage isOpen_H (O x).isOpen
  have hhar : ∀ᵐ x ∂P', HarmonicDist (pullAdd hWin (ψ (r x)) (β (r x)) (M x)) (H \ {w | ψ (r x) w ∉ points (O x)}) := by
    filter_upwards [hac.ae_le hharm] with x hx
    rw [hset]
    exact (pull_harm (g1 (r x)).1 (g1 (r x)).2.injOn (g2 (r x)) (O x).isOpen hx).2.1
  have h4 := bank_lim hle hm hgff hrec (ae_of_all _ hop) hhar hG
  exact hback (by filter_upwards [h4, hhar] with x a b using ⟨hop x, b, a.1, a.2⟩)

end

section
variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}
variable {Q : Ω → X} {H₀ M : Ω → PlaneField} {O : Ω → Window}

theorem rec_id {T : Type} [MeasurableSpace T] {f : Ω → T} (h : Recovers P Q f) : @Recovers Ω Ω T mΩ (readSigma P Q) _ P id f := by
  obtain ⟨h1, g, hg, hge⟩ := h
  have hid : @Measurable Ω Ω mΩ (readSigma P Q) id := measurable_id'' (N30_2Ker.readSigma_le Q)
  refine ⟨@Measurable.aemeasurable Ω Ω mΩ (readSigma P Q) id P hid, g ∘ h1.mk Q, @Measurable.comp Ω X T (readSigma P Q) _ _ g (h1.mk Q) hg (N30_2Ker.measurable_mk_readSigma h1), ?_⟩
  filter_upwards [hge, h1.ae_eq_mk] with x a b
  show g (h1.mk Q x) = f x
  rw [← b, a]

/-- The record as a point of the space. -/
theorem ker_id (hK : Ker P Q H₀ M O) : @Ker Ω Ω mΩ (readSigma P Q) P id H₀ M O := by
  refine @Ker.mk Ω Ω mΩ (readSigma P Q) P id H₀ M O (rec_id hK.mean) (rec_id hK.dom) hK.adm ?_
  rw [N48_3Fin.read_id]; exact hK.law

/-- **The mean in the chart of a disk has the plain boundary values.** -/
theorem bnd_fib [IsProbabilityMeasure P] (hH : AEMeasurable H₀ P) (hK : Ker P Q H₀ M O) (hharm : ∀ᵐ x ∂P, HarmonicDist (M x) (points (O x)))
    {E : Set Ω} (hE : Known P (readSigma P Q) E) (hEm : NullMeasurableSet E P) {ψ : Ω → ℂ → ℂ} {β : Ω → ℂ → ℝ}
    (h1 : ∀ᵐ x ∂P, x ∈ E → ∃ V : Window, IsConformalBijection (ψ x) (hWin : Set ℂ) (V : Set ℂ) ∧ Harmonic H (β x) ∧
      ∀ p ∈ points (O x), p ∈ closure (points V) → p ∈ points V)
    (r1 : ∀ w ∈ H, Recovers (P.restrict E) Q fun x => ψ x w) (r2 : ∀ w ∈ H, Recovers (P.restrict E) Q fun x => β x w) {K : ℝ}
    (hlaw : (P.restrict E).map (fun x => pullAdd hWin (ψ x) (β x) (H₀ x)) = P E • (plainHeights K).law) :
    ∀ᵐ x ∂P, x ∈ E → Bnd K {w | ψ x w ∉ points (O x)} (pullAdd hWin (ψ x) (β x) (M x)) := by
  have hZ : AEMeasurable Q P := hK.mean.1
  have hh0 : Harmonic H fun _ => (0 : ℝ) := fun w _ => InnerProductSpace.harmonicAt_const 0
  obtain ⟨E₀, m0, e0, p0, mψ⟩ := fam_read hZ hE (ψ := fun x w => (ψ x w, β x w)) (fun w => (w, (0 : ℝ)))
    (p := fun x => ∃ V : Window, IsConformalBijection (ψ x) (hWin : Set ℂ) (V : Set ℂ) ∧ Harmonic H (β x) ∧
      ∀ p ∈ points (O x), p ∈ closure (points V) → p ∈ points V) h1
    (fun x hx => by obtain ⟨V, h2, h3, -⟩ := hx; exact h2.1.continuousOn.prodMk (harm_cont h3)) (fun w hw => by
      obtain ⟨a1, f, a2, a3⟩ := r1 w hw
      obtain ⟨-, g, b2, b3⟩ := r2 w hw
      exact ⟨a1, fun z => (f z, g z), a2.prodMk b2, by filter_upwards [a3, b3] with x a b; rw [a, b]⟩) hEm
  choose! V hV using p0
  let ψ' : Ω → ℂ → ℂ := fun x w => (if x ∈ E₀ then (ψ x w, β x w) else (w, (0 : ℝ))).1
  let β' : Ω → ℂ → ℝ := fun x w => (if x ∈ E₀ then (ψ x w, β x w) else (w, (0 : ℝ))).2
  let V' : Ω → Window := fun x => if x ∈ E₀ then V x else hWin
  have eψ : ∀ x ∈ E₀, ψ' x = ψ x := fun x hx => funext fun w => by simp only [ψ', ite_eq_left hx]
  have eβ : ∀ x ∈ E₀, β' x = β x := fun x hx => funext fun w => by simp only [β', ite_eq_left hx]
  have eV : ∀ x ∈ E₀, V' x = V x := fun x hx => ite_eq_left hx
  have eψ' : ∀ x ∉ E₀, ψ' x = id := fun x hx => funext fun w => by simp only [ψ', ite_eq_right hx, id]
  have eβ' : ∀ x ∉ E₀, β' x = fun _ => 0 := fun x hx => funext fun w => by simp only [β', ite_eq_right hx]
  have g1 : ∀ x, IsConformalBijection (ψ' x) (hWin : Set ℂ) (V' x : Set ℂ) := fun x => by
    by_cases hx : x ∈ E₀
    · rw [eψ x hx, eV x hx]; exact (hV x hx).1
    · rw [eψ' x hx, show V' x = hWin from ite_eq_right hx]; exact conf_id
  have g2 : ∀ x, Harmonic H (β' x) := fun x => by
    by_cases hx : x ∈ E₀
    · rw [eβ x hx]; exact (hV x hx).2.1
    · rw [eβ' x hx]; exact hh0
  have m1 : ∀ w ∈ H, Measurable[readSigma P Q] fun x => ψ' x w := fun w hw => @Measurable.fst _ _ _ (readSigma P Q) _ _ _ (mψ w hw)
  have m2 : ∀ w ∈ H, Measurable[readSigma P Q] fun x => β' x w := fun w hw => @Measurable.snd _ _ _ (readSigma P Q) _ _ _ (mψ w hw)
  have hid : @Measurable Ω Ω mΩ (readSigma P Q) id := measurable_id'' (N30_2Ker.readSigma_le Q)
  have e1 : (E₀ : Set Ω) =ᵐ[P] E := e0.mono fun x hx => propext hx
  have hlaw' : (P.restrict E₀).map (fun x => pullAdd hWin (ψ' x) (β' x) (H₀ x)) = P E₀ • (plainHeights K).law := by
    rw [Measure.restrict_congr_set e1, measure_congr e1, ← hlaw]
    refine Measure.map_congr ((ae_restrict_iff'₀ hEm).2 ?_)
    filter_upwards [e0] with x hx h
    rw [eψ x (hx.2 h), eβ x (hx.2 h)]
  have key := @bnd_core Ω Ω mΩ (readSigma P Q) P _ id H₀ M O ψ' β' V' E₀ hid hH (ker_id hK) hharm m0 g1 g2 m1 m2 (ae_of_all _ fun x hx => by
    show ∀ p ∈ points (O x), p ∈ closure (points (V' x)) → p ∈ points (V' x)
    rw [eV x hx]; exact (hV x hx).2.2) K hlaw'
  filter_upwards [key, e0] with x h2 h3 h4
  have h5 : Bnd K {w | ψ' x w ∉ points (O x)} (pullAdd hWin (ψ' x) (β' x) (M x)) := h2 (h3.2 h4)
  rwa [eψ x (h3.2 h4), eβ x (h3.2 h4)] at h5

end

end IGBlueprint.Lib.N48_2Fin
