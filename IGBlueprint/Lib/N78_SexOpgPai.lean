import IGBlueprint.Lib.N78_SexOpgGeo
import IGBlueprint.Lib.N78_SexOpgCnt
import IGBlueprint.Lib.N78_SexDbl

/-!
# 78.1, `OpenPointStep` without 77.1: a pair with the ordered resampling property

`not_after`: a point which is a function of the first path stopped at `t`, and is visited before `t`, is not visited after `t`. Given the first path, the
second one visits the point fewer times (`second_fewer`). Given the second path, a visit after `t` would be on both walls (`later_pinched`), and then the
second path would have at least as many visits (`first_not_more`).
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_SexOpg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_2Fin IGBlueprint.Lib.N78_XoneFin IGBlueprint.Lib.N78_SexOpn
open IGBlueprint.Lib.N77_5RayMeas (rayη measurable_rayη)

/-! ### Measurability -/

theorem borel_sph : StandardBorelSpace Sph := by
  let _ := CurveBorel.sphMetric
  have := CurveBorel.sph_secondCountable
  have : PolishSpace Sph := inferInstance
  have : BorelSpace Sph := ⟨rfl⟩
  infer_instance

theorem npre {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {F : X → Y} (hF : AEMeasurable F μ) {S : Set Y}
    (hS : NullMeasurableSet S (μ.map F)) : NullMeasurableSet (F ⁻¹' S) μ := by
  have e : μ.map F = μ.map (hF.mk F) := Measure.map_congr hF.ae_eq_mk
  rw [e] at hS
  refine (hS.preimage (hF.measurable_mk.measurePreserving μ).quasiMeasurePreserving).congr ?_
  filter_upwards [hF.ae_eq_mk] with x hx
  exact propext (by show hF.mk F x ∈ S ↔ F x ∈ S; rw [hx])

theorem null_visits (m : ℕ) (μ : Measure (Curve × Sph)) [IsFiniteMeasure μ] :
    NullMeasurableSet {q : Curve × Sph | (m : ℕ∞) ≤ (q.1.times q.2).encard} μ := by
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : StandardBorelSpace Sph := borel_sph
  have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have hT : MeasurableSet {q : (Curve × Sph) × (Fin m → ℝ) | (∀ i j, i ≠ j → q.2 i ≠ q.2 j) ∧ ∀ i, q.2 i ∈ unitInterval ∧ q.1.1.run (q.2 i) = q.1.2} := by
    have hc (i : Fin m) : Measurable fun q : (Curve × Sph) × (Fin m → ℝ) => q.2 i := (measurable_pi_apply i).comp measurable_snd
    simp only [ofPred_and, ofPred_forall]
    refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (hc i) (hc j)).compl).inter (MeasurableSet.iInter fun i => ((hc i) measurableSet_Icc).inter ?_)
    exact N78_XoneMea.meas_sph_eq (meas_runs.comp ((measurable_fst.comp measurable_fst).prodMk (hc i))) (measurable_snd.comp measurable_fst)
  have := N36_3.nullMeasurableSet_of_analytic μ (hT.analyticSet_image measurable_fst)
  convert this using 1
  ext ⟨c, y⟩
  constructor
  · intro h
    obtain ⟨S, hS, hSm⟩ := exists_subset_encard_eq h
    have hf : S.Finite := finite_of_encard_eq_coe hSm
    have hcard : hf.toFinset.card = m := by
      rw [hf.encard_eq_coe_toFinset_card] at hSm; exact_mod_cast hSm
    let E := hf.toFinset.equivFinOfCardEq hcard
    refine ⟨((c, y), fun i => (E.symm i : ℝ)), ⟨fun i j hij he => hij (E.symm.injective (Subtype.ext he)), fun i => ?_⟩, rfl⟩
    exact hS (hf.mem_toFinset.1 (E.symm i).2)
  · rintro ⟨⟨⟨c', y'⟩, t⟩, ⟨h1, h2⟩, h3⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    have hinj : Function.Injective t := fun i j he => by
      by_contra hne; exact h1 i j hne he
    have h4 : (range t).encard = m := by
      rw [← image_univ, hinj.encard_image, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    show (m : ℕ∞) ≤ (c'.times y').encard
    rw [← h4]
    exact encard_le_encard (by rintro _ ⟨i, rfl⟩; exact h2 i)

theorem lt_iff_nat (a b : ℕ∞) : a < b ↔ ∃ m : ℕ, (m : ℕ∞) ≤ b ∧ ¬ (m : ℕ∞) ≤ a := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 h.ne_top
    exact ⟨n + 1, by exact_mod_cast Order.add_one_le_of_lt h, not_le.2 (by exact_mod_cast Nat.lt_succ_self n)⟩
  · rintro ⟨m, h1, h2⟩
    exact (not_le.1 h2).trans_le h1

/-- "One path visits a point fewer times than another one", for measurable data. -/
theorem null_fewer {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {F G : X → Curve} {Z : X → Sph} (hF : Measurable F)
    (hG : Measurable G) (hZ : AEMeasurable Z μ) : NullMeasurableSet {x | ((F x).times (Z x)).encard < ((G x).times (Z x)).encard} μ := by
  have h1 (m : ℕ) := npre (hG.aemeasurable.prodMk hZ) (null_visits m _)
  have h2 (m : ℕ) := npre (hF.aemeasurable.prodMk hZ) (null_visits m _)
  have := NullMeasurableSet.iUnion fun m : ℕ => (h1 m).inter (h2 m).compl
  convert this using 1
  ext x
  rw [mem_iUnion]
  exact lt_iff_nat _ _

/-- The paths which come back after `t` to a point. -/
theorem null_later {μ : Measure C(ℝ, ℂ)} [IsFiniteMeasure μ] {Φ : C(ℝ, ℂ) → ℂ} (hΦ : AEMeasurable Φ μ) (t : ℝ) :
    NullMeasurableSet {f : C(ℝ, ℂ) | Φ f ≠ 0 ∧ ∃ u > t, f u = Φ f} μ := by
  have hm := hΦ.measurable_mk
  have hT : MeasurableSet {q : C(ℝ, ℂ) × ℝ | hΦ.mk Φ q.1 ≠ 0 ∧ t < q.2 ∧ q.1 q.2 = hΦ.mk Φ q.1} := by
    have h1 : Continuous fun q : C(ℝ, ℂ) × ℝ => q.1 q.2 := by fun_prop
    exact ((hm.comp measurable_fst) (measurableSet_singleton 0)).compl.inter ((measurable_snd measurableSet_Ioi).inter
      (measurableSet_eq_fun h1.measurable (hm.comp measurable_fst)))
  refine (N36_3.nullMeasurableSet_of_analytic μ (hT.analyticSet_image measurable_fst)).congr ?_
  filter_upwards [hΦ.ae_eq_mk] with f hf
  refine propext ?_
  constructor
  · rintro ⟨⟨f', w⟩, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨hf.symm ▸ h1, w, h2, hf.symm ▸ h3⟩
  · rintro ⟨h1, w, h2, h3⟩
    exact ⟨(f, w), ⟨hf ▸ h1, h2, hf ▸ h3⟩, rfl⟩

/-- From the conditional law to the pair, for a null measurable event. -/
theorem ae_pair_null {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} (hF : Measurable F) (hG' : Measurable G) {K : X → Measure Y} (hG : Given P F G K) {E : Set (X × Y)}
    (hE : NullMeasurableSet E (P.map fun ω => (F ω, G ω))) (h : ∀ᵐ ω ∂P, ∀ᵐ y ∂K (F ω), (F ω, y) ∈ E) : ∀ᵐ ω ∂P, (F ω, G ω) ∈ E := by
  obtain ⟨S, hSE, hSm, hSe⟩ := hE.compl.exists_measurable_subset_ae_eq
  have h1 := N78_SexDbl.ae_pair_of hG hSm.compl (h.mono fun ω hω => hω.mono fun y hy hS => hSE hS hy)
  filter_upwards [h1, ae_of_ae_map (hF.prodMk hG').aemeasurable hSe.mem_iff] with ω a1 a2
  by_contra hn
  exact a1 (a2.2 hn)

/-! ### Given one path -/

variable {p : PairParameters} {M : Measure Curve}

/-- **Given the first path**, the second one visits a point fewer times than the first one. -/
theorem second_fewer (hp : p.good) [IsProbabilityMeasure M] {A : Curve} (h : pairComponents p A M) {z : ℂ} (hz : z ≠ 0)
    (hne : (A.times (pt z)).Nonempty) : ∀ᵐ B ∂M, (B.times (pt z)).encard < (A.times (pt z)).encard := by
  have hae := h.2.2.2
  obtain ⟨B0, hB0⟩ := hae.exists
  have ha := N77_5Tips.properLine_of_line hB0.1.1.1
  have hz' : Complex.exp (Complex.log z) = z := Complex.exp_log hz
  set w := Complex.log z with hw
  rw [← hz'] at hne ⊢
  have hcA := encard_times (w := w) ha hB0.1.1.2
  have hidx : (idx (heldLift A).pos w).Nonempty := by
    rw [← encard_ne_zero, ← hcA, encard_ne_zero]; exact hne
  obtain ⟨m, hm⟩ := hidx
  have hwall : ∀ᵐ B ∂M, ∀ n : ℤ, N78_SexDbl.Wall (heldLift A) (deck n w) → deck n w ∉ range (relativeLift (heldLift A) B).pos := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hW : N78_SexDbl.Wall (heldLift A) (deck n w)
    · filter_upwards [N78_SexDbl.wall_missed hp h hW] with B hB _ using hB
    · exact .of_forall fun B h' => absurd h' hW
  filter_upwards [hwall, hae] with B h1 hB
  have hb := N77_5Tips.properLine_of_line hB.1.2.1.1
  rw [hcA, encard_times hb hB.1.2.1.2]
  refine fewer ⟨m, hm⟩ (finite_idx (N77_5Tips.line29 ha) w) fun n hn => ?_
  have hW : ¬ N78_SexDbl.Wall (heldLift A) (deck n w) := fun k => h1 n k hn
  have e1 : deck n w ∈ range ((heldLift A).translate 1).pos ↔ n - 1 ∈ idx (heldLift A).pos w := mem_idx_deck
  have hon : deck n w ∈ range ((heldLift A).translate (n - m)).pos :=
    (mem_idx_deck (f := (heldLift A).pos)).2 (by rwa [sub_sub_cancel])
  have hfar := N78_SexDbl.far ha (N77_5Tips.ordered_of hB.1) hn hon
  by_cases h3 : deck n w ∈ range (heldLift A).pos
  · refine ⟨h3, ?_⟩
    by_contra h4
    exact hW (Or.inl ⟨h3, fun h5 => h4 (e1.1 h5)⟩)
  · exfalso
    rcases le_or_gt 1 (n - m) with h4 | h4
    · exact hW (Or.inr ⟨hfar.1 h4, h3⟩)
    · exact h3 (hfar.2 (by omega))

/-- **Given the second path**: if the first one comes back after `t` to a point known at `t`, it has not more visits than the second one. -/
theorem first_not_more (hp : p.good) [IsProbabilityMeasure M] {B : Curve} (h : pairComponents' p B M) (t : ℝ)
    {Φ : C(ℝ, ℂ) → ℂ} (hΦ : ∀ μ : Measure C(ℝ, ℂ), IsFiniteMeasure μ → AEMeasurable Φ μ) (hst : ∀ f, Φ (stop t f) = Φ f)
    (hold : ∀ f, Φ f = 0 ∨ ∃ r < t, Φ f = f r) :
    ∀ᵐ A ∂M, Φ (rayη A) ≠ 0 → (∃ u > t, rayη A u = Φ (rayη A)) →
      (A.times (pt (Φ (rayη A)))).encard ≤ (B.times (pt (Φ (rayη A)))).encard := by
  filter_upwards [later_pinched hp h t hΦ hst] with A ⟨hG, hA⟩ h0 ⟨u, hu, he⟩
  have hC := core_of_ordered hG.1
  have hcut := (cuts_of_ordered hG.1).2
  obtain ⟨r, hr, her⟩ := (hold (rayη A)).resolve_left h0
  set w := Complex.log (Φ (rayη A)) with hw
  have hz' : Complex.exp w = Φ (rayη A) := Complex.exp_log h0
  -- the last visit
  have hK := compact_visits hC.lg w
  have e1 : Complex.exp ((bl B A).pos (clk B A u)) = Complex.exp w := by rw [hz', ← rayη_clk hG, he]
  obtain ⟨v, hv, hmax⟩ := hK.exists_isGreatest ⟨_, e1⟩
  have hv' : Complex.exp ((bl B A).pos v) = Complex.exp w := hv
  have hlast : ∀ x, Complex.exp ((bl B A).pos x) = Complex.exp w → x ≤ v := fun x hx => hmax hx
  have h1 : clk B A t < v := ((clk B A).strictMono hu).trans_le (hlast _ e1)
  obtain ⟨k0, k1⟩ := hA (clk B A r) v h1 (((clk B A).strictMono hr).trans h1) h0 (by rw [← rayη_clk hG, ← her]) (hv'.trans hz')
  have key := not_fewer hC hcut hv' hlast k0 k1
  rw [← hz', encard_times (N77_5Tips.properLine_of_line hG.1.2.1.1) hG.1.2.1.2,
    encard_times (N77_5Tips.properLine_of_line hG.1.1.1) hG.1.1.2]
  exact key

/-! ### The pair -/

/-- **No visit after `t` of a point which is known at `t`.** -/
theorem not_after {P : Measure DirectedPair} (hp : p.good) (hP : OrderedResampling p P) (t : ℝ)
    {Φ : C(ℝ, ℂ) → ℂ} (hΦ : ∀ μ : Measure C(ℝ, ℂ), IsFiniteMeasure μ → AEMeasurable Φ μ) (hst : ∀ f, Φ (stop t f) = Φ f)
    (hold : ∀ f, Φ f = 0 ∨ ∃ r < t, Φ f = f r) :
    ∀ᵐ x ∂P, Φ (rayη x.1) ≠ 0 → ∀ u > t, rayη x.1 u ≠ Φ (rayη x.1) := by
  obtain ⟨hprob, -, ⟨K, hG, hKc⟩, ⟨K', hG', hKc'⟩⟩ := id hP
  have hP' : OrderedResampling' p P := hP
  have hZ {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {F : X → Curve} (hF : Measurable F) :
      AEMeasurable (fun x => Φ (rayη (F x))) μ := (hΦ (μ.map fun x => rayη (F x)) inferInstance).comp_measurable (measurable_rayη.comp hF)
  have hZs {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {F : X → Curve} (hF : Measurable F) :
      AEMeasurable (fun x => pt (Φ (rayη (F x)))) μ := OnePoint.continuous_coe.measurable.comp_aemeasurable (hZ hF)
  have hL : ∀ᵐ x ∂P, Lined x.1 := ae_of_ae_map measurable_fst.aemeasurable (N78_TipSingle.ae_lined hP')
  have a1 : ∀ᵐ x ∂P, (x.1, x.2) ∈ {q : Curve × Curve | Φ (rayη q.1) = 0 ∨
      (q.2.times (pt (Φ (rayη q.1)))).encard < (q.1.times (pt (Φ (rayη q.1)))).encard} := by
    refine ae_pair_null measurable_fst measurable_snd hG ?_ ?_
    · exact ((hZ measurable_fst).nullMeasurableSet_preimage (measurableSet_singleton 0)).union
        (null_fewer measurable_snd measurable_fst (hZs measurable_fst))
    · filter_upwards [hL, ae_of_ae_map measurable_fst.aemeasurable hKc, ae_of_ae_map measurable_fst.aemeasurable hG.2.2.2.1] with x hx hc hpr
      by_cases h0 : Φ (rayη x.1) = 0
      · exact .of_forall fun _ => Or.inl h0
      have := hpr
      refine (second_fewer hp hc h0 ?_).mono fun B hB => Or.inr hB
      obtain ⟨r, -, hr⟩ := (hold (rayη x.1)).resolve_left h0
      obtain ⟨g, c, κ, -, hg, ht, hpa, -, hκ, -, -⟩ := ray_of_lined hx
      have hη : ⇑(rayη x.1) = (coordinateRay x.1).η := by have := rayη_path hg ht; rwa [hpa] at this
      refine ⟨κ r, ⟨(hκ.mem r).1.le, (hκ.mem r).2.le⟩, ?_⟩
      have := hκ.run r
      rw [hpa] at this
      rw [this, hr, hη]
  have a2 : ∀ᵐ x ∂P, (x.2, x.1) ∈ {q : Curve × Curve | (Φ (rayη q.2) = 0 ∨ rayη q.2 ∉ {f | Φ f ≠ 0 ∧ ∃ u > t, f u = Φ f}) ∨
      ¬ (q.1.times (pt (Φ (rayη q.2)))).encard < (q.2.times (pt (Φ (rayη q.2)))).encard} := by
    refine ae_pair_null measurable_snd measurable_fst hG' ?_ ?_
    · refine (((hZ measurable_snd).nullMeasurableSet_preimage (measurableSet_singleton 0)).union ?_).union
        (null_fewer measurable_fst measurable_snd (hZs measurable_snd)).compl
      exact npre (F := fun q : Curve × Curve => rayη q.2) (measurable_rayη.comp measurable_snd).aemeasurable
        (null_later (hΦ _ inferInstance) t).compl
    · filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hKc', ae_of_ae_map measurable_snd.aemeasurable hG'.2.2.2.1] with x hc hpr
      have := hpr
      filter_upwards [first_not_more (good_swap hp) hc t hΦ hst hold] with A hA
      by_cases h0 : Φ (rayη A) = 0
      · exact Or.inl (Or.inl h0)
      by_cases h1 : ∃ u > t, rayη A u = Φ (rayη A)
      · exact Or.inr (not_lt.2 (hA h0 h1))
      · exact Or.inl (Or.inr fun h => h1 h.2)
  filter_upwards [a1, a2] with x h1 h2 h0 u hu he
  rcases h2 with (h2 | h2) | h2
  · exact h0 h2
  · exact h2 ⟨h0, u, hu, he⟩
  · exact h2 (h1.resolve_left h0)

end IGBlueprint.Lib.N78_SexOpg
