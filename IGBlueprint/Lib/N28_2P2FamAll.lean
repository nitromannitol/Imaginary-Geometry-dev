import IGBlueprint.Lib.N28_2P2Fam
import IGBlueprint.Lib.N28_2P2a
import IGBlueprint.Lib.N27_4FinLanding

/-!
# Node 28.2, piece P2: the countable family of restarts

`fresh_of`: one restart of the strand behind the first contact gives a fresh strand. `familyGoal`: the first contact
and all rational times whose first return to the real line is a landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P2

section

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {k θ m : ℝ}
  {e : Side} {h : Ω → HField} {E : Set Ω} {W : Ω → ℂ → ℂ} {α : Ω → ℂ → ℝ} {a : Ω → Stage} {y : Ω → Y}
  {F : Y → ℂ → ℂ} {β : Y → ℂ → ℝ}

/-- **One restart.** `L` is the event of the restart, `R` the record of the old strand, `G` and `A` the map and its
argument read from the record, `g` and `c` the map and its argument for the strand, `x` the new strand. -/
theorem fresh_of (hk : flowing k) (hm : -2 < m) (hE : NullMeasurableSet E P)
    (hP : ∀ᵐ ω ∂P, ω ∈ E → N27_4Fin.Plate (W ω) (α ω)) (hY : Past P k θ m e h E W α a y F β)
    {L : Set (Stage × HField)} (hL : NullMeasurableSet L (coupled k (.one e.opp 0 m))) {T : Type} [MeasurableSpace T]
    {R : Stage → T} (hR : Measurable R) {G : T → ℂ → ℂ} (hG : ∀ z ∈ H, Measurable fun r => G r z)
    {A : T → ℂ → ℝ} {g : Stage → ℂ → ℂ} {c : Stage → ℂ → ℝ} {x : Stage × HField → Curve × HField}
    (h1 : ∀ᵐ p ∂(coupled k (.one e.opp 0 m)).restrict L, EqOn (G (R p.1)) (g p.1) (closure H) ∧
      EqOn (A (R p.1)) (c p.1) H ∧ N27_4Fin.Plate (g p.1) (c p.1) ∧
      ∀ (V : ℂ → ℂ) (γ : ℂ → ℝ) (f : HField), N27_4Fin.Plate V γ → p.2 = coordField hWin V γ (chi k) f →
        (x p).2 = coordField hWin (V ∘ g p.1) (fun z => γ (g p.1 z) + c p.1 z) (chi k) f)
    (hx : AEMeasurable x ((coupled k (.one e.opp 0 m)).restrict L))
    (hi : ((coupled k (.one e.opp 0 m)).restrict L).map (fun p => (R p.1, x p)) =
      (((coupled k (.one e.opp 0 m)).restrict L).map fun p => R p.1).prod (paired k (.one e.opp 0 m))) :
    let p := fun ω => (a ω, coordField hWin (W ω) (α ω) (chi k) (shift (h ω) (θ * chi k)))
    let f := fun (z : Y × T) (w : ℂ) => F z.1 (fixMap G z.2 w)
    Fresh P k m e.opp (θ * chi k) h (p ⁻¹' L ∩ E) (fun ω => (y ω, R (a ω))) f
        (fun z w => β z.1 (fixMap G z.2 w) + A z.2 w) (fun ω => x (p ω)) ∧
      ∀ᵐ ω ∂P, ω ∈ p ⁻¹' L ∩ E → EqOn (f (y ω, R (a ω))) (W ω ∘ g (a ω)) (closure H) := by
  intro p f
  have hr : (Word.one e.opp 0 m).ready := N5_2.ready_of_legal (N27_4Fin.one_legal hm)
  have hν := N4_1.isProbabilityMeasure_coupled hk.1 hr.1
  have hπ := N4_1.isProbabilityMeasure_paired hk.1 hr.1
  obtain ⟨i1, i2, i3, i4⟩ := prod_restart hY.my hY.mx hY.law hL (hR.comp measurable_fst) hx hi
  have hset : (P.restrict E).restrict (p ⁻¹' L) = P.restrict (p ⁻¹' L ∩ E) := Measure.restrict_restrict₀ i1
  have hle : P.restrict (p ⁻¹' L ∩ E) ≪ P.restrict E := by
    rw [← hset]; exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hme : NullMeasurableSet (p ⁻¹' L ∩ E) P := (nullMeasurableSet_restrict hE).1 i1
  have key : ∀ᵐ ω ∂P.restrict (p ⁻¹' L ∩ E), N27_4Fin.Plate (W ω ∘ g (a ω)) (fun z => α ω (g (a ω) z) + c (a ω) z) ∧
      EqOn (f (y ω, R (a ω))) (W ω ∘ g (a ω)) (closure H) ∧
      EqOn (fun w => β (y ω) (fixMap G (R (a ω)) w) + A (R (a ω)) w) (fun z => α ω (g (a ω) z) + c (a ω) z) H ∧
      (x (p ω)).2 = coordField hWin (W ω ∘ g (a ω)) (fun z => α ω (g (a ω) z) + c (a ω) z) (chi k)
        (shift (h ω) (θ * chi k)) := by
    have j1 := i3 _ h1
    rw [hset] at j1
    filter_upwards [j1, hle.ae_le ((ae_restrict_iff'₀ hE).2 hP), hle.ae_le hY.eq] with ω b1 b2 b3
    obtain ⟨c1, c2, c3, c4⟩ := b1
    have hfix : EqOn (fixMap G (R (a ω))) (g (a ω)) (closure H) := fixMap_eq c1 c3.up
    refine ⟨b2.comp c3, fun w hw => ?_, fun w hw => ?_, c4 _ _ _ b2 rfl⟩
    · show F (y ω) (fixMap G (R (a ω)) w) = W ω (g (a ω) w)
      rw [hfix hw, b3.1]
    · show β (y ω) (fixMap G (R (a ω)) w) + A (R (a ω)) w = α ω (g (a ω) w) + c (a ω) w
      rw [hfix (subset_closure hw), b3.2, c2 hw]
  have hRa : AEMeasurable (fun ω => R (a ω)) (P.restrict E) :=
    (hR.comp measurable_fst).comp_aemeasurable hY.mx
  refine ⟨⟨hme, (hY.my.prodMk hRa).mono_ac hle, fun w hw => ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact measurable_at hY.mF hY.cF measurable_fst ((measurable_fixMap hG hw).comp measurable_snd)
      fun z => fixMap_mem G z.2 hw
  · rw [← hset]; exact i2
  · rw [← hset]; exact i4.absolutelyContinuous
  · filter_upwards [key] with ω b
    exact b.1.hol.continuousOn.congr fun w hw => b.2.1 (subset_closure hw)
  · filter_upwards [key] with ω b
    exact lift_congr b.1.lift (fun w hw => b.2.1 (subset_closure hw)) b.2.2.1
  · filter_upwards [key] with ω b
    rw [b.2.2.2]
    refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => (b.2.1 (subset_closure hz)).symm) fun z hz => ?_
    show -chi k * _ = -chi k * _
    rw [← b.2.2.1 hz]
  · exact (ae_restrict_iff'₀ hme).1 (key.mono fun ω b => b.2.1)

end

/-- **(c) The countable family of restarts.** -/
theorem familyGoal : FamilyGoal := by
  intro Ω Y _ _ P _ k θ m e h E W α a y F β hk hm hE hP hY
  set w := Word.one e.opp 0 m with hw
  have hl : w.legal := N27_4Fin.one_legal hm
  have hr : w.ready := N5_2.ready_of_legal hl
  have hν := N4_1.isProbabilityMeasure_coupled hk.1 hr.1
  have hπ := N4_1.isProbabilityMeasure_paired hk.1 hr.1
  -- the strand
  have hS : ∀ᵐ b ∂stageLaw k w, N42_1Fin.StrandOK k w b ∧ b.life = ⊤ :=
    (N42_1Fin.ae_strand hk hr fun s x hx => by
      have := hl.2 s _ (abs_nonneg x)
      unfold crit; linarith [hk.2]).and
      ((N7_2Fin.ae_facts ⟨hk.1, hk.2.le⟩ hr).mono fun b h => h.2.2.2.2.2 hl)
  rw [← N15_6.coupled_fst hk.1 hr.1] at hS
  have hS' : ∀ᵐ p ∂coupled k w, N42_1Fin.StrandOK k w p.1 ∧ p.1.life = ⊤ := ae_of_ae_map measurable_fst.aemeasurable hS
  let p : Ω → Stage × HField := fun ω => (a ω, coordField hWin (W ω) (α ω) (chi k) (shift (h ω) (θ * chi k)))
  -- the first contact
  have mx : AEMeasurable (fun p : Stage × HField => (p.1.path, p.2)) (coupled k w) := N4_5K.aem_pair hk.1 hr.1
  obtain ⟨s1, s2⟩ := fresh_of hk hm hE hP hY (L := univ) .univ (R := fun _ => ((default : Stage), false))
    measurable_const (G := fun _ z => z) (fun z _ => measurable_const) (A := fun _ _ => 0) (g := fun _ z => z)
    (c := fun _ _ => 0) (x := fun p => (p.1.path, p.2))
    (Eventually.of_forall fun p => ⟨fun _ _ => rfl, fun _ _ => rfl, plate_id, fun V γ f _ h2 => by
      rw [show (fun z => γ z + 0) = γ from funext fun z => add_zero _]; exact h2⟩)
    (by rw [Measure.restrict_univ]; exact mx)
    (by
      rw [Measure.restrict_univ, Measure.map_const, measure_univ, one_smul, Measure.dirac_prod]
      show _ = Measure.map (Prod.mk _) ((coupled k w).map fun p => (p.1.path, p.2))
      rw [AEMeasurable.map_map_of_aemeasurable measurable_prodMk_left.aemeasurable mx]
      rfl)
  -- the rational times
  have hq : ∀ q : ℚ, ∃ (f : Y × (Stage × Bool) → ℂ → ℂ) (γ : Y × (Stage × Bool) → ℂ → ℝ)
      (z : Ω → Y × (Stage × Bool)) (x : Ω → Curve × HField) (E' : Set Ω),
      Fresh P k m e.opp (θ * chi k) h E' z f γ x ∧
      (∀ ω ∈ E, N27_4Fin.Lands e.opp (q : ℝ).toNNReal (a ω).η → ω ∈ E') ∧
      ∀ᵐ ω ∂P, ω ∈ E' →
        EqOn (f (z ω)) (W ω ∘ N27_4Fin.zipMap (a ω) (N27_4Fin.nextReal (a ω).η (q : ℝ).toNNReal)) (closure H) ∧
        (x ω).1 = (a ω).liftedFuture (N27_4Fin.nextReal (a ω).η (q : ℝ).toNNReal) := by
    intro q
    obtain ⟨R, G, A, mR, mG, h1, h2, h3⟩ := restart_indep hk hm e.opp (q : ℝ).toNNReal
    have hL : NullMeasurableSet {p : Stage × HField | N27_4Fin.Lands e.opp (q : ℝ).toNNReal p.1.η} (coupled k w) :=
      N27_4Fin.null_lands (fun t => ((PathMeasurable.measurable_eta_at t).comp measurable_fst).aemeasurable)
        (hS'.mono fun p h => h.1.reg.cont) _ _
    obtain ⟨t1, t2⟩ := fresh_of hk hm hE hP hY hL mR mG (A := A)
      (g := fun b => N27_4Fin.zipMap b (N27_4Fin.nextReal b.η (q : ℝ).toNNReal))
      (c := fun b => N27_4Fin.zipArg b (N27_4Fin.nextReal b.η (q : ℝ).toNNReal))
      (x := fun p => (p.1.liftedFuture (N27_4Fin.nextReal p.1.η (q : ℝ).toNNReal),
        p.1.active k p.2 (N27_4Fin.nextReal p.1.η (q : ℝ).toNNReal))) (by
        filter_upwards [h1, ae_restrict_of_ae hS', ae_restrict_mem₀ hL] with p b1 b2 b3
        have hle : (N27_4Fin.nextReal p.1.η (q : ℝ).toNNReal : ℝ≥0∞) ≤ p.1.life := by rw [b2.2]; exact le_top
        refine ⟨b1.1, b1.2, N27_4Fin.zip_plate b2.1.reg (bot_le.trans_lt b3.1) hle, fun V γ f hV h4 => ?_⟩
        show p.1.active k p.2 _ = _
        rw [h4]
        exact N27_4Fin.active_pocket b2.1.reg hle hV k f) h2 h3
    exact ⟨_, _, _, _, _, t1, fun ω h4 h5 => ⟨h5, h4⟩, t2.mono fun ω h4 h5 => ⟨h4 h5, rfl⟩⟩
  choose f γ z x E' q1 q2 q3 using hq
  obtain ⟨φ, hφ⟩ := exists_surjective_nat ℚ
  refine ⟨Y × (Stage × Bool), inferInstance, fun i => Nat.casesOn i (p ⁻¹' univ ∩ E) fun n => E' (φ n),
    fun i => Nat.casesOn i (fun ω => (y ω, ((default : Stage), false))) fun n => z (φ n),
    fun i => Nat.casesOn i (fun z w => F z.1 (fixMap (fun _ z => z) z.2 w)) fun n => f (φ n),
    fun i => Nat.casesOn i (fun z w => β z.1 (fixMap (fun _ z => z) z.2 w) + 0) fun n => γ (φ n),
    fun i => Nat.casesOn i (fun ω => ((p ω).1.path, (p ω).2)) fun n => x (φ n), fun i => ?_, ?_⟩
  · cases i with
    | zero => exact s1
    | succ n => exact q1 (φ n)
  · filter_upwards [s2, ae_all_iff.2 q3] with ω b1 b2 b3
    refine ⟨⟨0, ⟨mem_univ _, b3⟩, b1 ⟨mem_univ _, b3⟩, rfl⟩, fun q hq => ?_⟩
    obtain ⟨n, rfl⟩ := hφ q
    have h4 := q2 (φ n) ω b3 hq
    exact ⟨n + 1, h4, (b2 (φ n) h4).1, (b2 (φ n) h4).2⟩

end IGBlueprint.Lib.N28_2P2

