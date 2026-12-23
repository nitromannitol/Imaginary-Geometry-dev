import IGBlueprint.Lib.N28_2P1Bank
import IGBlueprint.S04Local

/-!
# Node 28.2, piece P1: the reading function of one force at the root

`landG_spec`: the reading function exists. `landG_launch`: it reads every matching launch, together with the
boundary heights. `same_curve`: two paths read in one chart and one field follow the same curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

namespace IGBlueprint.Lib.N28_2P1

open IGBlueprint.Lib

/-- The heights of one force at the root. -/
theorem one_heights (k v : ℝ) (e i : Side) {x : ℝ} (hx : x ∈ i.ray) :
    x ∉ (Word.one e 0 v).marks ∧
      (Word.one e 0 v).heights k x = i.sign * lam k * (1 + if i = e then v else 0) := by
  have hx0 : 0 < i.sign * x := hx
  constructor
  · rintro (h | ⟨j, h⟩ | ⟨j, h⟩)
    · rw [h, mul_zero] at hx0; exact lt_irrefl _ hx0
    · cases e
      · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        have h : (0 : ℝ) = x := h
        rw [← h, mul_zero] at hx0; exact lt_irrefl _ hx0
      · exact (show Fin 0 from j).elim0
    · cases e
      · exact (show Fin 0 from j).elim0
      · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        have h : (0 : ℝ) = x := h
        rw [← h, mul_zero] at hx0; exact lt_irrefl _ hx0
  · show (if x < 0 then -(π / √k) * (1 + ∑ j ∈ Finset.univ.filter (fun j => x < (Word.one e 0 v).xL j),
        (Word.one e 0 v).ρL j)
      else (π / √k) * (1 + ∑ j ∈ Finset.univ.filter (fun j => (Word.one e 0 v).xR j ≤ x), (Word.one e 0 v).ρR j)) =
      i.sign * (π / √k) * (1 + if i = e then v else 0)
    simp only [Finset.sum_filter]
    cases i
    · have h1 : x < 0 := by have : 0 < (-1 : ℝ) * x := hx0; linarith
      rw [ite_eq_left h1]
      cases e
      · rw [show (∑ j, if x < (Word.one .left 0 v).xL j then (Word.one .left 0 v).ρL j else 0) =
          ∑ j : Fin 1, if x < 0 then v else 0 from Finset.sum_congr rfl fun j _ => by
            obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
            rfl]
        simp [h1, Side.sign]
      · rw [show (∑ j, if x < (Word.one .right 0 v).xL j then (Word.one .right 0 v).ρL j else 0) = 0 from
          Finset.sum_eq_zero fun j _ => (show Fin 0 from j).elim0]
        simp [Side.sign]
    · have h1 : 0 < x := by have : 0 < (1 : ℝ) * x := hx0; linarith
      rw [ite_eq_right (not_lt.2 h1.le)]
      cases e
      · rw [show (∑ j, if (Word.one .left 0 v).xR j ≤ x then (Word.one .left 0 v).ρR j else 0) = 0 from
          Finset.sum_eq_zero fun j _ => (show Fin 0 from j).elim0]
        simp [Side.sign]
      · rw [show (∑ j, if (Word.one .right 0 v).xR j ≤ x then (Word.one .right 0 v).ρR j else 0) =
          ∑ j : Fin 1, if 0 ≤ x then v else 0 from Finset.sum_congr rfl fun j _ => by
            obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
            rfl]
        simp [h1.le, Side.sign]

theorem sign_mem_ray (i : Side) : i.sign ∈ i.ray := by
  cases i
  · show (0 : ℝ) < -1 * -1; norm_num
  · show (0 : ℝ) < 1 * 1; norm_num

theorem landG_spec {k : ℝ} (hk : flowing k) {v : ℝ} (hv : -2 < v) (e : Side) {N : Nest} (hN : N.valid) :
    atOpening N k (.one e 0 v) (landG k v e N) :=
  Classical.epsilon_spec (N37_3.exists_atOpening hk.1 (N4_6.ready_one e hv) hN)

theorem landG_launch {k : ℝ} (hk : flowing k) {v : ℝ} (hv : -2 < v) (e : Side) {N : Nest} (hN : N.valid)
    {B : Launch} (hB : B.valid N) (hm : (⟨.one e 0 v, id, 0⟩ : Launch).matchesOn N k B) :
    ∀ᵐ w ∂paired k B.word, landG k v e N (B.localField N k w.2) = B.segment N w.1 ∧
      ∀ i : Side, BankVal N i (B.localField N k w.2) ((Word.one e 0 v).heights k i.sign) := by
  have hw := N4_6.ready_one e hv
  have hA : (N37_3.idLaunch (.one e 0 v)).valid N := N37_3.idLaunch_valid hN hw
  obtain ⟨hE, G, hGm, hGA, hGB⟩ := (IGBlueprint.n4_1 k hk.1).1 N _ B hN hA hB hm
  obtain ⟨hLm, hL⟩ := landG_spec hk hv e hN
  have mA := N4_1.experiment_aemeasurable hN hA hk.1
  have mB := N4_1.experiment_aemeasurable hN hB hk.1
  -- the event on the fields
  let S : Set (Fld N.middle.inside) := {η | landG k v e N η = G η} ∩
    ⋂ i : Side, {η | BankVal N i η ((Word.one e 0 v).heights k i.sign)}
  have hSm : MeasurableSet S := by
    refine (measurableSet_eq_fun hLm hGm).inter ?_
    have : Finite Side := Finite.of_injective (fun e : Side => decide (e = .left)) fun a b h => by
      cases a <;> cases b <;> simp_all
    exact MeasurableSet.iInter fun i => measurableSet_bankVal i _
  have hSA : ∀ᵐ x ∂(N37_3.idLaunch (.one e 0 v)).experiment N k, x.2 ∈ S := by
    refine (ae_map_iff mA (measurable_snd hSm)).2 ?_
    have h1 : ∀ᵐ w ∂paired k (Word.one e 0 v), ∀ i : Side,
        BankVal N i (restrictField N.middle.inside w.2) ((Word.one e 0 v).heights k i.sign) := by
      have h2 : ∀ i : Side, ∀ᵐ w ∂paired k (Word.one e 0 v),
          BankVal N i (restrictField N.middle.inside w.2) ((Word.one e 0 v).heights k i.sign) := fun i => by
        refine ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable
          (p := fun g : HField => BankVal N i (restrictField N.middle.inside g) _) ?_
        rw [N37_3.paired_snd hk.1 hw.1]
        refine bank_ae hN _ i fun x hx => ⟨(one_heights k v e i hx).1, ?_⟩
        rw [(one_heights k v e i hx).2, (one_heights k v e i (sign_mem_ray i)).2]
      filter_upwards [h2 .left, h2 .right] with w h3 h4 i
      cases i
      exacts [h3, h4]
    filter_upwards [hL, hGA.1, h1, N37_3.ae_paired_geom hk.1 hw.1] with w h2 h3 h4 h5
    have h6 := N37_3.localField_id hN k (.one e 0 v) w.2
    have h7 := N37_3.segment_id hN (.one e 0 v) h5.1 h5.2
    show (N37_3.idLaunch (.one e 0 v)).localField N k w.2 ∈ S
    have h3 : G ((N37_3.idLaunch (.one e 0 v)).localField N k w.2) =
      (N37_3.idLaunch (.one e 0 v)).segment N w.1 := h3
    rw [h6] at h3 ⊢
    refine ⟨?_, mem_iInter.2 h4⟩
    show landG k v e N _ = G _
    rw [h2, h3, h7]
  have hSB := (ae_map_iff mB (measurable_snd hSm)).1 (hE.2.ae_le hSA)
  filter_upwards [hSB, hGB.1] with w h1 h2
  exact ⟨h1.1.trans h2, fun i => mem_iInter.1 h1.2 i⟩

theorem same_curve {k : ℝ} (hk : flowing k) {N : Nest} (hN : N.valid) {e : Side} {χ : ℂ → ℂ} {α : ℂ → ℝ}
    {O : Window} {h : Fld O} {p q : ℝ → ℂ} {τ τ' σ σ' : ℝ} (h1 : LandRead k N e χ α h p τ τ')
    (h2 : LandRead k N e χ α h q σ σ') : ∃ c : Curve, Rides N χ c p τ τ' ∧ Rides N χ c q σ σ' := by
  obtain ⟨v₁, c₁, -, hb₁, hr₁⟩ := h1
  obtain ⟨v₂, c₂, -, hb₂, hr₂⟩ := h2
  have hl : lam k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)).ne'
  have key : ∀ i : Side, i.sign * lam k * (1 + if i = e then v₁ else 0) - c₁ =
      i.sign * lam k * (1 + if i = e then v₂ else 0) - c₂ := fun i => by
    have h3 := (bankVal_shift hN i _ _ _).1 (hb₁ i)
    have h4 := (bankVal_shift hN i _ _ _).1 (hb₂ i)
    rw [(one_heights k _ e i (sign_mem_ray i)).2] at h3 h4
    exact tendsto_nhds_unique h3 h4
  have hc : c₁ = c₂ := by
    have h3 := key e.opp
    have h4 : e.opp ≠ e := by cases e <;> exact Side.noConfusion
    rw [ite_eq_right h4, ite_eq_right h4] at h3
    linarith
  have hv : v₁ = v₂ := by
    have h3 := key e
    rw [ite_eq_left rfl, ite_eq_left rfl, hc] at h3
    have h4 : e.sign * lam k ≠ 0 := mul_ne_zero (by cases e <;> norm_num [Side.sign]) hl
    have h5 : e.sign * lam k * (1 + v₁) = e.sign * lam k * (1 + v₂) := by linarith
    linarith [mul_left_cancel₀ h4 h5]
  subst hc hv
  exact ⟨_, hr₁, hr₂⟩

end IGBlueprint.Lib.N28_2P1
