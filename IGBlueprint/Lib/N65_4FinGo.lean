import IGBlueprint.Lib.N65_4FinDefs
import IGBlueprint.Lib.N47_4FinTls
import IGBlueprint.Lib.N48_3FinClk
import IGBlueprint.Lib.N74_1Circle
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 65.4: two curves which agree at the start go on together

`go_far`: if two curves have a common start, and go on together at each pair of times up to which they agree (under a condition `P`), then one of them is a start of
the other, or `P` fails. `go_ride`: two curves which run along rays of the list go on together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg Fol LocArc arc)
open IGBlueprint.Lib.N59_1Fin (Ahead)

local notation "I" => unitInterval

variable {X Y : Curve} {t t' : ℝ}

theorem run_c (c : Curve) : Continuous c.run := N17_2Window.continuous_run c

/-- Equal starts in terms of the two runs. -/
theorem head_iff (ht : t ∈ I) (ht' : t' ∈ I) : X.part 0 t = Y.part 0 t' ↔ ∀ r ∈ I, X.run (t * r) = Y.run (t' * r) := by
  constructor
  · intro h r hr
    rw [← N48_3Fin.part_run X ht hr, ← N48_3Fin.part_run Y ht' hr, h]
  · intro h
    refine N1_2.ofFun_congr fun r hr => ?_
    have := h r hr
    simpa using this

/-- **One curve is a start of the other**, if the two curves go on together at each common start. -/
theorem go_far {P : ℝ → Prop} {t₀ t₀' : ℝ} (ht₀ : t₀ ∈ I) (ht₀' : t₀' ∈ I) (h0 : X.part 0 t₀ = Y.part 0 t₀') (hne : X.run t₀ ≠ X.run 0)
    (hgo : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1, t₀ ≤ t → X.part 0 t = Y.part 0 t' → P t → Ahead X Y t t') :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ t' ∈ Ioc (0 : ℝ) 1, t₀ ≤ t ∧ X.part 0 t = Y.part 0 t' ∧ (t = 1 ∨ t' = 1 ∨ ¬ P t) := by
  have ht0 : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun e => hne (by rw [← e])
  set S : Set (ℝ × ℝ) := (Icc t₀ 1 ×ˢ Icc 0 1) ∩ {p | ∀ r ∈ I, X.run (p.1 * r) = Y.run (p.2 * r)} with hS
  have hcl : IsClosed {p : ℝ × ℝ | ∀ r ∈ I, X.run (p.1 * r) = Y.run (p.2 * r)} := by
    have e : {p : ℝ × ℝ | ∀ r ∈ I, X.run (p.1 * r) = Y.run (p.2 * r)} = ⋂ r ∈ I, {p : ℝ × ℝ | X.run (p.1 * r) = Y.run (p.2 * r)} := by
      ext p; simp only [mem_ofPred_eq, mem_iInter]
    rw [e]
    exact isClosed_biInter fun r _ => isClosed_eq ((run_c X).comp (continuous_fst.mul continuous_const)) ((run_c Y).comp (continuous_snd.mul continuous_const))
  have hK : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right hcl
  obtain ⟨⟨t, t'⟩, ⟨⟨h1, h2⟩, h3⟩, hmax⟩ := hK.exists_isMaxOn ⟨(t₀, t₀'), ⟨⟨le_rfl, ht₀.2⟩, ht₀'⟩, (head_iff ht₀ ht₀').1 h0⟩ continuous_fst.continuousOn
  change t ∈ Icc t₀ 1 at h1
  change t' ∈ Icc 0 1 at h2
  change ∀ r ∈ I, X.run (t * r) = Y.run (t' * r) at h3
  have ht : 0 < t := ht0.trans_le h1.1
  have hhead : X.part 0 t = Y.part 0 t' := (head_iff ⟨ht.le, h1.2⟩ h2).2 h3
  have ht' : 0 < t' := lt_of_le_of_ne h2.1 fun e => hne (by
    have a1 := h3 (t₀ / t) ⟨by positivity, (div_le_one ht).2 h1.1⟩
    have a2 := h3 0 ⟨le_rfl, zero_le_one⟩
    rw [← e, zero_mul, mul_div_cancel₀ _ ht.ne'] at a1
    rw [← e, zero_mul, mul_zero] at a2
    exact a1.trans a2.symm)
  refine ⟨t, ⟨ht, h1.2⟩, t', ⟨ht', h2.2⟩, h1.1, hhead, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2, c3⟩ := hcon
  obtain ⟨p, hp, q, hq, h4⟩ := hgo t ⟨ht, lt_of_le_of_ne h1.2 c1⟩ t' ⟨ht', lt_of_le_of_ne h2.2 c2⟩ h1.1 hhead c3
  have h5 : X.part 0 p = Y.part 0 q := by
    have j1 := N60_4Fin.join_adj X (a := 0) ht.le hp.1.le
    have j2 := N60_4Fin.join_adj Y (a := 0) ht'.le hq.1.le
    rw [← j1, ← j2, hhead, h4]
  have h6 : (p, q) ∈ S := ⟨⟨⟨h1.1.trans hp.1.le, hp.2⟩, ht'.le.trans hq.1.le, hq.2⟩,
    (head_iff ⟨ht.le.trans hp.1.le, hp.2⟩ ⟨ht'.le.trans hq.1.le, hq.2⟩).1 h5⟩
  exact absurd (hmax h6) (not_le.2 hp.1)

/-! ### Rays -/

theorem LocArc.of_germ {x y : ℝ → ℂ} {s r : ℝ} (h : Germ x y s r) (hy : LocArc y r) : LocArc x s := by
  obtain ⟨ε, hε, σ, rfl, hσ⟩ := h
  obtain ⟨d, hd, h1, h2⟩ := hy
  have hs : s ∈ Icc (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, h3⟩ := Metric.continuousWithinAt_iff.1 (hσ.cont s hs) d hd
  set η := min ε (δ / 2)
  have hη : 0 < η := lt_min hε (by linarith)
  have hm : Icc (s - η) (s + η) ⊆ Icc (s - ε) (s + ε) := Icc_subset_Icc (by linarith [min_le_left ε (δ / 2)]) (by linarith [min_le_left ε (δ / 2)])
  have hmap : MapsTo σ (Icc (s - η) (s + η)) (Icc (σ s - d) (σ s + d)) := fun r hr => by
    have h4 := h3 (hm hr) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_right ε (δ / 2)])
    rw [Real.dist_eq, abs_lt] at h4
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  refine ⟨η, hη, (h1.comp (hσ.cont.mono hm) hmap).congr fun r hr => (hσ.pos r (hm hr)).symm, fun p hp q hq e => ?_⟩
  rw [← hσ.pos p (hm hp), ← hσ.pos q (hm hq)] at e
  exact hσ.mono.injOn (hm hp) (hm hq) (h2 (hmap hp) (hmap hq) e)

/-- A curve in the plane, as an arc. -/
theorem part_arc {a c : ℝ} (hac : a ≤ c) (h : ∀ r ∈ Icc a c, X.run r ≠ pole) : X.part a c = arc (fun r => value (X.run r)) a c := by
  refine N1_2.ofFun_congr fun r hr => ?_
  refine (N74_1Full.pt_value (h _ ⟨?_, ?_⟩)).symm
  · nlinarith [mul_nonneg (sub_nonneg.2 hac) hr.1]
  · nlinarith [mul_le_mul_of_nonneg_left hr.2 (sub_nonneg.2 hac)]

/-- **Two curves which run along rays of the list go on together.** -/
theorem go_ride {K : ℝ} {w : Word} {z : ℕ → ℂ} {s : Side} {g : HField} (hR : RayGood K w z g) (hl : ∀ i, ∀ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i)
      (centeredOut (dual K) g), LocArc (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) τ)
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) (hin : X.run t ∈ half) (h : X.part 0 t = Y.part 0 t') (hX : Rides K w z s g X t)
    (hY : Rides K w z s g Y t') : Ahead X Y t t' := by
  obtain ⟨i, τ, hτ, gX⟩ := hX
  obtain ⟨j, τ', hτ', gY⟩ := hY
  set x : ℝ → ℂ := fun r => value (X.run r)
  set y : ℝ → ℂ := fun r => value (Y.run r)
  have h1 := (head_iff (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht')).1 h
  have hend : X.run t = Y.run t' := by simpa using h1 1 ⟨zero_le_one, le_rfl⟩
  -- the common incoming arc
  have hin' : Co (neg x) (neg y) (-t) (-t') := by
    have hc : 0 < t' / t := div_pos ht'.1 ht.1
    refine ⟨0, by linarith [ht.1], fun r => t' / t * r, by field_simp [ht.1.ne'], (continuous_const.mul continuous_id).continuousOn,
      fun p _ q _ hpq => mul_lt_mul_of_pos_left hpq hc, fun r hr => ?_⟩
    have h2 := h1 (-r / t) ⟨div_nonneg (by linarith [hr.2]) ht.1.le, (div_le_one ht.1).2 (by linarith [hr.1])⟩
    rw [mul_div_cancel₀ _ ht.1.ne', show t' * (-r / t) = -(t' / t * r) by ring] at h2
    exact (congrArg value h2).symm
  have hxy : Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g) τ = Xr (dual K) s.θ (w.outerSteps K) (z j) (centeredOut (dual K) g) τ' := by
    rw [gX.pos, gY.pos]; exact congrArg value hend
  have hout := hR.keep i j s τ hτ τ' hτ' hxy ((gX.co_neg.symm.trans hin').trans gY.co_neg)
  have hco : Co x y t t' := (gX.co.trans hout).trans gY.co.symm
  have ho : IsOpen ({pole}ᶜ : Set Sph) := isClosed_singleton.isOpen_compl
  have hnp : ∀ {p : Sph}, p ∈ half → p ≠ pole := fun {p} hp e => by
    obtain ⟨v, -, rfl⟩ := hp; exact OnePoint.coe_ne_infty v e
  have A : ∀ {Z : Curve} {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → Z.run r ∈ half → ∃ δ > 0, Metric.ball r δ ⊆ {v | Z.run v ≠ pole ∧ v ∈ Ioo (0 : ℝ) 1} := fun {Z r} hr hz =>
    Metric.mem_nhds_iff.1 (((run_c Z).continuousAt.eventually (ho.mem_nhds (hnp hz))).and (Ioo_mem_nhds hr.1 hr.2))
  obtain ⟨δ, hδ, a1⟩ := A ht hin
  obtain ⟨δ', hδ', a2⟩ := A ht' (hend ▸ hin)
  obtain ⟨p, hp, q, hq, htp, htq, e⟩ := hco.arcs (LocArc.of_germ gX (hl i τ hτ)) (LocArc.of_germ gY (hl j τ' hτ')) (Metric.ball_mem_nhds t hδ)
    (Metric.ball_mem_nhds t' hδ')
  refine ⟨p, ⟨htp, (a1 hp).2.2.le⟩, q, ⟨htq, (a2 hq).2.2.le⟩, ?_⟩
  have B : ∀ {r δ p v : ℝ}, 0 < δ → p ∈ Metric.ball r δ → r < p → v ∈ Icc r p → v ∈ Metric.ball r δ := fun {r δ p v} hd hp hrp hv => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hp ⊢
    constructor <;> linarith [hp.1, hp.2, hv.1, hv.2]
  rw [part_arc htp.le fun v hv => (a1 (B hδ hp htp hv)).1, part_arc htq.le fun v hv => (a2 (B hδ' hq htq hv)).1]
  exact e

end IGBlueprint.Lib.N65_4Fin
