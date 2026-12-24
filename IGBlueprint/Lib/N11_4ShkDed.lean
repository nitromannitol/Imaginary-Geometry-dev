import IGBlueprint.Lib.N11_4ShkBas
import IGBlueprint.Lib.N11_4ShkSig
import IGBlueprint.Lib.N77_3FinSpa
import IGBlueprint.Lib.N9_4FinCnjA
import IGBlueprint.Lib.N9_8D

/-! # Node 11.4, `KerStep`: the points at which a stroke may stop, and the beginnings of a compact set of curves

`ded_form`: on the flank the points of `ded` are those of a fixed countable union of closed sets, and countably many points which are Borel functions of
the first walk (for the second walk: the points of the ray which are isolated from the side of `0`; each is the first point of the first walk after a rational).
`closed_begin`: the beginnings of a compact family of curves are closed. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde
open IGBlueprint.Lib.N11_4Sdm (ded wal rdg)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable CurveMeas.sph_borel

local notation "I" => unitInterval

/-! ### The first point after a rational -/

/-- The radii `≥ q` at which `y` is on the ray of sign `s`. -/
def rad (s q : ℝ) (y : Curve) : Set ℝ := {r | q ≤ r ∧ realPt (s * r) ∈ y.trace}

theorem rad_bdd (s q : ℝ) (y : Curve) : BddBelow (rad s q y) := ⟨q, fun _ h => h.1⟩

theorem cont_ray (s : ℝ) : Continuous fun r : ℝ => realPt (s * r) := by
  show Continuous fun r : ℝ => pt ((s * r : ℝ) : ℂ)
  exact OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))

theorem rad_closed (s q : ℝ) (y : Curve) : IsClosed (rad s q y) :=
  isClosed_Ici.inter ((isCompact_Icc.image (N17_2Window.continuous_run y)).isClosed.preimage (cont_ray s))

theorem meas_hit (s q b : ℝ) : MeasurableSet {y : Curve | ∃ r ∈ rad s q y, r ≤ b} := by
  have hK : IsClosed ((fun r : ℝ => realPt (s * r)) '' Icc q b) := (isCompact_Icc.image (cont_ray s)).isClosed
  refine (congrArg MeasurableSet (Set.ext fun y => ?_)).mp (N19_1Rep.meas_miss hK).compl
  simp only [mem_compl_iff, mem_ofPred_eq, Set.not_disjoint_iff]
  constructor
  · rintro ⟨_, h1, r, h2, rfl⟩; exact ⟨r, ⟨h2.1, h1⟩, h2.2⟩
  · rintro ⟨r, h1, h2⟩; exact ⟨_, h1.2, r, ⟨h1.1, h2⟩, rfl⟩

theorem meas_ne (s q : ℝ) : MeasurableSet {y : Curve | (rad s q y).Nonempty} := by
  refine (congrArg MeasurableSet (Set.ext fun y => ?_)).mp (MeasurableSet.iUnion fun n : ℕ => meas_hit s q n)
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨n, r, h, -⟩; exact ⟨r, h⟩
  · rintro ⟨r, h⟩; obtain ⟨n, hn⟩ := exists_nat_ge r; exact ⟨n, r, h, hn⟩

/-- The first radius. -/
def fst (s q : ℝ) (y : Curve) : ℝ := sInf (rad s q y)

theorem meas_fst (s q : ℝ) : Measurable (fst s q) := by
  refine measurable_of_Iic fun b => ?_
  have e : fst s q ⁻¹' Iic b = {y | ∃ r ∈ rad s q y, r ≤ b} ∪ ({y | (rad s q y).Nonempty}ᶜ ∩ {_y | 0 ≤ b}) := by
    ext y
    simp only [mem_preimage, mem_Iic, mem_union, mem_ofPred_eq, mem_inter_iff, mem_compl_iff]
    constructor
    · intro h
      by_cases hn : (rad s q y).Nonempty
      · exact Or.inl ⟨_, (rad_closed s q y).csInf_mem hn (rad_bdd s q y), h⟩
      · refine Or.inr ⟨hn, ?_⟩
        rw [fst, not_nonempty_iff_eq_empty.1 hn, Real.sInf_empty] at h; exact h
    · rintro (⟨r, h1, h2⟩ | ⟨hn, hb⟩)
      · exact (csInf_le (rad_bdd s q y) h1).trans h2
      · rw [fst, not_nonempty_iff_eq_empty.1 hn, Real.sInf_empty]; exact hb
  rw [e]
  exact (meas_hit s q b).union ((meas_ne s q).compl.inter (MeasurableSet.const _))

theorem prior_ev (w : Wall) (ρ : ℝ) : ∀ᶠ r in 𝓝[<] ρ, w.val r = w.prior ρ := by
  have h2 : ∀ᶠ r in 𝓝[<] ρ, ∀ j, (w.pos j ≤ r ↔ w.pos j < ρ) := by
    rw [eventually_all]
    intro j
    by_cases hj : w.pos j < ρ
    · filter_upwards [(lt_mem_nhds hj).filter_mono nhdsWithin_le_nhds] with r hr using iff_of_true hr.le hj
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact iff_of_false (not_le.2 (lt_of_lt_of_le hr (not_lt.1 hj))) hj
  filter_upwards [h2] with r hr
  unfold Wall.val Wall.prior
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [if_congr (hr j) rfl rfl]

/-! ### The dead points of the flank -/

variable {A : Scheme} (Φ : Strand A)

theorem sgn_sq (s : Side) (r : ℝ) : s.sign * (s.sign * r) = r := by cases s <;> simp [Side.sign]

theorem ray_cases {s : Side} {q : Sph} (hq : q ∈ closure s.physicalRay) : q = pt 0 ∨ q = pole ∨ ∃ r : ℝ, 0 < r ∧ q = realPt (s.sign * r) := by
  have h1 : s.physicalRay ⊆ (alongRay s).trace := by rw [N9_4Fin.ray_split]; exact subset_union_right
  have h2 := closure_minimal h1 (isCompact_Icc.image (N17_2Window.continuous_run (alongRay s))).isClosed hq
  rw [N9_4Fin.ray_split] at h2
  rcases h2 with (h2 | h2) | h2
  · exact Or.inl h2
  · exact Or.inr (Or.inl h2)
  · obtain ⟨x, -, rfl⟩ := id h2
    exact Or.inr (Or.inr ⟨s.sign * x, N9_8.mem_physicalRay.1 h2, by rw [sgn_sq]⟩)

theorem ray_mem {s : Side} {r : ℝ} (hr : 0 < r) : realPt (s.sign * r) ∈ closure s.physicalRay :=
  subset_closure (N9_8.mem_physicalRay.2 (by rwa [sgn_sq]))

theorem val_real (r : ℝ) : value (realPt r) = (r : ℂ) := rfl

theorem ray_norm {s : Side} {r : ℝ} (hr : 0 < r) : ‖value (realPt (s.sign * r))‖ = r := by
  rw [val_real, Complex.norm_real, Real.norm_eq_abs]
  cases s <;> simp [Side.sign, abs_of_pos hr]

/-- The fixed dead points of the second walk. -/
def fix : Set Sph := {q | q ∉ closure Φ.s.physicalRay ∨ q = pt 0 ∨ q = pole ∨ 0 ≤ Φ.u.prior ‖value q‖}

theorem fix_closed : ∃ K : ℕ → Set Sph, (∀ n, IsClosed (K n)) ∧ fix Φ = ⋃ n, K n := by
  have e : (fix Φ)ᶜ = closure Φ.s.physicalRay ∩ ({pt 0}ᶜ ∩ ({pole}ᶜ ∩ {q | Φ.u.prior ‖value q‖ < 0})) := by
    ext q; simp [fix]
  have h : IsGδ (fix Φ)ᶜ := by
    rw [e]
    exact isClosed_closure.isGδ.inter (isClosed_singleton.isOpen_compl.isGδ.inter (isClosed_singleton.isOpen_compl.isGδ.inter
      (gd_pull (P := fun r => r < 0) (gd_prior Φ.u fun r => r < 0))))
  obtain ⟨f, hf, e⟩ := h.eq_iInter_nat
  refine ⟨fun n => (f n)ᶜ, fun n => (hf n).isClosed_compl, ?_⟩
  rw [← compl_iInter, ← e, compl_compl]

variable {Φ}

theorem ded_two (hi : Φ.i = false) {y : Curve} {ρ : ℝ} (hρ : 0 < ρ) : realPt (Φ.s.sign * ρ) ∈ ded Φ y ↔
    0 ≤ Φ.u.prior ρ ∨ ∀ᶠ r in 𝓝[<] ρ, realPt (Φ.s.sign * r) ∉ wal Φ y := by
  have hp : ∀ᶠ r : ℝ in 𝓝[<] ρ, 0 < r := (lt_mem_nhds hρ).filter_mono nhdsWithin_le_nhds
  have e1 : ∀ᶠ r in 𝓝[<] ρ, (rdg Φ (realPt (Φ.s.sign * r)) ≤ -2 ↔ 0 ≤ Φ.u.prior ρ) := by
    filter_upwards [hp, prior_ev Φ.u ρ] with r h1 h2
    have : rdg Φ (realPt (Φ.s.sign * r)) = -2 + max 0 (-Φ.u.prior ρ) := by
      simp only [rdg, hi, Bool.false_eq_true, ite_false, ray_mem h1, ite_true, ray_norm h1, h2]
    rw [this]; simp
  have e2 : realPt (Φ.s.sign * ρ) ∈ ded Φ y ↔ ∀ᶠ r : ℝ in 𝓝[<] ρ, realPt (Φ.s.sign * r) ∈ wal Φ y → rdg Φ (realPt (Φ.s.sign * r)) ≤ -2 := by
    simp only [ded, hi, Bool.false_eq_true, ite_false, mem_ofPred_eq, ray_mem hρ, forall_true_left, ray_norm hρ]
  rw [e2]
  constructor
  · intro h
    by_cases h0 : 0 ≤ Φ.u.prior ρ
    · exact Or.inl h0
    · right
      filter_upwards [h, e1] with r h1 h2 h3 using h0 (h2.1 (h1 h3))
  · rintro (h | h)
    · filter_upwards [e1] with r h1 _ using h1.2 h
    · filter_upwards [h] with r h1 h2 using absurd h2 h1

theorem ded_end (hi : Φ.i = false) {y : Curve} {q : Sph} (h0 : ‖value q‖ = 0) : q ∈ ded Φ y := by
  simp only [ded, hi, Bool.false_eq_true, ite_false, mem_ofPred_eq, h0]
  intro _
  filter_upwards [self_mem_nhdsWithin] with r hr _
  have hn : realPt (Φ.s.sign * r) ∉ closure Φ.s.physicalRay := fun h => by
    have key : ∀ x : ℝ, 0 ≤ x → realPt (Φ.s.sign * r) ≠ realPt (Φ.s.sign * x) := fun x hx e => by
      have e1 : Φ.s.sign * r = Φ.s.sign * x := Complex.ofReal_injective (OnePoint.coe_injective e)
      have e2 := congrArg (Φ.s.sign * ·) e1
      simp only [sgn_sq] at e2
      exact absurd (e2 ▸ hx) (not_le.2 hr)
    rcases ray_cases h with h1 | h1 | ⟨x, hx, h1⟩
    · exact key 0 le_rfl (by rw [h1, mul_zero]; simp [realPt])
    · exact OnePoint.coe_ne_infty _ h1
    · exact key x hx.le h1
  simp only [rdg, hi, Bool.false_eq_true, ite_false, hn, le_refl]

theorem two_form (hi : Φ.i = false) (y : Curve) : wal Φ y ∩ ded Φ y = wal Φ y ∩ (fix Φ ∪ {p | ∃ q : ℚ, (0:ℝ) < q ∧ realPt (Φ.s.sign * (q:ℝ)) ∉ y.trace ∧
    (rad Φ.s.sign q y).Nonempty ∧ p = realPt (Φ.s.sign * fst Φ.s.sign q y)}) := by
  have ew : wal Φ y = y.trace := by simp [wal, N11_4Sda.flk, hi]
  ext p
  refine and_congr_right fun hp => ?_
  constructor
  · intro h
    by_cases hc : p ∈ closure Φ.s.physicalRay
    swap
    · exact Or.inl (Or.inl hc)
    rcases ray_cases hc with h1 | h1 | ⟨ρ, hρ, rfl⟩
    · exact Or.inl (Or.inr (Or.inl h1))
    · exact Or.inl (Or.inr (Or.inr (Or.inl h1)))
    rcases (ded_two hi hρ).1 h with h2 | h2
    · exact Or.inl (Or.inr (Or.inr (Or.inr (by rw [ray_norm hρ]; exact h2))))
    right
    obtain ⟨l, hl, hs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hρ).1 (h2.and (Ioo_mem_nhdsLT hρ))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show l < ρ from hl)
    have hq := hs ⟨hq1, hq2⟩
    rw [ew] at hp
    have hm : ρ ∈ rad Φ.s.sign q y := ⟨hq2.le, hp⟩
    refine ⟨q, hq.2.1, ew ▸ hq.1, ⟨ρ, hm⟩, ?_⟩
    have : fst Φ.s.sign q y = ρ := by
      refine le_antisymm (csInf_le (rad_bdd _ _ _) hm) (le_csInf ⟨ρ, hm⟩ fun r hr => ?_)
      by_contra hlt
      exact (hs ⟨hq1.trans_le hr.1, not_le.1 hlt⟩).1 (ew ▸ hr.2)
    rw [this]
  · rintro ((h | h | h | h) | ⟨q, hq, h1, h2, rfl⟩)
    · simp only [ded, hi, Bool.false_eq_true, ite_false, mem_ofPred_eq]; exact fun h' => absurd h' h
    · exact ded_end hi (by rw [h]; exact norm_eq_zero.2 (show value (pt 0) = 0 from rfl))
    · exact ded_end hi (by rw [h]; exact norm_eq_zero.2 rfl)
    · by_cases hc : p ∈ closure Φ.s.physicalRay
      swap
      · simp only [ded, hi, Bool.false_eq_true, ite_false, mem_ofPred_eq]; exact fun h' => absurd h' hc
      rcases ray_cases hc with h1 | h1 | ⟨ρ, hρ, rfl⟩
      · exact ded_end hi (by rw [h1]; exact norm_eq_zero.2 (show value (pt 0) = 0 from rfl))
      · exact ded_end hi (by rw [h1]; exact norm_eq_zero.2 rfl)
      · rw [ray_norm hρ] at h; exact (ded_two hi hρ).2 (Or.inl h)
    · have hm : fst Φ.s.sign q y ∈ rad Φ.s.sign q y := (rad_closed _ _ _).csInf_mem h2 (rad_bdd _ _ _)
      have hlt : (q:ℝ) < fst Φ.s.sign q y := lt_of_le_of_ne hm.1 fun e => h1 (by have := hm.2; rwa [← e] at this)
      refine (ded_two hi (hq.trans hlt)).2 (Or.inr ?_)
      filter_upwards [Ioo_mem_nhdsLT hlt] with r hr h3
      exact absurd (csInf_le (rad_bdd _ _ _) ⟨hr.1.le, ew ▸ h3⟩) (not_le.2 hr.2)

variable (Φ) in
/-- **The dead points of the flank**: a fixed countable union of closed sets and countably many moving points. -/
theorem ded_form : ∃ (E : ℕ → Set Sph) (G : ℚ → Set Curve) (P : ℚ → Curve → Sph), (∀ n, IsClosed (E n)) ∧ (∀ q, MeasurableSet (G q)) ∧
    (∀ q, Measurable (P q)) ∧ ∀ y, wal Φ y ∩ ded Φ y = wal Φ y ∩ ((⋃ n, E n) ∪ {p | ∃ q, y ∈ G q ∧ p = P q y}) := by
  by_cases hi : Φ.i = true
  · obtain ⟨K, hK, e⟩ := low_closed Φ
    refine ⟨K, fun _ => ∅, fun _ _ => pole, hK, fun _ => MeasurableSet.empty, fun _ => measurable_const, fun y => ?_⟩
    have : ded Φ y = {q | rdg Φ q ≤ -2} := by ext q; simp only [ded, hi, ite_true, mem_ofPred_eq]
    rw [this, e]; simp
  · have hi' : Φ.i = false := by simpa using hi
    obtain ⟨K, hK, e⟩ := fix_closed Φ
    refine ⟨K, fun q => {y | (0:ℝ) < q ∧ realPt (Φ.s.sign * (q:ℝ)) ∉ y.trace ∧ (rad Φ.s.sign q y).Nonempty},
      fun q y => realPt (Φ.s.sign * fst Φ.s.sign q y), hK, fun q => ?_, fun q => (cont_ray _).measurable.comp (meas_fst _ _), fun y => ?_⟩
    · refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ (meas_ne _ _))
      exact ((measurable_id.prodMk measurable_const) N11_4Sgc.meas_mem).compl
    · rw [two_form hi' y, e]
      congr 2
      ext p
      simp only [mem_ofPred_eq, and_assoc]

/-! ### The beginnings of a compact family -/

attribute [-instance] curveTopology in
theorem closed_begin {K : Set Curve} (h : compactCurves K) : IsClosed (Curve.ofRaw ⁻¹' {c | ∃ c' ∈ K, c.Prefix c'}) := by
  refine IsSeqClosed.isClosed fun f γ hf hγ => ?_
  choose c hc t ht e using hf
  obtain ⟨c₀, hc₀, u, hu, hl⟩ := h.2 c hc
  have h1 : Tendsto (fun n => dist (Curve.ofRaw (f (u n))) (Curve.ofRaw γ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => Real.pi / 2 * dist (f (u n)) γ) atTop (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.1 (hγ.comp hu.tendsto_atTop)).const_mul (Real.pi / 2)
      rwa [mul_zero] at this
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h2
    rw [CurveBorel.dist_ofRaw]
    exact CurveBorel.matchCost_le_dist _ _
  have h3 : Tendsto (fun n => dist (c (u n)) c₀) atTop (𝓝 0) := hl
  have key : ∀ n, ∃ T : I, dist ((c (u n)).part 0 (t (u n))) (c₀.part 0 T) ≤ dist (c (u n)) c₀ + 1 / ((n:ℝ) + 1) := fun n => by
    have hlt : (c (u n)).fd c₀ < dist (c (u n)) c₀ + 1 / ((n:ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨o, ho⟩ := N77_3Fin.Sup.fd_match hlt
    have h5 := N77_3Fin.Sup.fd_cut o ho (o ⟨t (u n), ht (u n)⟩)
    rw [o.symm_apply_apply] at h5
    exact ⟨_, h5⟩
  choose T hT using key
  obtain ⟨T₀, -, v, hv, hv'⟩ := isCompact_univ.tendsto_subseq (x := T) fun _ => mem_univ _
  have h6 : Tendsto (fun n => dist (c₀.part 0 (T (v n))) (c₀.part 0 T₀)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 (((N36_3.continuous_part0 c₀).tendsto _).comp ((continuous_subtype_val.tendsto _).comp hv'))
  have h7 : Tendsto (fun n => (dist (c (u n)) c₀ + 1 / ((n:ℝ) + 1)) + dist (Curve.ofRaw (f (u n))) (Curve.ofRaw γ)) atTop (𝓝 0) := by
    simpa using (h3.add tendsto_one_div_add_atTop_nhds_zero_nat).add h1
  have h8 : dist (Curve.ofRaw γ) (c₀.part 0 T₀) ≤ 0 := by
    have h9 := (h7.comp hv.tendsto_atTop).add h6
    rw [add_zero] at h9
    refine ge_of_tendsto' h9 fun n => ?_
    have a1 := hT (v n)
    rw [e] at a1
    have a2 := dist_triangle (Curve.ofRaw γ) (Curve.ofRaw (f (u (v n)))) (c₀.part 0 T₀)
    have a3 := dist_triangle (Curve.ofRaw (f (u (v n)))) (c₀.part 0 (T (v n))) (c₀.part 0 T₀)
    rw [dist_comm (Curve.ofRaw γ) (Curve.ofRaw (f (u (v n))))] at a2
    simp only [Function.comp_apply]
    linarith
  exact ⟨c₀, hc₀, T₀, T₀.2, (dist_le_zero.1 h8).symm⟩

end IGBlueprint.Lib.N11_4Shk
