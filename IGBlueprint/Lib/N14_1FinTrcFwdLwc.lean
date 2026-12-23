import IGBlueprint.Lib.N14_1FinTrcFwdLwb
import IGBlueprint.Lib.N14_1FinTrcFwdNrt
import IGBlueprint.Lib.N14_1FinTrcRomMkv

/-!
# After a good record the rest passes the test with a chance bounded below

`lowC_of_room`: `LowC` from the room beyond `v` (`RomVS`) and `noRet`, for a test, an exit level `-b` and a distance `g`, with the plane facts in `Lev`.
The chord is stopped at `v` (11.3 with the tube of the room), then at its first visit of the level `-b`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint IGBlueprint.Lib.N14_1FinTst IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcRom IGBlueprint.Lib.N11_3Fin

attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- **The plane facts** for the exit level `-b`, the angles `S` there and the level `-b + g`. -/
structure Plc (s : Side) (P Q : Tst) (V : Curve → Prop) (a b g φ : ℝ) (S : Region) : Prop where
  ok : Q.ok
  opS : IsOpen S
  up : ∀ p, p ∈ Q.R ∨ p ∈ Q.E.area → high (-b) p
  ang : ∀ p ∈ S, p ∈ atLevel (-b) → ∃ ζ ∈ Zone s φ, 0 < ζ.im ∧ ζ.im < Real.pi ∧ ζ.re = -b ∧ p = logPoint ζ
  clear : ∀ X, Cur s X → P.good X → V X → ∀ ζ ∈ Zone s φ, -b - 1 ≤ ζ.re → ζ.re ≤ -b → logPoint ζ ∉ X.trace
  low : ∀ p, ¬ high (-b + g) p → p ∈ Q.U ∧ p ∉ Bbx Q
  far : -b + g ≤ 5 * a

variable {k a b g φ δ : ℝ} {s : Side} {P Q : Tst} {V : Curve → Prop} {S : Region} {L : ℕ} {B r : ℝ} {X : Curve} {d : ChordData} {A : Set Curve} {T : Tube}

theorem inS_good (h : InS s X d) : d.good := by
  obtain ⟨U, hU⟩ := h.strip
  have h1 : U = d.region := hU.1.1.1.2.2.1.image_eq.symm
  exact ⟨N5_2.ready_of_legal h.legal, h1 ▸ hU.1.1, by rintro _ ⟨p, hp, rfl⟩; exact h.up hp⟩

theorem inS_ends (hX : Cur s X) (h : InS s X d) : d.launch = pole ∧ d.goal = pt 0 :=
  ⟨(inS_dom hX h).f0, (inS_dom hX h).f1⟩

/-- The stop at `v`. -/
theorem step_room (hk : ordinary k) (hP : Plc s P Q V a b g φ S) (hA : MeasurableSet A) (hX : Cur s X) (h : InS s X d) {p : ℝ}
    (hM : ∃ q : Curve → ℝ≥0∞, Measurable q ∧ (∀ S, MeasurableSet S → ∫⁻ y in S, q y ∂((d.law k).map fun c => c.through Q.E.v) ≤
      d.law k {z | z.through Q.E.v ∈ S ∧ T.follows (z.after (z.through Q.E.v))}) ∧
        ∀ᵐ y ∂((d.law k).map fun c => c.through Q.E.v), y.finish ∈ Q.E.v → y.start ∉ Q.E.v → beyondU T d (one s.opp r) δ y → ENNReal.ofReal p ≤ q y)
    (hb : ∀ y, RecV Q y → beyondU T d (one s.opp r) δ y) :
    ENNReal.ofReal p * d.law k (ev Q A) ≤ d.law k {z | (RecE Q (z.through Q.E.v) ∧ (z.through Q.E.v).rev ∈ A) ∧ T.follows (z.after (z.through Q.E.v))} := by
  obtain ⟨q, -, q1, q2⟩ := hM
  have hv := v_closed hP.ok.box
  have mT : Measurable fun c : Curve => c.through Q.E.v := N37_3.measurable_through hv
  have mS : MeasurableSet {y : Curve | RecE Q y ∧ y.rev ∈ A} := (meas_recE hP.ok).inter (N12_1Fin.measurable_rev hA)
  have hst : ∀ᵐ y ∂((d.law k).map fun c => c.through Q.E.v), y.start ∉ Q.E.v := by
    refine (ae_map_iff mT.aemeasurable (meas_start hv).compl).2 ?_
    filter_upwards [ae_ends hk (inS_good h) h.legal] with c hc
    show (c.through Q.E.v).start ∉ Q.E.v
    rw [N11_3Fin.through_start c hv, hc.1, (inS_ends hX h).1]
    rintro ⟨z, hz, e⟩
    have := hP.ok.box.2.2 ⟨z, hz.1, e⟩
    exact N42_1Fin.pole_not_half this
  refine le_trans ?_ (q1 _ mS)
  have e1 : d.law k (ev Q A) = ((d.law k).map fun c => c.through Q.E.v) {y | RecE Q y ∧ y.rev ∈ A} := (Measure.map_apply mT mS).symm
  rw [e1, ← setLIntegral_const]
  refine lintegral_mono_ae ?_
  refine (ae_restrict_iff' mS).2 ?_
  filter_upwards [q2, hst] with y h1 h2 h3
  exact h1 h3.1.fin h2 (hb y (recV_of hP.ok h3.1))

/-- The stop at the level `-b`. -/
theorem step_low (hk : ordinary k) (hP : Plc s P Q V a b g φ S) (hA : MeasurableSet A) (hX : Cur s X) (hXP : P.good X) (hXV : V X) (h : InS s X d)
    (hN : ∀ (a' : Stage) (t : ℝ≥0) (ζ₀ : ℂ), Stp s X d b φ a' t ζ₀ → (d.after a' t).law k {c | ∃ p ∈ c.trace, high (-b + g) p} ≤ 1 / 2) :
    d.law k {c | (c.through (atLevel (-b))).finish ∈ atLevel (-b) ∧ Nxt Q A S (c.through (atLevel (-b)))} ≤
      2 * d.law k {c | (c.through (atLevel (-b))).finish ∈ atLevel (-b) ∧ Nxt Q A S (c.through (atLevel (-b))) ∧
        (c.after (c.through (atLevel (-b)))).trace ⊆ {p | high (-b + g) p}ᶜ} := by
  set Z := atLevel (-b) with hZd
  have hZ : IsClosed Z := level_closed (-b)
  obtain ⟨e0, e1⟩ := inS_ends hX h
  have hl0 : d.launch ∉ Z := fun h' => h'.1 (.inl e0)
  have hg0 : d.goal ∉ Z := fun h' => h'.2 (.inl e1)
  obtain ⟨η, Ψ, κ, hη, hΨ, hκ, hD, hae⟩ := restZ hk (inS_good h) h.legal hZ hl0 hg0
  have mN := meas_nxt (A := A) hP.ok hA hP.opS
  have mH : MeasurableSet {u : Curve | u.trace ⊆ {p | high (-b + g) p}ᶜ} := N11_1Rep.meas_sub (N14_1.isOpen_high _).isClosed_compl
  have h1 := hD {q | Nxt Q A S q.1} (mN.preimage measurable_fst)
  have h2 := hD {q | Nxt Q A S q.1 ∧ q.2.trace ⊆ {p | high (-b + g) p}ᶜ} ((mN.preimage measurable_fst).inter (mH.preimage measurable_snd))
  refine (le_of_eq h1).trans (le_trans ?_ (mul_le_mul' le_rfl (le_of_eq h2.symm)))
  rw [← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with y hy
  obtain ⟨a', t, hu, hra, ht, hseg, hgd, hlg, hf, hth, hκy⟩ := hy
  by_cases hNy : Nxt Q A S (Ψ y)
  · -- the place of the tip
    obtain ⟨ζ₀, z1, z2, z3, z4, z5⟩ := hP.ang _ hNy.fin hf
    have hS : Stp s X d b φ a' t ζ₀ := by
      refine ⟨hX, h, hu, hra, ht, hP.clear X hX hXP hXV, z1, z2, z3, z4, by rw [hseg]; exact z5, fun p hp => ?_⟩
      rw [hseg] at hp
      obtain ⟨x, hx, a1, a2, e1, -⟩ := through_seg (Ψ y) hZ
      have hz := run_cont (Ψ y)
      rw [hth] at e1
      have hst : (Ψ y).start = pole := by
        rw [← hseg, ← e0]
        have hD' := inS_dom hX h
        have hg := hra.reg.geo ht (N65_1Fin.le_top' hra.life t)
        have h5 := (ends_ofFun (hD'.cht.cont.comp (run_cont (a'.segment t)) fun v hv => hg.sub ⟨v, hv, rfl⟩)).1
        refine h5.trans ?_
        show d.f (a'.segment t).start = d.f (pt 0)
        rw [hg.start]
      rw [e1, seg_trace hz i0 hx, uIcc_of_le hx.1] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rcases hq.2.eq_or_lt with h5 | h5
      · left; rw [h5, ← z5]
        conv_rhs => rw [e1]
        exact (seg_ends hz i0 hx).2.symm
      · right
        have hqI : q ∈ I := ⟨hq.1, hq.2.trans hx.2⟩
        by_contra h6
        have h7 : low (-b) ((Ψ y).run q) := by
          by_contra h8
          exact a1 q hqI h5 ⟨h6, h8⟩
        obtain ⟨r', hr', h9⟩ := visits hz hqI (.inl hst) h7
        exact a1 r' ⟨hr'.1, hr'.2.trans hqI.2⟩ (hr'.2.trans_lt h5) h9
    have h3 := hN a' t ζ₀ hS
    have hpr : IsProbabilityMeasure ((d.after a' t).law k) := law_prob hk hgd
    have s1 : {u : Curve | Nxt Q A S (Ψ y)} = univ := eq_univ_of_forall fun u => hNy
    have s2 : {u : Curve | Nxt Q A S (Ψ y) ∧ u.trace ⊆ {p | high (-b + g) p}ᶜ} = {u | u.trace ⊆ {p | high (-b + g) p}ᶜ} :=
      ext fun u => ⟨fun h => h.2, fun h => ⟨hNy, h⟩⟩
    rw [s1, s2, hκy, measure_univ]
    have h4 : {c : Curve | ∃ p ∈ c.trace, high (-b + g) p} = {u : Curve | u.trace ⊆ {p | high (-b + g) p}ᶜ}ᶜ := by
      ext u
      constructor
      · rintro ⟨p, hp, hp'⟩ h5; exact h5 hp hp'
      · intro h5
        by_contra h6
        exact h5 fun p hp hp' => h6 ⟨p, hp, hp'⟩
    rw [h4, prob_compl_eq_one_sub mH] at h3
    have h5 : (1 : ℝ≥0∞) / 2 ≤ (d.after a' t).law k {u | u.trace ⊆ {p | high (-b + g) p}ᶜ} := by
      have h6 := tsub_le_iff_right.1 h3
      have h7 : (1 : ℝ≥0∞) / 2 + 1 / 2 ≤ 1 / 2 + (d.after a' t).law k {u | u.trace ⊆ {p | high (-b + g) p}ᶜ} := by
        rwa [ENNReal.add_halves]
      exact (ENNReal.add_le_add_iff_left (by norm_num)).1 h7
    calc (1 : ℝ≥0∞) = 2 * (1 / 2) := by rw [mul_one_div, ENNReal.div_self (by norm_num) (by norm_num)]
      _ ≤ _ := mul_le_mul' le_rfl h5
  · have s1 : {u : Curve | Nxt Q A S (Ψ y)} = ∅ := eq_empty_of_forall_notMem fun u hu => hNy hu
    rw [s1, measure_empty]; exact zero_le

/-- **`LowC` from the room and the bound for the return.** -/
theorem lowC_of_room (hk : ordinary k) (hB : 0 < B) (hr : -2 < r) (hP : Plc s P Q V a b g φ S) (hR : RomVS s P Q V a b S)
    (hN : ∀ (s : Side) (X : Curve) (d : ChordData) (b φ : ℝ) (a : Stage) (t : ℝ≥0) (ζ₀ : ℂ), Stp s X d b φ a t ζ₀ → d.bounded L B → Far (-b + g) d →
      d.w.total s.opp = r → (d.after a t).law k {c | ∃ p ∈ c.trace, high (-b + g) p} ≤ 1 / 2) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ LowC s k L B r a P Q V M := by
  obtain ⟨T, δ, hδ, hTv, hT3, hTf, hTr⟩ := hR
  obtain ⟨p, hp, hM⟩ := markovU k δ B hk hδ hB (max L 3) (one s.opp r) fun i => by
    unfold one; split_ifs
    · exact hr
    · norm_num
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  refine ⟨2 / ENNReal.ofReal p, (ENNReal.div_lt_top (by norm_num) hp0).ne, fun X d hX hXP h hb hF ht hXV A hA => ?_⟩
  have hgd := inS_good h
  have hv := v_closed hP.ok.box
  have hgoal : d.goal ∉ Q.E.v := by
    rw [(inS_ends hX h).2]
    rintro ⟨z, hz, e⟩
    have := hP.ok.box.2.2 ⟨z, hz.1, e⟩
    exact lt_irrefl _ (N17_2Chart.mem_half.1 this)
  have h1 := step_room hk hP hA hX h (hM d T Q.E.v hgd (fun i => ⟨((hb i).1).trans (le_max_left _ _), (hb i).2⟩) h.legal hTv (hT3 ▸ le_max_right _ _) hv hgoal)
    fun y hy => ht ▸ hTr X d y hX hXP hXV h hgd hF hy
  have hF' : Far (-b + g) d := fun i m hm => (hF i m hm).imp_right (high_mono hP.far)
  have h2 := step_low (A := A) hk hP hA hX hXP hXV h fun a' t ζ₀ hS => hN s X d b φ a' t ζ₀ hS hb hF' ht
  have h3 : ENNReal.ofReal p * d.law k (ev Q A) ≤ 2 * d.law k {c | c ∈ ev Q A ∧ RestE Q (c.after (c.through Q.E.v))} := by
    refine h1.trans (le_trans (measure_mono_ae ?_) (h2.trans (mul_le_mul' le_rfl (measure_mono ?_))))
    · filter_upwards [ae_ends hk hgd h.legal] with c hc hc'
      exact nxt_of_follows hP.ok hP.up (hc.1.trans (inS_ends hX h).1) hTf hc'.1.1 hc'.1.2 hc'.2
    · rintro c ⟨-, c2, c3⟩
      exact rest_of_nxt hP.ok (level_closed (-b)) c2 fun p hp => hP.low p (c3 hp)
  rw [ENNReal.div_eq_inv_mul, mul_assoc]
  rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hp0) (.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h3

end IGBlueprint.Lib.N14_1FinTrcFwd
