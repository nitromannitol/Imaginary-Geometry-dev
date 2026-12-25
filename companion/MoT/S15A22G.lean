import MoT.S15A22F
import MoT.S15A22E

/-!
# 15.A22, part G: one label

For a point `q > 0` and labels `gr M j = j/(M+1)`: `Lab` says that `gr M j` is the first label not below the local time at the swallowing of `q`. `Fj` is a functional `g` of the path
up to the swallowing time of `q` on this event. `one_label`: the mean of `Fj` times the martingale of `x > q` at the time `T_v`, `v = gr M j`, is at most `x^{-p}` times the mean
of `Fj` under the law with the force `-4` at `x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A22

open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
open MoT.Anc MoT.Anc8 MoT.S08A MoT.Sk15

variable {a b : Stage} {t : ℝ≥0} {q x β k r : ℝ} {ℓ : Stage → ℝ≥0 → ℝ≥0} {v s : ℝ≥0} {n M j : ℕ} {w w' : Dr} {g : Curve → ℝ≥0∞}

theorem exists_pt {s t : ℝ≥0} (h : s < t) : ∃ m, s < S08I.pt' m ∧ S08I.pt' m < t := by
  obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)
  exact ⟨m, hm.1, hm.2⟩

/-- The local time is above `v` before the swallowing of `q`. -/
def Abv (β : ℝ) (q : ℝ) (v : ℝ≥0) (w : Dr) : Prop := ∃ m, S08I.pt' m < sw q w ∧ (v : ℝ) < lcl β w (S08I.pt' m)

/-- `gr M j` is the first label not below the local time at the swallowing of `q`. -/
def Lab (β : ℝ) (q : ℝ) (M j : ℕ) (w : Dr) : Prop := ¬ Abv β q (gr M j) w ∧ ∀ i < j, Abv β q (gr M i) w

/-- `q` is swallowed. -/
def Hit (q : ℝ) (w : Dr) : Prop := gp q w (sw q w) = 0

/-- The path of the stage up to `t`, a Borel function of both. -/
def seg (a : Stage) (t : ℝ≥0) : Curve := Lib.N42_1StageCurve.segment a t

/-- `g` of the path up to the swallowing of `q`. -/
def Fq (g : Curve → ℝ≥0∞) (q : ℝ) (a : Stage) : ℝ≥0∞ := if Hit q (drv a) ∧ (sw q (drv a) : ℝ≥0∞) < a.life then g (seg a (sw q (drv a))) else 0

def Fj (g : Curve → ℝ≥0∞) (β q : ℝ) (M j : ℕ) (a : Stage) : ℝ≥0∞ := if Lab β q M j (drv a) then Fq g q a else 0

theorem Fj_zero (h : ¬ Lab β q M j (drv a)) : Fj g β q M j a = 0 := ite_eq_right h
theorem Fj_eq (h : Lab β q M j (drv a)) : Fj g β q M j a = Fq g q a := ite_eq_left h
theorem Fq_zero (h : ¬ Hit q (drv a)) : Fq g q a = 0 := ite_eq_right fun h' => h h'.1

theorem Fj_ne (h : Fj g β q M j a ≠ 0) : Lab β q M j (drv a) ∧ Hit q (drv a) := by
  have h1 : Lab β q M j (drv a) := by by_contra h'; exact h (Fj_zero h')
  exact ⟨h1, by by_contra h'; exact h ((Fj_eq h1).trans (Fq_zero h'))⟩

theorem measurable_seg {T : Stage → ℝ≥0} (hT : Measurable T) : Measurable fun a => seg a (T a) :=
  Lib.N42_1StageCurve.measurable_segment.comp (f := fun a : Stage => (a, T a)) (measurable_id.prodMk hT)

theorem measurableSet_abv (β q : ℝ) (v : ℝ≥0) : MeasurableSet {w | Abv β q v w} := by
  have e : {w | Abv β q v w} = ⋃ m, {w | S08I.pt' m < sw q w} ∩ {w | (v : ℝ) < lcl β w (S08I.pt' m)} := by ext w; simp [Abv]
  rw [e]
  exact MeasurableSet.iUnion fun m => (measurableSet_lt measurable_const (measurable_sw q)).inter (measurableSet_lt measurable_const (measurable_lcl β _))

theorem measurableSet_lab (β q : ℝ) (M j : ℕ) : MeasurableSet {w | Lab β q M j w} := by
  have e : {w | Lab β q M j w} = {w | Abv β q (gr M j) w}ᶜ ∩ ⋂ i, ⋂ (_ : i < j), {w | Abv β q (gr M i) w} := by ext w; simp [Lab]
  rw [e]
  exact (measurableSet_abv β q _).compl.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_abv β q _)

theorem measurable_life : Measurable fun a : Stage => a.life := by
  have h : Measurable fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η)) := comap_measurable _
  have h1 : Measurable fun a : Drive => (a.W, a.V, a.life, decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) := comap_measurable _
  exact measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (h1.comp (measurable_fst.comp h))))

theorem measurable_Fq (hg : Measurable g) (q : ℝ) : Measurable (Fq g q) := by
  have hs : Measurable fun a => sw q (drv a) := (measurable_sw q).comp measurable_drv
  have h1 : MeasurableSet {a : Stage | Hit q (drv a)} :=
    measurable_gp (X := fun _ : Stage => q) measurable_const measurable_drv hs (measurableSet_singleton 0)
  have h2 : MeasurableSet {a : Stage | (sw q (drv a) : ℝ≥0∞) < a.life} := measurableSet_lt hs.coe_nnreal_ennreal measurable_life
  have h3 : Measurable fun a => g (seg a (sw q (drv a))) := hg.comp (measurable_seg hs)
  exact Measurable.ite (h1.inter h2) h3 measurable_const

theorem measurable_Fj (hg : Measurable g) (β q : ℝ) (M j : ℕ) : Measurable (Fj g β q M j) :=
  Measurable.ite (measurable_drv (measurableSet_lab β q M j)) (measurable_Fq hg q) measurable_const

theorem Lab.unique {i : ℕ} (h : Lab β q M i w) (h' : Lab β q M j w) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd (h'.2 i h1) h.1
  · exact h1
  · exact absurd (h.2 j h1) h'.1

theorem tsum_Fj_le (g : Curve → ℝ≥0∞) (β q : ℝ) (M : ℕ) (a : Stage) : ∑' j, Fj g β q M j a ≤ Fq g q a := by
  by_cases h : ∃ i, Lab β q M i (drv a)
  · obtain ⟨i, hi⟩ := h
    rw [tsum_eq_single (f := fun j => Fj g β q M j a) i fun j hj => Fj_zero fun hl => hj (Lab.unique hl hi)]
    exact (Fj_eq hi).le
  · refine (ENNReal.tsum_eq_zero.2 fun j => Fj_zero fun hl => h ⟨j, hl⟩).le.trans zero_le

/-! ## The functional sees only the path up to the swallowing time -/

theorem seg_congr (ha : Continuous a.η) (hb : Continuous b.η) (h : ∀ u ≤ t, b.η u = a.η u) : seg b t = seg a t := by
  unfold seg Lib.N42_1StageCurve.segment
  congr 1
  ext u
  have h1 : ((t : ℝ) * u).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg u.2.2)
  show pt (Lib.StageLaw.creg b.η _) = pt (Lib.StageLaw.creg a.η _)
  rw [Lib.StageLaw.creg_eq ha, Lib.StageLaw.creg_eq hb, h _ h1]

theorem abv_congr (h : ∀ u ≤ sw q w, w u = w' u) (hs : sw q w' = sw q w) : Abv β q v w ↔ Abv β q v w' := by
  unfold Abv
  rw [hs]
  refine exists_congr fun m => and_congr_right fun hm => ?_
  rw [lcl_congr fun u hu => h u (hu.trans hm.le)]

/-- Two stages which agree up to the swallowing of `q`. -/
theorem Fj_core (ha : Continuous a.η) (hb : Continuous b.η) (hd : ∀ u ≤ sw q (drv a), drv a u = drv b u) (hη : ∀ u ≤ sw q (drv a), b.η u = a.η u)
    (hl : (sw q (drv a) : ℝ≥0∞) < b.life) (hne : Fj g β q M j a ≠ 0) :
    sw q (drv b) = sw q (drv a) ∧ Fj g β q M j b = Fj g β q M j a := by
  obtain ⟨hl1, h1⟩ := Fj_ne hne
  obtain ⟨h2, h3⟩ := sw_congr h1 hd
  have hl' : Lab β q M j (drv b) := ⟨fun h => hl1.1 ((abv_congr hd h3).2 h), fun i hi => (abv_congr hd h3).1 (hl1.2 i hi)⟩
  refine ⟨h3, ?_⟩
  have h4 : (sw q (drv a) : ℝ≥0∞) < a.life := by
    by_contra h; exact hne ((Fj_eq hl1).trans (ite_eq_right fun h' => h h'.2))
  have e1 : Fj g β q M j b = g (seg b (sw q (drv b))) :=
    (Fj_eq hl').trans (ite_eq_left ⟨by unfold Hit; rw [h3]; exact h2, by rw [h3]; exact hl⟩)
  have e2 : Fj g β q M j a = g (seg a (sw q (drv a))) := (Fj_eq hl1).trans (ite_eq_left ⟨h1, h4⟩)
  rw [e1, e2, h3, seg_congr ha hb hη]

theorem Fj_local (ha : a.generated) (haW : Continuous a.W) (ha0 : a.W 0 = 0) (hb : b.generated) (hbW : Continuous b.W) (hb0 : b.W 0 = 0)
    (htop : a.life = ⊤) {S : ℝ≥0} (hS : (S : ℝ≥0∞) < b.life) (hab : ∀ u ≤ S, b.W u = a.W u) (hsw : sw q (drv a) ≤ S) (hne : Fj g β q M j a ≠ 0) :
    sw q (drv b) = sw q (drv a) ∧ Fj g β q M j b = Fj g β q M j a :=
  Fj_core (Lib.N2_5.continuous_eta_of_generated ha) (Lib.N2_5.continuous_eta_of_generated hb)
    (fun u hu => by rw [drv_eq haW, drv_eq hbW, hab u (hu.trans hsw)])
    (fun u hu => Lib.N8_2AgreeMeas.eta_eq_of_W_eq ha hb haW hbW ha0 hb0 (by rw [htop]; exact ENNReal.coe_lt_top)
      (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hu.trans hsw)) hS) fun r hr => hab r (hr.trans (hu.trans hsw)))
    (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hsw) hS) hne

/-! ## The stopping rules tend to `T_v` -/

theorem gr_near (n : ℕ) (t : ℝ≥0) : ∃ m, t < gr n m ∧ gr n m ≤ t + 1 / ((n : ℝ≥0) + 1) := by
  have h0 : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
  refine ⟨⌊((n : ℝ≥0) + 1) * t⌋₊ + 1, ?_, ?_⟩
  · unfold gr
    rw [lt_div_iff₀ h0, mul_comm]; exact_mod_cast Nat.lt_floor_add_one (((n : ℝ≥0) + 1) * t)
  · unfold gr
    rw [Nat.cast_add, Nat.cast_one, add_div]
    gcongr
    rw [div_le_iff₀ h0, mul_comm]; exact Nat.floor_le zero_le

theorem gridT_le (h : Gd β ℓ a) (n : ℕ) (v : ℝ≥0) : gridT β n v (drv a) ≤ cT ℓ a v + 1 / ((n : ℝ≥0) + 1) := by
  obtain ⟨m, h1, h2⟩ := gr_near n (cT ℓ a v)
  refine le_trans (gr_mono n (Nat.find_min' _ (Or.inl ?_))) h2
  rw [lcl_eq h]; exact_mod_cast lt_ell h h1

theorem lt_gridT (h : Gd β ℓ a) (hn : cT ℓ a v < n) : cT ℓ a v < gridT β n v (drv a) := by
  rcases gridT_spec β n v (drv a) with h1 | h1
  · rw [lcl_eq h] at h1
    have h1 : v < ℓ a (gridT β n v (drv a)) := by exact_mod_cast h1
    by_contra hn
    have h2 := h.clock.mono (not_lt.1 hn)
    rw [ell_cT h] at h2
    exact h1.not_ge h2
  · exact hn.trans_le h1

theorem tendsto_gridT (h : Gd β ℓ a) (v : ℝ≥0) : Tendsto (fun n => gridT β n v (drv a)) atTop (𝓝 (cT ℓ a v)) := by
  have h1 : Tendsto (fun n : ℕ => cT ℓ a v + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (cT ℓ a v)) := by
    have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h2.const_add (cT ℓ a v)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ (Eventually.of_forall fun n => gridT_le h n v)
  obtain ⟨m, hm⟩ := exists_nat_gt (cT ℓ a v)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (lt_gridT h (hm.trans_le (by exact_mod_cast hn))).le

theorem stp_facts (h : Gd β ℓ a) (hx : 0 < x) (hg : gp x (drv a) (cT ℓ a v) ≠ 0) :
    Tendsto (fun n => stp β n v x (drv a)) atTop (𝓝 (cT ℓ a v)) ∧ ∀ᶠ n in atTop, cT ℓ a v ≤ stp β n v x (drv a) := by
  obtain ⟨s, hs, h1⟩ : ∃ s, cT ℓ a v < s ∧ gp x (drv a) s ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝[>] cT ℓ a v, gp x (drv a) t ≠ 0 := nhdsWithin_le_nhds ((gp x (drv a)).continuous.continuousAt.eventually_ne hg)
    obtain ⟨t, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨t, h3, h2⟩
  have h2 := eventually_lt_capT hx (lt_of_le_of_ne (gp_nonneg hx.le _ _) h1.symm)
  have h3 := (tendsto_gridT h v).eventually_lt_const hs
  have e : ∀ᶠ n in atTop, gridT β n v (drv a) = stp β n v x (drv a) := by
    filter_upwards [h2, h3] with n h4 h5 using (min_eq_left (h5.trans h4).le).symm
  refine ⟨(tendsto_gridT h v).congr' e, ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (cT ℓ a v)
  filter_upwards [e, eventually_ge_atTop m] with n h4 hn
  rw [← h4]; exact (lt_gridT h (hm.trans_le (by exact_mod_cast hn))).le

/-- On the event of the label `v`, `q` is swallowed at a positive time at most `T_v`. -/
theorem lab_le (h : Gd β ℓ a) (h0 : 0 < q) (hq : Hit q (drv a)) (hl : ¬ Abv β q v (drv a)) : 0 < sw q (drv a) ∧ sw q (drv a) ≤ cT ℓ a v := by
  constructor
  · refine lt_of_le_of_ne bot_le fun e => ?_
    unfold Hit at hq
    rw [← e, gp_zero (by rw [drv_eq h.chord.shore.cont]; exact h.chord.shore.zero) h0.le] at hq
    exact h0.ne' hq
  · by_contra hn
    obtain ⟨m, h1, h2⟩ := exists_pt (not_le.1 hn)
    exact hl ⟨m, h2, by rw [lcl_eq h]; exact_mod_cast lt_ell h h1⟩

/-! ## The inequality for one label -/

theorem martE_tendsto (h : Gd β ℓ a) (hx : 0 < x) (hg : gp x (drv a) (cT ℓ a v) ≠ 0) (h0 : 0 < cT ℓ a v) :
    Tendsto (fun n => martE k r x (drv a) (stp β n v x (drv a))) atTop (𝓝 (martE k r x (drv a) (cT ℓ a v))) := by
  obtain ⟨s, hs, h1⟩ : ∃ s, cT ℓ a v < s ∧ gp x (drv a) s ≠ 0 := by
    have h1 : ∀ᶠ t in 𝓝[>] cT ℓ a v, gp x (drv a) t ≠ 0 := nhdsWithin_le_nhds ((gp x (drv a)).continuous.continuousAt.eventually_ne hg)
    obtain ⟨t, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨t, h3, h2⟩
  have hc := (continuousWithinAt_mart (k := k) (r := r) hx hg hs h1).resolve_right h0.ne'
  have ht := (stp_facts h hx hg).1
  rw [martE_eq hx hg]
  refine (ENNReal.tendsto_ofReal (hc.tendsto.comp ht)).congr' ?_
  filter_upwards [ht.eventually ((gp x (drv a)).continuous.continuousAt.eventually_ne hg)] with n hn using (martE_eq hx hn).symm

/-- **The inequality for one label.** -/
theorem one_label (hk : 0 < k) (hr : -2 < r) (h0 : 0 < q) (hqx : q < x) (hg : Measurable g) (hae : ∀ᵐ a ∂stageLaw k (fw r), Gd β ℓ a) (M j : ℕ) :
    ∫⁻ a, Fj g β q M j a * martE k r x (drv a) (cT ℓ a (gr M j)) ∂stageLaw k (fw r) ≤
      ENNReal.ofReal (x ^ (-(4 / k) - 2 * r / k)) * ∫⁻ b, Fj g β q M j b ∂stageLaw k (pw r x) := by
  have hx : 0 < x := h0.trans hqx
  set v := gr M j with hv
  let Ψ : ℕ → Stage → ℝ≥0∞ := fun n a => if sw q (drv a) ≤ stp β n v x (drv a) then Fj g β q M j a else 0
  have hsw : Measurable fun a => sw q (drv a) := (measurable_sw q).comp measurable_drv
  have hst : ∀ n, Measurable fun a => stp β n v x (drv a) := fun n => (measurable_stp β n v x).comp measurable_drv
  have hΨm : ∀ n, Measurable (Ψ n) := fun n => Measurable.ite (measurableSet_le hsw (hst n)) (measurable_Fj hg β q M j) measurable_const
  have hΨle : ∀ n b, Ψ n b ≤ Fj g β q M j b := fun n b => by
    show (if _ then _ else _) ≤ _
    split_ifs
    · exact le_rfl
    · exact zero_le
  have hmain : ∀ᶠ n : ℕ in atTop, ∫⁻ a, Ψ n a * martE k r x (drv a) (stp β n v x (drv a)) ∂stageLaw k (fw r) ≤
      ENNReal.ofReal (x ^ (-(4 / k) - 2 * r / k)) * ∫⁻ b, Fj g β q M j b ∂stageLaw k (pw r x) := by
    filter_upwards [eventually_gt_atTop 0, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hx] with n hn hnx
    refine (tilt hk hr hx (measurable_stp β n v x) (loc_stp β n v x) (N := n) (stp_le β n v x) (δ := 1 / ((n : ℝ) + 1)) (by positivity)
      (fun w hw t ht => le_gp_of_le_capT hw hnx (ht.trans (min_le_right _ _))) (fun w hw => lt_min (gridT_pos hn v w) (capT_pos hn hw hnx)) (hΨm n)
      fun a b ha haW ha0 htop hb hbW hb0 hS hab => ?_).trans (mul_le_mul_right (lintegral_mono (hΨle n)) _)
    by_cases h1 : sw q (drv a) ≤ stp β n v x (drv a)
    · by_cases h2 : Fj g β q M j a = 0
      · rw [show Ψ n a = Fj g β q M j a from ite_eq_left h1, h2]; exact zero_le
      · obtain ⟨h3, h4⟩ := Fj_local ha haW ha0 hb hbW hb0 htop hS hab h1 h2
        have h5 : stp β n v x (drv b) = stp β n v x (drv a) := loc_stp β n v x _ _ fun u hu => by rw [drv_eq haW, drv_eq hbW, hab u hu]
        rw [show Ψ n a = Fj g β q M j a from ite_eq_left h1, show Ψ n b = Fj g β q M j b from ite_eq_left (by rw [h3, h5]; exact h1), h4]
    · rw [show Ψ n a = 0 from ite_eq_right h1]; exact zero_le
  calc ∫⁻ a, Fj g β q M j a * martE k r x (drv a) (cT ℓ a v) ∂stageLaw k (fw r)
      ≤ ∫⁻ a, liminf (fun n => Ψ n a * martE k r x (drv a) (stp β n v x (drv a))) atTop ∂stageLaw k (fw r) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with a h
        by_cases h1 : Fj g β q M j a = 0
        · rw [h1, zero_mul]; exact zero_le
        by_cases h2' : martE k r x (drv a) (cT ℓ a v) = 0
        · rw [h2', mul_zero]; exact zero_le
        have h2 : gp x (drv a) (cT ℓ a v) ≠ 0 := fun h => h2' (martE_zero h)
        obtain ⟨hl, hh⟩ := Fj_ne h1
        obtain ⟨h3, h4⟩ := lab_le h h0 hh hl.1
        obtain ⟨-, h5⟩ := stp_facts h hx h2
        refine le_of_eq (Tendsto.liminf_eq ?_).symm
        have h6 := ENNReal.Tendsto.const_mul (a := Fj g β q M j a) (martE_tendsto (k := k) (r := r) h hx h2 (h3.trans_le h4))
          (Or.inl h2')
        refine h6.congr' ?_
        filter_upwards [h5] with n hn
        rw [show Ψ n a = Fj g β q M j a from ite_eq_left (h4.trans hn)]
    _ ≤ liminf (fun n => ∫⁻ a, Ψ n a * martE k r x (drv a) (stp β n v x (drv a)) ∂stageLaw k (fw r)) atTop :=
        lintegral_liminf_le fun n => (hΨm n).mul (measurable_martE measurable_const measurable_drv (hst n))
    _ ≤ _ := by
        refine liminf_le_of_frequently_le' (hmain.frequently)

end MoT.S15A22
