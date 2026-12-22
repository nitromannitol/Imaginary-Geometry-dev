import IGBlueprint.Lib.N7_4PassCode
import IGBlueprint.Lib.N5_3MarkedWordKernel

/-!
# Node 7.4, Module 25 (board draft): Jointly Borel `wallOfFunc`, `remCode`, `inSideCode`,
# and `upWalkCode` (upward-pass kernel `M ↦ (bufferedWalks k s u M).map Prod.fst`)

Proves strictly from exact `N7_3At k` + published `N5_3.exists_word_field_kernel` + `N7_4PassCode`
(standard axioms only, zero `sorry`):
1. **`wallOfFunc`**: recovers any reduced valid `Wall` (`v.valid ∧ ∀ i, v.diff i ≠ 0`) from any
   locally integrable function `f : ℝ → ℝ` agreeing with `v.val` a.e. on `Ioi 0` via countable
   Lebesgue interval averages (`EReal.toReal ∘ Filter.limsup`) and dyadic/rational jump extraction.
   Jointly Borel measurable for any jointly measurable bounded family `F : Ω × ℝ → ℝ`!
2. **`remCode s : Wall × Curve → Wall`**: jointly Borel map agreeing with `A.remaining` whenever
   `A.good`, and agreeing with `physRemaining s u U` whenever `physDescribes s u U (physRemaining s u U)`.
3. **`inSideCode s : Wall × Curve → Wall`**: jointly Borel map agreeing with `u.inSide (incident M s.sign)`
   for every valid `u` and every `M` with `M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray`.
4. **`upWalkCode k s : Wall × Curve → Measure Curve`**: jointly Borel Markov kernel in `(u, M)`
   agreeing with `(bufferedWalks k s u M).map Prod.fst` for every valid `u` and every `M` with
   `M.Simple ∧ halfChord M ∧ Disjoint M.realTrace s.ray`!
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 1. Borel wall recovery `wallOfFunc` from Lebesgue-a.e. values on `Ioi 0` -/

/-- Interval average `((b - a)⁻¹) * ∫ r in Ioo a b, f r` (using `EReal.toReal ∘ limsup` for limits). -/
def intAvg (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ r in Ioo a b, f r

def valLim (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  EReal.toReal (Filter.limsup (fun n : ℕ => (intAvg f x (x + 1 / ((n : ℝ) + 1)) : EReal)) atTop)

def priorLim (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  EReal.toReal (Filter.limsup (fun n : ℕ => (intAvg f (x - 1 / ((n : ℝ) + 1)) x : EReal)) atTop)

def botLim (f : ℝ → ℝ) : ℝ :=
  EReal.toReal (Filter.limsup (fun n : ℕ =>
    (intAvg f (1 / (2 * ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) : EReal)) atTop)

def nextJump (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨅ q : ℚ, if x < (q : ℝ) ∧ valLim f q ≠ (if x = 0 then botLim f else valLim f x) then
    ENNReal.ofReal (q : ℝ) else ⊤

def jumpPos (f : ℝ → ℝ) : ℕ → ℝ≥0∞
  | 0 => nextJump f 0
  | j + 1 =>
    let p := jumpPos f j
    if p = ⊤ then ⊤ else nextJump f p.toReal

def jumpCount (f : ℝ → ℝ) : ℕ :=
  sInf {j : ℕ | jumpPos f j = ⊤}

def wallOfFunc (f : ℝ → ℝ) : Wall :=
  ⟨botLim f, List.ofFn fun i : Fin (jumpCount f) =>
    let x := (jumpPos f i.1).toReal
    (x, valLim f x - priorLim f x)⟩

theorem intAvg_const {a b c : ℝ} (hab : a < b) :
    intAvg (fun _ => c) a b = c := by
  unfold intAvg
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.2 hab.le), ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 hab.ne'),
    one_mul]

theorem intAvg_congr_ae {f g : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), f r = g r) :
    intAvg f a b = intAvg g a b := by
  unfold intAvg
  congr 1
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun r hr => lt_of_le_of_lt ha hr.1
  have h1 : ∀ᵐ r ∂volume, r ∈ Ioi (0 : ℝ) → f r = g r := (ae_restrict_iff' measurableSet_Ioi).1 hae
  filter_upwards [h1] with r hr hmem
  exact hr (hsub hmem)

theorem ereal_toReal_limsup_of_eventuallyEq {u : ℕ → ℝ} {c : ℝ}
    (hev : ∀ᶠ n in atTop, u n = c) :
    EReal.toReal (Filter.limsup (fun n => (u n : EReal)) atTop) = c := by
  have ht : Tendsto (fun n => (u n : EReal)) atTop (𝓝 (c : EReal)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm ▸ rfl)
  rw [ht.limsup_eq, EReal.toReal_coe]

theorem valLim_eq_of_ae {v : Wall} (hv : v.valid) {f : ℝ → ℝ}
    (hae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r = f r) {x : ℝ} (hx : 0 < x) :
    valLim f x = v.val x := by
  unfold valLim
  apply ereal_toReal_limsup_of_eventuallyEq
  have hev := wall_val_eventually_eq_right hv x
  obtain ⟨δ, hδ, hδ_eq⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.eventually_iff.1 hev)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hlen : 1 / ((n : ℝ) + 1) < δ :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
  rw [← intAvg_congr_ae hx.le hae]
  have hconst : intAvg v.val x (x + 1 / ((n : ℝ) + 1)) = intAvg (fun _ => v.val x) x (x + 1 / ((n : ℝ) + 1)) := by
    unfold intAvg; congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hb : t ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 ht.1)]; linarith [ht.2]
    exact hδ_eq ⟨hb, ht.1.le⟩
  rw [hconst, intAvg_const (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])]

theorem priorLim_eq_of_ae {v : Wall} (hv : v.valid) {f : ℝ → ℝ}
    (hae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r = f r) {x : ℝ} (hx : 0 < x) :
    priorLim f x = v.prior x := by
  unfold priorLim
  apply ereal_toReal_limsup_of_eventuallyEq
  have hev := wall_val_eventually_eq_left hv x
  obtain ⟨δ, hδ, hδ_eq⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.eventually_iff.1 hev)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ hx)
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hlen : 1 / ((n : ℝ) + 1) < min δ x :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
  have hpos_a : 0 ≤ x - 1 / ((n : ℝ) + 1) := by linarith [hlen.trans_le (min_le_right δ x)]
  rw [← intAvg_congr_ae hpos_a hae]
  have hconst : intAvg v.val (x - 1 / ((n : ℝ) + 1)) x = intAvg (fun _ => v.prior x) (x - 1 / ((n : ℝ) + 1)) x := by
    unfold intAvg; congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hb : t ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 ht.2)]
      linarith [ht.1, hlen.trans_le (min_le_left δ x)]
    exact hδ_eq ⟨hb, ht.2⟩
  rw [hconst, intAvg_const (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])]

theorem botLim_eq_of_ae {v : Wall} (hv : v.valid) {f : ℝ → ℝ}
    (hae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r = f r) :
    botLim f = v.bottom := by
  unfold botLim
  apply ereal_toReal_limsup_of_eventuallyEq
  have hex : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ, v.val t = v.bottom := by
    by_cases hne : (Finset.univ : Finset v.Idx).Nonempty
    · have hS : (Finset.univ.image v.pos).Nonempty := hne.image _
      set m := (Finset.univ.image v.pos).min' hS
      have hm : 0 < m := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 (Finset.min'_mem (Finset.univ.image v.pos) hS)
        exact (hv.2 i).trans_eq hi
      refine ⟨m, hm, fun t ht => ?_⟩
      unfold Wall.val
      have : ∑ i : v.Idx, (if v.pos i ≤ t then v.diff i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (ht.2.trans_le
          (Finset.min'_le _ _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))))
      rw [this, add_zero]
    · refine ⟨1, one_pos, fun t _ => ?_⟩
      unfold Wall.val
      have hem : (Finset.univ : Finset v.Idx) = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      rw [hem, Finset.sum_empty, add_zero]
  obtain ⟨δ, hδ, hδ_eq⟩ := hex
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hlen : 1 / ((n : ℝ) + 1) < δ :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
  have ha0 : (0 : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1)) := by positivity
  rw [← intAvg_congr_ae ha0 hae]
  have hab : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hconst : intAvg v.val (1 / (2 * ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) =
      intAvg (fun _ => v.bottom) (1 / (2 * ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) := by
    unfold intAvg; congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht =>
      hδ_eq t ⟨lt_of_le_of_lt ha0 ht.1, ht.2.trans hlen⟩
  rw [hconst, intAvg_const hab]

theorem wallOfFunc_eq {v : Wall} (hv : v.valid) (hd : ∀ i, v.diff i ≠ 0) {f : ℝ → ℝ}
    (hae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r = f r) :
    wallOfFunc f = v := by
  have hbot := botLim_eq_of_ae hv hae
  have hval : ∀ x : ℝ, 0 < x → valLim f x = v.val x := fun x hx => valLim_eq_of_ae hv hae hx
  have hpri : ∀ x : ℝ, 0 < x → priorLim f x = v.prior x := fun x hx => priorLim_eq_of_ae hv hae hx
  -- Compute `nextJump f x` for `x = 0` and `x = v.pos i`!
  have hnext : ∀ (x : ℝ), 0 ≤ x →
      (∀ i : v.Idx, v.pos i ≤ x ∨ x < v.pos i) →
      nextJump f x =
        if h : ∃ i : v.Idx, x < v.pos i then
          ENNReal.ofReal ((Finset.univ.filter (fun i : v.Idx => x < v.pos i)).image v.pos |>.min'
            (by obtain ⟨i, hi⟩ := h; exact ⟨v.pos i, Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩))
        else ⊤ := by
    intro x hx0 _
    have hx_val : (if x = 0 then botLim f else valLim f x) = v.val x := by
      by_cases h0 : x = 0
      · subst h0; rw [if_pos rfl, hbot]
        unfold Wall.val
        have : ∑ i : v.Idx, (if v.pos i ≤ 0 then v.diff i else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (hv.2 i))
        rw [this, add_zero]
      · rw [if_neg h0, hval x (lt_of_le_of_ne hx0 (Ne.symm h0))]
    split_ifs with hex
    · set S := (Finset.univ.filter (fun i : v.Idx => x < v.pos i)).image v.pos
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hex
        exact ⟨v.pos i, Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
      set m := S.min' hSne
      obtain ⟨i₀, hi₀f, hi₀m⟩ := Finset.mem_image.1 (Finset.min'_mem S hSne)
      have hx_lt_m : x < m := (Finset.mem_filter.1 hi₀f).2.trans_eq hi₀m
      have hm_pos : 0 < m := lt_of_le_of_lt hx0 hx_lt_m
      have hconst_before : ∀ t : ℝ, x < t → t < m → v.val t = v.val x := fun t hxt htm => by
        unfold Wall.val; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiff : v.pos i ≤ t ↔ v.pos i ≤ x := by
          constructor
          · intro hle
            by_contra hgt; push_neg at hgt
            have : m ≤ v.pos i := Finset.min'_le S _ (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩, rfl⟩)
            linarith
          · intro hle; exact hle.trans hxt.le
        simp only [hiff]
      have hne_at_m : v.val m ≠ v.val x := by
        have hpri_m : v.prior m = v.val x := by
          unfold Wall.prior Wall.val; congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          have hiff : v.pos i < m ↔ v.pos i ≤ x := by
            constructor
            · intro hlt
              by_contra hgt; push_neg at hgt
              have : m ≤ v.pos i := Finset.min'_le S _ (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt⟩, rfl⟩)
              linarith
            · intro hle; exact lt_of_le_of_lt hle hx_lt_m
          simp only [hiff]
        rw [← hpri_m]
        intro heq
        have hsub := wall_val_sub_prior_at_pos hv i₀
        rw [show v.pos i₀ = m from hi₀m, heq, sub_self] at hsub
        exact hd i₀ hsub.symm
      unfold nextJump
      rw [hx_val]
      refine le_antisymm ?_ ?_
      · -- Upper bound: for every `ε > 0`, pick a rational `q ∈ (m, m + min δ ε)` where `v.val q = v.val m ≠ v.val x`!
        have hev := wall_val_eventually_eq_right hv m
        obtain ⟨δ, hδ, hδ_eq⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.eventually_iff.1 hev)
        refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
        -- Find `ε > 0` with `ENNReal.ofReal (m + ε) < b`
        have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal (m + ε) ≤ b := by
          cases b with
          | top => exact ⟨1, one_pos, le_top⟩
          | coe r =>
            have hlt : m < (r : ℝ) := by
              have : ENNReal.ofReal m < (r : ℝ≥0∞) := hb
              rw [ENNReal.ofReal_lt_coe_iff hm_pos.le] at this
              exact_mod_cast this
            refine ⟨min δ (((r : ℝ) - m) / 2), lt_min hδ (by linarith), ?_⟩
            have hle : m + min δ (((r : ℝ) - m) / 2) ≤ (r : ℝ) := by linarith [min_le_right δ (((r : ℝ) - m) / 2)]
            exact (ENNReal.ofReal_le_ofReal hle).trans (by simp)
        obtain ⟨ε, hε, hεb⟩ := hex_eps
        obtain ⟨q, hqm, hqlt⟩ := exists_rat_btwn (show m < m + min δ ε by linarith [lt_min hδ hε])
        have hxq : x < (q : ℝ) := hx_lt_m.trans hqm
        have hq0 : 0 < (q : ℝ) := hm_pos.trans hqm
        have hdist : dist (q : ℝ) m < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hqm)]
          linarith [min_le_left δ ε]
        have hval_q : valLim f q = v.val m := by
          rw [hval q hq0]; exact hδ_eq ⟨Metric.mem_ball.2 hdist, hqm.le⟩
        have hcond : x < (q : ℝ) ∧ valLim f q ≠ v.val x := ⟨hxq, hval_q.symm ▸ hne_at_m⟩
        have hle_q : (⨅ q' : ℚ, if x < (q' : ℝ) ∧ valLim f q' ≠ v.val x then ENNReal.ofReal (q' : ℝ) else ⊤) ≤
            ENNReal.ofReal (q : ℝ) := by
          have := iInf_le (fun q' : ℚ => if x < (q' : ℝ) ∧ valLim f q' ≠ v.val x then ENNReal.ofReal (q' : ℝ) else ⊤) q
          rwa [if_pos hcond] at this
        have hq_le : (q : ℝ) ≤ m + ε := by linarith [min_le_right δ ε]
        exact hle_q.trans ((ENNReal.ofReal_le_ofReal hq_le).trans hεb)
      · refine le_iInf fun q => ?_
        split_ifs with hq
        · have hqm : m ≤ (q : ℝ) := by
            by_contra hlt; push_neg at hlt
            have hq0 : 0 < (q : ℝ) := lt_of_le_of_lt hx0 hq.1
            rw [hval q hq0, hconst_before q hq.1 hlt] at hq
            exact hq.2 rfl
          exact ENNReal.ofReal_le_ofReal hqm
        · exact le_top
    · unfold nextJump
      rw [hx_val]
      refine eq_top_iff.2 (le_iInf fun q => ?_)
      split_ifs with hq
      · exfalso
        have hq0 : 0 < (q : ℝ) := lt_of_le_of_lt hx0 hq.1
        rw [hval q hq0] at hq
        apply hq.2
        unfold Wall.val; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hle_x : v.pos i ≤ x := by by_contra hgt; push_neg at hgt; exact hex ⟨i, hgt⟩
        have hle_q : v.pos i ≤ (q : ℝ) := hle_x.trans hq.1.le
        simp [hle_x, hle_q]
      · exact le_rfl
  -- Now prove by induction on `j : ℕ` that `jumpPos f j = if h : j < v.steps.length then ENNReal.ofReal (v.pos ⟨j, h⟩) else ⊤`!
  have hjp : ∀ j : ℕ, jumpPos f j = if h : j < v.steps.length then ENNReal.ofReal (v.pos ⟨j, h⟩) else ⊤ := by
    intro j
    induction j with
    | zero =>
      unfold jumpPos
      rw [hnext 0 le_rfl (fun i => Or.inr (hv.2 i))]
      by_cases h0 : 0 < v.steps.length
      · have hex : ∃ i : v.Idx, (0 : ℝ) < v.pos i := ⟨⟨0, h0⟩, hv.2 ⟨0, h0⟩⟩
        rw [dif_pos hex, dif_pos h0]
        congr 1
        refine le_antisymm ?_ (Finset.le_min' _ _ _ fun y hy => ?_)
        · refine Finset.min'_le _ _ ?_
          exact Finset.mem_image.2 ⟨(⟨0, h0⟩ : v.Idx),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hv.2 _⟩, rfl⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
          exact hv.1.monotone (Nat.zero_le i.1)
      · have hno : ¬ ∃ i : v.Idx, (0 : ℝ) < v.pos i := fun ⟨i, _⟩ => h0 (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)
        rw [dif_neg hno, dif_neg h0]
    | succ j ih =>
      unfold jumpPos
      rw [ih]
      by_cases hj : j < v.steps.length
      · rw [dif_pos hj, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hv.2 ⟨j, hj⟩).le]
        rw [hnext (v.pos ⟨j, hj⟩) (hv.2 ⟨j, hj⟩).le (fun i => le_or_gt _ _)]
        by_cases hj1 : j + 1 < v.steps.length
        · have hex : ∃ i : v.Idx, v.pos ⟨j, hj⟩ < v.pos i :=
            ⟨⟨j + 1, hj1⟩, hv.1 (show (⟨j, hj⟩ : v.Idx) < ⟨j + 1, hj1⟩ from Nat.lt_succ_self j)⟩
          rw [dif_pos hex, dif_pos hj1]
          congr 1
          refine le_antisymm ?_ (Finset.le_min' _ _ _ fun y hy => ?_)
          · refine Finset.min'_le _ _ ?_
            exact Finset.mem_image.2 ⟨(⟨j + 1, hj1⟩ : v.Idx), Finset.mem_filter.2 ⟨Finset.mem_univ _,
              hv.1 (show (⟨j, hj⟩ : v.Idx) < ⟨j + 1, hj1⟩ from Nat.lt_succ_self j)⟩, rfl⟩
          · obtain ⟨i, hif, rfl⟩ := Finset.mem_image.1 hy
            have hlt : v.pos ⟨j, hj⟩ < v.pos i := (Finset.mem_filter.1 hif).2
            have hij : j < i.1 := by
              by_contra hle; push_neg at hle
              exact not_le_of_gt hlt (hv.1.monotone hle)
            exact hv.1.monotone (show j + 1 ≤ i.1 by omega)
        · have hno : ¬ ∃ i : v.Idx, v.pos ⟨j, hj⟩ < v.pos i := fun ⟨i, hi⟩ => by
            have hij : j < i.1 := by
              by_contra hle; push_neg at hle
              exact not_le_of_gt hi (hv.1.monotone hle)
            exact hj1 (by omega)
          rw [dif_neg hno, dif_neg hj1]
      · have hj1 : ¬ j + 1 < v.steps.length := by omega
        rw [dif_neg hj, if_pos rfl, dif_neg hj1]
  have hcnt : jumpCount f = v.steps.length := by
    unfold jumpCount
    have hlast : jumpPos f v.steps.length = ⊤ := by rw [hjp, dif_neg (lt_irrefl _)]
    refine le_antisymm (Nat.sInf_le hlast) ?_
    refine le_csInf ⟨v.steps.length, hlast⟩ fun m hm => ?_
    by_contra hlt; push_neg at hlt
    have hm' : jumpPos f m = ⊤ := hm
    rw [hjp, dif_pos hlt] at hm'
    exact ENNReal.ofReal_ne_top hm'
  cases v with | mk b st =>
  unfold wallOfFunc
  simp only [hbot]
  congr 1
  refine List.ext_getElem (by simp [hcnt]) fun n hn1 hn2 => ?_
  simp only [List.getElem_ofFn]
  have hpn : (jumpPos f n).toReal = (⟨b, st⟩ : Wall).pos ⟨n, hn2⟩ := by
    rw [hjp n, dif_pos hn2, ENNReal.toReal_ofReal (hv.2 ⟨n, hn2⟩).le]
  rw [hpn, hval _ (hv.2 ⟨n, hn2⟩), hpri _ (hv.2 ⟨n, hn2⟩), wall_val_sub_prior_at_pos hv ⟨n, hn2⟩]
  simp [Wall.pos, Wall.diff, List.get_eq_getElem]

/-! ### 2. Measurability of `wallOfFunc` for jointly measurable bounded families -/

theorem measurable_intAvg_comp {Ω : Type} [MeasurableSpace Ω]
    {F : Ω × ℝ → ℝ} (hFm : Measurable F) {a b : Ω → ℝ} (ham : Measurable a) (hbm : Measurable b) :
    Measurable (fun ω : Ω => intAvg (fun r => F (ω, r)) (a ω) (b ω)) := by
  have hint : Measurable (fun ω : Ω => ∫ r, (Ioo (a ω) (b ω)).indicator (fun r => F (ω, r)) r ∂volume) := by
    have hprod : Measurable (fun p : Ω × ℝ => (Ioo (a p.1) (b p.1)).indicator (fun r => F (p.1, r)) p.2) := by
      have hset : MeasurableSet {p : Ω × ℝ | a p.1 < p.2 ∧ p.2 < b p.1} :=
        (measurableSet_lt (ham.comp measurable_fst) measurable_snd).inter
          (measurableSet_lt measurable_snd (hbm.comp measurable_fst))
      have heq : (fun p : Ω × ℝ => (Ioo (a p.1) (b p.1)).indicator (fun r => F (p.1, r)) p.2) =
          {p : Ω × ℝ | a p.1 < p.2 ∧ p.2 < b p.1}.indicator F := by
        funext ⟨ω, r⟩; by_cases h : a ω < r ∧ r < b ω <;> simp [mem_Ioo, h]
      rw [heq]; exact hFm.indicator hset
    exact hprod.stronglyMeasurable.integral_prod_right.measurable
  have heq : (fun ω : Ω => intAvg (fun r => F (ω, r)) (a ω) (b ω)) =
      fun ω => (b ω - a ω)⁻¹ * ∫ r, (Ioo (a ω) (b ω)).indicator (fun r => F (ω, r)) r ∂volume := by
    funext ω; unfold intAvg; rw [integral_indicator measurableSet_Ioo]
  rw [heq]
  exact ((hbm.sub ham).inv).mul hint

theorem measurable_wallOfFunc {Ω : Type} [MeasurableSpace Ω]
    {F : Ω × ℝ → ℝ} (hFm : Measurable F) :
    Measurable (fun ω : Ω => wallOfFunc (fun r => F (ω, r))) := by
  have hm_val : ∀ x : Ω → ℝ, Measurable x →
      Measurable (fun ω : Ω => valLim (fun r => F (ω, r)) (x ω)) := fun x hxm => by
    unfold valLim
    refine measurable_ereal_toReal.comp (Measurable.limsup fun n : ℕ => ?_)
    exact measurable_coe_real_ereal.comp (measurable_intAvg_comp hFm hxm (hxm.add measurable_const))
  have hm_pri : ∀ x : Ω → ℝ, Measurable x →
      Measurable (fun ω : Ω => priorLim (fun r => F (ω, r)) (x ω)) := fun x hxm => by
    unfold priorLim
    refine measurable_ereal_toReal.comp (Measurable.limsup fun n : ℕ => ?_)
    exact measurable_coe_real_ereal.comp (measurable_intAvg_comp hFm (hxm.sub measurable_const) hxm)
  have hm_bot : Measurable (fun ω : Ω => botLim (fun r => F (ω, r))) := by
    unfold botLim
    refine measurable_ereal_toReal.comp (Measurable.limsup fun n : ℕ => ?_)
    exact measurable_coe_real_ereal.comp (measurable_intAvg_comp hFm measurable_const measurable_const)
  have hm_next : ∀ x : Ω → ℝ, Measurable x →
      Measurable (fun ω : Ω => nextJump (fun r => F (ω, r)) (x ω)) := fun x hxm => by
    unfold nextJump
    refine Measurable.iInf fun q : ℚ => ?_
    have h1 : Measurable (fun ω => valLim (fun r => F (ω, r)) (q : ℝ)) := hm_val _ measurable_const
    have h2 : Measurable (fun ω => if x ω = 0 then botLim (fun r => F (ω, r)) else valLim (fun r => F (ω, r)) (x ω)) :=
      Measurable.ite (hxm (MeasurableSet.singleton 0)) hm_bot (hm_val x hxm)
    exact Measurable.ite
      ((measurableSet_lt hxm measurable_const).inter (measurableSet_eq_fun h1 h2).compl)
      measurable_const measurable_const
  have hm_jp : ∀ j : ℕ, Measurable (fun ω : Ω => jumpPos (fun r => F (ω, r)) j) := fun j => by
    induction j with
    | zero => exact hm_next _ measurable_const
    | succ j ih =>
      unfold jumpPos
      exact Measurable.ite (ih (MeasurableSet.singleton ⊤)) measurable_const
        (hm_next _ (ENNReal.measurable_toReal.comp ih))
  have hm_cnt : Measurable (fun ω : Ω => jumpCount (fun r => F (ω, r))) := by
    refine measurable_to_countable' fun n => ?_
    have htop_m : ∀ m : ℕ, MeasurableSet {ω : Ω | jumpPos (fun r => F (ω, r)) m = ⊤} := fun m =>
      (hm_jp m) (MeasurableSet.singleton ⊤)
    by_cases hn0 : n = 0
    · subst hn0
      have heq : (fun ω => jumpCount (fun r => F (ω, r))) ⁻¹' {0} =
          {ω | jumpPos (fun r => F (ω, r)) 0 = ⊤} ∪ ⋂ m : ℕ, {ω | jumpPos (fun r => F (ω, r)) m = ⊤}ᶜ := by
        ext ω; simp only [jumpCount, mem_preimage, mem_singleton_iff, mem_union, mem_iInter, mem_compl_iff, mem_setOf_eq]
        by_cases hne : {m : ℕ | jumpPos (fun r => F (ω, r)) m = ⊤}.Nonempty
        · constructor
          · intro h0; left; have := Nat.sInf_mem hne; rwa [h0] at this
          · rintro (h0 | hall)
            · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)
            · obtain ⟨m, hm⟩ := hne; exact absurd hm (hall m)
        · have hemp := Set.not_nonempty_iff_eq_empty.1 hne
          rw [hemp, Nat.sInf_empty]
          exact ⟨fun _ => Or.inr fun m hm => by have : m ∈ (∅ : Set ℕ) := hemp ▸ hm; exact this, fun _ => rfl⟩
      rw [heq]; exact (htop_m 0).union (MeasurableSet.iInter fun m => (htop_m m).compl)
    · have heq : (fun ω => jumpCount (fun r => F (ω, r))) ⁻¹' {n} =
          {ω | jumpPos (fun r => F (ω, r)) n = ⊤} ∩ ⋂ m ∈ Finset.range n, {ω | jumpPos (fun r => F (ω, r)) m = ⊤}ᶜ := by
        ext ω; simp only [jumpCount, mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter,
          Finset.mem_range, mem_compl_iff, mem_setOf_eq]
        constructor
        · intro hsn
          have hne : {m : ℕ | jumpPos (fun r => F (ω, r)) m = ⊤}.Nonempty := by
            by_contra h; rw [Set.not_nonempty_iff_eq_empty.1 h, Nat.sInf_empty] at hsn; exact hn0 hsn.symm
          refine ⟨hsn ▸ Nat.sInf_mem hne, fun m hm hmt => by
            have := Nat.sInf_le (s := {m : ℕ | jumpPos (fun r => F (ω, r)) m = ⊤}) hmt
            omega⟩
        · rintro ⟨hnt, hprev⟩
          refine le_antisymm (Nat.sInf_le hnt) (le_csInf ⟨n, hnt⟩ fun m hm => ?_)
          by_contra hlt; push_neg at hlt; exact hprev m hlt hm
      rw [heq]; exact (htop_m n).inter (MeasurableSet.biInter (Finset.countable_toSet _) fun m _ => (htop_m m).compl)
  have hm_steps : Measurable (fun ω : Ω => (wallOfFunc (fun r => F (ω, r))).steps) := by
    refine measurable_of_nat_cover (fun n : ℕ => {ω | jumpCount (fun r => F (ω, r)) = n})
      (fun n => hm_cnt (measurableSet_singleton n)) (fun ω => ⟨_, rfl⟩)
      (fun n ω => List.ofFn fun i : Fin n =>
        ((jumpPos (fun r => F (ω, r)) i.1).toReal,
          valLim (fun r => F (ω, r)) (jumpPos (fun r => F (ω, r)) i.1).toReal -
            priorLim (fun r => F (ω, r)) (jumpPos (fun r => F (ω, r)) i.1).toReal))
      (fun n => ?_) (fun n ω hω => ?_)
    · refine N42_1ListCode.measurable_ofFn.comp (measurable_pi_iff.2 fun i : Fin n => ?_)
      have hxm := ENNReal.measurable_toReal.comp (hm_jp i.1)
      exact hxm.prodMk ((hm_val _ hxm).sub (hm_pri _ hxm))
    · obtain rfl : jumpCount (fun r => F (ω, r)) = n := hω
      rfl
  exact measurable_wall_of (hm_bot.prodMk hm_steps)

/-! ### 3. Jointly Borel `inSideCode` and `upWalkCode` (upward-pass kernel in `(u, M)`) -/

def inSideCode (s : Side) (p : Wall × Curve) : Wall :=
  ⟨p.1.bottom, p.1.steps.map fun m =>
    (sSup {q : ℝ | ∃ n : ℚ, (n : ℝ) = q ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) p.2 ≤ m.1}, m.2)⟩

theorem measurable_inSideCode (s : Side) : Measurable (inSideCode s) := by
  -- Countable piecewise over `p.1.steps.length = N`!
  have hlen_m : Measurable (fun p : Wall × Curve => p.1.steps.length) :=
    N42_1ListCode.measurable_length.comp (measurable_wall_steps.comp measurable_fst)
  have hproxy_joint : Measurable (fun q : ℝ × Curve =>
      sSup {x : ℝ | ∃ n : ℚ, (n : ℝ) = x ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) q.2 ≤ q.1}) := by
    let f : ℚ → ℝ × Curve → ℝ := fun n q => if 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) q.2 ≤ q.1 then (n : ℝ) else 0
    have hf_m : ∀ n : ℚ, Measurable (f n) := fun n =>
      Measurable.ite ((MeasurableSet.const (0 < (n : ℝ))).inter (measurableSet_le ((measurable_wallRealCoord s n).comp measurable_snd) measurable_fst))
        measurable_const measurable_const
    refine measurable_of_Iic fun c => ?_
    by_cases hc : c < 0
    · have hemp : (fun q : ℝ × Curve => sSup {x : ℝ | ∃ n : ℚ, (n : ℝ) = x ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) q.2 ≤ q.1}) ⁻¹' Iic c = ∅ := by
        ext q; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        have hge0 : 0 ≤ sSup {x : ℝ | ∃ n : ℚ, (n : ℝ) = x ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) q.2 ≤ q.1} := by
          by_cases hne : {x : ℝ | ∃ n : ℚ, (n : ℝ) = x ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) q.2 ≤ q.1}.Nonempty
          · by_cases hbdd : BddAbove {x : ℝ | ∃ n : ℚ, (n : ℝ) = x ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) q.2 ≤ q.1}
            · obtain ⟨x, ⟨n, rfl, hn0, hnr⟩⟩ := hne
              exact hn0.le.trans (le_csSup hbdd ⟨n, rfl, hn0, hnr⟩)
            · rw [Real.sSup_of_not_bddAbove hbdd]
          · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
        linarith
      rw [hemp]; exact MeasurableSet.empty
    · push_neg at hc
      have hset : (fun q : ℝ × Curve => sSup {x : ℝ | ∃ n : ℚ, (n : ℝ) = x ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) q.2 ≤ q.1}) ⁻¹' Iic c =
          (⋂ n : ℚ, {q | f n q ≤ c}) ∪ (⋂ k : ℕ, ⋃ n : ℚ, {q | (k : ℝ) < f n q}) := by
        ext q; simp only [mem_preimage, mem_Iic, mem_union, mem_iInter, mem_iUnion, mem_setOf_eq]
        set S := {x : ℝ | ∃ n : ℚ, (n : ℝ) = x ∧ 0 < (n : ℝ) ∧ wallRealCoord s (n : ℝ) q.2 ≤ q.1}
        by_cases hbdd : BddAbove S
        · constructor
          · intro hle; left; intro n; dsimp only [f]; split_ifs with hn
            · exact (le_csSup hbdd ⟨n, rfl, hn.1, hn.2⟩).trans hle
            · exact hc
          · rintro (hall | hunb)
            · by_cases hne : S.Nonempty
              · refine csSup_le hne ?_
                rintro _ ⟨n, rfl, hn0, hnr⟩
                have h := hall n
                dsimp only [f] at h
                rwa [if_pos ⟨hn0, hnr⟩] at h
              · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]; exact hc
            · exfalso
              obtain ⟨B, hB⟩ := hbdd
              obtain ⟨k, hk⟩ := exists_nat_gt (max B 0)
              obtain ⟨n, hn⟩ := hunb k
              have h0lt : 0 < f n q := lt_of_le_of_lt (Nat.cast_nonneg k) hn
              dsimp only [f] at h0lt hn; split_ifs at h0lt hn with hcond
              · have hleB : (n : ℝ) ≤ B := hB ⟨n, rfl, hcond.1, hcond.2⟩
                linarith [le_max_left B 0]
              · exact lt_irrefl 0 h0lt
        · rw [Real.sSup_of_not_bddAbove hbdd]
          refine ⟨fun _ => Or.inr fun k => ?_, fun _ => hc⟩
          rw [bddAbove_def] at hbdd; push_neg at hbdd
          obtain ⟨x, ⟨n, rfl, hn0, hnr⟩, hxk⟩ := hbdd (k : ℝ)
          exact ⟨n, by dsimp only [f]; rw [if_pos ⟨hn0, hnr⟩]; exact hxk⟩
      rw [hset]
      exact (MeasurableSet.iInter fun n => (hf_m n) measurableSet_Iic).union
        (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => (hf_m n) measurableSet_Ioi)
  have hm_steps : Measurable (fun p : Wall × Curve => (inSideCode s p).steps) := by
    refine measurable_of_nat_cover (fun n : ℕ => {p : Wall × Curve | p.1.steps.length = n})
      (fun n => hlen_m (measurableSet_singleton n)) (fun p => ⟨_, rfl⟩)
      (fun n p => List.ofFn fun i : Fin n =>
        (sSup {x : ℝ | ∃ q : ℚ, (q : ℝ) = x ∧ 0 < (q : ℝ) ∧
          wallRealCoord s (q : ℝ) p.2 ≤ (p.1.steps.getD i.1 (0, 0)).1},
          (p.1.steps.getD i.1 (0, 0)).2)) (fun n => ?_) (fun n p hlen => ?_)
    · refine N42_1ListCode.measurable_ofFn.comp (measurable_pi_iff.2 fun i : Fin n => ?_)
      have hm_i : Measurable (fun p : Wall × Curve => p.1.steps.getD i.1 (0, 0)) :=
        (N42_1ListCode.measurable_getD (0, 0) i.1).comp (measurable_wall_steps.comp measurable_fst)
      exact (hproxy_joint.comp ((measurable_fst.comp hm_i).prodMk measurable_snd)).prodMk
        (measurable_snd.comp hm_i)
    · have hlen' : p.1.steps.length = n := hlen
      unfold inSideCode
      refine List.ext_getElem (by simp [hlen']) fun i hi1 hi2 => ?_
      have hilt : i < p.1.steps.length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hilt, Option.getD_some]
  exact measurable_wall_of ((measurable_wall_bottom.comp measurable_fst).prodMk hm_steps)

theorem inSideCode_eq {s : Side} {u : Wall} {M : Curve} (hu : u.valid)
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray) :
    inSideCode s (u, M) = u.inSide (incident M s.sign) := by
  obtain ⟨-, -, hqM_side, -, -, -, -, -, -⟩ := incident_side_of_free hMs hMh hMfree
  unfold inSideCode Wall.inSide
  congr 1
  refine List.ext_getElem (by simp) fun n hn1 hn2 => ?_
  simp only [List.getElem_map, hqM_side]
  have hpos : 0 < (u.steps[n]'(by simpa using hn1)).1 := hu.2 ⟨n, by simpa using hn1⟩
  exact Prod.ext (realInvRatProxy_eq hpos hMs hMh hMfree) rfl

/-! ### 4. Jointly Borel `upWalkCode k s : Wall × Curve → Measure Curve` -/

theorem measurable_curry_comp {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {f : α → β → γ}
    (hf : Measurable fun p : α × β => f p.1 p.2) {g : δ → α} {h : δ → β}
    (hg : Measurable g) (hh : Measurable h) : Measurable fun x => f (g x) (h x) :=
  hf.comp (hg.prodMk hh)

theorem measurable_pair_comp {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {F : α × β → γ} (hF : Measurable F)
    {g : δ → α} {h : δ → β} (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x => F (g x, h x) :=
  hF.comp (hg.prodMk hh)

/-- Jointly Borel Markov kernel agreeing with `(bufferedWalks k s u M).map Prod.fst` for every
valid `u` and every `M` avoiding `s.ray`. -/
def upWalkCode (k : ℝ) (hk : 0 < k) (s : Side) (p : Wall × Curve) : Measure Curve :=
  let L := (N5_3.exists_word_field_kernel k hk).choose
  let v := inSideCode s p
  let P_v := L (passWordCode k s v)
  let P_safe := if IsProbabilityMeasure P_v then P_v else Measure.dirac 0
  P_safe.map fun h => N42_1RecordOperations.mapCurve (wallChart s p.2) (upArcCode k s (v, h))

set_option maxHeartbeats 1000000 in
theorem measurable_upWalkCode {k : ℝ} (hk : 0 < k) (s : Side) (hsamp : Sampler sampleStage) :
    Measurable (upWalkCode k hk s) := by
  let L := (N5_3.exists_word_field_kernel k hk).choose
  have hLm : Measurable L := (N5_3.exists_word_field_kernel k hk).choose_spec.1
  have hPv_m : Measurable (fun p : Wall × Curve => L (passWordCode k s (inSideCode s p))) :=
    hLm.comp ((measurable_passWordCode k s).comp (measurable_inSideCode s))
  have hPr_m : MeasurableSet {p : Wall × Curve | IsProbabilityMeasure (L (passWordCode k s (inSideCode s p)))} := by
    have he : {p : Wall × Curve | IsProbabilityMeasure (L (passWordCode k s (inSideCode s p)))} =
        {p | L (passWordCode k s (inSideCode s p)) univ = 1} := by
      ext p; exact ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩
    rw [he]; exact measurableSet_eq_fun ((Measure.measurable_coe MeasurableSet.univ).comp hPv_m) measurable_const
  let K_field : Kernel (Wall × Curve) HField :=
    ⟨fun p => if IsProbabilityMeasure (L (passWordCode k s (inSideCode s p)))
        then L (passWordCode k s (inSideCode s p)) else Measure.dirac 0,
     Measurable.ite hPr_m hPv_m measurable_const⟩
  haveI : IsMarkovKernel K_field := ⟨fun p => by
    change IsProbabilityMeasure (if IsProbabilityMeasure _ then _ else Measure.dirac 0)
    split_ifs with h <;> [exact h; infer_instance]⟩
  let Φ : (Wall × Curve) × HField → Curve := fun q =>
    N42_1RecordOperations.mapCurve (wallChart s q.1.2) (upArcCode k s (inSideCode s q.1, q.2))
  have hΦ : Measurable Φ :=
    N42_1RecordOperations.measurable_mapCurve.comp
      (((measurable_wallChart s).comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_upArcCode s hsamp).comp (((measurable_inSideCode s).comp measurable_fst).prodMk measurable_snd)))
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have heq : (fun p : Wall × Curve => upWalkCode k hk s p E) =
      fun p => K_field p (Prod.mk p ⁻¹' (Φ ⁻¹' E)) := funext fun p => by
    show (K_field p).map (fun h => Φ (p, h)) E = _
    exact Measure.map_apply (hΦ.comp measurable_prodMk_left) hE
  rw [heq]
  exact Kernel.measurable_kernel_prodMk_left (hΦ hE)

theorem isProbabilityMeasure_map_safe {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) (a₀ : α) {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure
      ((if IsProbabilityMeasure ν then ν else Measure.dirac a₀).map f) := by
  split_ifs with h
  · exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 h
  · exact (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

theorem isProbabilityMeasure_upWalkCode {k : ℝ} (hk : 0 < k) (s : Side)
    (hsamp : Sampler sampleStage) (p : Wall × Curve) :
    IsProbabilityMeasure (upWalkCode k hk s p) := by
  have hm : Measurable (fun h : HField =>
      N42_1RecordOperations.mapCurve (wallChart s p.2) (upArcCode k s (inSideCode s p, h))) :=
    measurable_curry_comp (f := N42_1RecordOperations.mapCurve)
      N42_1RecordOperations.measurable_mapCurve measurable_const
      (measurable_pair_comp (measurable_upArcCode s hsamp) measurable_const measurable_id)
  exact isProbabilityMeasure_map_safe _ _ hm

/-- The field re-read after turning is measurable in the noise. -/
theorem measurable_turnedMap (k : ℝ) (s : Side) : Measurable (turnedMap k s) := by
  have hJd : DifferentiableOn ℂ N7_1F.J (points hWin) := N7_1F.differentiableOn_J
  have hJi : InjOn N7_1F.J (points hWin) := N7_1F.injOn_J
  have hJm : MapsTo N7_1F.J (points hWin) (points hWin) := N7_1F.mapsTo_J
  have hbc : ContinuousOn (fun z : ℂ => chi k * (2 * z.arg - π) + s.sign * 2 * lp k)
      (points hWin) := by
    refine (continuousOn_const.mul ((continuousOn_const.mul ?_).sub continuousOn_const)).add
      continuousOn_const
    intro z hz
    have hz' : 0 < z.im := hz
    exact (Complex.continuousAt_arg
      (Complex.mem_slitPlane_iff.2 (Or.inr hz'.ne'))).continuousWithinAt
  obtain ⟨P_J, -, hPe, -, -⟩ := N4_6FieldCompose.pullAdd_rule hJd hJi hJm hbc
  rw [N25_2.measurable_fld_iff]
  intro φ
  have heq : (fun g : HField => turnedMap k s g φ) =
      fun g => g (P_J φ) + ∫ z, (chi k * (2 * z.arg - π) + s.sign * 2 * lp k) * φ z :=
    funext fun g => hPe g φ
  rw [heq]
  exact (N25_2.measurable_eval (P_J φ)).add measurable_const

/-- The chart read off the wall code agrees with the chart of a free incident pocket. -/
theorem wallChart_free {s : Side} {M : Curve}
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (z : N42_1ChartRead.K) : wallChart s M z = (incident M s.sign).chart z := by
  have h := N3_2.wallChart_spec (incident_side_of_free hMs hMh hMfree).1 z.2
  rwa [N3_2.fill_at _ z.2] at h

theorem continuousOn_incident_free {s : Side} {M : Curve}
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray) :
    ContinuousOn (incident M s.sign).chart (closure half) :=
  (incident_stripChart_free hMs hMh hMfree).1.1.2

/-- Transport by a free incident chart is the coded transport on curves of the closed half-plane. -/
theorem mapCurve_free {s : Side} {M c : Curve}
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray)
    (hc : c.trace ⊆ closure half) :
    N42_1RecordOperations.mapCurve (wallChart s M) c = c.map (incident M s.sign).chart :=
  N42_1RecordOperations.mapCurve_eq (continuousOn_incident_free hMs hMh hMfree)
    (wallChart_free hMs hMh hMfree) hc

/-- The retained pocket of a good pass is the free incident pocket of its arc. -/
theorem mapCurve_retained {k : ℝ} {s : Side} {v : Wall} {h : HField}
    (hg : (upPass k s v h).good) {c : Curve} (hc : c.trace ⊆ closure half) :
    N42_1RecordOperations.mapCurve (wallChart s.opp (upPass k s v h).arc) c =
      c.map (upPass k s v h).retained.chart := by
  have hret_spec : N9_8.ispec (upPass k s v h).arc s.opp.sign (upPass k s v h).retained :=
    (incident_side_of_free hg.2.2.1 hg.2.1 (disjoint_left.2 fun x hx hxr =>
      disjoint_left.1 hg.2.2.2.1 hx ⟨x, hxr, rfl⟩)).1
  have hret_c : ContinuousOn (upPass k s v h).retained.chart (closure half) :=
    hg.2.2.2.2.1.2.2.2.2.1.1.1.2
  refine N42_1RecordOperations.mapCurve_eq hret_c (fun z => ?_) hc
  have h1 := N3_2.wallChart_spec hret_spec z.2
  rwa [N3_2.fill_at _ z.2] at h1

theorem retained_mapsTo {k : ℝ} {s : Side} {v : Wall} {h : HField}
    (hg : (upPass k s v h).good) :
    MapsTo (upPass k s v h).retained.chart (closure half) (closure half) := fun z hz => by
  have h1 := N6_6Branch.closed_image hg.2.2.2.2.1
  have hsub : closure (onSphere (upPass k s v h).retained.dom) ⊆ closure half :=
    closure_mono fun _ ⟨w, hw, hwe⟩ =>
      hwe ▸ N17_2Chart.mem_half.2 (N9_8.dom_subset hg.2.2.2.2.1 hw).1
  exact hsub (h1 ▸ mem_image_of_mem _ hz)

theorem trace_map_exchange {c : Curve} (hc : c.trace ⊆ closure half) :
    (c.map exchange).trace ⊆ closure half := by
  rw [N4_1.trace_map_compact isClosed_closure.isCompact hc
    N17_2Rev.continuous_exchange.continuousOn]
  rintro _ ⟨x, hx, rfl⟩; exact N3_2.mapsTo_exchange (hc hx)

/-- The downward arc, as a coded function of the upward arc and of the turned downward arc. -/
theorem downArc_code {k : ℝ} {s : Side} {v : Wall} {h : HField}
    (hg : (upPass k s v h).good) {c : Curve} (hc : c.trace ⊆ closure half) :
    N42_1RecordOperations.mapCurve (wallChart s.opp (upPass k s v h).arc) (c.map exchange) =
      c.map ((upPass k s v h).retained.chart ∘ exchange) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  rw [mapCurve_retained hg (trace_map_exchange hc),
    N17_2Chart.map_map hK hK hc N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange
      hg.2.2.2.2.1.2.2.2.2.1.1.1.2]

theorem trace_map_retained {k : ℝ} {s : Side} {v : Wall} {h : HField}
    (hg : (upPass k s v h).good) {c : Curve} (hc : c.trace ⊆ closure half) :
    (c.map ((upPass k s v h).retained.chart ∘ exchange)).trace ⊆ closure half := by
  have hret_c : ContinuousOn (upPass k s v h).retained.chart (closure half) :=
    hg.2.2.2.2.1.2.2.2.2.1.1.1.2
  rw [N4_1.trace_map_compact isClosed_closure.isCompact hc
    (hret_c.comp N17_2Rev.continuous_exchange.continuousOn N3_2.mapsTo_exchange)]
  rintro _ ⟨x, hx, rfl⟩; exact retained_mapsTo hg (N3_2.mapsTo_exchange (hc hx))

set_option maxHeartbeats 1000000 in
/-- Everything measurable about one double pass, from `N7_3At` at the wall `v`. -/
theorem passes_aemeasurable {k : ℝ} {s : Side} {v : Wall}
    (hk : ordinary k) (hv : v.valid) (h73 : N7_3At k) :
    (∀ᵐ h ∂(passWord k s v).field k, upArcCode k s (v, h) = (upPass k s v h).arc) ∧
    AEMeasurable (fun h => (upPass k s v h).arc) ((passWord k s v).field k) ∧
    (∀ᵐ h ∂(passWord k s v).field k,
      upArcCode k s.opp ((upPass k s v h).down.data, (upPass k s v h).down.field) =
        (upPass k s v h).down.arc) ∧
    AEMeasurable (bothPasses k s v) ((passWord k s v).field k) := by
  obtain ⟨hsamp, hP_prob, hgood_ae, hfresh, hfresh_dn, _⟩ := h73 s v hv
  haveI : IsProbabilityMeasure ((passWord k s v).field k) := hP_prob
  have harc_ae : ∀ᵐ h ∂(passWord k s v).field k, upArcCode k s (v, h) = (upPass k s v h).arc :=
    upArcCode_eq_of_fresh (F := upPass k s v) hk hsamp (fun _ => rfl) (fun _ => rfl)
      (Filter.Eventually.of_forall fun _ => hv) hfresh
  have h1 : AEMeasurable (fun h => (upPass k s v h).arc) ((passWord k s v).field k) :=
    ((measurable_upArcCode s hsamp).comp
      (measurable_const.prodMk measurable_id)).aemeasurable.congr harc_ae
  have hrem_v : ∀ᵐ h ∂(passWord k s v).field k, (upPass k s v h).down.data.valid :=
    hgood_ae.mono fun _ hg => Wall.valid_flip hg.1.2.2.2.2.2.2.1.1
  have hdn_ae : ∀ᵐ h ∂(passWord k s v).field k,
      upArcCode k s.opp ((upPass k s v h).down.data, (upPass k s v h).down.field) =
        (upPass k s v h).down.arc :=
    upArcCode_eq_of_fresh (F := fun h => (upPass k s v h).down) hk hsamp (fun _ => rfl)
      (fun _ => rfl) hrem_v hfresh_dn
  have hrem_aem : AEMeasurable (fun h => (upPass k s v h).remaining) ((passWord k s v).field k) :=
    (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable hfresh.2.1
  have hflip_aem : AEMeasurable (fun h => (upPass k s v h).down.data) ((passWord k s v).field k) :=
    (measurable_flipCode.comp_aemeasurable hrem_aem).congr
      (hgood_ae.mono fun _ hg => flipCode_eq hg.1.2.2.2.2.2.2.1.1)
  have htf_aem : AEMeasurable (fun h => (upPass k s v h).down.field) ((passWord k s v).field k) :=
    (measurable_turnedMap k s).comp_aemeasurable hfresh.2.2.1
  have hdn_aem : AEMeasurable (fun h => (upPass k s v h).down.arc) ((passWord k s v).field k) :=
    ((measurable_upArcCode s.opp hsamp).comp_aemeasurable
      (hflip_aem.prodMk htf_aem)).congr hdn_ae
  have hdnArc_aem : AEMeasurable (fun h => (upPass k s v h).downArc) ((passWord k s v).field k) := by
    have h_aem : AEMeasurable (fun h =>
        N42_1RecordOperations.mapCurve (wallChart s.opp (upPass k s v h).arc)
          (((upPass k s v h).down.arc).map exchange)) ((passWord k s v).field k) :=
      N42_1RecordOperations.measurable_mapCurve.comp_aemeasurable
        (((measurable_wallChart s.opp).comp_aemeasurable h1).prodMk
          (measurable_map_exchange.comp_aemeasurable hdn_aem))
    refine h_aem.congr ?_
    filter_upwards [hgood_ae] with h hg
    exact downArc_code hg.1 hg.2.1.2.1.2.2
  exact ⟨harc_ae, h1, hdn_ae, h1.prodMk hdnArc_aem⟩

/-- Transport of the two walks by the chart of `M` is measurable for the direct walk law. -/
theorem transport_aemeasurable {k : ℝ} {s : Side} {v : Wall} {M : Curve}
    (hk : ordinary k) (hv : v.valid) (h73 : N7_3At k)
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray) :
    AEMeasurable (fun ab : WalkPair => (ab.1.map (incident M s.sign).chart,
      ab.2.map (incident M s.sign).chart)) (directWalkLaw k s v) := by
  have h_m : Measurable (fun ab : WalkPair =>
      (N42_1RecordOperations.mapCurve (wallChart s M) ab.1,
        N42_1RecordOperations.mapCurve (wallChart s M) ab.2)) :=
    (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_fst)).prodMk
      (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_snd))
  have htr_m : MeasurableSet {ab : WalkPair |
      ab.1.trace ⊆ closure half ∧ ab.2.trace ⊆ closure half} :=
    ((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_fst).inter
      ((N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet.preimage measurable_snd)
  have htr_ae : ∀ᵐ ab ∂directWalkLaw k s v,
      ab.1.trace ⊆ closure half ∧ ab.2.trace ⊆ closure half := by
    unfold directWalkLaw
    rw [ae_map_iff (passes_aemeasurable (s := s) hk hv h73).2.2.2 htr_m]
    filter_upwards [(h73 s v hv).2.2.1] with h hg
    exact ⟨hg.1.2.1.2.2, trace_map_retained hg.1 hg.2.1.2.1.2.2⟩
  exact h_m.aemeasurable.congr (htr_ae.mono fun ab hab =>
    Prod.ext (mapCurve_free hMs hMh hMfree hab.1) (mapCurve_free hMs hMh hMfree hab.2))

/-- The buffered walks as one push-forward of the pass field. -/
theorem bufferedWalks_eq_map {k : ℝ} {s : Side} {u : Wall} {M : Curve}
    (hk : ordinary k) (hu : u.valid) (h73 : N7_3At k)
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray) :
    AEMeasurable (fun h =>
      (((upPass k s (u.inSide (incident M s.sign)) h).arc).map (incident M s.sign).chart,
        ((upPass k s (u.inSide (incident M s.sign)) h).downArc).map (incident M s.sign).chart))
      ((passWord k s (u.inSide (incident M s.sign))).field k) ∧
    bufferedWalks k s u M = ((passWord k s (u.inSide (incident M s.sign))).field k).map (fun h =>
      (((upPass k s (u.inSide (incident M s.sign)) h).arc).map (incident M s.sign).chart,
        ((upPass k s (u.inSide (incident M s.sign)) h).downArc).map (incident M s.sign).chart)) := by
  have hv := inSide_valid_of_free hu hMs hMh hMfree
  have h1 := transport_aemeasurable hk hv h73 hMs hMh hMfree
  have h2 := (passes_aemeasurable (s := s) hk hv h73).2.2.2
  unfold directWalkLaw at h1
  refine ⟨h1.comp_aemeasurable h2, ?_⟩
  unfold bufferedWalks directWalkLaw
  exact AEMeasurable.map_map_of_aemeasurable h1 h2

theorem upWalkCode_eq {k : ℝ} {s : Side} {u : Wall} {M : Curve}
    (hk : ordinary k) (hu : u.valid) (h73 : N7_3At k)
    (hMs : M.Simple) (hMh : halfChord M) (hMfree : Disjoint M.realTrace s.ray) :
    upWalkCode k hk.1 s (u, M) = (bufferedWalks k s u M).map Prod.fst := by
  have hv := inSide_valid_of_free hu hMs hMh hMfree
  obtain ⟨haem, heq⟩ := bufferedWalks_eq_map hk hu h73 hMs hMh hMfree
  obtain ⟨harc_ae, -, -, -⟩ := passes_aemeasurable (s := s) hk hv h73
  obtain ⟨hsamp, hP_prob, hgood_ae, -, -, -⟩ := h73 s _ hv
  have hL_eq : (N5_3.exists_word_field_kernel k hk.1).choose
      (passWordCode k s (u.inSide (incident M s.sign))) =
      (passWord k s (u.inSide (incident M s.sign))).field k := by
    rw [passWordCode_eq k s hv]
    exact (N5_3.exists_word_field_kernel k hk.1).choose_spec.2 _ (passWord_ordered hv)
  rw [heq, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable haem]
  unfold upWalkCode
  simp only [inSideCode_eq hu hMs hMh hMfree, hL_eq]
  rw [if_pos hP_prob]
  refine Measure.map_congr ?_
  filter_upwards [harc_ae, hgood_ae] with h ha hg
  rw [ha]
  exact mapCurve_free hMs hMh hMfree hg.1.2.1.2.2

/-! ### 5. Jointly Borel `remCode s : Wall × Curve → Wall` recovering `physRemaining` -/

def origCode (s : Side) (U : Curve) (r : ℝ) : Prop :=
  ∃ m : ℕ, ∀ q : ℚ, |r - (q : ℝ)| < 1 / ((m : ℝ) + 1) → 0 < (q : ℝ) →
    let p := wallChart s.opp U ⟨realPt (s.sign * (q : ℝ)), N9_8.realPt_mem_closure_half _⟩
    p ≠ pole ∧ (value p).im = 0 ∧ 0 < s.sign * (value p).re

def exposedCode (s : Side) (p : Wall × Curve) (r : ℝ) : ℝ :=
  if origCode s p.2 r then
    p.1.val |(value (wallChart s.opp p.2 ⟨realPt (s.sign * r), N9_8.realPt_mem_closure_half _⟩)).re|
  else 0

def remCode (s : Side) (p : Wall × Curve) : Wall :=
  wallOfFunc (exposedCode s p)

/-- The value of a wall is jointly Borel in the wall and the abscissa. -/
theorem measurable_wallVal : Measurable (fun q : Wall × ℝ => q.1.val q.2) := by
  have hsum : Measurable (fun q : Wall × ℝ => ∑ i : q.1.Idx, if q.1.pos i ≤ q.2 then q.1.diff i else 0) := by
    refine measurable_of_nat_cover (fun n : ℕ => {q : Wall × ℝ | q.1.steps.length = n})
      (fun n => (N42_1ListCode.measurable_length.comp (measurable_wall_steps.comp measurable_fst))
        (measurableSet_singleton n)) (fun q => ⟨_, rfl⟩)
      (fun n q => ∑ i : Fin n, if (q.1.steps.getD i.1 (0, 0)).1 ≤ q.2 then
        (q.1.steps.getD i.1 (0, 0)).2 else 0) (fun n => ?_) (fun n q hlen => ?_)
    · refine Finset.measurable_sum Finset.univ fun i _ => ?_
      have hst : Measurable fun q : Wall × ℝ => q.1.steps := measurable_wall_steps.comp measurable_fst
      have hm_i : Measurable fun q : Wall × ℝ => q.1.steps.getD i.1 (0, 0) :=
        (N42_1ListCode.measurable_getD ((0, 0) : ℝ × ℝ) i.1).comp hst
      exact Measurable.ite (measurableSet_le (measurable_fst.comp hm_i) measurable_snd)
        (measurable_snd.comp hm_i) measurable_const
    · obtain rfl : q.1.steps.length = n := hlen
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : q.1.steps.getD i.1 (0, 0) = q.1.steps.get i := by
        simp [List.getD_eq_getElem?_getD]
      refine Eq.trans ?_
        (congrArg (fun p : ℝ × ℝ => if p.1 ≤ q.2 then p.2 else (0 : ℝ)) hi.symm)
      exact if_congr Iff.rfl rfl rfl
  exact (measurable_wall_bottom.comp measurable_fst).add hsum

set_option maxHeartbeats 1000000 in
/-- The profile exposed by `U` is jointly Borel in the wall, the curve and the abscissa. -/
theorem measurable_exposedCode (s : Side) :
    Measurable (fun q : (Wall × Curve) × ℝ => exposedCode s q.1 q.2) := by
  have hm_val_re : Measurable (fun p : Sph => (value p).re) := by
    refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton pole) ?_ ?_
    · have : ({pole} : Set Sph).domRestrict (fun p : Sph => (value p).re) = fun _ => (value pole).re := by
        funext ⟨p, hp⟩; simp at hp; subst hp; rfl
      rw [this]; exact measurable_const
    · have hcont : ContinuousOn (fun p : Sph => (value p).re) ({pole} : Set Sph)ᶜ := fun p hp => by
        rw [← N17_2Chart.pt_value hp]
        exact (Complex.continuous_re.continuousAt.comp (SphereRiemann.continuousAt_value _)).continuousWithinAt
      exact (continuousOn_iff_continuous_restrict.1 hcont).measurable
  have hm_val_im : Measurable (fun p : Sph => (value p).im) := by
    refine measurable_of_restrict_of_restrict_compl (measurableSet_singleton pole) ?_ ?_
    · have : ({pole} : Set Sph).domRestrict (fun p : Sph => (value p).im) = fun _ => (value pole).im := by
        funext ⟨p, hp⟩; simp at hp; subst hp; rfl
      rw [this]; exact measurable_const
    · have hcont : ContinuousOn (fun p : Sph => (value p).im) ({pole} : Set Sph)ᶜ := fun p hp => by
        rw [← N17_2Chart.pt_value hp]
        exact (Complex.continuous_im.continuousAt.comp (SphereRiemann.continuousAt_value _)).continuousWithinAt
      exact (continuousOn_iff_continuous_restrict.1 hcont).measurable
  have hm_eval : Measurable (fun q : Curve × ℝ =>
      wallChart s.opp q.1 ⟨realPt (s.sign * q.2), N9_8.realPt_mem_closure_half _⟩) := by
    have hpt : Measurable (fun r : ℝ => (⟨realPt (s.sign * r), N9_8.realPt_mem_closure_half _⟩ : N42_1ChartRead.K)) :=
      ((OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).subtype_mk _).measurable
    exact continuous_eval.measurable.comp (((measurable_wallChart s.opp).comp measurable_fst).prodMk (hpt.comp measurable_snd))
  have hm_orig : MeasurableSet {q : (Wall × Curve) × ℝ | origCode s q.1.2 q.2} := by
    have heq : {q : (Wall × Curve) × ℝ | origCode s q.1.2 q.2} =
        ⋃ m : ℕ, ⋂ q : ℚ,
          {x : (Wall × Curve) × ℝ | |x.2 - (q : ℝ)| < 1 / ((m : ℝ) + 1)}ᶜ ∪
          {x : (Wall × Curve) × ℝ | 0 < (q : ℝ)}ᶜ ∪
          {x : (Wall × Curve) × ℝ |
            let p := wallChart s.opp x.1.2 ⟨realPt (s.sign * (q : ℝ)), N9_8.realPt_mem_closure_half _⟩
            p ≠ pole ∧ (value p).im = 0 ∧ 0 < s.sign * (value p).re} := by
      ext x; simp only [origCode, mem_setOf_eq, mem_iUnion, mem_iInter, mem_union, mem_compl_iff]
      refine exists_congr fun m => forall_congr' fun q => ?_
      rw [← not_and_or, ← imp_iff_not_or, and_imp]
    rw [heq]
    refine MeasurableSet.iUnion fun m => MeasurableSet.iInter fun q => ?_
    have h1 : MeasurableSet {x : (Wall × Curve) × ℝ | |x.2 - (q : ℝ)| < 1 / ((m : ℝ) + 1)} :=
      measurableSet_lt (continuous_abs.measurable.comp (measurable_snd.sub measurable_const)) measurable_const
    have h2 : MeasurableSet {x : (Wall × Curve) × ℝ | (0 : ℝ) < (q : ℝ)} := MeasurableSet.const _
    have hm_pq : Measurable (fun x : (Wall × Curve) × ℝ =>
        wallChart s.opp x.1.2 ⟨realPt (s.sign * (q : ℝ)), N9_8.realPt_mem_closure_half _⟩) :=
      hm_eval.comp ((measurable_snd.comp measurable_fst).prodMk measurable_const)
    have h3 : MeasurableSet {x : (Wall × Curve) × ℝ |
        let p := wallChart s.opp x.1.2 ⟨realPt (s.sign * (q : ℝ)), N9_8.realPt_mem_closure_half _⟩
        p ≠ pole ∧ (value p).im = 0 ∧ 0 < s.sign * (value p).re} :=
      ((hm_pq (MeasurableSet.singleton pole)).compl).inter
        (((hm_val_im.comp hm_pq) (MeasurableSet.singleton 0)).inter
          ((measurable_const.mul (hm_val_re.comp hm_pq)) measurableSet_Ioi))
    exact (h1.compl.union h2.compl).union h3
  unfold exposedCode
  refine Measurable.ite hm_orig ?_ measurable_const
  exact measurable_wallVal.comp ((measurable_fst.comp measurable_fst).prodMk
      (continuous_abs.measurable.comp (hm_val_re.comp (hm_eval.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))))

theorem measurable_remCode (s : Side) : Measurable (remCode s) :=
  measurable_wallOfFunc (F := fun q => exposedCode s q.1 q.2) (measurable_exposedCode s)

theorem exposedCode_eq_physExposed {s : Side} {u : Wall} {U : Curve}
    (hUs : U.Simple) (hUh : halfChord U) (hUfree : Disjoint U.realTrace s.opp.ray)
    {r : ℝ} (hr : 0 < r) :
    exposedCode s (u, U) r = physExposed s u U r := by
  obtain ⟨hspec, hqU, _, hqU_f, hqU_l, _, _, _, _⟩ := incident_side_of_free hUs hUh hUfree
  set qU := incident U s.opp.sign
  have hqU_c : ContinuousOn qU.chart (closure half) := hqU.2.2.2.2.1.1.1.2
  have hqU_i : InjOn qU.chart (closure half) := hqU.2.2.2.2.1.2
  have hqU0 : qU.chart (pt 0) = pt 0 := by
    have h1 := hqU.2.2.2.2.1.1.2.1
    rw [hqU_f] at h1
    exact h1.trans hUh.1
  have hqU1 : qU.chart pole = pole := by
    have h1 := hqU.2.2.2.2.1.1.2.2
    rw [hqU_l] at h1
    exact h1.trans hUh.2.1
  have hch_eq : ∀ t : ℝ, wallChart s.opp U ⟨realPt (s.sign * t), N9_8.realPt_mem_closure_half _⟩ =
      qU.chart (realPt (s.sign * t)) := fun t => by
    have h := N3_2.wallChart_spec hspec (N9_8.realPt_mem_closure_half (s.sign * t))
    rwa [N3_2.fill_at _ (N9_8.realPt_mem_closure_half (s.sign * t))] at h
  have hne_ends : ∀ t : ℝ, 0 < t → qU.chart (realPt (s.sign * t)) ≠ pt 0 ∧ qU.chart (realPt (s.sign * t)) ≠ pole := fun t ht => by
    have ht0 : s.sign * t ≠ 0 := mul_ne_zero (N4_5G.sign_ne s) ht.ne'
    refine ⟨fun h0 => ht0 (N4_5D.realPt_inj (by
        have := hqU_i (N9_8.realPt_mem_closure_half _) N6_6.pt_zero_mem_closure_half (h0.trans hqU0.symm)
        simpa [realPt] using this)),
      fun hp => OnePoint.coe_ne_infty _ (hqU_i (N9_8.realPt_mem_closure_half _) N17_2Chart.pole_mem (hp.trans hqU1.symm))⟩
  have hray_iff : ∀ t : ℝ, 0 < t →
      (qU.chart (realPt (s.sign * t)) ∈ s.physicalRay ↔
        qU.chart (realPt (s.sign * t)) ≠ pole ∧
        (value (qU.chart (realPt (s.sign * t)))).im = 0 ∧
        0 < s.sign * (value (qU.chart (realPt (s.sign * t)))).re) := fun t ht => by
    constructor
    · rintro ⟨x, hxr, hx⟩
      rw [← hx]
      exact ⟨OnePoint.coe_ne_infty _, Complex.ofReal_im x, hxr⟩
    · rintro ⟨hnp, him, hre⟩
      refine ⟨(value (qU.chart (realPt (s.sign * t)))).re, hre, ?_⟩
      rw [← N17_2Chart.pt_value hnp]; unfold realPt; congr 1
      exact Complex.ext rfl him.symm
  have horig_iff : origCode s U r ↔ physOriginal s U r := by
    constructor
    · rintro ⟨m, hm⟩
      unfold physOriginal
      set δ := min (1 / ((m : ℝ) + 1)) (r / 2)
      have hδ : 0 < δ := lt_min (by positivity) (half_pos hr)
      filter_upwards [Metric.ball_mem_nhds r hδ] with t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have ht0 : 0 < t := by linarith [abs_lt.1 ht, min_le_right (1 / ((m : ℝ) + 1)) (r / 2)]
      have hnp : qU.chart (realPt (s.sign * t)) ≠ pole := (hne_ends t ht0).2
      have hnz : qU.chart (realPt (s.sign * t)) ≠ pt 0 := (hne_ends t ht0).1
      have hcont_t : ContinuousAt (fun x : ℝ => value (qU.chart (realPt (s.sign * x)))) t := by
        have h1 : ContinuousAt (fun x : ℝ => qU.chart (realPt (s.sign * x))) t := by
          have hmaps : MapsTo (fun x : ℝ => realPt (s.sign * x)) univ (closure half) := fun x _ => N9_8.realPt_mem_closure_half _
          have hc : Continuous (fun x : ℝ => qU.chart (realPt (s.sign * x))) :=
            continuousOn_univ.1 (hqU_c.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_id))).continuousOn hmaps)
          exact hc.continuousAt
        have hval_c : ContinuousAt value (qU.chart (realPt (s.sign * t))) := by
          rw [← N17_2Chart.pt_value hnp]; exact SphereRiemann.continuousAt_value _
        exact ContinuousAt.comp (g := value) (f := fun x : ℝ => qU.chart (realPt (s.sign * x))) hval_c h1
      have hrat_seq : ∀ n : ℕ, ∃ q : ℚ, |t - (q : ℝ)| < 1 / ((n : ℝ) + 1) ∧ |r - (q : ℝ)| < δ ∧ 0 < (q : ℝ) := fun n => by
        set ε := min (1 / ((n : ℝ) + 1)) (min (δ - |t - r|) (t / 2))
        have hε : 0 < ε := lt_min (by positivity) (lt_min (sub_pos.2 ht) (half_pos ht0))
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith)
        refine ⟨q, ?_, ?_, by linarith⟩
        · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hq1)]
          exact (sub_lt_iff_lt_add'.2 hq2).trans_le (min_le_left _ _)
        · calc |r - (q : ℝ)| ≤ |r - t| + |t - (q : ℝ)| := abs_sub_le r t q
            _ = |t - r| + ((q : ℝ) - t) := by rw [abs_sub_comm r t, abs_sub_comm t q, abs_of_pos (sub_pos.2 hq1)]
            _ < |t - r| + ε := by linarith
            _ ≤ |t - r| + (δ - |t - r|) := by
                have h1 : ε ≤ δ - |t - r| := (min_le_right _ _).trans (min_le_left _ _)
                linarith
            _ = δ := by ring
      choose qf hqf using hrat_seq
      have hqtend : Tendsto (fun n => (qf n : ℝ)) atTop (𝓝 t) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn => ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        exact (hqf n).1.trans ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN)
      have hlim := hcont_t.tendsto.comp hqtend
      have him0 : (value (qU.chart (realPt (s.sign * t)))).im = 0 := by
        have hlim_im : Tendsto (fun n => (value (qU.chart (realPt (s.sign * (qf n : ℝ))))).im) atTop
            (𝓝 (value (qU.chart (realPt (s.sign * t)))).im) :=
          (Complex.continuous_im.tendsto _).comp hlim
        have heq0 : (fun n => (value (qU.chart (realPt (s.sign * (qf n : ℝ))))).im) = fun _ => 0 := funext fun n => by
          have := hm (qf n) ((hqf n).2.1.trans_le (min_le_left _ _)) (hqf n).2.2
          rw [hch_eq] at this; exact this.2.1
        rw [heq0] at hlim_im
        exact tendsto_nhds_unique hlim_im tendsto_const_nhds
      have hre_ge : 0 ≤ s.sign * (value (qU.chart (realPt (s.sign * t)))).re := by
        have hlim_re : Tendsto (fun n => s.sign * (value (qU.chart (realPt (s.sign * (qf n : ℝ))))).re) atTop
            (𝓝 (s.sign * (value (qU.chart (realPt (s.sign * t)))).re)) :=
          ((continuous_const.mul Complex.continuous_re).tendsto _).comp hlim
        refine ge_of_tendsto hlim_re (Filter.Eventually.of_forall fun n => ?_)
        have := hm (qf n) ((hqf n).2.1.trans_le (min_le_left _ _)) (hqf n).2.2
        rw [hch_eq] at this; exact this.2.2.le
      have hre_ne : (value (qU.chart (realPt (s.sign * t)))).re ≠ 0 := by
        intro h0; apply hnz
        rw [← N17_2Chart.pt_value hnp]
        congr 1; exact Complex.ext h0 him0
      have hre_pos : 0 < s.sign * (value (qU.chart (realPt (s.sign * t)))).re :=
        lt_of_le_of_ne hre_ge (Ne.symm (mul_ne_zero (N4_5G.sign_ne s) hre_ne))
      exact (hray_iff t ht0).2 ⟨hnp, him0, hre_pos⟩
    · intro ho
      rw [physOriginal, Metric.eventually_nhds_iff] at ho
      obtain ⟨δ, hδ, hδ_ray⟩ := ho
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      refine ⟨m, fun q hq hq0 => ?_⟩
      rw [hch_eq]
      have hdist : dist (q : ℝ) r < δ := by rw [Real.dist_eq, abs_sub_comm]; exact hq.trans hm
      exact (hray_iff q hq0).1 (hδ_ray hdist)
  unfold exposedCode physExposed
  simp only [horig_iff, hch_eq]
  rfl

theorem remCode_eq_physRemaining {s : Side} {u : Wall} {U : Curve}
    (hUs : U.Simple) (hUh : halfChord U) (hUfree : Disjoint U.realTrace s.opp.ray)
    (hdesc : physDescribes s u U (physRemaining s u U)) :
    remCode s (u, U) = physRemaining s u U := by
  have hae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), (physRemaining s u U).val r = exposedCode s (u, U) r := by
    have hr_pos : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), 0 < r := ae_restrict_mem measurableSet_Ioi
    filter_upwards [hdesc.2.2, hr_pos] with r hr hpos
    rw [hr, exposedCode_eq_physExposed hUs hUh hUfree hpos]
  exact wallOfFunc_eq hdesc.1 hdesc.2.1 hae

end IGBlueprint.Lib.N7_4