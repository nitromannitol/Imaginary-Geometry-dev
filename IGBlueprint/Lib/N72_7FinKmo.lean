import IGBlueprint.Lib.N72_7FinKmoLaw
import IGBlueprint.Lib.N72_7FinKmoUni
import IGBlueprint.Lib.N72_7FinFloLab

/-!
# Node 72.7: `MisLo`

`sides`: on each side of the driver there is at most one access to the point of the mark. `mis_of`: a return to the point where an excursion of the gap began puts the path
into one of countably many null events `Ev`. **`misLo`: `MisLo`**.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Kmo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen coverStep)
open IGBlueprint.Lib.N72_3Fin.Lap (em)
open IGBlueprint.Lib.N72_3Fin.Roo (cv back_order)
open IGBlueprint.Lib.N72_7Fin.Flk (Free Thru Dense tip_cv em_val)
open IGBlueprint.Lib.N72_7Fin.Kfa
open IGBlueprint.Lib.RadSew (shiftW)

variable {r : Radial}

/-- The value on the circle of the lifted inverse map. -/
theorem cis_val (hA : AllGen r.W) (u : ℝ≥0) (z v : ℝ) (e : radialCoverInv r.W u (z : ℂ) = (v : ℂ)) : r.inv u (cis z) = cis v := by
  have h1 := (radialCoverInv_spec hA.cont (hA.gen0 u)).2.2.2.2.2.1 (z : ℂ) (by simp)
  rw [e, ← N23_1Fin.cis_eq_exp, ← N23_1Fin.cis_eq_exp] at h1
  exact h1.symm

/-- **At most one access on each side of the driver.** -/
theorem sides (h : Bas r) {u v : ℝ≥0} {y : ℝ} (hvu : v ≤ u) (hT : Thru r v) (hno : ∀ s ∈ Icc v u, r.tip s ≠ cis (r.W 0 + 2 * π * y)) (hg : r.oneGap u ∈ Ioo 0 (2 * π))
    (hV : radialCoverInv r.W u ((r.W u + r.oneGap u : ℝ) : ℂ) = ((r.W 0 + 2 * π * y : ℝ) : ℂ)) {x x' : ℝ} (hxx : x < x')
    (hs : 0 < x ∧ x' < r.oneGap u ∨ r.oneGap u < x ∧ x' < 2 * π) (h1 : Acs r u x) (h2 : Acs r u x') : False := by
  have hp := Real.pi_pos
  have hA := h.gen
  set g := r.oneGap u with hgd
  have hVg : r.V 0 u = r.W u + g := by rw [hgd]; unfold Radial.oneGap; ring
  -- the pocket of two accesses inside one turn
  have key : ∀ (a b : ℝ) (n : ℤ), 0 < a → a < b → b < 2 * π → radialCoverInv r.W u ((r.W u + a : ℝ) : ℂ) = ((r.W 0 + 2 * π * (y + n) : ℝ) : ℂ) →
      radialCoverInv r.W u ((r.W u + b : ℝ) : ℂ) = ((r.W 0 + 2 * π * (y + n) : ℝ) : ℂ) → False := fun a b n ha hab hb e1 e2 => by
    have e : ∀ c : ℝ, em r.W u ((c / (2 * π) : ℝ) : ℂ) = radialCoverInv r.W u ((r.W u + c : ℝ) : ℂ) := fun c => by
      rw [em_val]; congr 2; field_simp
    refine uni h hvu hT (a := a / (2 * π)) (b := b / (2 * π)) ((div_lt_div_iff_of_pos_right (by linarith)).2 hab) (by rw [e, e, e1, e2]) (fun m hm => ?_) fun s hs' m hm => ?_
    · have m1 : (0 : ℝ) < m := (div_pos ha (by linarith)).trans_le hm.1
      have m2 : (m : ℝ) < 1 := hm.2.trans_lt ((div_lt_one (by linarith)).2 hb)
      have m1' : 0 < m := by exact_mod_cast m1
      have m2' : m < 1 := by exact_mod_cast m2
      omega
    · rw [e, e1, tip_cv] at hm
      refine hno s hs' (tip_of hA (n := n - m) (mul_left_cancel₀ tpi_ne ?_))
      push_cast at hm ⊢; linear_combination hm
  have val : ∀ x, Acs r u x → ∃ n : ℤ, radialCoverInv r.W u ((r.W u + x : ℝ) : ℂ) = ((r.W 0 + 2 * π * (y + n) : ℝ) : ℂ) := fun x hx => by
    have h3 := (radialCoverInv_spec hA.cont (hA.gen0 u)).2.2.2.2.2.1 ((r.W u + x : ℝ) : ℂ) (by simp)
    have h4 : radialInv r.W u (cis (r.W u + x)) = cis (r.W 0 + 2 * π * y) := by
      have h5 : r.inv u (cis (r.W u + x)) = r.inv u (cis (r.V 0 u)) := hx
      rw [hVg, cis_val hA u _ _ hV] at h5; exact h5
    rw [← N23_1Fin.cis_eq_exp, h4, N23_1Fin.cis_eq_exp] at h3
    obtain ⟨n, hn⟩ := N23_1.deck_eq_of_cover_exp_eq h3
    exact ⟨n, by rw [hn]; push_cast; ring⟩
  have hV' : radialCoverInv r.W u ((r.W u + g : ℝ) : ℂ) = ((r.W 0 + 2 * π * (y + (0 : ℤ)) : ℝ) : ℂ) := by rw [hV]; push_cast; ring_nf
  have shift : ∀ k : ℤ, radialCoverInv r.W u ((r.W u + g + 2 * π * k : ℝ) : ℂ) = ((r.W 0 + 2 * π * (y + k) : ℝ) : ℂ) := fun k => by
    have h3 := (radialCoverInv_spec hA.cont (hA.gen0 u)).2.2.2.2.2.2 ((r.W u + g : ℝ) : ℂ) k
    rw [show ((r.W u + g + 2 * π * k : ℝ) : ℂ) = ((r.W u + g : ℝ) : ℂ) + 2 * π * k by push_cast; ring, h3, hV]
    push_cast; ring
  -- the order of the values
  have ord : ∀ (x : ℝ) (n k : ℤ), radialCoverInv r.W u ((r.W u + x : ℝ) : ℂ) = ((r.W 0 + 2 * π * (y + n) : ℝ) : ℂ) → (n < k → x < g + 2 * π * k) ∧ (k < n → g + 2 * π * k < x) := fun x n k e => by
    constructor <;> intro hnk
    · have h3 : (n : ℝ) < k := by exact_mod_cast hnk
      have := back_order hA e (shift k) (by nlinarith)
      linarith
    · have h3 : (k : ℝ) < n := by exact_mod_cast hnk
      have := back_order hA (shift k) e (by nlinarith)
      linarith
  have low : ∀ x, 0 < x → x < g → Acs r u x → radialCoverInv r.W u ((r.W u + x : ℝ) : ℂ) = ((r.W 0 + 2 * π * (y + (-1 : ℤ)) : ℝ) : ℂ) := fun x h3 h4 h5 => by
    obtain ⟨n, hn⟩ := val x h5
    have a1 : ¬ 0 < n := fun h6 => by have := (ord x n 0 hn).2 h6; push_cast at this; linarith
    have a2 : ¬ n < -1 := fun h6 => by have := (ord x n (-1) hn).1 h6; push_cast at this; linarith [hg.2]
    have a3 : n ≠ 0 := fun h6 => by subst h6; exact key x g 0 h3 h4 hg.2 hn hV'
    obtain rfl : n = -1 := by omega
    exact hn
  have high : ∀ x, g < x → x < 2 * π → Acs r u x → radialCoverInv r.W u ((r.W u + x : ℝ) : ℂ) = ((r.W 0 + 2 * π * (y + (1 : ℤ)) : ℝ) : ℂ) := fun x h3 h4 h5 => by
    obtain ⟨n, hn⟩ := val x h5
    have a1 : ¬ n < 0 := fun h6 => by have := (ord x n 0 hn).1 h6; push_cast at this; linarith
    have a2 : ¬ 1 < n := fun h6 => by have := (ord x n 1 hn).2 h6; push_cast at this; linarith [hg.1]
    have a3 : n ≠ 0 := fun h6 => by subst h6; exact key g x 0 hg.1 h3 h4 hV' hn
    obtain rfl : n = 1 := by omega
    exact hn
  rcases hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact key x x' (-1) h3 hxx (h4.trans hg.2) (low x h3 (hxx.trans h4) h1) (low x' (h3.trans hxx) h4 h2)
  · exact key x x' 1 (hg.1.trans h3) hxx h4 (high x h3 (hxx.trans h4) h1) (high x' (h3.trans hxx) h4 h2)

theorem free_mono (hA : AllGen r.W) {s t : ℝ≥0} (hst : s ≤ t) {φ : ℝ} (h : Free r t φ) : Free r s φ :=
  ⟨closure_mono (N23_1.radialDomain_mono_of_generated (hA.gen0 s) (hA.gen0 t) hst) h.1, fun ⟨u, hu, e⟩ => h.2 ⟨u, ⟨hu.1, hu.2.trans hst⟩, e⟩⟩

/-- **A return puts the path into a null event.** -/
theorem mis_of (h : Bas r) (hD : Dense r) (hE : ∀ (u q : ℚ) (m : ℕ) (a b : ℚ), (0 : ℝ) < q → (0 : ℝ) < a → (a : ℝ) < b → (b : ℝ) < 2 * π →
    r ∉ Ev (u : ℝ).toNNReal (q : ℝ).toNNReal (1 / ((m : ℝ) + 1)) a b) : Mis r := by
  intro t σ y htσ hy ht hg0 ⟨ε, hε, hf⟩ hin he
  have hp := Real.pi_pos
  have hA := h.gen
  have hF := force h
  have hpt : r.tip t = cis (r.W 0 + 2 * π * y) := tip_of hA (n := 0) (by rw [ht]; push_cast; ring)
  -- a free point of the lap a little after `t`
  obtain ⟨φ, f1, f2⟩ := exists_rat_btwn (show y < min (y + ε) 1 from lt_min (by linarith) hy.2)
  have hfφ : Free r t ((φ - 1 : ℚ) : ℝ) := by
    have h1 := hf φ ⟨f1, f2.trans_le (min_le_left _ _)⟩
    unfold Free at h1 ⊢
    have e : cis (r.W 0 + 2 * π * ((φ - 1 : ℚ) : ℝ)) = cis (r.W 0 + 2 * π * φ) := by
      rw [← N72_7Fin.Flo.cis_turn (r.W 0 + 2 * π * ((φ - 1 : ℚ) : ℝ)) 1]; congr 1; push_cast; ring
    rw [e]; exact h1
  have hφ : ((φ - 1 : ℚ) : ℝ) ∈ Ioo (-1 : ℝ) 0 := by
    push_cast; exact ⟨by linarith [hy.1], by linarith [f2.trans_le (min_le_right _ _)]⟩
  obtain ⟨t', ht', hf'⟩ := N72_7Fin.Flo.free_later hA hfφ
  -- a time without visit
  obtain ⟨w, hw1, hw2, hw3⟩ : ∃ w, t < w ∧ w < min t' σ ∧ r.tip w ≠ cis (r.W 0 + 2 * π * y) := by
    obtain ⟨s, s1, s2⟩ := exists_between (lt_min ht' htσ)
    obtain ⟨s', s3, s4⟩ := exists_between s2
    by_cases h1 : r.tip s = cis (r.W 0 + 2 * π * y)
    · obtain ⟨x, hx, hne⟩ := h.whole.moves s3
      exact ⟨x, s1.trans_le hx.1, hx.2.trans_lt s4, by rw [← h1]; exact hne⟩
    · exact ⟨s, s1, s2, h1⟩
  have hnb : {s | r.tip s ≠ cis (r.W 0 + 2 * π * y)} ∈ 𝓝 w := (isOpen_ne_fun hA.tip0 continuous_const).mem_nhds hw3
  obtain ⟨α, hα, hα2⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hw1).1 (mem_nhdsWithin_of_mem_nhds hnb)
  obtain ⟨β, hβ, hβ2⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hw2).1 (mem_nhdsWithin_of_mem_nhds hnb)
  obtain ⟨v, hv, hT⟩ := hD _ hφ (max α t) w (max_lt hα hw1) (free_mono hA (hw2.le.trans (min_le_left _ _)) hf')
  obtain ⟨u', hu1, hu2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 (lt_min hβ hw2))
  obtain ⟨u, hu⟩ : ∃ u, u = (u' : ℝ).toNNReal := ⟨_, rfl⟩
  have huc : (u : ℝ) = u' := by rw [hu]; exact Real.coe_toNNReal _ (w.2.trans hu1.le)
  have hwu : w < u := NNReal.coe_lt_coe.1 (by rw [huc]; exact hu1)
  have huβ : u < min β (min t' σ) := NNReal.coe_lt_coe.1 (by rw [huc]; exact hu2)
  have huσ : u < σ := huβ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have htu : t < u := hw1.trans hwu
  have hvu : v ≤ u := hv.2.le.trans hwu.le
  have hno : ∀ s ∈ Icc v u, r.tip s ≠ cis (r.W 0 + 2 * π * y) := fun s hs => by
    rcases le_total s w with h1 | h1
    · exact hα2 ⟨((le_max_left _ _).trans_lt hv.1).trans_le hs.1, h1⟩
    · exact hβ2 ⟨h1, hs.2.trans_lt (huβ.trans_le (min_le_left _ _))⟩
  have hgu := hin u ⟨htu, huσ.le⟩
  have hV := mark_val h ht hg0 htu fun s hs => hin s ⟨hs.1, hs.2.trans huσ.le⟩
  have hVg : r.V 0 u = r.W u + r.oneGap u := by unfold Radial.oneGap; ring
  -- the return, seen at the time `u`
  obtain ⟨n, hn⟩ := of_tip hA (he.trans hpt)
  obtain ⟨z1, z2⟩ := bk_real hA (tip_val hA hn) huσ.le
  set z := bk r σ (r.W σ) u
  have hWc := (N28_1Fin.allGen_shift hA u).cont
  have h9 : radialCoverTip (shiftW r.W u) (σ - u) = coverStep r.W u σ (r.W σ : ℂ) := by
    unfold coverStep radialCoverTip; congr 2; show r.W (u + (σ - u)) = _; rw [add_tsub_cancel_of_le huσ.le]
  have htz : radialTip (shiftW r.W u) (σ - u) = cis z := by
    rw [← N23_1.radialCoverTip_exp hWc (hA.gen u _), h9, z1, N23_1Fin.cis_eq_exp]
  obtain ⟨x, k, hx, hxz⟩ : ∃ x : ℝ, ∃ k : ℤ, x ∈ Ico 0 (2 * π) ∧ z = r.W u + x + 2 * π * k := by
    refine ⟨toIcoMod Real.two_pi_pos 0 (z - r.W u), toIcoDiv Real.two_pi_pos 0 (z - r.W u), by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 (z - r.W u), ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (z - r.W u)
    rw [zsmul_eq_mul] at this; linarith
  have htx : radialTip (shiftW r.W u) (σ - u) = cis (r.W u + x) := by rw [htz, hxz, N72_7Fin.Flo.cis_turn]
  have hiz : r.inv u (cis (r.W u + x)) = cis (r.W 0 + 2 * π * y) := by
    rw [← N72_7Fin.Flo.cis_turn _ k, ← hxz, cis_val hA u _ _ z2, ← N72_7Fin.Flo.cis_turn (r.W 0 + 2 * π * y) n]; congr 1; ring
  have hacs : Acs r u x := by unfold Acs; rw [hiz, hVg, cis_val hA u _ _ hV]
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun e => by
    rw [← e, add_zero] at hiz
    exact hno u ⟨hvu, le_rfl⟩ hiz
  have hxg : x ≠ r.oneGap u := fun e => by
    refine (mark_free h (u := u) (T := σ - u) fun s hs => ?_).1 _ le_rfl (by rw [htx, e, hVg])
    rw [add_tsub_cancel_of_le huσ.le] at hs
    exact hin s ⟨htu.trans_le hs.1, hs.2⟩
  -- the window
  obtain ⟨a, b, ha0, hax, hxb, hb, hside⟩ : ∃ a b : ℚ, (0 : ℝ) < a ∧ (a : ℝ) < x ∧ x < b ∧ (b : ℝ) < 2 * π ∧ ((b : ℝ) < r.oneGap u ∨ r.oneGap u < a) := by
    rcases lt_or_gt_of_ne hxg with h1 | h1
    · obtain ⟨a, a1, a2⟩ := exists_rat_btwn hx0
      obtain ⟨b, b1, b2⟩ := exists_rat_btwn h1
      exact ⟨a, b, a1, a2, b1, b2.trans hgu.2, Or.inl b2⟩
    · obtain ⟨a, a1, a2⟩ := exists_rat_btwn h1
      obtain ⟨b, b1, b2⟩ := exists_rat_btwn hx.2
      exact ⟨a, b, hgu.1.trans a1, a2, b1, b2, Or.inr a1⟩
  -- the gap up to a rational time after the return
  have hσ := hin σ ⟨htσ, le_rfl⟩
  obtain ⟨τ, hτ, hτ2⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (show σ < σ + 1 from lt_add_of_pos_right _ one_pos)).1
    (mem_nhdsWithin_of_mem_nhds (hF.cont.continuousAt.eventually (isOpen_Ioo.mem_nhds hσ)))
  obtain ⟨q', q1, q2⟩ := exists_rat_btwn (show (σ : ℝ) - u < τ - u by have := NNReal.coe_lt_coe.2 (show σ < τ from hτ); linarith)
  have huσ' := NNReal.coe_lt_coe.2 huσ
  have hq0 : (0 : ℝ) < q' := by linarith
  obtain ⟨q, hq⟩ : ∃ q, q = (q' : ℝ).toNNReal := ⟨_, rfl⟩
  have hqc : (q : ℝ) = q' := by rw [hq]; exact Real.coe_toNNReal _ hq0.le
  have hgap : ∀ s ∈ Icc u (u + q), r.oneGap s ∈ Ioo 0 (2 * π) := fun s hs => by
    rcases le_total s σ with h1 | h1
    · exact hin s ⟨htu.trans_le hs.1, h1⟩
    · refine hτ2 ⟨h1, NNReal.coe_lt_coe.1 ?_⟩
      have := NNReal.coe_le_coe.2 hs.2
      rw [NNReal.coe_add, hqc] at this; linarith
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (show u ≤ u + q from le_self_add))
    ((hF.cont.min (continuous_const.sub hF.cont) : Continuous fun s => min (r.oneGap s) (2 * π - r.oneGap s)).continuousOn)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < min (r.oneGap s₀) (2 * π - r.oneGap s₀) from lt_min (hgap s₀ hs₀).1 (by linarith [(hgap s₀ hs₀).2]))
  refine hE u' q' m a b hq0 ha0 (hax.trans hxb) hb ?_
  rw [← hu, ← hq]
  refine ⟨fun s hs => ?_, fun h1 => ?_, mem_iInter.2 fun b₁ => mem_iInter.2 fun a₂ => ?_, ?_⟩
  · have h1 := hm.trans_le (hmin (show u + s ∈ Icc u (u + q) from ⟨le_self_add, add_le_add_right hs u⟩))
    exact ⟨(h1.trans_le (min_le_left _ _)).le, by linarith [h1.trans_le (min_le_right _ _)]⟩
  · rcases hside with h2 | h2
    · exact absurd h1.2 (not_le.2 h2)
    · exact absurd h1.1 (not_le.2 h2)
  · rintro h1 h2 h3 ⟨⟨x₁, hx₁, e1⟩, ⟨x₂, hx₂, e2⟩⟩
    have h2' : (b₁ : ℝ) < a₂ := by exact_mod_cast h2
    refine sides h hvu hT hno hgu hV (x := x₁) (x' := x₂) (by linarith [hx₁.2, hx₂.1]) ?_ e1 e2
    rcases hside with h4 | h4
    · exact Or.inl ⟨ha0.trans_le hx₁.1, hx₂.2.trans_lt h4⟩
    · exact Or.inr ⟨h4.trans_le hx₁.1, hx₂.2.trans_lt hb⟩
  · refine ⟨σ - u, ⟨by linarith, by rw [hqc]; exact q1.le⟩, x, ⟨hax.le, hxb.le⟩, ?_, hacs⟩
    rw [← NNReal.coe_sub huσ.le, Real.toNNReal_coe]; exact htx

/-- **`MisLo`.** -/
theorem misLo : MisLo := by
  intro h42 K μ hK hK8
  have hK0 : 0 < K := by linarith
  have hc : -2 < crit K := by unfold crit; linarith
  have h2 : crit K < avoid K := by unfold crit avoid; linarith
  have hE : ∀ᵐ r ∂radial K μ (.one 0 0 (crit K)), ∀ (u q : ℚ) (m : ℕ) (a b : ℚ), (0 : ℝ) < q → (0 : ℝ) < a → (a : ℝ) < b → (b : ℝ) < 2 * π →
      r ∉ Ev (u : ℝ).toNNReal (q : ℝ).toNNReal (1 / ((m : ℝ) + 1)) a b := by
    refine ae_all_iff.2 fun u => ae_all_iff.2 fun q => ae_all_iff.2 fun m => ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases h : (0 : ℝ) < q ∧ (0 : ℝ) < a ∧ (a : ℝ) < b ∧ (b : ℝ) < 2 * π
    · filter_upwards [ev_null (μ := μ) hK hK8 (u : ℝ).toNNReal (Real.toNNReal_pos.2 h.1) (δ := 1 / ((m : ℝ) + 1)) (by positivity) h.2.1 h.2.2.1 h.2.2.2] with r hr _ _ _ _ using hr
    · exact ae_of_all _ fun r h1 h3 h4 h5 => absurd ⟨h1, h3, h4, h5⟩ h
  filter_upwards [bas_ae (μ := μ) hK0 hc, N72_7Fin.Fld.denseStep h42 h42 K (crit K) μ hK le_rfl h2, hE] with r h1 h3 h4
  exact mis_of h1 h3 h4

end IGBlueprint.Lib.N72_7Fin.Kmo
