import IGBlueprint.Lib.N79_1FogeoExt

/-!
# `HullStep` of 79.1, part 1: the second line does not come back to its start

The second line, read in the disc outside the stub, starts at the prime end of the last closing point of the stub. `no_return`: it is never there again.
Reason: near this prime end the outside of the stub is strictly between the sheets `m` and `m + 1` of the first line, where `m` is the sheet of the visit.
For the start `m = 0`; another visit has `m ≠ 0`, but the second line stays between the sheets `0` and `1`. No law is used.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Fsh

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N54_2Fin
open IGBlueprint.Lib.N79_1RulOrd (Straight)
open IGBlueprint.Lib.N79_1Fogeo

/-- Near a point of a line at the time `s` the line has only times near `s`. -/
theorem near_time {f : ℝ → ℂ} (hf : ProperLine f) {s : ℝ} (hs : s < 1) : ∃ U ∈ 𝓝 (f s), ∀ t, f t ∈ U → t ≤ 1 := by
  have h1 := sheets_closed hf {0} (isClosed_Ici (a := (1 : ℝ)))
  refine ⟨_, h1.isOpen_compl.mem_nhds ?_, fun t ht => ?_⟩
  · rintro ⟨j, hj, t, ht, he⟩
    have hj : j = 0 := hj
    rw [hj, deck0] at he
    have := hf.inj he
    have ht : 1 ≤ t := ht
    linarith
  · by_contra h2
    exact ht ⟨0, rfl, t, (not_le.1 h2).le, deck0 _⟩

variable {e : PlaneRay} {b : ℝ → ℂ} {F : Flattening}

theorem inv_cont (he : Fine e) : ContinuousOn (fun w : ℂ => e.inv 1 (pt w)) (closedBall 0 1) := by
  refine ((gen_disk he.gen 1).1.2).comp OnePoint.continuous_coe.continuousOn fun w hw => ?_
  refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt ?_)
  show w ∈ closure (ball (0 : ℂ) 1)
  rwa [closure_ball (0 : ℂ) one_ne_zero]

/-- Points with close logarithms and equal exponentials are on the same sheet. -/
theorem same_sheet {z w : ℂ} (h : cexp z = cexp w) (hd : ‖z - w‖ < 1) : z = w := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : z - w = k * (2 * π * I) := by rw [hk]; ring
  rcases eq_or_ne k 0 with h2 | h2
  · rw [hk, h2]; simp
  · exfalso
    rw [h1, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hd
    have h3 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs h2
    have h4 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h4] at hd
    nlinarith [Real.pi_gt_three]

/-- **The second line does not come back to the prime end of the last closing point.** -/
theorem no_return (he : Fine e) (h : Mid e.tipLog b) (hF : Straight F b) (hX : e.X 1 ∈ Ioo 0 (2 * π)) (h1 : ∀ u, e.η u = e.η 1 → u = 1)
    {r : ℝ} (hr : r ∈ After e b) (hb0 : cexp (b r) ≠ 0) : cexp (I * cov e F b r) ≠ cis (e.v 1) := by
  intro hE
  obtain ⟨hv, hP⟩ := cov_spec he h hF hr
  -- the value at the prime end
  have hval : e.inv 1 (pt (cis (e.v 1))) = pt (cexp (b r)) := by rw [← hE, inv_exp he.gen hv, hP]
  have hball : ∀ s ∈ After e b, cexp (I * cov e F b s) ∈ closedBall (0 : ℂ) 1 := fun s hs => by
    rw [mem_closedBall_zero_iff, norm_exp_I, Real.exp_le_one_iff, neg_nonpos]; exact (cov_spec he h hF hs).1.1
  have hcis : cis (e.v 1) ∈ closedBall (0 : ℂ) 1 := by rw [mem_closedBall_zero_iff, norm_cis']
  have key : ∀ {L : Filter ℝ} [L.NeBot] {w : ℂ}, (∀ᶠ s in L, s ∈ After e b) → Tendsto (fun s => cexp (b s)) L (𝓝 w) →
      Tendsto (fun s => cexp (I * cov e F b s)) L (𝓝 (cis (e.v 1))) → w = cexp (b r) := fun {L _ w} hL h2 h3 => by
    have h4 : Tendsto (fun s => e.inv 1 (pt (cexp (I * cov e F b s)))) L (𝓝 (e.inv 1 (pt (cis (e.v 1))))) :=
      ((inv_cont he) _ hcis).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h3, hL.mono fun s hs => hball s hs⟩)
    have h5 : Tendsto (fun s => e.inv 1 (pt (cexp (I * cov e F b s)))) L (𝓝 (pt w)) :=
      ((OnePoint.continuous_coe.tendsto w).comp h2).congr' (hL.mono fun s hs => by
        show pt (cexp (b s)) = e.inv 1 (pt (cexp (I * cov e F b s)))
        rw [inv_exp he.gen (cov_spec he h hF hs).1, (cov_spec he h hF hs).2])
    exact OnePoint.coe_injective ((tendsto_nhds_unique h5 h4).trans hval)
  rcases tm_dich h with ⟨x, hx, hxa, -⟩ | ⟨hno, -⟩
  · have hxr : x < r := by by_contra h2; exact hr x (not_lt.1 h2) hx
    have hL : ∀ᶠ s in 𝓝[>] x, s ∈ After e b := by
      filter_upwards [self_mem_nhdsWithin] with s hs r' hr'
      exact hxa r' (lt_of_lt_of_le (show x < s from hs) hr')
    have hst := start_lim he h hF hX (L := 𝓝[>] x) hL (Or.inr ⟨x, hx, nhdsWithin_le_nhds⟩)
    have hbx : Tendsto b (𝓝[>] x) (𝓝 (b x)) := h.lb.cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 := key hL ((Complex.continuous_exp.tendsto _).comp hbx) hst
    obtain ⟨m, hm⟩ : ∃ m : ℤ, deck m (b x) = b r := by
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
      refine ⟨-m, ?_⟩
      rw [hm]; unfold deck fullTurn; push_cast; ring
    have hm0 : m ≠ 0 := fun h3 => by rw [h3, deck0] at hm; exact hxr.ne (h.lb.inj hm)
    obtain ⟨s, hs, s', hs', e1, e2⟩ := hx
    have hη : e.η s = e.η s' := by rw [← he.exp, ← he.exp, e1, ← e2, N79_1Fogeo.exp_deck]
    have hne : s ≠ s' := fun h3 => by
      have h4 : e.tipLog s = deck 1 (e.tipLog s') := e1.trans e2.symm
      rw [h3] at h4
      have h5 := congrArg Complex.im h4
      simp [deck, fullTurn] at h5
    have hs1 : s < 1 := lt_of_le_of_ne hs fun h3 => hne (h3.trans (h1 s' (by rw [← hη, h3])).symm)
    have hs1' : s' < 1 := lt_of_le_of_ne hs' fun h3 => hne ((h1 s (by rw [hη, h3])).trans h3.symm)
    set f := deck m ∘ e.tipLog with hf
    set g := deck (m + 1) ∘ e.tipLog with hg
    have hfp : ProperLine f := h.da m
    have hgp : ProperLine g := h.da (m + 1)
    have hfs : f s = b r := by rw [← hm, ← e1]; rfl
    have hgs : g s' = b r := by rw [← hm, ← e2]; show deck (m + 1) _ = _; rw [deck_deck']
    obtain ⟨U₁, hU₁, u1⟩ := near_time hfp hs1
    obtain ⟨U₂, hU₂, u2⟩ := near_time hgp hs1'
    rw [hfs] at hU₁
    rw [hgs] at hU₂
    -- a small half disc at the prime end
    set θ := cov e F b r with hθ
    have hθ0 : θ.im = 0 := by
      have h3 := congrArg norm hE
      rw [norm_exp_I, norm_cis', Real.exp_eq_one_iff, neg_eq_zero] at h3
      exact h3
    have hc := Psi_cont he.gen hv
    rw [ContinuousWithinAt, hP] at hc
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hc (inter_mem (inter_mem hU₁ hU₂) (ball_mem_nhds _ (half_pos one_pos))))
    set C := ball θ ε ∩ H with hC
    have hCsub : ∀ y ∈ C, (Psi e 1 y ∈ U₁ ∧ Psi e 1 y ∈ U₂) ∧ dist (Psi e 1 y) (b r) < 1 / 2 := fun y hy =>
      hsub ⟨hy.1, (show 0 < y.im from hy.2).le⟩
    have hCc : IsPreconnected (Psi e 1 '' C) :=
      ((convex_ball θ ε).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _ ((Psi_diff he.gen 1).continuousOn.mono inter_subset_right)
    have hoff : ∀ j : ℤ, ∀ t ≤ (1 : ℝ), ∀ y ∈ C, deck j (e.tipLog t) ≠ Psi e 1 y := fun j t ht y hy h3 =>
      not_trace (h3 ▸ mem_Dm he.gen hy.2 : deck j (e.tipLog t) ∈ Dm e) (on_trace he ht rfl)
    have hCf : Psi e 1 '' C ⊆ (range f)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩ ⟨t, ht⟩
      exact hoff m t (u1 t (ht ▸ (hCsub y hy).1.1)) y hy ht
    have hCg : Psi e 1 '' C ⊆ (range g)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩ ⟨t, ht⟩
      exact hoff (m + 1) t (u2 t (ht ▸ (hCsub y hy).1.2)) y hy ht
    -- free times
    have hfree : ∀ α β : ℝ, α < β → α ∈ After e b → ∃ q ∈ Ioo α β, cov e F b q ∈ H ∧ b q ∉ range e.tipLog ∧ b q ∉ range (deck 1 ∘ e.tipLog) ∧
        b q ∉ range f ∧ b q ∉ range g := fun α β hαβ hα => by
      obtain ⟨q, hq, hfr⟩ := h.free_dense hαβ
      have hqa : q ∈ After e b := fun r' hr' => hα r' (hq.1.le.trans hr')
      refine ⟨q, hq, free_in he h hF hqa hfr, ?_, hfr.1 1, hfr.1 m, hfr.1 (m + 1)⟩
      have h3 := hfr.1 0
      rwa [show deck 0 ∘ e.tipLog = e.tipLog from funext fun t => deck0 _] at h3
    -- the point at the start
    obtain ⟨q₁, hq₁, p1, p2⟩ : ∃ q ∈ Psi e 1 '' C, q ∈ upSet f ∧ q ∈ downSet g := by
      have h3 : Tendsto (fun s => cexp (I * cov e F b s) / cexp (I * θ)) (𝓝[>] x) (𝓝 1) := by
        have h4 := hst.div_const (cexp (I * θ))
        rwa [← hE, div_self (Complex.exp_ne_zero _)] at h4
      have h4 : Tendsto (fun s => Complex.log (cexp (I * cov e F b s) / cexp (I * θ))) (𝓝[>] x) (𝓝 0) := by
        have h5 := (continuousAt_clog (x := 1) (by simp)).tendsto.comp h3
        rwa [Complex.log_one] at h5
      have h6 : ∀ᶠ s in 𝓝[>] x, ‖Complex.log (cexp (I * cov e F b s) / cexp (I * θ))‖ < ε ∧ dist (b s) (b x) < 1 / 2 :=
        ((h4.norm.eventually (gt_mem_nhds (by rwa [norm_zero])))).and (hbx.eventually (ball_mem_nhds _ (half_pos one_pos)))
      obtain ⟨β, hβ, h7⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h6
      have hβ : x < β := hβ
      obtain ⟨q, hq, q1, q2, q3, -, -⟩ := hfree ((x + β) / 2) β (by linarith) fun r' hr' => hxa r' (by linarith [show (x + β) / 2 ≤ r' from hr'])
      obtain ⟨g1, g2⟩ := h7 ⟨by linarith [hq.1], hq.2⟩
      have hqa : q ∈ After e b := fun r' hr' => hxa r' (by linarith [hq.1, show q ≤ r' from hr'])
      set l := Complex.log (cexp (I * cov e F b q) / cexp (I * θ)) with hl
      set y := θ - I * l with hy
      have hye : cexp (I * y) = cexp (I * cov e F b q) := by
        have h8 : I * y = I * θ + l := by rw [hy, mul_sub, ← mul_assoc, I_mul_I]; ring
        rw [h8, Complex.exp_add, hl, Complex.exp_log (div_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)),
          mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
      have hyH : y ∈ H := by
        have h8 := congrArg norm hye
        rw [norm_exp_I, norm_exp_I, Real.exp_eq_exp, neg_inj] at h8
        show 0 < y.im
        rw [h8]; exact q1
      have hyC : y ∈ C := ⟨by rw [mem_ball, dist_eq_norm, hy, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, one_mul]; exact g1, hyH⟩
      have h9 : Psi e 1 y = deck m (b q) := by
        refine same_sheet ?_ ?_
        · have a1 := inv_exp he.gen (vis_of_pos he.gen 1 hyH)
          have a2 := inv_exp he.gen (cov_spec he h hF hqa).1
          rw [hye, a2, (cov_spec he h hF hqa).2] at a1
          rw [N79_1Fogeo.exp_deck]; exact (OnePoint.coe_injective a1).symm
        · have a1 := (hCsub y hyC).2
          have a2 : dist (deck m (b q)) (b r) < 1 / 2 := by
            rw [← hm]; unfold deck; rw [dist_add_right]; exact g2
          rw [← dist_eq_norm]
          have := dist_triangle_right (Psi e 1 y) (deck m (b q)) (b r)
          linarith
      refine ⟨_, ⟨y, hyC, rfl⟩, ?_, ?_⟩ <;> rw [h9]
      · refine up_deck h.la m ?_
        by_contra h10
        exact q2 (mem_range_of_notMem h.la h10 (h.lo.up h.lb q))
      · have h10 : b q ∈ downSet (deck 1 ∘ e.tipLog) := by
          by_contra h10
          exact q3 (mem_range_of_notMem (h.da 1) (h.hi.down h.lb q) h10)
        have h11 := down_deck (h.da 1) m h10
        rwa [show deck m ∘ (deck 1 ∘ e.tipLog) = g from funext fun t => by show deck m (deck 1 _) = deck (m + 1) _; rw [deck_deck']] at h11
    -- the point of the other visit
    obtain ⟨q₂, hq₂, hq₂'⟩ : ∃ q, b q ∈ Psi e 1 '' C ∧ b q ∉ range f ∧ b q ∉ range g := by
      have h3 := (cov_cont he h hF hr (r + 1)) r ⟨le_rfl, by linarith⟩
      obtain ⟨δ, hδ, h4⟩ := Metric.mem_nhdsWithin_iff.1 (h3 (ball_mem_nhds _ hε))
      obtain ⟨q, hq, q1, -, -, q4, q5⟩ := hfree r (r + min δ 1) (by linarith [lt_min hδ one_pos]) hr
      have hqa : q ∈ After e b := fun r' hr' => hr r' (hq.1.le.trans hr')
      have h5 : cov e F b q ∈ ball θ ε := h4 ⟨by
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2, min_le_left δ 1], hq.1.le, by linarith [hq.2, min_le_right δ 1]⟩
      exact ⟨q, ⟨_, ⟨h5, q1⟩, (cov_spec he h hF hqa).2⟩, q4, q5⟩
    obtain ⟨fU, fD, fd, fc, -⟩ := hfp.sides'
    obtain ⟨gU, gD, gd, gc, -⟩ := hgp.sides'
    rcases lt_or_gt_of_ne hm0 with h3 | h3
    · have h4 : b q₂ ∈ upSet g := by
        by_contra h5
        exact hq₂'.2 (mem_range_of_notMem hgp h5 ((h.a_below (j := m + 1) (by omega)).up h.lb q₂))
      have h5 : Psi e 1 '' C ⊆ downSet g := hCc.subset_right_of_subset_union gU gD gd (by rw [gc]; exact hCg) ⟨_, hq₁, p2⟩
      exact Set.disjoint_left.1 gd h4 (h5 hq₂)
    · have h4 : b q₂ ∈ downSet f := by
        by_contra h5
        exact hq₂'.1 (mem_range_of_notMem hfp ((h.a_above (j := m) (by omega)).down h.lb q₂) h5)
      have h5 : Psi e 1 '' C ⊆ upSet f := hCc.subset_left_of_subset_union fU fD fd (by rw [fc]; exact hCf) ⟨_, hq₁, p1⟩
      exact Set.disjoint_left.1 fd (h5 hq₂) h4
  · have hL : ∀ᶠ s in (atBot : Filter ℝ), s ∈ After e b := Eventually.of_forall fun s r' _ => hno r'
    have h2 : Tendsto (fun s => cexp (b s)) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (Real.tendsto_exp_atBot.comp h.lb.lo).congr fun s => ?_
      simp only [Function.comp]; rw [Complex.norm_exp]
    exact hb0 (key hL h2 (start_lim he h hF hX hL (Or.inl h2))).symm

end IGBlueprint.Lib.N79_1Fsh
