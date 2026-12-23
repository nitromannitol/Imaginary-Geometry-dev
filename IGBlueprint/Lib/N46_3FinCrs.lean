import IGBlueprint.Lib.N46_3FinRay

/-!
# Node 46.3: the copies of the past are in order along the boundary

`cross`: two disjoint proper paths, the first below the second at the left end and on a higher sheet at the right end, do not exist.
`Vd.cross_eq`: at a visit, if the boundary value at the height `x` is on the copy `k` of the past, the value at `y > x` is on the copy `j < k`,
then the two values are equal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet LineArg)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N45_1Fin (lift chart impression_eq fin_cl lift_inj)
open IGBlueprint.Lib.N46_3Fin.Ar (Pp arg_above arg_below arg_tail arg_conn)

namespace Ar

theorem Pp.low {f : ℝ → ℂ} (h : Pp f) (T : ℝ) : ∃ m, ∀ t ≥ T, m ≤ (f t).re := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 (h.hi.eventually (eventually_ge_atTop 0))
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := T) (b := B)).image (Complex.continuous_re.comp h.cont) |>.bddBelow
  refine ⟨min m 0, fun t ht => ?_⟩
  rcases le_total t B with h1 | h1
  · exact (min_le_left _ _).trans (hm ⟨t, ⟨ht, h1⟩, rfl⟩)
  · exact (min_le_right _ _).trans (hB t h1)

theorem Pp.upp {f : ℝ → ℂ} (h : Pp f) (T : ℝ) : ∃ m, ∀ t ≤ T, (f t).re ≤ m := by
  obtain ⟨B, hB⟩ := eventually_atBot.1 (h.lo.eventually (eventually_le_atBot 0))
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := B) (b := T)).image (Complex.continuous_re.comp h.cont) |>.bddAbove
  refine ⟨max m 0, fun t ht => ?_⟩
  rcases le_total B t with h1 | h1
  · exact (hm ⟨t, ⟨h1, ht⟩, rfl⟩).trans (le_max_left _ _)
  · exact (hB t h1).trans (le_max_right _ _)

end Ar

variable {a b : Passage} {l : Lens}

/-- **The left end.** -/
theorem left_arg {f g : ℝ → ℂ} (hf : Pp f) (hg : Pp g) {x y : ℝ} {c : ℂ} (hxy : x < y)
    (h1 : Tendsto (fun t : ℝ => f t - ((t : ℂ) + x * Complex.I)) atBot (𝓝 c))
    (h2 : Tendsto (fun t : ℝ => g t - ((t : ℂ) + y * Complex.I)) atBot (𝓝 c)) : ∃ z ∈ range g, LineArg f z 0 := by
  have hε : 0 < (y - x) / 3 := by linarith
  obtain ⟨T, hT⟩ := eventually_atBot.1 ((Metric.tendsto_nhds.1 h1 _ hε).and (Metric.tendsto_nhds.1 h2 _ hε))
  obtain ⟨m, hm⟩ := hf.low T
  obtain ⟨t, ht, htT⟩ := ((hg.lo.eventually (eventually_lt_atBot m)).and (eventually_le_atBot T)).exists
  refine ⟨g t, ⟨t, rfl⟩, arg_above hf fun r hr => ?_⟩
  have hrT : r ≤ T := by
    by_contra hn
    have := hm r (not_le.1 hn).le
    rw [hr] at this
    exact absurd ht (not_lt.2 this)
  have h3 := (Complex.abs_im_le_norm _).trans_lt (dist_eq_norm (_ : ℂ) c ▸ (hT r hrT).1)
  have h4 := (Complex.abs_im_le_norm _).trans_lt (dist_eq_norm (_ : ℂ) c ▸ (hT t htT).2)
  have h3 := (abs_lt.1 h3).2
  have h4 := (abs_lt.1 h4).1
  simp at h3 h4
  linarith

theorem deck_gap (H : N48_4Fin.Str a b) {j k : ℤ} (hjk : j < k) {u : ℂ} (hu : u ∈ a.gapRegion b) :
    deck j u ∈ downSet (deck k ∘ a.pos) := by
  have h1 : deck j u ∈ downSet (deck j ∘ b.pos) := (N50_2Fin.LastZ.deck_side H.lc j u).2.2 hu.2
  have h2 : deck j u ∈ downSet (deck (1 + j) ∘ a.pos) := by
    have h3 := (N29_5Fin.side_deck H.la 1 j u).2
    exact h3.2 (H.h2.1 hu.2)
  exact (N29_5Fin.below_deck H.la (H.h1.trans H.h2) (show 1 + j ≤ k by omega)).1 h2

/-- **The right end.** -/
theorem right_arg (F : Ful a b l) {f g : ℝ → ℂ} (hf : Pp f) (hg : Pp g) {j k : ℤ} (hjk : j < k) {σ σ' : ℝ → Sph} (hσ : Continuous σ)
    (h1 : ∀ t > 0, σ t ∈ half) (h2 : ∀ t > 0, σ' t ∈ half) (e1 : ∀ t > 0, f t = deck k (lpr l (σ t)))
    (e2 : ∀ t > 0, g t = deck j (lpr l (σ' t))) : ∃ z ∈ range g, LineArg f z (-1) := by
  obtain ⟨v, hv, ev⟩ := h1 1 one_pos
  have hv : 0 < v.im := hv
  let τ : ℝ → Sph := fun t => if t ≤ 1 then pt (v + ((1 - t : ℝ) : ℂ) * Complex.I) else σ t
  have hτ1 : ∀ t ≤ 1, τ t = pt (v + ((1 - t : ℝ) : ℂ) * Complex.I) := fun t ht => ite_eq_left ht
  have hτ2 : ∀ t, 1 ≤ t → τ t = σ t := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · rw [← h, hτ1 1 le_rfl, ← ev]; simp
    · exact ite_eq_right (not_le.2 h)
  have hτc : Continuous τ := by
    refine Continuous.if_le (OnePoint.continuous_coe.comp (by fun_prop)) hσ continuous_id continuous_const fun t ht => ?_
    rw [show t = 1 from ht, ← ev]; simp
  have hτh : ∀ t, τ t ∈ half := fun t => by
    rcases le_total t 1 with h | h
    · rw [hτ1 t h]
      refine ⟨_, ?_, rfl⟩
      show 0 < (v + ((1 - t : ℝ) : ℂ) * Complex.I).im
      simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]; linarith
    · rw [hτ2 t h]; exact h1 t (by linarith)
  let G : ℝ → ℂ := fun t => deck k (lpr l (τ t))
  have hre : ∀ (n : ℤ) z, (deck n z).re = z.re := fun n z => by unfold deck fullTurn; simp
  have hdc : ∀ n : ℤ, Continuous (deck n) := fun n => by unfold deck; fun_prop
  have hGf : ∀ t, 1 ≤ t → G t = f t := fun t ht => by rw [e1 t (by linarith)]; show deck k (lpr l (τ t)) = _; rw [hτ2 t ht]
  have hG : Pp G := by
    refine ⟨(hdc k).comp (F.lpr_cont.comp_continuous hτc fun t => half_Aa (hτh t)), ?_, ?_⟩
    · have h3 : Tendsto τ atBot (𝓝[Aa] pole) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => half_Aa (hτh t)⟩
        have h4 : Tendsto (fun t : ℝ => v + ((1 - t : ℝ) : ℂ) * Complex.I) atBot (cocompact ℂ) := by
          refine tendsto_norm_atTop_iff_cobounded.1 ?_ |>.mono_right Metric.cobounded_eq_cocompact.le
          have h5 : Tendsto (fun t : ℝ => v.im + (1 - t)) atBot atTop :=
            tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop)
          refine tendsto_atTop_mono (fun t => ?_) h5
          refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (Complex.abs_im_le_norm _))
          simp
        rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty] at h4
        exact (tendsto_comap_iff.1 h4).congr' (by filter_upwards [eventually_le_atBot 1] with t ht using (hτ1 t ht).symm)
      exact (F.re_bot.comp h3).congr fun t => (hre _ _).symm
    · exact hf.hi.congr' (by filter_upwards [eventually_ge_atTop 1] with t ht; show (f t).re = (G t).re; rw [hGf t ht])
  obtain ⟨m, hm⟩ := hf.upp 1
  obtain ⟨m', hm'⟩ := hG.upp 1
  obtain ⟨t, ht, ht0⟩ := ((hg.hi.eventually (eventually_gt_atTop (max m m'))).and (eventually_gt_atTop 0)).exists
  have ht : max m m' < (g t).re := ht
  refine ⟨g t, ⟨t, rfl⟩, arg_tail hf hGf (fun r hr => (hm' r hr).trans_lt ((le_max_right _ _).trans_lt ht))
    (fun r hr => (hm r hr).trans_lt ((le_max_left _ _).trans_lt ht)) hG.cont ?_⟩
  -- the point can go down
  have hW := N29_2.properLine_deck F.str.la k
  obtain ⟨-, -, hdis, -, -, hpc, -, -⟩ := hW.sides
  have hz : g t ∈ downSet (deck k ∘ a.pos) := by rw [e2 t ht0]; exact deck_gap F.str hjk (F.lpr_open (h2 t ht0))
  have hoff : downSet (deck k ∘ a.pos) ⊆ (range G)ᶜ := by
    rintro w hw ⟨r, rfl⟩
    exact disjoint_left.1 hdis ((N50_2Fin.LastZ.deck_side F.str.la k _).1.2 (F.lpr_open (hτh r)).1) hw
  obtain ⟨N, hN⟩ := N50_2Fin.LastZ.deck_low hW (g t)
  obtain ⟨A, B, hAB⟩ := hG.times |(g t).re|
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := A) (b := B)).image (Complex.continuous_im.comp hG.cont) |>.bddBelow
  obtain ⟨M, hM⟩ := exists_int_lt ((m - (g t).im) / (2 * π))
  have h5 : LineArg G (deck (min N M) (g t)) (-1) := by
    refine arg_below hG fun r hr => ?_
    rw [show (deck (min N M) (g t)).re = (g t).re from hre _ _] at hr
    have h6 : m ≤ (G r).im := hm ⟨r, hAB r (by rw [hr]), rfl⟩
    rw [N50_2Fin.LastZ.deck_im]
    have h7 := (lt_div_iff₀ Real.two_pi_pos).1 hM
    have h8 : ((min N M : ℤ) : ℝ) ≤ M := by exact_mod_cast min_le_right N M
    nlinarith [Real.two_pi_pos]
  exact arg_conn hG hpc hoff (hN _ (min_le_left _ _)) hz h5

/-- **No crossing.** -/
theorem cross (F : Ful a b l) {f g : ℝ → ℂ} (hf : Pp f) (hg : Pp g) (hd : Disjoint (range g) (range f)) {x y : ℝ} {c : ℂ} (hxy : x < y)
    (h1 : Tendsto (fun t : ℝ => f t - ((t : ℂ) + x * Complex.I)) atBot (𝓝 c))
    (h2 : Tendsto (fun t : ℝ => g t - ((t : ℂ) + y * Complex.I)) atBot (𝓝 c)) {j k : ℤ} (hjk : j < k) {σ σ' : ℝ → Sph} (hσ : Continuous σ)
    (h3 : ∀ t > 0, σ t ∈ half) (h4 : ∀ t > 0, σ' t ∈ half) (e1 : ∀ t > 0, f t = deck k (lpr l (σ t)))
    (e2 : ∀ t > 0, g t = deck j (lpr l (σ' t))) : False := by
  obtain ⟨z, hz, hz0⟩ := left_arg hf hg hxy h1 h2
  obtain ⟨w, hw, hw0⟩ := right_arg F hf hg hjk hσ h3 h4 e1 e2
  have := N29_1.lineArg_unique (arg_conn hf (isPreconnected_range hg.cont) (fun _ h => disjoint_left.1 hd h) hz hw hz0) hw0
  omega

/-! ### At a visit -/

theorem deck_re (n : ℤ) (z : ℂ) : (deck n z).re = z.re := by unfold deck fullTurn; simp

theorem exp_dk (n : ℤ) (z : ℂ) : Complex.exp (deck n z) = Complex.exp z := N36_2Fin.exp_deck' n z

namespace Vd

variable {c : Curve} {d : InwardLift} {θ : ℝ → ℝ} {s : ℝ} {y : ℂ} {P Q : Region} (V : Vd a b l c d θ s y P Q)
include V

theorem lin2_pp {x : ℝ} {k : ℤ} {σ : ℝ → Sph} (h1 : Continuous σ) (h2 : ∀ t, 0 ≤ t → σ t ∈ Aa) (h3 : Tendsto σ atTop (𝓝 (pt 0)))
    (e : d.impression s x = deck k (lpr l (σ 0))) : Pp (lin2 d l s x k σ) := by
  have hdc : Continuous (deck k) := by unfold deck; fun_prop
  refine ⟨?_, ?_, ?_⟩
  · refine continuous_if_le continuous_id continuous_const (V.ray_cont x) (hdc.comp_continuousOn (V.ful.lpr_cont.comp h1.continuousOn fun t ht => h2 t ht)) fun t ht => ?_
    rw [show t = 0 from ht, ← e, impression_eq]; simp
  · have h4 := (Complex.continuous_re.tendsto _).comp (V.ray_lim x)
    refine (Tendsto.add_atBot h4 tendsto_id).congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    simp only [Function.comp, lin2, ite_eq_left ht, id]; simp
  · have h4 : Tendsto σ atTop (𝓝[Aa] pt 0) := tendsto_nhdsWithin_iff.2 ⟨h3, by filter_upwards [eventually_ge_atTop 0] with t ht using h2 t ht⟩
    refine (V.ful.re_top.comp h4).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Function.comp, lin2, ite_eq_right (not_le.2 ht), deck_re]

theorem lin2_lim (x : ℝ) (k : ℤ) (σ : ℝ → Sph) :
    Tendsto (fun t : ℝ => lin2 d l s x k σ t - ((t : ℂ) + x * Complex.I)) atBot (𝓝 ((-s : ℝ) : ℂ)) := by
  refine (V.ray_lim x).congr' ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  simp only [lin2, ite_eq_left ht]

/-- A copy of the past does not meet a radius. -/
theorem ray_off {x t : ℝ} (ht : t < 0) {j : ℤ} {q : Sph} (hq : q ∈ closure P) (h0 : q ≠ pt 0) :
    lift (d.f s) s (x + ((-t : ℝ) : ℂ) * Complex.I) ≠ deck j (lpr l q) := fun e => by
  have h1 := V.ray_in (z := x + ((-t : ℝ) : ℂ) * Complex.I) (by simpa using ht)
  rw [e, exp_dk] at h1
  obtain ⟨-, r, hr, e1⟩ := V.cl_Aa hq h0
  have h2 : d.regionAt s ⊆ (d.X '' Iic (d.phys s))ᶜ := connectedComponentIn_subset _ _
  exact h2 h1 ⟨r, hr, by rw [V.run.X, e1]; rfl⟩

/-- **The copies are in order.** -/
theorem cross_eq {x x' : ℝ} (hx : x < x') {j k : ℤ} (hjk : j < k) (h1 : d.impression s x ∈ d.prefixCopy s k)
    (h2 : d.impression s x' ∈ d.prefixCopy s j) : d.impression s x = d.impression s x' := by
  by_contra hne
  obtain ⟨q, hq, hq0, e⟩ := V.mem_copy.1 h1
  obtain ⟨q', hq', hq0', e'⟩ := V.mem_copy.1 h2
  obtain ⟨σ, a1, a2, a3, a4⟩ := exists_inner V.vis.pj V.zero_cl hq hq0
  obtain ⟨σ', b1, b2, b3, b4⟩ := exists_inner V.vis.pj V.zero_cl hq' hq0'
  have hσ : ∀ t, 0 ≤ t → σ t ∈ closure P ∧ σ t ≠ pt 0 := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · rw [← h, a2]; exact ⟨hq, hq0⟩
    · exact ⟨subset_closure (a3 t h), fun h' => (half_Aa (V.vis.ph (a3 t h))).2 (.inl h')⟩
  have hσ' : ∀ t, 0 ≤ t → σ' t ∈ closure P ∧ σ' t ≠ pt 0 := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · rw [← h, b2]; exact ⟨hq', hq0'⟩
    · exact ⟨subset_closure (b3 t h), fun h' => (half_Aa (V.vis.ph (b3 t h))).2 (.inl h')⟩
  have hA : ∀ {q : Sph}, q ∈ closure P ∧ q ≠ pt 0 → q ∈ Aa := fun h => (V.cl_Aa h.1 h.2).1
  have c1 := V.lin2_pp (x := x) (k := k) a1 (fun t ht => hA (hσ t ht)) a4 (by rw [a2]; exact e)
  have c2 := V.lin2_pp (x := x') (k := j) b1 (fun t ht => hA (hσ' t ht)) b4 (by rw [b2]; exact e')
  have r0 : ∀ {u : ℝ} {n : ℤ} {ρ : ℝ → Sph}, d.impression s u = deck n (lpr l (ρ 0)) → ∀ t, 0 ≤ t → lin2 d l s u n ρ t = deck n (lpr l (ρ t)) :=
    fun h t ht => by
      rcases ht.eq_or_lt with h' | h'
      · subst h'; rw [← h, impression_eq]; simp [lin2]
      · simp only [lin2, ite_eq_right (not_le.2 h')]
  have r1 := r0 (ρ := σ) (by rw [a2]; exact e)
  have r2 := r0 (ρ := σ') (by rw [b2]; exact e')
  have l1 : ∀ {u : ℝ} {n : ℤ} {ρ : ℝ → Sph} {t : ℝ}, t < 0 → lin2 d l s u n ρ t = lift (d.f s) s (u + ((-t : ℝ) : ℂ) * Complex.I) :=
    fun h => by simp only [lin2, ite_eq_left h.le]
  refine cross V.ful c1 c2 ?_ hx (V.lin2_lim x k σ) (V.lin2_lim x' j σ') hjk a1 (fun t ht => V.vis.ph (a3 t ht)) (fun t ht => V.vis.ph (b3 t ht))
    (fun t ht => r1 t ht.le) (fun t ht => r2 t ht.le)
  rw [disjoint_left]
  rintro _ ⟨t', rfl⟩ ⟨t, E⟩
  rcases lt_or_ge t 0 with ht | ht <;> rcases lt_or_ge t' 0 with ht' | ht'
  · rw [l1 ht, l1 ht'] at E
    have h3 := congrArg Complex.re (lift_inj V.val V.clk V.bdd (by simpa using ht) (by simpa using ht'.le) E)
    simp at h3; exact hx.ne h3
  · rw [l1 ht, r2 t' ht'] at E
    exact V.ray_off ht (hσ' t' ht').1 (hσ' t' ht').2 E
  · rw [l1 ht', r1 t ht] at E
    exact V.ray_off ht' (hσ t ht).1 (hσ t ht).2 E.symm
  · rw [r1 t ht, r2 t' ht'] at E
    have h3 : Complex.exp (lpr l (σ t)) = Complex.exp (lpr l (σ' t')) := by rw [← exp_dk k, E, exp_dk]
    have h4 : lpr l (σ t) = lpr l (σ' t') := by
      rcases ht.eq_or_lt with h | h
      · rcases ht'.eq_or_lt with h' | h'
        · exfalso
          rw [← h, ← h', a2, b2, ← e, ← e'] at E
          exact hne E
        · exact (once_exp V.ful.str (V.ful.lpr_open (V.vis.ph (b3 t' h'))) (V.ful.lpr_mem (hA (hσ t ht))) h3.symm).symm
      · exact once_exp V.ful.str (V.ful.lpr_open (V.vis.ph (a3 t h))) (V.ful.lpr_mem (hA (hσ' t' ht'))) h3
    rw [h4] at E
    have h5 := congrArg Complex.im E
    rw [N50_2Fin.LastZ.deck_im, N50_2Fin.LastZ.deck_im] at h5
    have h6 : (k : ℝ) = j := by have := Real.two_pi_pos; nlinarith
    exact hjk.ne' (by exact_mod_cast h6)

end Vd

end IGBlueprint.Lib.N46_3Fin
