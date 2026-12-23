import IGBlueprint.Lib.N46_3FinCrs
import IGBlueprint.Lib.ArcNonconstancy

/-!
# Node 46.3: the test of the mark holds at a visit

`exists_mark`: a continuous function on the line whose values are on ordered closed copies has a mark. `Vd.test`: hence `d.test s (w s) v`
for some `v` at a visit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (lift chart impression_eq impression_turn impression_cont fin_cl exp_cl)

/-- **The mark of a function on ordered copies.** -/
theorem exists_mark {φ : ℝ → ℂ} {B : ℤ → Set ℂ} (hc : Continuous φ) (hB : ∀ j, IsClosed (B j)) (cov : ∀ x, ∃ j, φ x ∈ B j)
    (turn : ∀ (x : ℝ) (i n : ℤ), φ (x + fullTurn * n) ∈ B (i + n) ↔ φ x ∈ B i)
    (cr : ∀ (x y : ℝ) (j k : ℤ), x < y → j < k → φ x ∈ B k → φ y ∈ B j → φ x = φ y)
    (nc : ∀ a b : ℝ, a < b → ∃ x ∈ Ioo a b, ∃ y ∈ Ioo a b, x < y ∧ φ x ≠ φ y) {w : ℝ} (hw : φ w ∈ B 0) (hw' : ∀ i : ℤ, i ≠ 0 → φ w ∉ B i) :
    ∃ v, w - v ∈ Icc 0 fullTurn ∧ ∀ j : ℤ, MapsTo φ (Icc (v + fullTurn * j) (v + fullTurn * (j + 1))) (B j) ∧
      Icc (v + fullTurn * j) (v + fullTurn * (j + 1)) ⊆ closure {x ∈ Icc (v + fullTurn * j) (v + fullTurn * (j + 1)) | ∀ i : ℤ, i ≠ j → φ x ∉ B i} := by
  have hT : 0 < fullTurn := by unfold fullTurn; positivity
  let O : ℤ → Set ℝ := fun j => {x | φ x ∈ B j ∧ ∀ i, i ≠ j → φ x ∉ B i}
  have ot : ∀ (x : ℝ) (i n : ℤ), x ∈ O i → x + fullTurn * n ∈ O (i + n) := fun x i n h =>
    ⟨(turn x i n).2 h.1, fun k hk h' => h.2 (k - n) (by omega) ((turn x (k - n) n).1 (by rwa [sub_add_cancel]))⟩
  have oo : ∀ {x y : ℝ} {j k : ℤ}, j < k → x ∈ O j → y ∈ O k → x < y := fun {x y j k} hjk hx hy => by
    by_contra hn
    rcases (not_lt.1 hn).eq_or_lt with h | h
    · exact hx.2 k hjk.ne' (h ▸ hy.1)
    · exact hx.2 k hjk.ne' (cr y x j k h hjk hy.1 hx.1 ▸ hy.1)
  -- the points on one copy only are dense
  have den : ∀ a b : ℝ, a < b → ∃ x ∈ Ioo a b, ∃ j, x ∈ O j := by
    intro a b hab
    by_contra hn
    push Not at hn
    have two : ∀ x ∈ Ioo a b, ∃ j k, j < k ∧ φ x ∈ B j ∧ φ x ∈ B k := fun x hx => by
      obtain ⟨j, hj⟩ := cov x
      have h1 := hn x hx j
      have h2 : ∃ i, i ≠ j ∧ φ x ∈ B i := by
        by_contra h3
        push Not at h3
        exact h1 ⟨hj, h3⟩
      obtain ⟨i, hi, hi'⟩ := h2
      rcases lt_or_gt_of_ne hi with h | h
      · exact ⟨i, j, h, hi', hj⟩
      · exact ⟨j, i, h, hj, hi'⟩
    have up : ∀ {x y : ℝ} {k j' : ℤ}, x < y → φ x ≠ φ y → φ x ∈ B k → φ y ∈ B j' → k ≤ j' := fun {x y k j'} hxy hne hk hj' => by
      by_contra h
      exact hne (cr x y j' k hxy (not_le.1 h) hk hj')
    have key : ∀ (n : ℕ) (x y : ℝ) (j k j' k' : ℤ), x ∈ Ioo a b → y ∈ Ioo a b → x < y → j < k → j' < k' → φ x ∈ B j → φ x ∈ B k → φ y ∈ B j' →
        φ y ∈ B k' → k' - k ≤ n → φ x = φ y := by
      intro n
      induction n with
      | zero =>
        intro x y j k j' k' _ _ hxy _ h2 _ h4 h5 _ h7
        by_contra hne
        have := up hxy hne h4 h5
        push_cast at h7
        omega
      | succ n ih =>
        intro x y j k j' k' hx hy hxy h1 h2 h3 h4 h5 h6 h7
        by_contra hne
        have hd : 0 < dist (φ y) (φ x) := dist_pos.2 (Ne.symm hne)
        obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc hxy.le (f := fun t => dist (φ t) (φ x)) (by fun_prop)
          (show dist (φ y) (φ x) / 2 ∈ Icc _ _ from ⟨by show dist (φ x) (φ x) ≤ _; rw [dist_self]; linarith, by show _ ≤ dist (φ y) (φ x); linarith⟩)
        have hz' : dist (φ z) (φ x) = dist (φ y) (φ x) / 2 := hz'
        have n1 : φ x ≠ φ z := fun h => by rw [h, dist_self] at hz'; rw [h] at hd; linarith
        have n2 : φ z ≠ φ y := fun h => by rw [h] at hz'; linarith
        have hz1 : x < z := lt_of_le_of_ne hz.1 fun h => n1 (h ▸ rfl)
        have hz2 : z < y := lt_of_le_of_ne hz.2 fun h => n2 (h ▸ rfl)
        have hzI : z ∈ Ioo a b := ⟨hx.1.trans hz1, hz2.trans hy.2⟩
        obtain ⟨i, m, him, hi, hm⟩ := two z hzI
        have h8 := up hz2 n2 hm h5
        push_cast at h7
        exact n1 (ih x z j k i m hx hzI hz1 h1 him h3 h4 hi hm (by omega))
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := nc a b hab
    obtain ⟨j, k, h1, h2, h3⟩ := two x hx
    obtain ⟨j', k', h1', h2', h3'⟩ := two y hy
    exact hne (key (k' - k).toNat x y j k j' k' hx hy hxy h1 h1' h2 h3 h2' h3' (Int.self_le_toNat _))
  -- the mark
  have hw0 : w ∈ O 0 := ⟨hw, hw'⟩
  let S : Set ℝ := {x | ∃ j < 0, x ∈ O j}
  have hS1 : w - fullTurn ∈ S := ⟨-1, by norm_num, by have := ot w 0 (-1) hw0; simpa [sub_eq_add_neg] using this⟩
  have hSb : ∀ {k : ℤ} {y : ℝ}, 0 ≤ k → y ∈ O k → ∀ x ∈ S, x ≤ y := fun hk hy x ⟨j, hj, hx⟩ => (oo (hj.trans_le hk) hx hy).le
  have hbd : BddAbove S := ⟨w, hSb le_rfl hw0⟩
  refine ⟨sSup S, ⟨sub_nonneg.2 (csSup_le ⟨_, hS1⟩ (hSb le_rfl hw0)), by linarith [le_csSup hbd hS1]⟩, fun j => ?_⟩
  set v := sSup S with hv
  have hin : ∀ x ∈ Ioo (v + fullTurn * j) (v + fullTurn * (j + 1)), ∀ i, x ∈ O i → i = j := fun x hx i hi => by
    have h1 := ot x i (-j) hi
    have e1 : x + fullTurn * ((-j : ℤ) : ℝ) = x - fullTurn * j := by push_cast; ring
    rw [e1] at h1
    rcases lt_trichotomy i j with h | h | h
    · have := le_csSup hbd (show x - fullTurn * j ∈ S from ⟨_, by omega, h1⟩)
      rw [← hv] at this; linarith [hx.1]
    · exact h
    · have h2 := ot x i (-(j + 1)) hi
      have e2 : x + fullTurn * ((-(j + 1) : ℤ) : ℝ) = x - fullTurn * (j + 1) := by push_cast; ring
      rw [e2] at h2
      have := csSup_le ⟨_, hS1⟩ (hSb (by omega) h2)
      rw [← hv] at this; linarith [hx.2]
  have hcl : Icc (v + fullTurn * j) (v + fullTurn * (j + 1)) ⊆ closure (O j ∩ Icc (v + fullTurn * j) (v + fullTurn * (j + 1))) := by
    rw [← closure_Ioo (show v + fullTurn * j ≠ v + fullTurn * (j + 1) by intro h; linarith)]
    refine closure_minimal (fun x hx => ?_) isClosed_closure
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨u, hu, i, hi⟩ := den x (min (x + ε) (v + fullTurn * (j + 1))) (lt_min (by linarith) hx.2)
    have hu1 : u ∈ Ioo (v + fullTurn * j) (v + fullTurn * (j + 1)) := ⟨hx.1.trans hu.1, hu.2.trans_le (min_le_right _ _)⟩
    refine ⟨u, ⟨hin u hu1 i hi ▸ hi, subset_closure hu1⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 hu.1)]
    linarith [hu.2.trans_le (min_le_left _ _)]
  exact ⟨fun x hx => closure_minimal (fun u hu => hu.1.1) ((hB j).preimage hc) (hcl hx), hcl.trans (closure_mono fun u hu => ⟨hu.2, hu.1.2⟩)⟩

namespace Vd

variable {a b : Passage} {l : Lens} {c : Curve} {d : InwardLift} {θ : ℝ → ℝ} {s : ℝ} {y : ℂ} {P Q : Region} (V : Vd a b l c d θ s y P Q)
include V

theorem copy_closed (j : ℤ) : IsClosed (d.prefixCopy s j) := by
  have h1 : Tendsto (fun t => ‖d.L t‖) (cocompact ℝ) atTop := by
    have h3 : ∀ t, (d.L t).re = Real.log ‖d.X t‖ := fun t => by rw [← V.run.exp t, Complex.norm_exp, Real.log_exp]
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · have h4 : Tendsto (fun t => ‖d.X t‖) atBot atTop := by
        have h5 := V.run.X_bot
        have h6 : Tendsto d.X atBot (cocompact ℂ) := by
          rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]; exact tendsto_comap_iff.2 h5
        exact tendsto_norm_cocompact_atTop.comp h6
      refine tendsto_atTop_mono (fun t => (le_abs_self _).trans (Complex.abs_re_le_norm _)) ((Real.tendsto_log_atTop.comp h4).congr fun t => (h3 t).symm)
    · have h4 : Tendsto (fun t => ‖d.X t‖) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨by simpa using V.run.X_top.norm, Eventually.of_forall fun t => norm_ne_zero_iff.2 (V.run.X_ne t)⟩
      have h5 := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp h4)
      refine tendsto_atTop_mono (fun t => ?_) h5
      show -Real.log ‖d.X t‖ ≤ _
      rw [← h3]
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have h2 : IsProperMap d.L := isProperMap_iff_tendsto_cocompact.2 ⟨V.run.L, tendsto_norm_atTop_iff_cobounded.1 h1 |>.mono_right Metric.cobounded_eq_cocompact.le⟩
  have h3 := (Homeomorph.addRight ((fullTurn * j : ℂ) * Complex.I)).isClosedMap _ (h2.isClosedMap _ (isClosed_Iic (a := d.phys s)))
  exact h3

/-- The boundary values are on the copies. -/
theorem covered (x : ℝ) : ∃ j, d.impression s x ∈ d.prefixCopy s j := by
  have h1 : Complex.exp (d.impression s x) ∈ closure (d.regionAt s) := by
    refine mem_closure_of_tendsto (f := fun t : ℝ => Complex.exp (lift (d.f s) s (x + ((-t : ℝ) : ℂ) * Complex.I))) (b := 𝓝[<] 0) ?_
      (eventually_mem_nhdsWithin.mono fun t ht => V.ray_in (by simpa using ht))
    have h2 := ((V.ray_cont x) 0 (mem_Iic.2 le_rfl)).mono Iio_subset_Iic_self
    rw [ContinuousWithinAt, show (x : ℂ) + ((-(0:ℝ) : ℝ) : ℂ) * Complex.I = x by simp, ← impression_eq] at h2
    exact (Complex.continuous_exp.tendsto _).comp h2
  have h2 : Complex.exp (d.impression s x) ∈ d.X '' Iic (d.phys s) := by
    by_contra hn
    have ho := V.run.past_open (d.phys s)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho _ hn
    obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.1 h1 ε hε
    have h3 : ball (Complex.exp (d.impression s x)) ε ⊆ d.regionAt s := by
      unfold InwardLift.regionAt InwardLift.dom at hu ⊢
      rw [connectedComponentIn_eq hu]
      exact (convex_ball _ _).isPreconnected.subset_connectedComponentIn (by rwa [mem_ball, dist_comm]) hb
    exact V.bdy_out x (h3 (mem_ball_self hε))
  obtain ⟨r, hr, e⟩ := h2
  rw [← V.run.exp] at e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e.symm
  exact ⟨n, _, ⟨r, hr, rfl⟩, by rw [hn]; unfold deck fullTurn; push_cast; ring⟩

/-- **The test of the mark** holds at the visit. -/
theorem test {w : ℝ → ℝ} (hw : d.drives w) : ∃ v, d.test s (w s) v := by
  have hda : ∀ (m n : ℤ) (z : ℂ), deck m (deck n z) = deck (m + n) z := fun m n z => by unfold deck; push_cast; ring
  have h0 : d.impression s (w s) = lpr l (pt y) := by
    have h1 : c.run (θ (d.phys s)) = pt y := (V.vis.time.symm ▸ mem_singleton _ : θ (d.phys s) ∈ c.times (pt y)).2
    rw [(hw.2.2 s).2.1, ← h1]; exact V.L _
  have hy : pt y ∈ half := ⟨y, V.vis.inH, rfl⟩
  refine exists_mark (impression_cont V.val V.clk V.bdd s) V.copy_closed V.covered (fun x i n => ?_) (fun x y j k hxy hjk h1 h2 => V.cross_eq hxy hjk h1 h2)
    (fun a b hab => ?_) (w := w s) ⟨d.liftAt s, ⟨_, mem_Iic.2 le_rfl, rfl⟩, by rw [(hw.2.2 s).2.1]; unfold deck; simp⟩ fun i hi h => ?_
  · rw [impression_turn]
    constructor
    · rintro ⟨u, hu, e⟩
      refine ⟨u, hu, ?_⟩
      have := congrArg (deck (-n)) e
      rwa [hda, hda, show -n + (i + n) = i by ring, show -n + n = 0 by ring, show deck 0 (d.impression s x) = d.impression s x by unfold deck; simp] at this
    · rintro ⟨u, hu, e⟩
      exact ⟨u, hu, by rw [← e, hda, add_comm]⟩
  · by_contra hn
    push Not at hn
    have h1 : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, d.impression s x = d.impression s y := fun x hx y hy => by
      rcases lt_trichotomy x y with h | h | h
      · exact hn x hx y hy h
      · rw [h]
      · exact (hn y hy x hx h).symm
    have hE := (V.clk.2.2.2 s)
    refine ArcNonconstancy.not_const_on_arc (f := d.f s) (U := onSphere (win (d.regionAt s))) ⟨hE.1.1, hE.2⟩ hab
      (pt (Complex.exp (d.impression s ((a + b) / 2)))) fun t ht => ?_
    rw [← h1 t ht _ ⟨by linarith, by linarith⟩, impression_eq, (chart V.clk s).lift_exp (by simp) (fin_cl V.val V.clk V.bdd s (exp_cl (by simp))),
      N45_1Fin.cis_eq]
    rfl
  · obtain ⟨q, hq, hq0, e⟩ := V.mem_copy.1 h
    rw [h0] at e
    have h2 := once_exp V.ful.str (V.ful.lpr_open hy) (V.ful.lpr_mem (V.cl_Aa hq hq0).1) (by rw [e, exp_dk])
    rw [h2] at e
    have h5 := congrArg Complex.im e
    rw [N50_2Fin.LastZ.deck_im] at h5
    have h6 : (i : ℝ) = 0 := by have := Real.two_pi_pos; nlinarith
    exact hi (by exact_mod_cast h6)

end Vd

end IGBlueprint.Lib.N46_3Fin
