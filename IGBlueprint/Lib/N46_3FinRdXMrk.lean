import IGBlueprint.Lib.N46_3FinGeo
import IGBlueprint.Lib.N46_3FinTst

/-!
# Node 46.3, `ReadStep`: one turn of the circle sees one copy of the past

**`in_copy`**: at every time, between the mark `v` and `v + 2 pi` the boundary values of the logarithmic chart are finite and are in the past itself, not
in a translate of it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_3Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (mem_range_of_notMem range_notMem_sides)
open IGBlueprint.Lib.N45_1Fin (Chart chart lift impression_eq points_region exp_cl cis_eq fin_cl impression_cont st st_near lift_st drives_pre pt_mem_cl)

variable {A B : Passage} {l : Lens} {c : Curve} {d : InwardLift} {θ : ℝ → ℝ} {w v : ℝ → ℝ}

theorem ft_pos : 0 < fullTurn := by unfold fullTurn; positivity

theorem dk0 (z : ℂ) : deck 0 z = z := by simp [deck]

theorem prefix0 (s : ℝ) : d.prefixCopy s 0 = d.L '' Iic (d.phys s) := by
  unfold InwardLift.prefixCopy
  rw [show (deck 0 : ℂ → ℂ) = id from funext dk0, image_id]

/-- Translates of the closed strip are disjoint if the walls do not touch. -/
theorem no_touch (V : Lft A B l c d θ) (h : range B.pos ∩ range (deck 1 ∘ A.pos) = ∅) {n : ℤ} (hn : 1 ≤ n) {z : ℂ} (h1 : z ∈ Cs A B) (h2 : deck n z ∈ Cs A B) :
    False := by
  have H := V.ful.str
  have hA := N29_2.properLine_deck H.la 1
  have hda : N29_5Fin.Below A.pos (deck 1 ∘ A.pos) := H.h1.trans H.h2
  have h3 := N29_5Fin.below_deck H.la hda hn
  have h4 : deck n z ∉ downSet (deck 1 ∘ A.pos) := fun h5 => by
    have h6 := (N29_5Fin.side_deck H.la 0 n z).2
    rw [zero_add, N29_5Fin.deck_zero_comp] at h6
    exact h1.1 (h6.1 (h3.1 h5))
  have h5 : deck n z ∈ range B.pos := mem_range_of_notMem H.lc h2.2 fun h6 => h4 (H.h2.1 h6)
  have h6 : deck n z ∈ range (deck 1 ∘ A.pos) := by
    refine mem_range_of_notMem hA (fun h7 => ?_) h4
    obtain ⟨u, hu⟩ := h5
    rw [← hu] at h7
    exact (range_notMem_sides H.lc u).1 (H.h2.2 h7)
  have h7 : deck n z ∈ range B.pos ∩ range (deck 1 ∘ A.pos) := ⟨h5, h6⟩
  rw [h] at h7; exact h7

/-- A finite boundary value of the chart is on the past. -/
theorem bd_past (V : Lft A B l c d θ) (hc : d.clock) (s x : ℝ) (hp : d.f s (cpt x) ≠ pole) :
    pt (Complex.exp (d.impression s x)) = d.f s (cpt x) ∧ Complex.exp (d.impression s x) ∉ d.regionAt s ∧
      Complex.exp (d.impression s x) ∈ closure (d.regionAt s) ∧ Complex.exp (d.impression s x) ∈ d.X '' Iic (d.phys s) := by
  have hC := chart hc s
  have e : pt (Complex.exp (d.impression s x)) = d.f s (cpt x) := by
    rw [impression_eq]
    have := hC.lift_exp (z := (x : ℂ)) (by simp) (by rw [cis_eq]; exact hp)
    rwa [cis_eq] at this
  have hreg := points_region V.run.valid s
  have h1 : Complex.exp (d.impression s x) ∉ d.regionAt s := fun h => by
    rw [← hreg] at h
    exact hC.out (z := cis x) (by unfold cis; exact Complex.norm_exp_ofReal_mul_I x) e.symm h
  have hcl : pt (Complex.exp (d.impression s x)) ∈ closure (onSphere (win (d.regionAt s))) := by
    rw [e]
    have h2 : cpt x ∈ closure disc := by
      have := exp_cl (z := (x : ℂ)) (by simp)
      rw [cis_eq] at this; exact pt_mem_cl this
    exact ((hC.cont _ h2).mono subset_closure).mem_closure h2 hC.ext.1.2.2.1.mapsTo
  have h2 : Complex.exp (d.impression s x) ∈ closure (d.regionAt s) := by
    have h3 : onSphere (win (d.regionAt s)) = (OnePoint.some : ℂ → Sph) '' d.regionAt s := by
      show pt '' points _ = _; rw [hreg]; rfl
    rw [h3] at hcl
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
    exact hcl
  refine ⟨e, h1, h2, ?_⟩
  by_contra hn
  have ho := V.run.past_open (d.phys s)
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho _ hn
  obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.1 h2 ε hε
  have h3 : ball (Complex.exp (d.impression s x)) ε ⊆ d.regionAt s := by
    unfold InwardLift.regionAt InwardLift.dom at hu ⊢
    rw [connectedComponentIn_eq hu]
    exact (convex_ball _ _).isPreconnected.subset_connectedComponentIn (by rwa [mem_ball, dist_comm]) hb
  exact h1 (h3 (mem_ball_self hε))

theorem imp_contOn (hc : d.clock) {s : ℝ} {J : Set ℝ} (hJ : ∀ x ∈ J, d.f s (cpt x) ≠ pole) : ContinuousOn (d.impression s) J := by
  rw [show d.impression s = fun x : ℝ => lift (d.f s) s (x : ℂ) from funext fun x => impression_eq d s x]
  exact (chart hc s).lift_cont.comp Complex.continuous_ofReal.continuousOn fun x hx => ⟨by simp, by rw [cis_eq]; exact hJ x hx⟩

/-- A point which is on every later past is on the past. -/
theorem past_inf (hd : d.valid) (hc : d.clock) {z : ℂ} {s : ℝ} (h : ∀ s' > s, z ∈ d.L '' Iic (d.phys s')) : z ∈ d.L '' Iic (d.phys s) := by
  obtain ⟨N, hN, a, ha⟩ := copy_near hd z
  set S : Set ℝ := {r | d.L r = z} with hS
  have hSc : IsClosed S := isClosed_eq hd.2.2.2.1 continuous_const
  have hSb : BddBelow S := ⟨a, fun r hr => ha 0 r (by rw [dk0, show d.L r = z from hr]; exact mem_of_mem_nhds hN)⟩
  have hSn : S.Nonempty := by obtain ⟨r, -, e⟩ := h (s + 1) (by linarith); exact ⟨r, e⟩
  refine ⟨sInf S, ?_, hSc.csInf_mem hSn hSb⟩
  have h1 : ∀ s' > s, sInf S ≤ d.phys s' := fun s' hs' => by
    obtain ⟨r, hr, e⟩ := h s' hs'
    exact (csInf_le hSb e).trans hr
  have h2 : Tendsto d.phys (𝓝[>] s) (𝓝 (d.phys s)) := ((N45_1Fin.phys_cont hc).tendsto s).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono h1)

/-- **One turn of the circle.** -/
theorem in_copy (V : Lft A B l c d θ) (hO : Oc B.pos (deck 1 ∘ A.pos)) (hw : d.drives w) (hv : d.separator w v) (s : ℝ) :
    w s - v s ∈ Icc 0 fullTurn ∧ ∀ x ∈ Ioo (v s) (v s + fullTurn), d.f s (cpt x) ≠ pole ∧ d.impression s x ∈ d.L '' Iic (d.phys s) := by
  have hc := hw.1
  have hd : d.valid := V.run.valid
  have hft := ft_pos
  obtain ⟨⟨-, hvc, hode⟩, -, hcase⟩ := hv
  have hvc' : Continuous v := continuousOn_univ.1 hvc
  refine ⟨(hode s (mem_univ _)).1, ?_⟩
  rcases hcase with ⟨ho, h1⟩ | ⟨⟨hb, hden⟩, h1⟩
  · -- no contacts
    have hno : range B.pos ∩ range (deck 1 ∘ A.pos) = ∅ := by
      rcases hO with h | h
      · exact h
      · exact absurd (V.bdd_of h.2 (d.phys s)) (ho s)
    obtain ⟨h2, h3⟩ := h1 s
    have hfin : ∀ x ∈ Ioo (v s) (v s + fullTurn), d.f s (cpt x) ≠ pole := fun x hx e => by
      have h4 : cpt x ∈ accesses (d.f s) pole := ⟨⟨cis x, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I x), rfl⟩, e⟩
      rw [h2] at h4
      have h5 : cis x = cis (v s) := OnePoint.coe_injective h4
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
      have h6 := congrArg Complex.im hn
      simp [Complex.mul_im] at h6
      have h7 : x = v s + n * fullTurn := by unfold fullTurn; linarith
      have h8 : (0 : ℝ) < n := by have := hx.1; by_contra h; nlinarith [not_lt.1 h]
      have h9 : (n : ℝ) < 1 := by have := hx.2; by_contra h; nlinarith [not_lt.1 h]
      have a1 : (0 : ℤ) < n := by exact_mod_cast h8
      have a2 : n < (1 : ℤ) := by exact_mod_cast h9
      omega
    refine fun x hx => ⟨hfin x hx, ?_⟩
    have hcov : ∀ x ∈ Ioo (v s) (v s + fullTurn), ∃ j, d.impression s x ∈ d.prefixCopy s j := fun x hx => by
      obtain ⟨-, -, -, r, hr, e⟩ := bd_past V hc s x (hfin x hx)
      rw [← V.run.exp] at e
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e.symm
      exact ⟨n, _, ⟨r, hr, rfl⟩, by rw [hn]; unfold deck fullTurn; push_cast; ring⟩
    have hdis : ∀ i j : ℤ, i ≠ j → ∀ z, z ∈ d.prefixCopy s i → z ∉ d.prefixCopy s j := by
      have key : ∀ i j : ℤ, i < j → ∀ z, z ∈ d.prefixCopy s i → z ∉ d.prefixCopy s j := by
        rintro i j hij _ ⟨_, ⟨r, -, rfl⟩, rfl⟩ ⟨_, ⟨r', -, rfl⟩, e⟩
        have e1 : deck (j - i) (d.L r') = d.L r := by
          have := congrArg (deck (-i)) e
          simp only [deck] at this ⊢; push_cast at this ⊢
          linear_combination this
        exact no_touch V hno (n := j - i) (by omega) (V.mem r') (by rw [e1]; exact V.mem r)
      intro i j hij z h1 h2
      rcases lt_or_gt_of_ne hij with h | h
      · exact key i j h z h1 h2
      · exact key j i h z h2 h1
    have hpre : IsPreconnected (d.impression s '' Ioo (v s) (v s + fullTurn)) := isPreconnected_Ioo.image _ (imp_contOn hc hfin)
    have h4 := isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _ (copy_closed hd s 0) (copies_closed hd s 0) (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨j, hj⟩ := hcov y hy
      by_cases h : j = 0
      · exact .inl (h ▸ hj)
      · exact .inr (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩)) (by
      refine eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨⟨j, hj⟩, hz3⟩ := mem_iUnion.1 hz.2.2
      exact hdis j 0 hj z hz3 hz.2.1)
    rw [← prefix0]
    rcases h4 with h4 | h4
    · exact h4 ⟨x, hx, rfl⟩
    · exfalso
      have hwm : w s ∈ Ioo (v s) (v s + fullTurn) := ⟨by linarith [h3.1], by linarith [h3.2]⟩
      obtain ⟨⟨j, hj⟩, h5⟩ := mem_iUnion.1 (h4 ⟨w s, hwm, rfl⟩)
      refine hdis j 0 hj _ h5 ?_
      rw [prefix0, (hw.2.2 s).2.1]
      exact ⟨d.phys s, mem_Iic.2 le_rfl, rfl⟩
  · -- the test at a dense set of times
    have hfin : ∀ x, d.f s (cpt x) ≠ pole := fun x => by
      have := fin_cl hd hc hb s (exp_cl (z := (x : ℂ)) (by simp)); rwa [cis_eq] at this
    refine fun x hx => ⟨hfin x, past_inf hd hc fun s₁ hs₁ => ?_⟩
    have hp := drives_pre hw
    rw [← prefix0]
    refine (copy_closed hd s₁ 0).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    -- the lift is continuous at `x`
    have hl := (chart hc s).lift_cont (x : ℂ) ⟨by simp, by rw [cis_eq]; exact hfin x⟩
    obtain ⟨η, hη, h2⟩ := Metric.continuousWithinAt_iff.1 hl ε hε
    obtain ⟨δ, hδ, h3⟩ := st_near hp s (half_pos hη)
    have h4 : ∀ᶠ t in 𝓝 s, x ∈ Ioo (v t) (v t + fullTurn) :=
      (hvc'.continuousAt.eventually_lt continuousAt_const hx.1).and (continuousAt_const.eventually_lt (hvc'.add continuous_const).continuousAt hx.2)
    obtain ⟨δ', hδ', h5⟩ := Metric.eventually_nhds_iff.1 h4
    obtain ⟨t, ⟨x₀, ht⟩, ht1, ht2⟩ := hden.exists_between (show s < min s₁ (s + min δ δ') from lt_min hs₁ (by linarith [lt_min hδ hδ']))
    have ht3 : t < s + min δ δ' := ht2.trans_le (min_le_right _ _)
    have ht4 : |t - s| < min δ δ' := by rw [abs_of_pos (by linarith)]; linarith
    have hx' := h5 (show dist t s < δ' from ht4.trans_le (min_le_right _ _))
    rw [h1 t x₀ ht] at hx'
    have h6 : d.impression t x ∈ d.prefixCopy t 0 := (ht.2 0).1 ⟨by simpa using hx'.1.le, by simpa using hx'.2.le⟩
    have h7 : d.impression t x ∈ d.prefixCopy s₁ 0 := by
      rw [prefix0] at h6 ⊢
      exact image_mono (Iic_subset_Iic.2 ((N45_1Fin.phys_mono hc).monotone (ht2.trans_le (min_le_left _ _)).le)) h6
    refine ⟨_, h7, ?_⟩
    have h8 : d.impression t x = lift (d.f s) s (st w s t x) := by rw [impression_eq, lift_st hp hd hc hb ht1.le (by simp)]
    have h9 : ‖st w s t x - x‖ ≤ η / 2 := (h3 s t ht1.le (by simpa using hδ) (ht4.trans_le (min_le_left _ _))).1 x (by simp)
    have h10 := h2 (x := st w s t x) ⟨N45_1Fin.st_im hp s t (by simp), fin_cl hd hc hb s (exp_cl (N45_1Fin.st_im hp s t (by simp)))⟩ (by rw [dist_eq_norm]; linarith)
    rw [dist_comm, h8, impression_eq]; exact h10

end IGBlueprint.Lib.N46_3Fin.RdX
