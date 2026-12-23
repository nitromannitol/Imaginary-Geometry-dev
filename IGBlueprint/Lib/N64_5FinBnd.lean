import IGBlueprint.Lib.N64_5FinGlv
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.N24_5Ray
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.JoiningData

/-!
# Node 64.5: a band around a path

* `Weak.access`: from every boundary point there is an arc in the complement to the point `-i`.
* `bounds_of`: a band with a connected complement whose walks are on the path and which contains the path satisfies `BankPair.bounds`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem)
open IGBlueprint.Lib.N57_2Fin (rim_of of_rim band_closed fill_cover)

local notation "I" => unitInterval

variable {Z : BankPair} {X : Curve} {x : Sph}

/-- The two walks are locally connected: they are one closed curve. -/
theorem Weak.rim_loc (h : Weak Z) : LocallyConnectedSpace Z.rim := by
  let γ : ℝ → Sph := fun t => if t ≤ 1 / 2 then (Z .left).run (2 * t) else (Z .right).run (2 - 2 * t)
  have hγ : Continuous γ := by
    refine Continuous.if_le ((N17_2Window.continuous_run _).comp (by fun_prop)) ((N17_2Window.continuous_run _).comp (by fun_prop)) continuous_id
      continuous_const fun t ht => ?_
    rw [ht]
    norm_num
    exact (h.finish .right).symm
  have hr : range (fun t : I => γ t) = Z.rim := by
    ext z
    constructor
    · rintro ⟨⟨t, ht⟩, rfl⟩
      show γ t ∈ _
      by_cases h1 : t ≤ 1 / 2
      · rw [show γ t = _ from ite_eq_left h1]; exact Or.inl (run_mem _ ⟨by linarith [ht.1], by linarith⟩)
      · rw [show γ t = _ from ite_eq_right h1]; push Not at h1; exact Or.inr (run_mem _ ⟨by linarith [ht.2], by linarith⟩)
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨⟨t / 2, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        show γ (t / 2) = _
        rw [show γ (t / 2) = _ from ite_eq_left (by linarith [ht.2])]; congr 1; ring
      · rcases ht.2.eq_or_lt with h1 | h1
        · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
          show γ (1 / 2) = _
          rw [show γ (1 / 2) = _ from ite_eq_left le_rfl, h1]
          norm_num
          exact (h.finish .right).symm
        · refine ⟨⟨1 - t / 2, by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
          show γ (1 - t / 2) = _
          rw [show γ (1 - t / 2) = _ from ite_eq_right (by linarith)]; congr 1; ring
  rw [← hr]
  exact N23_1.locallyConnected_range_interval (hγ.comp continuous_subtype_val)

/-- **Access to the boundary from outside.** -/
theorem Weak.access (h : Weak Z) (hc : IsPreconnected Z.closedᶜ) (hs : north (-1) ∉ Z.closed) (hx : x ∈ Z.rim) :
    ∃ A : Curve, A.start = x ∧ A.finish = north (-1) ∧ Disjoint A.openTrace Z.closed := by
  have hne : Z.closed ≠ univ := fun e => hs (e ▸ mem_univ _)
  have hcl := band_closed Z
  have hfr := h.front hne
  have hrc : IsClosed Z.rim := (N9_8.isClosed_trace _).union (N9_8.isClosed_trace _)
  have hrconn : IsConnected Z.rim := by
    refine ⟨⟨_, Or.inl (run_mem _ mem0)⟩, ?_⟩
    exact IsPreconnected.union (Z .left).start (run_mem _ mem0) (h.start .right ▸ run_mem _ mem0) (conn_run _ _ _) (conn_run _ _ _)
  have hrn : Z.rim.Nontrivial := ⟨_, Or.inl (run_mem (Z .left) mem0), _, Or.inl (run_mem (Z .left) mem1), run_ne (h.simple .left) mem0 mem1 zero_ne_one⟩
  have hsr : north (-1) ∈ Z.rimᶜ := fun h1 => hs (Or.inr h1)
  have hcomp : IsComp Z.rimᶜ Z.closedᶜ := by
    refine ⟨north (-1), hsr, ?_⟩
    refine Subset.antisymm (hc.subset_connectedComponentIn hs fun z hz h1 => hz (Or.inr h1)) ?_
    refine N14_1.subset_of_frontier isPreconnected_connectedComponentIn hcl.isOpen_compl (fun z hz h1 => ?_) ⟨_, mem_connectedComponentIn hsr, hs⟩
    rw [frontier_compl, hfr] at h1
    exact connectedComponentIn_subset _ _ hz h1
  obtain ⟨f, hf⟩ := SphereRiemann.exists_extended hrc.isCompact hrconn hrn h.rim_loc hcomp
  have hxc : x ∈ closure Z.closedᶜ := by
    rw [← hfr, frontier_eq_closure_inter_closure] at hx; exact hx.2
  obtain ⟨z, hz, hfz⟩ := N24_5Ray.exists_access hf hxc fun h1 => h1 (Or.inr hx)
  have hz1 : ‖z‖ = 1 := by
    rw [show D = Metric.ball (0 : ℂ) 1 from rfl, frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz; exact hz
  obtain ⟨_, ⟨w, hw, rfl⟩, hfw⟩ := hf.1.2.2.1.surjOn hs
  have hw1 : ‖w‖ < 1 := by rwa [show D = Metric.ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff] at hw
  let L : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w
  have hLc : Continuous L := by fun_prop
  have hLn : ∀ t ∈ I, ‖L t‖ ≤ 1 - t + t * ‖w‖ := fun t ht => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hz1, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1, mul_one]
  have hLd : ∀ t ∈ I, 0 < t → pt (L t) ∈ disc := fun t ht h0 => by
    refine ⟨L t, ?_, rfl⟩
    rw [show D = Metric.ball (0 : ℂ) 1 from rfl, mem_ball_zero_iff]
    refine (hLn t ht).trans_lt ?_
    nlinarith
  have hLcd : ∀ t ∈ I, pt (L t) ∈ closure disc := fun t ht => by
    show _ ∈ closure (pt '' Metric.ball (0 : ℂ) 1)
    rw [N29_5Fin.closure_pt_image Metric.isBounded_ball, closure_ball _ one_ne_zero]
    refine ⟨L t, ?_, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine (hLn t ht).trans ?_
    nlinarith [ht.1]
  have hgc : ContinuousOn (fun t => f (pt (L t))) I := hf.2.comp (OnePoint.continuous_coe.comp hLc).continuousOn hLcd
  have h0 : f (pt (L 0)) = x := by
    have : L 0 = z := by simp [L]
    rw [this, hfz]
  have h1 : f (pt (L 1)) = north (-1) := by
    have : L 1 = w := by simp [L]
    rw [this, hfw]
  have hout : ∀ t ∈ I, 0 < t → f (pt (L t)) ∉ Z.closed := fun t ht h2 => hf.1.2.2.1.mapsTo (hLd t ht h2)
  have hzw : z ≠ w := fun e => by rw [← e, hz1] at hw1; exact lt_irrefl _ hw1
  have hinj : InjOn (fun t => f (pt (L t))) I := by
    intro s hs t ht e
    have key : ∀ s ∈ I, ∀ t ∈ I, f (pt (L s)) = f (pt (L t)) → s = 0 → t = 0 := fun s _ t ht e h2 => by
      subst h2
      by_contra h3
      exact hout t ht (ht.1.lt_of_ne (Ne.symm h3)) (e ▸ h0.symm ▸ Or.inr hx)
    by_cases h2 : s = 0
    · rw [h2, key s hs t ht e h2]
    by_cases h3 : t = 0
    · exact absurd (key t ht s hs e.symm h3) h2
    have h4 := hf.1.2.2.1.injOn (hLd s hs (hs.1.lt_of_ne (Ne.symm h2))) (hLd t ht (ht.1.lt_of_ne (Ne.symm h3))) e
    have h5 : L s = L t := OnePoint.coe_injective h4
    have h6 : ((s - t : ℝ) : ℂ) * (w - z) = 0 := by
      have : ((s - t : ℝ) : ℂ) * (w - z) = L s - L t := by simp only [L]; push_cast; ring
      rw [this, h5, sub_self]
    have h7 := (mul_eq_zero.1 h6).resolve_right (sub_ne_zero.2 hzw.symm)
    have h8 : s - t = 0 := by exact_mod_cast h7
    linarith
  have hsim := N11_3Fin.simple_ofFun hgc hinj
  obtain ⟨es, ef⟩ := N11_3Fin.ends_ofFun hgc
  refine ⟨_, es.trans h0, ef.trans h1, ?_⟩
  rw [disjoint_left]
  intro v hv
  obtain ⟨h2, h3, -⟩ := (trace_split hsim v).1 hv
  rw [N5_2.trace_ofFun hgc] at h2
  obtain ⟨t, ht, rfl⟩ := h2
  exact hout t ht (ht.1.lt_of_ne fun e => h3 (by rw [es, e]))

/-- **A band around a path.** -/
theorem bounds_of (h : Weak Z) (hc : IsPreconnected Z.closedᶜ) (hs : north (-1) ∉ Z.closed) (h1 : (Z .left).start = X.finish)
    (h2 : (Z .left).finish = X.start) (h3 : Z.rim ⊆ X.trace) (h4 : X.trace ⊆ Z.closed) : Z.bounds X := by
  have hne : Z.closed ≠ univ := fun e => hs (e ▸ mem_univ _)
  have hfr := h.front hne
  exact ⟨fun s => ⟨h.simple s, (h.start s).trans h1, (h.finish s).trans h2⟩, h3, fill_cover (band_closed Z) hc hs h4 (by rw [hfr]; exact h3), hfr,
    ⟨⟨_, hs⟩, hc⟩, fun x hx => h.access hc hs hx, h.order, h.thin, h.tiled, fun C hC B hB hne => h.apart hC hB hne⟩

end IGBlueprint.Lib.N64_5Fin
