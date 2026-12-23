import IGBlueprint.Lib.N80_3FinCfdZer

/-!
# Node 80.3, the field in the collar: the difference of the means vanishes at the circle

`diff_zero`: off the marks by the values at the edge, at the marks because a bounded harmonic function does not see single boundary points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Cfd

open N77_4Cht (openStrip Equiv')
open Edg Clk Col

variable {I : AnnularCut} {e : PlaneRay} {A L : ℂ → ℂ} {p : PairParameters} {x : ℝ}

theorem cis_inj_int {a b : ℝ} (h : cis a = cis b) : ∃ k : ℤ, a = b + k * (2 * π) := N79_2.cis_eq_cis h

/-- Off the marks the point of the circle is not a mark of the word. -/
theorem off_marks (hI : I.marked) (hs : I.separated) (hm : 1 ≤ I.modulus) (a : Arm I e A L) (hx : x ∈ Ioo 0 fullTurn)
    (hf : readsForce I e x) {y : ℝ} (hy : ∀ j : ℤ, y ≠ I.driver + 2 * π * j ∧ y ≠ I.force + 2 * π * j) :
    ContinuousAt (refMean p I e x) (exp (-((bdry I.modulus A y : ℂ) * Complex.I))) := by
  have hinj := (a.uni.pre.strictMono hm).injective
  obtain ⟨n, hn⟩ := unit_int a
  have hg := force_gap hI hs hm a hx hf
  have e0 : exp (-((bdry I.modulus A y : ℂ) * Complex.I)) = cis (-bdry I.modulus A y) := by rw [cis]; congr 1; push_cast; ring
  rw [e0]
  refine N27_5.harmonic_continuousAt _ _ _ (norm_cis _).le (fun h => ?_) fun i h => ?_
  · obtain ⟨k, hk⟩ := cis_inj_int h
    have hk' : -bdry I.modulus A y = e.w I.time + k * (2 * π) := hk
    refine (hy (-n - k)).1 (hinj ?_)
    rw [show I.driver + 2 * π * ((-n - k : ℤ) : ℝ) = I.driver + ((-n - k : ℤ) : ℝ) * (2 * π) by ring, bdry_int a.uni hm]
    push_cast; linarith
  · obtain ⟨k, hk⟩ := cis_inj_int h
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hk' : -bdry I.modulus A y = (e.w I.time - x) + k * (2 * π) := by rw [hi] at hk; exact hk
    refine (hy (-n - k)).2 (hinj ?_)
    rw [show I.force + 2 * π * ((-n - k : ℤ) : ℝ) = I.force + ((-n - k : ℤ) : ℝ) * (2 * π) by ring, bdry_int a.uni hm]
    push_cast; linarith

theorem diff_zero (hp : p.good) (hI : I.marked) (hs : I.separated) (he : e.generated) (hst : I.stub = e.prefixTo I.time)
    (hm : 1 ≤ I.modulus) (hw : Wide I e) (a : Arm I e A L) (hx : x ∈ Ioo 0 fullTurn) (hf : readsForce I e x) :
    Zero fun z => diskMean p I e z - refMean p I e x z := by
  obtain ⟨F, hU, h1, -, h3, h4⟩ := exists_inverse a.uni hm one_le_wide (arm_covers hI he hst hw a)
  set D : ℂ → ℝ := fun z => diskMean p I e z - refMean p I e x z with hD
  intro ξ hξ
  obtain ⟨η, hη⟩ : ∃ η : ℝ, exp (-((η : ℂ) * Complex.I)) = ξ := by
    refine ⟨-ξ.arg, ?_⟩
    have := norm_mul_exp_arg_mul_I ξ
    rw [hξ, ofReal_one, one_mul] at this
    refine Eq.trans ?_ this; congr 1; push_cast; ring
  set v : ℂ → ℝ := fun w => D (exp (-(w + η * Complex.I))) with hv
  have hmem : ∀ w : ℂ, 0 < w.re → ‖w‖ < 1 / 2 → exp (-(w + η * Complex.I)) ∈ ring rad := fun w h5 h6 => by
    have h7 : (-(w + η * Complex.I)).re = -w.re := by simp
    have h8 := (le_abs_self _).trans (abs_re_le_norm w)
    have h9 := one_le_wide
    constructor
    · rw [norm_exp, h7, rad]; exact Real.exp_lt_exp.2 (by linarith)
    · rw [norm_exp, h7, Real.exp_lt_one_iff]; linarith
  set E : Set ℝ := (fun y => bdry I.modulus A y - η) '' ((range fun j : ℤ => I.driver + 2 * π * j) ∪ range fun j : ℤ => I.force + 2 * π * j)
  have hE : E.Countable := ((countable_range _).union (countable_range _)).image _
  have hlim : Tendsto v (𝓝[{w | 0 < w.re}] 0) (𝓝 0) := by
    refine N79_2.tendsto_zero_of_horizontal (r := 1 / 2) (by norm_num) (fun w hw' => ?_)
      (fun w h5 h6 => diff_bound hp hI he hst hm hw a hx le_rfl _ (hmem w h5 h6)) hE fun y hy _ => ?_
    · exact N4_1.harmonicAt_comp (f := fun w : ℂ => exp (-(w + η * Complex.I))) (diff_harm hI he hst hm hw a _ (hmem w hw'.1 hw'.2))
        ((by fun_prop : Differentiable ℂ fun w : ℂ => exp (-(w + η * Complex.I))).analyticAt w)
    · obtain ⟨y', hy'⟩ := bdry_surj a.uni hm (y + η)
      have hy2 : ∀ j : ℤ, y' ≠ I.driver + 2 * π * j ∧ y' ≠ I.force + 2 * π * j := fun j =>
        ⟨fun h => hy ⟨y', Or.inl ⟨j, h.symm⟩, by simp only [hy']; ring⟩, fun h => hy ⟨y', Or.inr ⟨j, h.symm⟩, by simp only [hy']; ring⟩⟩
      have t0 : Tendsto (fun t : ℝ => (t : ℂ) + y * Complex.I + η * Complex.I) (𝓝[>] 0)
          (𝓝[openStrip wide] ((bdry I.modulus A y' : ℂ) * Complex.I)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h5 := ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) + y * Complex.I + η * Complex.I).tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi 0))
          have h6 : ((0 : ℝ) : ℂ) + y * Complex.I + η * Complex.I = (bdry I.modulus A y' : ℂ) * Complex.I := by
            rw [hy']; push_cast; ring
          rwa [h6] at h5
        · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < wide by linarith [one_le_wide])] with t ht
          exact mem_strip.2 (by simpa using ht)
      have t1 := (strip_edge hp hI hs hm a hx hf hy2).comp ((h4 y').comp t0)
      have t2 : Tendsto (fun t : ℝ => refMean p I e x (exp (-((t : ℂ) + y * Complex.I + η * Complex.I)))) (𝓝[>] 0)
          (𝓝 (refMean p I e x (exp (-((bdry I.modulus A y' : ℂ) * Complex.I))))) := by
        refine (off_marks hI hs hm a hx hf hy2).tendsto.comp ?_
        exact ((by fun_prop : Continuous fun ζ : ℂ => exp (-ζ)).tendsto _).comp (t0.mono_right nhdsWithin_le_nhds)
      have t3 := t1.sub t2
      have e3 : (refWord p.ρ (e.w I.time) x).harmonic p.q (refC p.q p.ρ) (exp (-((bdry I.modulus A y' : ℂ) * Complex.I))) -
          refMean p I e x (exp (-((bdry I.modulus A y' : ℂ) * Complex.I))) = 0 := sub_self _
      rw [e3] at t3
      refine t3.congr' ?_
      filter_upwards [t0 self_mem_nhdsWithin] with t ht
      obtain ⟨h9, h10⟩ := h1 _ ht
      show stripMean p I e (F _) - _ = diskMean p I e _ - _
      congr 1
      rw [← disk_read hI he hst hm a h9, armDisk, ← a.gq _ h9, h10]
  -- back to the disk
  have hξ0 : ξ ≠ 0 := norm_pos_iff.1 (by rw [hξ]; exact one_pos)
  have hc : ContinuousAt (fun z : ℂ => -log (z / ξ)) ξ := by
    have h5 : ContinuousAt (fun z : ℂ => z / ξ) ξ := by fun_prop
    exact (ContinuousAt.clog h5 (by rw [div_self hξ0]; exact one_mem_slitPlane)).neg
  have t : Tendsto (fun z : ℂ => -log (z / ξ)) (𝓝[ball 0 1] ξ) (𝓝[{w | 0 < w.re}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hc.tendsto
      rw [div_self hξ0, log_one, neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hξ0)] with z hz hz0
      show 0 < (-log (z / ξ)).re
      rw [neg_re, log_re, norm_div, hξ, div_one]
      linarith [Real.log_neg (norm_pos_iff.2 hz0) (mem_ball_zero_iff.1 hz)]
  refine (hlim.comp t).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hξ0)] with z hz0
  show D (exp (-(-log (z / ξ) + η * Complex.I))) = D z
  congr 1
  rw [show -(-log (z / ξ) + η * Complex.I) = log (z / ξ) + -(η * Complex.I) by ring, exp_add, exp_log (div_ne_zero hz0 hξ0), hη,
    div_mul_cancel₀ _ hξ0]

end IGBlueprint.Lib.N80_3Fin.Cfd
