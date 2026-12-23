import IGBlueprint.Lib.N72_0FinText
import IGBlueprint.Lib.N72_0FinShp
import IGBlueprint.Lib.N62_4OrderedSubarc
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N29_5FinPack
import IGBlueprint.Lib.N37_4FinPsC
import IGBlueprint.Lib.N11_3FinStp

/-!
# Node 72.0: from germs of sets to initial arcs

`clock_cont`: a line which starts at `-∞` is continuous in the clock `T + log t`. `germ_arc`: a bank whose germ at the target is the germ of a line begins with
an arc of this line; in the chart `packedLog` this is `packedTo`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_0Fin.Grm

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole pre_of_ordered)
open IGBlueprint.Lib.N57_2Fin (liftC Is wp wp_ne wp_inj wp_cont wp_zero wp_tendsto lift_end)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N29_5Fin (pk pk_injective continuous_pk tendsto_squeeze_atBot packed_eq abs_squeeze_lt pk_re)
open IGBlueprint.Lib.N72_0Fin.Loc (Lin)
open IGBlueprint.Lib.N22_1Fin (RayPath rayDecode)

variable {T : ℝ} {ℓ : ℝ → ℂ}

theorem clock_cont {g : ℝ → Sph} {a : Sph} (hg : ContinuousOn g (Iic T)) (h0 : Tendsto g atBot (𝓝 a)) :
    ContinuousOn (fun t : ℝ => if t ≤ 0 then a else g (T + Real.log t)) (Icc 0 1) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h
  · have h1 : Tendsto (fun t : ℝ => g (T + Real.log t)) (𝓝[>] 0) (𝓝 a) :=
      h0.comp (tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero)
    show Tendsto _ _ (𝓝 (if (0:ℝ) ≤ 0 then a else _))
    rw [ite_eq_left le_rfl]
    have h2 : Tendsto (fun t : ℝ => if t ≤ 0 then a else g (T + Real.log t)) (𝓝[>] 0) (𝓝 a) :=
      h1.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; rw [ite_eq_right (not_le.2 ht)])
    have h3 : Tendsto (fun t : ℝ => if t ≤ 0 then a else g (T + Real.log t)) (𝓝[≤] 0) (𝓝 a) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (ite_eq_left ht).symm)
    have h4 := h3.sup h2
    rw [nhdsLE_sup_nhdsGT] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  · have hev : (fun t : ℝ => if t ≤ 0 then a else g (T + Real.log t)) =ᶠ[𝓝[Icc 0 1] t] fun t => g (T + Real.log t) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with u hu; exact ite_eq_right (not_le.2 hu)
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hev (ite_eq_right (not_le.2 h))
    have h1 : ContinuousWithinAt (fun t => T + Real.log t) (Icc 0 1 ∩ Ioi 0) t := (continuousAt_const.add (Real.continuousAt_log h.ne')).continuousWithinAt
    have h2 : ContinuousWithinAt (fun t => g (T + Real.log t)) (Icc 0 1 ∩ Ioi 0) t :=
      (hg (T + Real.log t) (by simpa using Real.log_nonpos ht.1 ht.2)).comp (f := fun t => T + Real.log t) h1
        (fun u hu => by simpa using Real.log_nonpos hu.1.1 hu.1.2)
    exact h2.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)))

/-- The chart takes the cover coordinate to the packed plane. -/
theorem packed_wp {v : ℂ} (hv : v ≠ 0) : packedLog (wp (-Complex.I * v)) = packed v := by
  unfold packedLog
  rw [ite_eq_right (wp_ne _)]
  have h : wp (-Complex.I * v) = pt (-1 / (-Complex.I * v)) := by
    unfold wp; rw [N33_1Fin.exchange_pt (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hv)]; congr 1; rw [neg_div, one_div]
  rw [h]
  congr 1
  show -Complex.I / (-1 / (-Complex.I * v)) = v
  have := Complex.I_ne_zero
  field_simp
  linear_combination -Complex.I_sq

theorem packed_low {ι : Type} {l : Filter ι} {w : ι → ℂ} (h : Tendsto (fun i => (w i).re) l atBot) : Tendsto (fun i => packed (w i)) l (𝓝 (pt (-1))) := by
  have h1 : Tendsto (fun i => squeeze (w i).re) l (𝓝 (-1)) := tendsto_squeeze_atBot.comp h
  have h2 : Tendsto (fun i => (1 - |squeeze (w i).re|) * squeeze (w i).im) l (𝓝 0) := by
    have h3 : Tendsto (fun i => 1 - |squeeze (w i).re|) l (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h1.abs
    refine squeeze_zero_norm (fun i => ?_) (by simpa using h3.norm)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_squeeze_lt _).le
  have h3 : Tendsto (fun i => pk (w i)) l (𝓝 (((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
    ((Complex.continuous_ofReal.tendsto _).comp h1).add (((Complex.continuous_ofReal.tendsto _).comp h2).mul_const _)
  have e : (((-1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = -1 := by simp
  rw [e] at h3
  exact (OnePoint.continuous_coe.tendsto _).comp h3

/-- **A curve begins with an arc of a line.** -/
theorem line_arc {X : Curve} (hX : X.Simple) (hs : X.start = pt 0) (hf : X.finish = pole) (h : Lin ℓ T) {R : ℝ} (hR : ∀ v : ℂ, v.re < R → v ∈ ℓ '' Iic T → wp (-Complex.I * v) ∈ X.trace)
    {L : Passage} (hL : ∀ t ≤ T, t ∈ L.I ∧ L.pos t = ℓ t) : ∃ t ∈ Ioo (0 : ℝ) 1, ∃ S ∈ L.I, (X.part 0 t).map packedLog = L.packedTo S := by
  obtain ⟨S₀, hS₀⟩ := eventually_atBot.1 (h.low.eventually (eventually_lt_atBot (min R 0)))
  set S := min S₀ T with hS
  have hST : S ≤ T := min_le_right _ _
  have hre : ∀ t ≤ S, (ℓ t).re < min R 0 := fun t ht => hS₀ t (ht.trans (min_le_left _ _))
  have hne : ∀ t ≤ S, ℓ t ≠ 0 := fun t ht e => by
    have := (hre t ht).trans_le (min_le_right _ _); rw [e] at this; exact lt_irrefl _ this
  have hI : ∀ t ≤ S, -Complex.I * ℓ t ≠ 0 := fun t ht => mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (hne t ht)
  set g : ℝ → Sph := fun t => wp (-Complex.I * ℓ t) with hg
  have hgc : ContinuousOn g (Iic S) := wp_cont.comp_continuousOn (continuousOn_const.mul (h.cont.mono (Iic_subset_Iic.2 hST)))
  have hg0 : Tendsto g atBot (𝓝 (pt 0)) := by
    refine wp_tendsto ?_
    have h1 : Tendsto (fun t => |(ℓ t).re|) atBot atTop := tendsto_abs_atBot_atTop.comp h.low
    refine tendsto_atTop_mono (fun t => ?_) h1
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact Complex.abs_re_le_norm _
  set F : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else g (S + Real.log t) with hF
  have hFc : ContinuousOn F (Icc 0 1) := clock_cont hgc hg0
  have hlog : ∀ t ∈ Icc (0 : ℝ) 1, S + Real.log t ≤ S := fun t ht => by simpa using Real.log_nonpos ht.1 ht.2
  have hFi : InjOn F (Icc 0 1) := by
    intro a ha b hb e
    simp only [hF] at e
    split_ifs at e with h1 h2 h2
    · exact (le_antisymm h1 ha.1).trans (le_antisymm h2 hb.1).symm
    · exact absurd e.symm (wp_ne _)
    · exact absurd e (wp_ne _)
    · have e1 := h.inj ((hlog a ha).trans hST) ((hlog b hb).trans hST) (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) (wp_inj e))
      exact Real.log_injOn_pos (not_le.1 h1) (not_le.1 h2) (add_left_cancel e1)
  set d := Curve.ofFun F with hd
  have hdS : d.Simple := N11_3Fin.simple_ofFun hFc hFi
  have hdt : d.trace ⊆ X.trace := by
    rw [hd, N5_2.trace_ofFun hFc]
    rintro _ ⟨t, ht, rfl⟩
    simp only [hF]
    split_ifs with h1
    · rw [← hs]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact hR _ ((hre _ (hlog t ht)).trans_le (min_le_left _ _)) ⟨_, (hlog t ht).trans hST, rfl⟩
  have hd1 : d.finish = g S := by
    rw [hd, N37_4Fin.finish_ofFun hFc]; simp only [hF]; rw [ite_eq_right (by norm_num), Real.log_one, add_zero]
  have hd0 : d.start = pt 0 := by rw [hd, N4_3Rep.start_ofFun hFc]; exact ite_eq_left le_rfl
  obtain ⟨v, hv, ev⟩ : g S ∈ X.trace := hdt (by rw [← hd1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  have hv0 : v ≠ 0 := by rintro rfl; exact wp_ne _ (ev.symm.trans hs)
  have hv1 : v ≠ 1 := by
    rintro rfl
    exact hI S le_rfl (wp_inj ((ev.symm.trans hf).trans wp_zero.symm))
  refine ⟨v, ⟨hv.1.lt_of_ne hv0.symm, hv.2.lt_of_ne hv1⟩, S, (hL S hST).1, ?_⟩
  rw [N62_4.ordered_subarc_of_trace hX hdS hdt le_rfl (hv.1.lt_of_ne hv0.symm) hv.2 (hs.trans hd0.symm) (ev.trans hd1.symm)]
  -- the chart along the arc
  have hP : ∀ t ∈ Icc (0 : ℝ) 1, packedLog (F t) = if t ≤ 0 then pt (-1) else packed (ℓ (S + Real.log t)) := fun t ht => by
    simp only [hF]
    split_ifs with h1
    · exact ite_eq_left rfl
    · exact packed_wp (hne _ (hlog t ht))
  have hPc : ContinuousOn (fun t => packedLog (F t)) (Icc 0 1) := by
    refine ContinuousOn.congr (clock_cont (T := S) (g := fun t => packed (ℓ t)) ?_ (packed_low h.low)) hP
    exact (OnePoint.continuous_coe.comp continuous_pk).comp_continuousOn (h.cont.mono (Iic_subset_Iic.2 hST))
  rw [hd, N62_7Fin.map_ofFun hFc hPc]
  refine N5_2.ofFun_congr fun u hu => ?_
  rw [hP u hu]
  split_ifs with h1
  · rfl
  · rw [(hL _ ((hlog u hu).trans hST)).2]

/-- **From the germ to the arcs.** -/
theorem germs_of {p : ConeProfile} {x : DiskPair} (hw : Whole x.1) (hA : AllGen x.1.W) (h0 : x.1.W 0 = 0) {Z : BankPair} (hZ : Is Z (liftC x.1)) {V O : Window} {q : Seed} {c : Side → Fld O → RayPath}
    (hl : ∀ s φ, Loc.Ln q V (rayDecode (c s φ))) (hG : Vis.Germ V O c x.1 (-x.2))
    (hr : ∀ s : Side, ∀ t ≤ (rayDecode (c s (restrictField O (-x.2)))).exitTime V, Ray.live (around dWin 0) (sourceRay p (s.θ+π) (-x.2)) t ∧
      Ray.logPath (around dWin 0) (sourceRay p (s.θ+π) (-x.2)) t = (rayDecode (c s (restrictField O (-x.2)))).tipLog t) : Germs p x Z := by
  intro s
  have hP := pre_of_ordered hZ.ord
  obtain ⟨R, hR⟩ := hG Z hZ s
  refine line_arc (hP.walk s).1 ((hP.walk s).2.1.trans (lift_end hA hw)) ?_ (hl s _).lin (R := R) (fun v hv hv' => ?_) (fun t ht => ⟨(hr s t ht).1, ?_⟩)
  · obtain ⟨κ, k⟩ := N57_2Fin.exists_kap hw hA
    refine (hP.walk s).2.2.trans ?_
    show (liftC x.1).run 0 = pole
    rw [← k.zero, k.run, N57_2Fin.lc_zero hA, wp_zero]
  · have h1 := (hR v hv).2 hv'
    unfold Vis.bk at h1
    rw [mem_ofPred_eq, h0, Complex.ofReal_zero, sub_zero] at h1
    exact h1
  · show deck 0 (Ray.logPath _ _ t) = _
    rw [(hr s t ht).2]; unfold deck; simp

end IGBlueprint.Lib.N72_0Fin.Grm
