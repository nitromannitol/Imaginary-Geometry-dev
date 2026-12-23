import IGBlueprint.Lib.N72_9FinCut
import IGBlueprint.Lib.N27_1FinSecant

/-!
# Node 72.9: what the clause `Germs` says about the points of the banks

The chart `packedLog` is not continuous at the source, so the curve on the left side of `Germs` may be the default value of `Curve.ofFun`
(`jc`). `germ_run`: if the ray misses countably many fixed points of `jc`, this does not happen, and the beginning of the line is in the bank.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (pk pk_injective continuous_pk tendsto_squeeze_atBot packed_eq abs_squeeze_lt)
open IGBlueprint.Lib.N27_1Fin (LogArc)

/-- The value of `Curve.ofFun` for functions which are not continuous. -/
def jc : Curve := Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False)

theorem trace_or (F : ℝ → Sph) : (Curve.ofFun F).trace ⊆ F '' unitInterval ∨ Curve.ofFun F = jc := by
  by_cases h : ∃ q : RawCurve, ∀ u, q u = F u
  · left
    obtain ⟨q, hq⟩ := h
    have hc : ContinuousOn F unitInterval := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact q.continuous.congr hq
    exact (N5_2.trace_ofFun hc).subset
  · right
    unfold Curve.ofFun jc
    congr 2
    funext q
    exact propext ⟨fun h1 => h ⟨q, h1⟩, False.elim⟩

theorem clock_cont {T : ℝ} {g : ℝ → Sph} {a : Sph} (hg : ContinuousOn g (Iic T)) (h0 : Tendsto g atBot (𝓝 a)) :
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

theorem packed_ne (v : ℂ) : packed v ≠ pt (-1) := fun h => by
  have h1 : pk v = -1 := OnePoint.coe_injective (by rwa [packed_eq] at h)
  have h2 := congrArg Complex.re h1
  have h3 : (pk v).re = squeeze v.re := N29_5Fin.pk_re v
  rw [h3] at h2
  have h4 := abs_squeeze_lt v.re
  rw [h2] at h4
  norm_num at h4

theorem packed_cont : Continuous packed := (OnePoint.continuous_coe.comp continuous_pk).congr fun v => (packed_eq v).symm

variable {L : Passage} {T : ℝ}

theorem packedTo_cont (h : LogArc L.I L.pos) (hT : T ∈ L.I) :
    ContinuousOn (fun t : ℝ => if t ≤ 0 then pt (-1) else packed (L.pos (T + Real.log t))) (Icc 0 1) :=
  clock_cont (g := fun t => packed (L.pos t)) (packed_cont.comp_continuousOn (h.cont.mono (h.low T hT))) (packed_low h.far)

/-- The points of the packed beginning. -/
theorem packedTo_trace (h : LogArc L.I L.pos) (hT : T ∈ L.I) :
    (L.packedTo T).trace = insert (pt (-1)) ((fun t => packed (L.pos t)) '' Iic T) := by
  unfold Passage.packedTo
  rw [N5_2.trace_ofFun (packedTo_cont h hT)]
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only
    split_ifs with h1
    · exact mem_insert _ _
    · exact Or.inr ⟨_, by simpa using Real.log_nonpos ht.1 ht.2, rfl⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, ite_eq_left le_rfl⟩
    · refine ⟨Real.exp (t - T), ⟨(Real.exp_pos _).le, by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (sub_nonpos.2 ht)⟩, ?_⟩
      simp only
      rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel]

theorem packedTo_simple (h : LogArc L.I L.pos) (hT : T ∈ L.I) : (L.packedTo T).Simple := by
  refine N11_3Fin.simple_ofFun (packedTo_cont h hT) fun a ha b hb e => ?_
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, T + Real.log t ∈ L.I := fun t ht =>
    h.low T hT (show T + Real.log t ≤ T by simpa using Real.log_nonpos ht.1 ht.2)
  split_ifs at e with h1 h2 h2
  · exact (le_antisymm h1 ha.1).trans (le_antisymm h2 hb.1).symm
  · exact absurd e.symm (packed_ne _)
  · exact absurd e (packed_ne _)
  · exact Real.log_injOn_pos (not_le.1 h1) (not_le.1 h2) (add_left_cancel (h.inj (hl a ha) (hl b hb) (packed_inj e)))

/-- The fixed points which the ray has to miss. -/
def fixedPt (n : ℕ) : ℂ := Complex.exp (unpack (jc.run (1 / ((n : ℝ) + 2))))

/-- **The clause `Germs` for the points.** -/
theorem germ_run {c : Curve} (h : LogArc L.I L.pos) {ℓ : ℝ → ℂ} {S : ℝ} (hℓ : ∀ t ≤ S, L.pos t = ℓ t)
    (hmiss : ∀ n t, Complex.exp (ℓ t) ≠ fixedPt n)
    (hg : ∃ t ∈ Ioo (0 : ℝ) 1, ∃ T ∈ L.I, (c.part 0 t).map ConeProfile.packedLog = L.packedTo T) :
    ∃ S', ∀ t ≤ S', kp (ℓ t) ∈ c.trace := by
  obtain ⟨u, hu, T, hT, e⟩ := hg
  rcases trace_or (ConeProfile.packedLog ∘ (c.part 0 u).run) with h1 | h1
  · refine ⟨min S T, fun t ht => ?_⟩
    have h2 : packed (L.pos t) ∈ (L.packedTo T).trace := by
      rw [packedTo_trace h hT]; exact Or.inr ⟨t, ht.trans (min_le_right _ _), rfl⟩
    rw [← e] at h2
    obtain ⟨a, ha, e1⟩ := h1 h2
    have h3 : (c.part 0 u).run a ≠ pt 0 := fun h4 => by
      have : ConeProfile.packedLog ((c.part 0 u).run a) = packed (L.pos t) := e1
      rw [h4] at this
      unfold ConeProfile.packedLog at this
      rw [ite_eq_left rfl] at this
      exact packed_ne _ this.symm
    have h4 : packed (kv ((c.part 0 u).run a)) = packed (L.pos t) := by
      rw [← packed_kp, kp_kv h3]; exact e1
    rw [← hℓ t (ht.trans (min_le_left _ _)), ← packed_inj h4, kp_kv h3]
    have h5 : (c.part 0 u).run a ∈ (c.part 0 u).trace := ⟨a, ha, rfl⟩
    rw [N15_1.trace_part c le_rfl hu.1.le hu.2.le] at h5
    obtain ⟨b, hb, e2⟩ := h5
    exact ⟨b, ⟨hb.1, hb.2.trans hu.2.le⟩, e2⟩
  · exfalso
    have hj : jc = L.packedTo T := h1.symm.trans e
    have hs := packedTo_simple h hT
    have h0 : (L.packedTo T).run 0 = pt (-1) := by
      show (L.packedTo T).start = _
      unfold Passage.packedTo
      rw [N4_3Rep.start_ofFun (packedTo_cont h hT)]; exact ite_eq_left le_rfl
    -- the compact part of the line is away from the start
    have hK : IsClosed ((fun t => packed (L.pos t)) '' Icc S T) :=
      (isCompact_Icc.image_of_continuousOn (packed_cont.comp_continuousOn (h.cont.mono fun t ht => h.low T hT ht.2))).isClosed
    have h2 : Tendsto (fun n : ℕ => (L.packedTo T).run (1 / ((n : ℝ) + 2))) atTop (𝓝 (pt (-1))) := by
      rw [← h0]
      refine ((N17_2Window.continuous_run _).tendsto 0).comp ?_
      exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    obtain ⟨n, hn⟩ := (h2.eventually (hK.isOpen_compl.mem_nhds (by rintro ⟨t, -, h3⟩; exact packed_ne _ h3))).exists
    have hr : (1 / ((n : ℝ) + 2)) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith⟩
    have h3 : (L.packedTo T).run (1 / ((n : ℝ) + 2)) ∈ (L.packedTo T).trace := ⟨_, hr, rfl⟩
    rw [packedTo_trace h hT] at h3
    rcases h3 with h3 | ⟨t, ht, h3⟩
    · have := hs hr ⟨le_rfl, zero_le_one⟩ (h3.trans h0.symm)
      have h4 : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    · have h4 : t ≤ S := by
        by_contra h5
        exact hn ⟨t, ⟨(not_le.1 h5).le, ht⟩, h3⟩
      refine hmiss n t ?_
      unfold fixedPt
      rw [hj, ← h3, ← hℓ t h4]
      congr 1
      exact packed_inj (Classical.epsilon_spec (p := fun z => packed z = packed (L.pos t)) ⟨L.pos t, rfl⟩).symm

end IGBlueprint.Lib.N72_9Fin.Cut
