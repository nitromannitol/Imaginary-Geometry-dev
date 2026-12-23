import IGBlueprint.Lib.N13_4FinEll
import IGBlueprint.Lib.N13_3FinCts
import IGBlueprint.Lib.N13_1FinRst
import IGBlueprint.Lib.N8_1FinWeak
import IGBlueprint.Lib.N10_3FinCont

/-!
# Node 13.4: weak convergence passes from one weight to another

`transfer`: let the positions of the words `wdA (x n) ρ` converge. If their chordal laws converge weakly, then so do
the laws of the words `wdA (x n) ρ'`, for weights `ρ'` with the same totals which differ from `ρ` only at marks that
stay apart from the origin and from the other marks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N13_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N13_1Fin IGBlueprint.Lib.N7_2Fin IGBlueprint.Lib.N9_4Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The partial sums are at least `avoid k`. -/
def Av (k : ℝ) (w : Word) : Prop := w.ordered ∧ ∀ s r, 0 ≤ r → avoid k ≤ w.cum s r

theorem Av.legal {k : ℝ} (hk : ordinary k) {w : Word} (h : Av k w) : w.legal :=
  ⟨h.1, fun s r hr => (avoid_gt' hk).trans_le (h.2 s r hr)⟩

theorem Av.prob {k : ℝ} (hk : ordinary k) {w : Word} (h : Av k w) : IsProbabilityMeasure (chordal k w) :=
  StageLaw.isProbabilityMeasure_chordal hk.1 h.1

/-- **Such a chord is a middle path.** -/
theorem Av.middle {k : ℝ} (hk : ordinary k) {w : Word} (h : Av k w) : ∀ᵐ c ∂chordal k w, Middle c := by
  have hr : w.ready := N5_2.ready_of_legal (h.legal hk)
  obtain ⟨h1, h2, h3, -⟩ := N8_1Fin.rdr_spec hk hr
  have a := N8_1Fin.aeFit hk .left w hr (h.2 _)
  have b := N8_1Fin.aeFit hk .right w hr (h.2 _)
  rw [← h2] at a b
  filter_upwards [h3, ae_of_ae_map h1.aemeasurable a, ae_of_ae_map h1.aemeasurable b,
    N10_3Fin.ae_chord hk (h.legal hk)] with c e fa fb hc
  have oa := fa.off
  have ob := fb.off
  rw [e.1] at oa ob
  refine middle_iff_off.2 ⟨hc, ?_, ?_⟩
  · exact disjoint_left.2 fun x hx hx' => disjoint_left.1 ob hx ⟨x, hx', rfl⟩
  · exact disjoint_left.2 fun x hx hx' => disjoint_left.1 oa hx ⟨x, hx', rfl⟩

variable {m : Side → ℕ}

/-- **The density of the whole law.** -/
theorem dens_wdA {k : ℝ} (hk : ordinary k) {x ρ ρ' : Arr m} (h : Av k (wdA x ρ)) (h' : Av k (wdA x ρ'))
    (hS : ∀ s, Stat (x s) (ρ s) (ρ' s)) : AEMeasurable (ellA k x ρ ρ') (chordal k (wdA x ρ)) ∧
      chordal k (wdA x ρ') = (chordal k (wdA x ρ)).withDensity fun c => ENNReal.ofReal (ellA k x ρ ρ' c) := by
  obtain ⟨hL, hR⟩ := stat_wdA x ρ ρ' hS
  have hC : ∀ c, Middle c → c ∈ avS fun _ => True := fun c hc =>
    ⟨hc.1.2.1, fun s _ => disjoint_left.2 fun p hp hp' => by
      obtain ⟨y, hy, rfl⟩ := hp'
      exact N9_3Fin.ray_not_middle hc s ⟨y, hy, rfl⟩ hp⟩
  obtain ⟨hm, hA⟩ := density (C := avS fun _ => True) hk (h.legal hk) (N5_2.ready_of_legal (h'.legal hk))
    (same_wdA x ρ ρ') hL hR (measurableSet_avS _) (fun c hc => hc.1) (fun _ c hc => hc.2 .left trivial)
    fun _ c hc => hc.2 .right trivial
  have e : ell k (same_wdA x ρ ρ') = ellA k x ρ ρ' := funext fun c => ell_wdA x ρ ρ' k c
  rw [e] at hm hA
  have hs := (h.middle hk).mono hC
  have ht := (h'.middle hk).mono hC
  refine ⟨hm.congr (hs.mono fun c hc => indicator_of_mem hc _), Measure.ext fun A hAm => ?_⟩
  rw [withDensity_apply _ hAm]
  have e1 : chordal k (wdA x ρ') A = chordal k (wdA x ρ') (A ∩ avS fun _ => True) :=
    measure_congr (ht.mono fun c hc => propext ⟨fun h => ⟨h, hc⟩, fun h => h.1⟩)
  have e2 : (A ∩ avS fun _ => True : Set Curve) =ᵐ[chordal k (wdA x ρ)] A :=
    hs.mono fun c hc => propext ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩
  rw [e1, hA A hAm, setLIntegral_congr e2]

theorem Pls.ray {x : Arr m} (h : Pls x) (s : Side) (i : Fin (m s)) : x s i ∈ s.ray ∨ x s i = 0 := by
  rcases ((h s).1 i).eq_or_lt with h1 | h1
  · right
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · cases s <;> simp [Side.sign] at h2
    · exact h2
  · exact .inl h1

/-- **The density is continuous.** -/
theorem ellA_lim {k : ℝ} {ρ ρ' : Arr m} {x : ℕ → Arr m} {x' : Arr m} (hx : ∀ n, Pls (x n)) (hx' : Pls x')
    (hl : ∀ s i, Tendsto (fun n => x n s i) atTop (𝓝 (x' s i))) (hS : ∀ n s, Stat (x n s) (ρ s) (ρ' s))
    (hS' : ∀ s, Stat (x' s) (ρ s) (ρ' s)) {c : ℕ → Curve} {c' : Curve} (hc : Tendsto c atTop (𝓝 c'))
    (hM : ∀ n, Middle (c n)) (hM' : Middle c') :
    Tendsto (fun n => ellA k (x n) ρ ρ' (c n)) atTop (𝓝 (ellA k x' ρ ρ' c')) := by
  have g := fun s => ellE_lim (k := k) (s := s) (fun n i => (hx n).ray s i) (hx'.ray s) (hl s) (hS' s).2
    (fun n i hi => ((hS n s).2 i hi).1) hc hM hM'
  have hne : ∀ s s' : Side, s ≠ s' → ∀ i j, x' s i ≠ 0 → x' s i ≠ x' s' j := by
    intro s s' hs i j h0 h
    have h1 := (hx' s).1 i
    have h2 := (hx' s').1 j
    rw [h] at h1 h0
    cases s <;> cases s' <;> simp only [Side.sign, ne_eq, not_true] at h1 h2 hs <;>
      exact h0 (by linarith)
  refine ((Real.continuous_exp.tendsto _).comp (((g .left).add (g .right)).sub
    (lg0_lim (x := fun n => bth (x n)) (x' := bth x') ?_ ?_)))
  · rintro (i | i)
    · exact hl .left i
    · exact hl .right i
  · rintro (i | i) hi
    · obtain ⟨h1, h2⟩ := (hS' .left).2 i hi
      refine ⟨h1, ?_⟩
      rintro (j | j) hij
      · exact h2 j fun e => hij (by rw [e])
      · exact hne .left .right (by simp) i j h1
    · obtain ⟨h1, h2⟩ := (hS' .right).2 i hi
      refine ⟨h1, ?_⟩
      rintro (j | j) hij
      · exact hne .right .left (by simp) i j h1
      · exact h2 j fun e => hij (by rw [e])

/-- An array from its two sides. -/
def unA (u : (Fin (m .left) → ℝ) × (Fin (m .right) → ℝ)) : Arr m
  | .left => u.1
  | .right => u.2

theorem unA_mk (x : Arr m) : unA (x .left, x .right) = x := funext fun s => by cases s <;> rfl

/-- **Weak convergence passes to other weights.** -/
theorem transfer {k : ℝ} (hk : ordinary k) {ρ ρ' : Arr m} {x : ℕ → Arr m} {x' : Arr m} (hx : ∀ n, Pls (x n))
    (hx' : Pls x') (hl : ∀ s i, Tendsto (fun n => x n s i) atTop (𝓝 (x' s i)))
    (hS : ∀ n s, Stat (x n s) (ρ s) (ρ' s)) (hS' : ∀ s, Stat (x' s) (ρ s) (ρ' s))
    (a1 : ∀ n, Av k (wdA (x n) ρ)) (a2 : ∀ n, Av k (wdA (x n) ρ')) (a3 : Av k (wdA x' ρ)) (a4 : Av k (wdA x' ρ'))
    (hw : ∀ g : Curve → ℝ, LipT g → Tendsto (fun n => ∫ c, g c ∂chordal k (wdA (x n) ρ)) atTop
      (𝓝 (∫ c, g c ∂chordal k (wdA x' ρ)))) {f : Curve → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ c, |f c| ≤ C) :
    Tendsto (fun n => ∫ c, f c ∂chordal k (wdA (x n) ρ')) atTop (𝓝 (∫ c, f c ∂chordal k (wdA x' ρ'))) := by
  have p1 := fun n => (a1 n).prob hk
  have p2 := fun n => (a2 n).prob hk
  have p3 := a3.prob hk
  have p4 := a4.prob hk
  refine N8_1Fin.weak_of_lower (fun g hg M hM hgM a ha => ?_) hf hC
  -- the truncated integrands
  let F : ℕ → Arr m → Curve → ℝ := fun N y c => min ((g c).toReal * ellA k y ρ ρ' c) N
  have hgt : ∀ c, g c ≠ ⊤ := fun c => ((hgM c).trans_lt hM.lt_top).ne
  have hF0 : ∀ N y c, 0 ≤ F N y c := fun N y c =>
    le_min (mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (Nat.cast_nonneg N)
  have hFe : ∀ N y c, ENNReal.ofReal (F N y c) = min (g c * ENNReal.ofReal (ellA k y ρ ρ' c)) N := fun N y c => by
    show ENNReal.ofReal (min _ _) = _
    rw [ENNReal.ofReal_min, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hgt c),
      ENNReal.ofReal_natCast]
  have hgr : Measurable fun c => (g c).toReal := hg.measurable.ennreal_toReal
  have hint : ∀ N (y : Arr m), IsProbabilityMeasure (chordal k (wdA y ρ)) →
      AEMeasurable (ellA k y ρ ρ') (chordal k (wdA y ρ)) →
      ∫⁻ c, ENNReal.ofReal (F N y c) ∂chordal k (wdA y ρ) = ENNReal.ofReal (∫ c, F N y c ∂chordal k (wdA y ρ)) :=
    fun N y _ hy => (ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound
      ((hgr.aemeasurable.mul hy).min aemeasurable_const).aestronglyMeasurable (N : ℝ) (.of_forall fun c => by
        show ‖F N y c‖ ≤ N
        rw [Real.norm_eq_abs, abs_of_nonneg (hF0 N y c)]; exact min_le_right _ _)) (.of_forall (hF0 N y))).symm
  have hchg : ∀ y : Arr m, (∀ s, Stat (y s) (ρ s) (ρ' s)) → Av k (wdA y ρ) → Av k (wdA y ρ') →
      AEMeasurable (ellA k y ρ ρ') (chordal k (wdA y ρ)) ∧
      ∫⁻ c, g c ∂chordal k (wdA y ρ') = ∫⁻ c, g c * ENNReal.ofReal (ellA k y ρ ρ' c) ∂chordal k (wdA y ρ) := by
    intro y h1 h2 h3
    obtain ⟨h4, h5⟩ := dens_wdA hk h2 h3 h1
    refine ⟨h4, ?_⟩
    rw [h5, lintegral_withDensity_eq_lintegral_mul₀ h4.ennreal_ofReal hg.measurable.aemeasurable]
    exact lintegral_congr fun c => mul_comm _ _
  obtain ⟨m', e'⟩ := hchg x' hS' a3 a4
  -- the choice of the level
  obtain ⟨N, hN⟩ : ∃ N : ℕ, a < ∫⁻ c, ENNReal.ofReal (F N x' c) ∂chordal k (wdA x' ρ) := by
    have h1 : Tendsto (fun N : ℕ => ∫⁻ c, ENNReal.ofReal (F N x' c) ∂chordal k (wdA x' ρ)) atTop
        (𝓝 (∫⁻ c, g c * ENNReal.ofReal (ellA k x' ρ ρ' c) ∂chordal k (wdA x' ρ))) := by
      refine lintegral_tendsto_of_tendsto_of_monotone (fun N => ?_) (.of_forall fun c N N' h => ?_)
        (.of_forall fun c => ?_)
      · exact ((hgr.aemeasurable.mul m').min aemeasurable_const).ennreal_ofReal
      · exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast h))
      · simp only [hFe]
        have h2 : g c * ENNReal.ofReal (ellA k x' ρ ρ' c) ≠ ⊤ := ENNReal.mul_ne_top (hgt c) ENNReal.ofReal_ne_top
        obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt h2
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        exact (min_eq_left (hN.le.trans (by exact_mod_cast hn))).symm
    rw [← e'] at h1
    exact (h1.eventually (lt_mem_nhds ha)).exists
  -- the limit of the truncated integrals
  let X := (Fin (m .left) → ℝ) × (Fin (m .right) → ℝ)
  let u : ℕ → X := fun n => (x n .left, x n .right)
  let u' : X := (x' .left, x' .right)
  have hu : Tendsto u atTop (𝓝 u') :=
    (tendsto_pi_nhds.2 (hl .left)).prodMk_nhds (tendsto_pi_nhds.2 (hl .right))
  set J : Set X := insert u' (range u) with hJ
  have hJ1 : ∀ v ∈ J, Pls (unA v) ∧ ∀ s, Stat (unA v s) (ρ s) (ρ' s) := by
    rintro v (rfl | ⟨n, rfl⟩)
    · rw [unA_mk]; exact ⟨hx', hS'⟩
    · show Pls (unA (x n .left, x n .right)) ∧ ∀ s, Stat (unA (x n .left, x n .right) s) (ρ s) (ρ' s)
      rw [unA_mk]; exact ⟨hx n, hS n⟩
  have hG : ContinuousOn (fun z : X × Curve => F N (unA z.1) z.2) (J ×ˢ {c | Middle c}) := by
    refine N13_3Fin.co_seq fun z b hz hb hzb => ?_
    have t1 := (continuous_fst.tendsto b).comp hzb
    have t2 : Tendsto (fun n => (z n).2) atTop (𝓝 b.2) := (continuous_snd.tendsto b).comp hzb
    have t3 := ellA_lim (k := k) (ρ := ρ) (ρ' := ρ') (x := fun n => unA (z n).1) (x' := unA b.1)
      (fun n => (hJ1 _ (hz n).1).1) (hJ1 _ hb.1).1 (fun s i => by
        cases s
        · exact ((continuous_apply i).comp continuous_fst).tendsto b.1 |>.comp t1
        · exact ((continuous_apply i).comp continuous_snd).tendsto b.1 |>.comp t1)
      (fun n => (hJ1 _ (hz n).1).2) (hJ1 _ hb.1).2 t2 (fun n => (hz n).2) hb.2
    have t4 : Tendsto (fun n => (g (z n).2).toReal) atTop (𝓝 (g b.2).toReal) :=
      ((ENNReal.continuousAt_toReal (hgt _)).tendsto.comp (hg.tendsto _)).comp t2
    exact (t4.mul t3).min tendsto_const_nhds
  have hlim := N13_3Fin.joint_lim hu p1 p3 hw (G := J ×ˢ {c | Middle c})
    (fun n => ((a1 n).middle hk).mono fun c hc => ⟨.inr ⟨n, rfl⟩, hc⟩)
    ((a3.middle hk).mono fun c hc => ⟨.inl rfl, hc⟩)
    (((countable_range u).insert u').measurableSet.prod measurableSet_middle) hG (C := N)
    (fun z _ => by rw [abs_of_nonneg (hF0 _ _ _)]; exact min_le_right _ _)
  rw [hint N x' p3 m'] at hN
  have h2 := (ENNReal.tendsto_ofReal hlim).eventually (lt_mem_nhds (a := a) (by
    show a < ENNReal.ofReal (∫ y, F N (unA (x' .left, x' .right)) y ∂_)
    rw [unA_mk]; exact hN))
  filter_upwards [h2] with n hn
  obtain ⟨m1, e1⟩ := hchg (x n) (hS n) (a1 n) (a2 n)
  rw [e1]
  have h3 : a < ENNReal.ofReal (∫ y, F N (x n) y ∂chordal k (wdA (x n) ρ)) := by
    have : unA (u n) = x n := unA_mk (x n)
    rw [this] at hn; exact hn
  rw [← hint N (x n) (p1 n) m1] at h3
  refine h3.trans_le (lintegral_mono fun c => ?_)
  rw [hFe]
  exact min_le_left _ _

end IGBlueprint.Lib.N13_4Fin
