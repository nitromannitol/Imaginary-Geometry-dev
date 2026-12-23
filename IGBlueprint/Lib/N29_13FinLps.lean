import IGBlueprint.Lib.N29_13FinCtc
import IGBlueprint.Lib.N29_13FinDefs
import IGBlueprint.Lib.N27_1FinBkD

/-!
# Node 29.13: a flow path does not close a loop with its past outside

`chart_of`: a flattening read in the log plane. `no_loop`: the two ends of such a loop would have a gap of one period on
the wrong side, which the rule 27.5 excludes. `loopStep`: the step `LoopStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N28_2FinPer (outer)
open IGBlueprint.Lib.N27_1Fin (eo eo_pos eo_le eo_im expTurn_symm)
open IGBlueprint.Lib.N27_1Q5 (argOf_expTurn expTurn_cont)

/-- A flattening read in the log plane near a point. -/
theorem chart_of {f : Flattening} (hf : PairLift univ f.F f.L) {x : ℂ} (h0 : f.F (Complex.exp x) = 0) :
    Chart x (eo / 2) (fun u => f.F (Complex.exp u))
      (fun u u' => expTurn u u' + f.L (Complex.exp u) (Complex.exp u')) := by
  have hd : ∀ u ∈ ball x (eo / 2), ∀ u' ∈ ball x (eo / 2), ‖u' - u‖ < eo := fun u hu u' hu' => by
    rw [← dist_eq_norm]
    have := dist_triangle_right u' u x
    rw [mem_ball] at hu hu'
    linarith
  have hinj : InjOn Complex.exp (ball x (eo / 2)) :=
    (N29_1.exp_injOn_ball x).mono (ball_subset_ball (by linarith [eo_le, eo_pos]))
  refine ⟨half_pos eo_pos, (f.F.continuous.comp Complex.continuous_exp).continuousOn,
    fun u hu u' hu' h => hinj hu hu' (f.F.injective h), h0, ?_, fun u hu u' hu' hne => ?_, fun u hu u' hu' hne => ?_⟩
  · refine (expTurn_cont continuousOn_fst continuousOn_snd fun q hq => eo_im (hd _ hq.1 _ hq.2.1)).add ?_
    exact hf.1.comp ((Complex.continuous_exp.comp continuous_fst).prodMk
      (Complex.continuous_exp.comp continuous_snd)).continuousOn
      fun q hq => ⟨trivial, trivial, fun h => hq.2.2 (hinj hq.1 hq.2.1 h)⟩
  · have hne' : Complex.exp u ≠ Complex.exp u' := fun h => hne (hinj hu hu' h)
    have h1 := N32_1Fin.argOf_mul (argOf_expTurn (eo_im (hd u hu u' hu'))) (hf.2 _ trivial _ trivial hne').1
    have h2 := dd_exp_mul hne
    have e1 := sub_ne_zero.2 hne.symm
    have e2 := sub_ne_zero.2 hne'.symm
    have h3 : N4_2.dd Complex.exp u u' = (Complex.exp u' - Complex.exp u) / (u' - u) := by
      rw [← h2]; field_simp
    rw [h3, div_mul_div_comm, mul_comm (u' - u), mul_div_mul_left _ _ e2] at h1
    exact h1
  · show expTurn u u' + _ = expTurn u' u + _
    rw [expTurn_symm (hd u hu u' hu'), (hf.2 _ trivial _ trivial fun h => hne (hinj hu hu' h)).2]

variable {z : ℝ → ℂ} {ℓ : ℝ × ℝ → ℂ} {a b t v : ℝ} {c : Passage} {N : ℤ}

/-- A phase read just after the time. -/
theorem Ph.right (h : Ph z ℓ a b c t v N) (ht : a ≤ t) (htb : t < b) {P : ℝ → Prop} (hP : ∀ᶠ r in 𝓝[>] v, P r) :
    ∀ᶠ r in 𝓝[>] t, ∃ r', P r' ∧ c.pos v = ex z t ∧ c.pos r' = ex z r ∧ c.arg v r' = yarg z ℓ t r + fullTurn * N := by
  obtain ⟨δ, hδ, σ, h0, hσ, hN⟩ := h
  have hJ : Icc (t - δ) (t + δ) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have mt : t ∈ Icc (t - δ) (t + δ) := mem_of_mem_nhds hJ
  have hc : Tendsto σ (𝓝[>] t) (𝓝[>] v) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hσ.cont.continuousAt hJ
      rw [ContinuousAt, h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hJ] with r h1 h2
      exact h0 ▸ hσ.mono mt h2 h1
  filter_upwards [hc.eventually hP, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hJ, Ioo_mem_nhdsGT htb]
    with r h1 h2 h3 h4
  refine ⟨σ r, h1, ?_, hσ.pos r h3, ?_⟩
  · rw [← h0]; exact hσ.pos t mt
  · rw [← h0]; exact hN t r ht h2 h4.2.le mt h3

/-- A phase read just before the time. -/
theorem Ph.left (h : Ph z ℓ a b c t v N) (ht : t ≤ b) (hta : a < t) {P : ℝ → Prop} (hP : ∀ᶠ r in 𝓝[<] v, P r) :
    ∀ᶠ r in 𝓝[<] t, ∃ r', P r' ∧ c.pos v = ex z t ∧ c.pos r' = ex z r ∧ c.arg r' v = yarg z ℓ r t + fullTurn * N := by
  obtain ⟨δ, hδ, σ, h0, hσ, hN⟩ := h
  have hJ : Icc (t - δ) (t + δ) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have mt : t ∈ Icc (t - δ) (t + δ) := mem_of_mem_nhds hJ
  have hc : Tendsto σ (𝓝[<] t) (𝓝[<] v) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := hσ.cont.continuousAt hJ
      rw [ContinuousAt, h0] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hJ] with r h1 h2
      exact h0 ▸ hσ.mono h2 mt h1
  filter_upwards [hc.eventually hP, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hJ, Ioo_mem_nhdsLT hta]
    with r h1 h2 h3 h4
  refine ⟨σ r, h1, ?_, hσ.pos r h3, ?_⟩
  · rw [← h0]; exact hσ.pos t mt
  · rw [← h0]; exact hN r t h4.1.le h2 ht h3 mt

/-- If the past of the start of a loop is outside, the two ends do not come together. -/
theorem not_in (hab : a < b) (hz : Continuous z) (he : z a = z b)
    (hout : ∃ᶠ r in 𝓝[<] a, z r ∈ outer (z '' Icc a b)) : ¬ Co (neg (ex z)) (neg (ex z)) (-a) (-b) := by
  rintro ⟨u, hu, σ, h0, hσ⟩
  have hc : Tendsto σ (𝓝[Icc (-a) u] (-a)) (𝓝 (-b)) := h0 ▸ hσ.cont (-a) ⟨le_rfl, hu.le⟩
  have hT : Tendsto (fun r : ℝ => -r) (𝓝[<] a) (𝓝[Icc (-a) u] (-a)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto a).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show -u < a by linarith)] with r hr
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have h2 := hc.comp hT
  have h3 : Tendsto (fun r : ℝ => z (-σ (-r))) (𝓝[<] a) (𝓝 (z b)) := by
    have h4 : Tendsto (fun r : ℝ => -σ (-r)) (𝓝[<] a) (𝓝 b) := by simpa using h2.neg
    exact (hz.tendsto b).comp h4
  have h5 : Tendsto z (𝓝[<] a) (𝓝 (z a)) := (hz.tendsto a).mono_left nhdsWithin_le_nhds
  have h6 : ∀ᶠ r in 𝓝[<] a, σ (-r) < -a := by
    have : ∀ᶠ r in 𝓝[<] a, σ (-r) ∈ Iio (-a) := h2.eventually (Iio_mem_nhds (by linarith))
    exact this
  have key : ∀ᶠ r in 𝓝[<] a, z r ∈ z '' Icc a b := by
    filter_upwards [h3.eventually (ball_mem_nhds _ one_pos), h5.eventually (ball_mem_nhds _ one_pos), h6,
      Ioo_mem_nhdsLT (show -u < a by linarith)] with r g1 g2 g3 g4
    have m1 : -r ∈ Icc (-a) u := ⟨by linarith [g4.2], by linarith [g4.1]⟩
    have g5 : Complex.exp (z (-σ (-r))) = Complex.exp (z (- -r)) := hσ.pos (-r) m1
    rw [neg_neg] at g5
    rw [he] at g2
    refine ⟨-σ (-r), ⟨by linarith, ?_⟩, N29_1.exp_injOn_ball (z b) g1 g2 g5⟩
    have : σ (-a) < σ (-r) := hσ.mono ⟨le_rfl, hu.le⟩ m1 (by linarith [g4.2])
    linarith
  obtain ⟨r, ⟨U, hU, -, hr, -⟩, h7⟩ := (hout.and_eventually key).exists
  exact hU hr h7

/-- The rule excludes the gap at the end of the loop. -/
theorem no_signed {k : ℝ} (hk : flowing k) {c c' : Passage} {v v' : ℝ} (hz : Continuous z) (hab : a < b)
    (he : z a = z b) (hinj : InjOn z (Ico a b)) (hout : ∃ᶠ r in 𝓝[<] a, z r ∈ outer (z '' Icc a b))
    (hℓ : ContinuousOn ℓ (Dom a b)) (heℓ : ∀ q ∈ Dom a b, Complex.exp (ℓ q) = z q.2 - z q.1)
    (hPa : Ph z ℓ a b c a v N) (hPb : Ph z ℓ a b c' b v' N) (ho : c.offset = c'.offset) {e : Side} {d : ℝ}
    (hd : c.signed c' k v v' e d) : ¬ -π * chi k < e.sign * d := by
  intro h5
  obtain ⟨-, fl, hst, hfs, m, j, ⟨hm, hk'⟩, hdd⟩ := hd
  have hx : c.pos v = Complex.exp (z a) := hPa.germ.pos
  have h0 : fl.F (Complex.exp (z a)) = 0 := by rw [← hx]; exact hst.2.1
  have hch := chart_of hst.1 h0
  have hst' : fl.straight (pass (ex z)) a := hPa.germ.straight (f := fl) hst
  obtain ⟨M, hM, hmono, him⟩ := hst'.2.2
  have haM := mem_of_mem_nhds hM
  have hre0 : (fl.F (ex z a)).re = 0 := by
    have : fl.F (ex z a) = 0 := h0
    rw [this]; rfl
  have g := loop_gap (e := e) (m := m - N) (n := j - N) hab hz.continuousOn he hinj hℓ heℓ hch ?_ ?_ ?_ ?_ ?_
  · -- the gap is one period on the wrong side
    have e2 : ((j - m : ℤ) : ℝ) = -e.sign := by
      rw [← g]; push_cast; ring
    rw [ho, e2, sub_self, zero_add] at hdd
    have e3 : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
    have e4 : period k = fullTurn * chi k := rfl
    have e5 : e.sign * d = -(fullTurn * chi k) := by
      rw [hdd, e4]; linear_combination (-(fullTurn * chi k)) * e3
    rw [e5] at h5
    have h7 := mul_pos Real.pi_pos (chi_pos' hk)
    unfold fullTurn at h5
    linarith
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hM] with r h6 h7
    refine ⟨him r h7, ?_⟩
    have := hmono haM h7 h6
    exact hre0 ▸ this
  · filter_upwards [hPb.left le_rfl hab hfs.1] with r ⟨r', q1, q2, q3, q4⟩
    have : 0 ≤ -e.sign * (fl.F (c'.pos r')).im := q1
    rwa [q3] at this
  · intro ε hε
    have h6 : ∀ᶠ r in 𝓝[<] a, z r ∈ ball (z a) ε :=
      mem_nhdsWithin_of_mem_nhds (hz.continuousAt.eventually (ball_mem_nhds _ hε))
    have h6' : ∀ᶠ r in 𝓝[<] a, r ∈ M := mem_nhdsWithin_of_mem_nhds hM
    have h6'' : ∀ᶠ r in 𝓝[<] a, r < a := self_mem_nhdsWithin
    obtain ⟨r, h7, h8, h9, h10⟩ := (hout.and_eventually (h6.and (h6'.and h6''))).exists
    refine ⟨z r, h8, h7, him r h9, ?_⟩
    have := hmono h9 haM h10
    exact hre0 ▸ this
  · filter_upwards [hPa.right le_rfl hab hm] with r ⟨r', q1, q2, q3, q4⟩
    have q5 : c.arg v r' + fl.L (c.pos v) (c.pos r') = fullTurn * m := q1
    rw [q2, q3, q4, yarg] at q5
    push_cast
    show _ + (_ + fl.L (ex z a) (ex z r)) = _
    linarith
  · filter_upwards [hPb.left le_rfl hab hk'] with r ⟨r', q1, q2, q3, q4⟩
    have q5 : c'.arg r' v' + fl.L (c'.pos r') (c'.pos v') =
      Flattening.halfArg e (-fl.F (c'.pos r')) + fullTurn * j := q1
    rw [q2, q3, q4, yarg] at q5
    push_cast
    show _ + (_ + fl.L (ex z r) (ex z b)) = Flattening.halfArg e (-fl.F (ex z r)) + _
    linarith

/-- **No loop with the past outside.** -/
theorem no_loop {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay}
    {φ : ℝ} {w : ℂ} {H : PlaneField} (h1 : ∀ s : Finset Lab, (∀ L ∈ s, L.ok ⊤) → ∃ f δ, Fam hk hG φ H s f δ)
    (h2 : ∀ L : Lab, L.ok ⊤ → ∃ g, Gd hk hG F φ w g ∧ Fits p.q p H L g) (hz : Continuous z)
    (hfl : ∀ t, Fl hk hG F φ w p H z t) (hab : a < b) (he : z a = z b) (hinj : InjOn z (Ico a b))
    (hout : ∃ᶠ r in 𝓝[<] a, z r ∈ outer (z '' Icc a b)) : False := by
  obtain ⟨s, hs, hcov⟩ := exists_labels hz hfl a b
  obtain ⟨f, δ, hF⟩ := h1 s hs
  obtain ⟨ℓ, hℓ, heℓ⟩ := exists_secant hab hz.continuousOn he hinj
  obtain ⟨N, hN⟩ := exists_phase hF hs hab hz hℓ heℓ fun t ht => by
    obtain ⟨L, hL, ho⟩ := hcov t ht
    obtain ⟨g, hg, hfit⟩ := h2 L (hs L hL)
    exact ⟨L, hL, ho, exists_fw hF hL (hs L hL) hg hfit (hfl t) ho⟩
  obtain ⟨L, hL, ho, n, v, hv, hPa⟩ := hN a ⟨le_rfl, hab.le⟩
  obtain ⟨L', hL', ho', n', v', hv', hPb⟩ := hN b ⟨hab.le, le_rfl⟩
  obtain ⟨O, T, hr⟩ := fw_rule hF hL hL' hv hv' he ho (he.symm ▸ ho')
  have hnin : ¬ (cp p.q φ L n (δ L n)).sameIn (cp p.q φ L' n' (δ L' n')) v v' := fun h => by
    have h3 := (sameIn_iff (fw_isPath hF hL hv) (fw_isPath hF hL' hv') hv.fresh.2.1.1 hv'.fresh.2.1.1).1 h
    exact not_in hab hz he hout ((hv.germ.co_neg.trans h3).trans (Germ.symm hv'.germ).co_neg)
  obtain ⟨-, ⟨e, d, hd⟩, h4, -⟩ := hr.2.1 hnin
  exact no_signed hk hz hab he hinj hout hℓ heℓ hPa hPb rfl hd (h4 e d hd).1.1

/-- **The step `LoopStep`.** -/
theorem loopStep {p : Seed} (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) {F : WPField (sd p.q).r → PlaneRay}
    {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray} (φ : ℝ) (w : ℂ) (hp : p.good)
    (hF : PlaneVersion (sd p.q) F) (hS : ∀ α, Smp p Φ α (S α)) : LoopStep p hk hG F φ w := by
  have h1 : ∀ᵐ H ∂plaw p, ∀ j : ℤ, (∀ s : Finset Lab, (∀ L ∈ s, L.ok ⊤) →
      ∃ f δ, Fam hk hG (φ + j * p.r / p.σ) H s f δ) ∧
      ∀ L : Lab, L.ok ⊤ → ∃ g, Gd hk hG F (φ + j * p.r / p.σ) w g ∧ Fits p.q p H L g :=
    ae_all_iff.2 fun j => (ae_fam frozen27_5 hp hk hG hS _).and
      (ae_lift hk hp (fits_conic hp) (ae_gd frozen27_3 frozen27_5 N28_2Proof.n28_2 hk hG hF _ w))
  filter_upwards [h1] with H h1 j u₀ z hz a b hab he hinj hout
  exact no_loop (h1 j).1 (h1 j).2 hz.cont hz.fl hab he hinj hout

end IGBlueprint.Lib.N29_13Fin
