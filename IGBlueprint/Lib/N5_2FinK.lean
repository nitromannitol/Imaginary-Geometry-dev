import IGBlueprint.Lib.N5_2FinL

/-!
# Node 5.2, final assembly, part K: the word of a pocket read from a base point

The boundary data of the field of a pocket, read from the base point `x₀ = side.sign * ρ` whose
image is `v - u`:

* `pword_match`: over the side ray it has the marks and the heights of the word of the flow line
  from `v`, moved by the chart;
* `pword_flank`: when the word from `v` is legal over the base, it is a `FlankWord`: legal up to the
  origin of the pocket coordinate, with the cumulative exactly `-2` from there on;
* `ready_of_base`: the word from `v` is ready.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N4_5J

variable {p : Pocket} {c : Curve}

/-! ### The boundary data of a pocket -/

/-- The boundary data of the field of a pocket. -/
def pst (hp : p.ofChord c) (w : Word) (k : ℝ) : Steps :=
  ⟨p.pocketHeights w k, (changes_finite hp w).toFinset⟩

theorem pst_valid (hp : p.ofChord c) (w : Word) (k : ℝ) : (pst hp w k).valid :=
  N4_5PointMean.piecewiseConstant_heights hp k w

/-- The word of the pocket field read from the base point `side.sign * ρ`. -/
def pword (hp : p.ofChord c) (w : Word) (k ρ : ℝ) : Word :=
  (pst hp w k).word k (p.side.sign * ρ) 0

section Read

variable (hp : p.ofChord c) {k : ℝ} (hk : 0 < k) {b : Steps} (hb : b.valid) (u θ : ℝ)

include hk hb in
/-- Over the side ray, the limits of the pocket data are those of the boundary data. -/
theorem pst_lims {x : ℝ} (hx : x ∈ p.side.ray) :
    limL (pst hp (b.word k u θ) k).value x = limL b.value (p.atReal x + u) + θ * chi k ∧
      limR (pst hp (b.word k u θ) k).value x = limR b.value (p.atReal x + u) + θ * chi k := by
  have hv : ∀ z ∈ p.side.ray, (pst hp (b.word k u θ) k).value z =
      (b.word k u θ).heights k (p.atReal z) := fun z hz => ite_eq_left hz
  constructor
  · refine limL_eq ?_
    filter_upwards [(atReal_tendsto_lt hp hx).eventually (heights_near_left hk hb u θ (p.atReal x)),
      nhdsWithin_le_nhds ((ray_open p.side).mem_nhds hx)] with z hz hzr
    rw [hv z hzr, hz]
  · refine limR_eq ?_
    filter_upwards [(atReal_tendsto_gt hp hx).eventually (heights_near_right hk hb u θ (p.atReal x)),
      nhdsWithin_le_nhds ((ray_open p.side).mem_nhds hx)] with z hz hzr
    rw [hv z hzr, hz]

include hk hb in
theorem pst_out {x : ℝ} (hx : x ∈ p.side.ray) (s : Side) :
    outL (pst hp (b.word k u θ) k).value s x = outL b.value s (p.atReal x + u) + θ * chi k := by
  obtain ⟨h1, h2⟩ := pst_lims hp hk hb u θ hx
  cases s
  · simpa [outL, Side.select] using h1
  · simpa [outL, Side.select] using h2

/-- At the origin, on the side opposite to the pocket side, the pocket data are the flank value. -/
theorem pst_flank (w : Word) : outL (pst hp w k).value p.side.opp 0 = p.side.sign * lam k := by
  have hv : ∀ z ∉ p.side.ray, (pst hp w k).value z = p.side.sign * lam k :=
    fun z hz => ite_eq_right hz
  rcases hs : p.side with _ | _
  · have e : outL (pst hp w k).value Side.left.opp 0 = limR (pst hp w k).value 0 := by
      simp [outL, Side.select, Side.opp]
    rw [e, ← hs]
    refine limR_eq ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hv z (by rw [hs]; simpa [Side.ray, Side.sign] using le_of_lt (show (0 : ℝ) < z from hz))
  · have e : outL (pst hp w k).value Side.right.opp 0 = limL (pst hp w k).value 0 := by
      simp [outL, Side.select, Side.opp]
    rw [e, ← hs]
    refine limL_eq ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hv z (by rw [hs]; simpa [Side.ray, Side.sign] using le_of_lt (show z < (0 : ℝ) from hz))

theorem opp_sign (s : Side) : s.opp.sign = -s.sign := by cases s <;> simp [Side.opp, Side.sign]

theorem sign_sq' (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

variable {ρ v : ℝ} (hρ : 0 < ρ) (hy : p.atReal (p.side.sign * ρ) = v - u)

theorem mem_base_ray (hρ : 0 < ρ) : p.side.sign * ρ ∈ p.side.ray := by
  show 0 < p.side.sign * (p.side.sign * ρ)
  rw [← mul_assoc, sign_sq', one_mul]
  exact hρ

include hk hb hρ hy in
/-- **Marks and heights over the side ray.** -/
theorem pword_match {z : ℝ} (hz : z + p.side.sign * ρ ∈ p.side.ray) :
    (p.atReal (z + p.side.sign * ρ) - (v - u) ∈ (b.word k v θ).marks ↔
      z ∈ (pword hp (b.word k u θ) k ρ).marks) ∧
    (p.atReal (z + p.side.sign * ρ) - (v - u) ∉ (b.word k v θ).marks →
      (b.word k v θ).heights k (p.atReal (z + p.side.sign * ρ) - (v - u)) =
        (pword hp (b.word k u θ) k ρ).heights k z) := by
  have hval := pst_valid hp (b.word k u θ) k
  obtain ⟨h1, h2⟩ := pst_lims hp hk hb u θ hz
  have e : p.atReal (z + p.side.sign * ρ) - (v - u) + v = p.atReal (z + p.side.sign * ρ) + u := by
    ring
  have h0 : p.atReal (z + p.side.sign * ρ) - (v - u) = 0 ↔ z = 0 := by
    rw [← hy, sub_eq_zero, (atReal_mono hp).injOn.eq_iff hz (mem_base_ray hρ)]
    constructor <;> intro h <;> linarith
  have hm : p.atReal (z + p.side.sign * ρ) - (v - u) ∈ (b.word k v θ).marks ↔
      z ∈ (pword hp (b.word k u θ) k ρ).marks := by
    rw [pword, word_marks hb, word_marks hval, h0, e, h1, h2, ne_eq, ne_eq, add_left_inj]
  refine ⟨hm, fun h => ?_⟩
  rw [word_heights hk hb v θ h, pword, word_heights hk hval _ 0 (fun h' => h (hm.2 h')), h2, e]
  ring

include hk hb hρ hy in
/-- **Cumulatives over the side ray.** -/
theorem pword_cum {s : Side} {r : ℝ} (hr : 0 ≤ r) (hz : s.sign * r + p.side.sign * ρ ∈ p.side.ray) :
    0 ≤ s.sign * (p.atReal (s.sign * r + p.side.sign * ρ) - (v - u)) ∧
    (pword hp (b.word k u θ) k ρ).cum s r =
      (b.word k v θ).cum s (s.sign * (p.atReal (s.sign * r + p.side.sign * ρ) - (v - u))) := by
  have hval := pst_valid hp (b.word k u θ) k
  set a := p.atReal (s.sign * r + p.side.sign * ρ) - (v - u) with ha
  have hs : 0 ≤ s.sign * a := by
    rw [ha, ← hy]
    have hm := (atReal_mono hp).monotoneOn
    cases s
    · have h1 : p.atReal (Side.left.sign * r + p.side.sign * ρ) ≤ p.atReal (p.side.sign * ρ) :=
        hm hz (mem_base_ray hρ) (by simp [Side.sign, hr])
      simp only [Side.sign] at h1 ⊢
      linarith
    · have h1 : p.atReal (p.side.sign * ρ) ≤ p.atReal (Side.right.sign * r + p.side.sign * ρ) :=
        hm (mem_base_ray hρ) hz (by simp [Side.sign, hr])
      simp only [Side.sign] at h1 ⊢
      linarith
  refine ⟨hs, ?_⟩
  have h1 := cum_out hk hval (p.side.sign * ρ) 0 s hr
  have h2 := cum_out hk hb v θ s hs
  rw [pst_out hp hk hb u θ hz] at h1
  have e : s.sign * (s.sign * a) + v = p.atReal (s.sign * r + p.side.sign * ρ) + u := by
    rw [← mul_assoc, sign_sq', one_mul, ha]
    ring
  rw [e] at h2
  have h3 : s.sign * lam k * (1 + (pword hp (b.word k u θ) k ρ).cum s r) =
      s.sign * lam k * (1 + (b.word k v θ).cum s (s.sign * a)) := by
    rw [h2]
    show s.sign * lam k * (1 + ((pst hp (b.word k u θ) k).word k (p.side.sign * ρ) 0).cum s r) = _
    rw [h1]
    ring
  have h4 : s.sign * lam k ≠ 0 := by
    refine mul_ne_zero (fun h => ?_) (N4_3.lam_pos hk).ne'
    have := sign_sq' s
    rw [h, zero_mul] at this
    exact zero_ne_one this
  linarith [mul_left_cancel₀ h4 h3]

variable (hleg : ∀ s : Side, ∀ x ∈ s.ray, realPt (x + v - u) ∈ p.base →
  -2 < (b.word k v θ).cum s |x|)

include hk hb hρ hy hleg in
/-- Legality over the side ray. -/
theorem pword_legal {s : Side} {r : ℝ} (hr : 0 ≤ r)
    (hz : s.sign * r + p.side.sign * ρ ∈ p.side.ray) :
    -2 < (pword hp (b.word k u θ) k ρ).cum s r := by
  have hpos : ∀ r, 0 < r → s.sign * r + p.side.sign * ρ ∈ p.side.ray →
      -2 < (pword hp (b.word k u θ) k ρ).cum s r := by
    intro r hr hz
    obtain ⟨h1, h2⟩ := pword_cum hp hk hb u θ hρ hy hr.le hz
    rw [h2]
    set a := p.atReal (s.sign * r + p.side.sign * ρ) - (v - u) with ha
    have h0 : a ≠ 0 := by
      rw [ha, ← hy, sub_ne_zero]
      refine fun h => ?_
      have h3 := (atReal_mono hp).injOn hz (mem_base_ray hρ) h
      have h4 : s.sign * r = 0 := by linarith
      have h5 : s.sign * (s.sign * r) = 0 := by rw [h4, mul_zero]
      rw [← mul_assoc, sign_sq', one_mul] at h5
      exact hr.ne' h5
    have hray : a ∈ s.ray := by
      refine lt_of_le_of_ne h1 fun h => h0 ?_
      have : s.sign * (s.sign * a) = 0 := by rw [← h, mul_zero]
      rwa [← mul_assoc, sign_sq', one_mul] at this
    have h3 := hleg s a hray (by
      have e : a + v - u = p.atReal (s.sign * r + p.side.sign * ρ) := by rw [ha]; ring
      rw [e]
      exact base_atReal hp hz)
    have h4 : |a| = s.sign * a := by
      cases s
      · have : a < 0 := by simpa [Side.ray, Side.sign] using hray
        rw [abs_of_neg this]; simp [Side.sign]
      · have : 0 < a := by simpa [Side.ray, Side.sign] using hray
        rw [abs_of_pos this]; simp [Side.sign]
    rwa [h4] at h3
  rcases hr.eq_or_lt with h | h
  · subst h
    have h1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), s.sign * z + p.side.sign * ρ ∈ p.side.ray := by
      have hc : ContinuousAt (fun z : ℝ => s.sign * z + p.side.sign * ρ) 0 := by fun_prop
      exact nhdsWithin_le_nhds (hc ((ray_open p.side).mem_nhds hz))
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ :=
      ((h1.and (eventually_cum (pword hp (b.word k u θ) k ρ) s 0)).and self_mem_nhdsWithin).exists
    rw [← hz2]
    exact hpos z hz3 hz1
  · exact hpos r h hz

include hp hk hb hρ hy hleg in
/-- **The word from `v` is ready.** -/
theorem ready_of_base : (b.word k v θ).ready := by
  refine ready_of_cum (word_ordered b k v θ) fun s => ?_
  have hz : s.sign * 0 + p.side.sign * ρ ∈ p.side.ray := by
    rw [mul_zero, zero_add]; exact mem_base_ray hρ
  have h1 := pword_legal hp hk hb u θ hρ hy hleg (s := s) le_rfl hz
  rw [(pword_cum hp hk hb u θ hρ hy (s := s) le_rfl hz).2, mul_zero, zero_add, hy, sub_self,
    mul_zero] at h1
  exact h1

include hk hb hρ hy hleg in
/-- **The word of the pocket field read from the base point is a flank word.** -/
theorem pword_flank : FlankWord p.side.opp ρ (pword hp (b.word k u θ) k ρ) := by
  have hval := pst_valid hp (b.word k u θ) k
  have hz0 : ∀ s : Side, s.sign * 0 + p.side.sign * ρ ∈ p.side.ray := fun s => by
    rw [mul_zero, zero_add]; exact mem_base_ray hρ
  have hnear : ∀ r, 0 ≤ r → r < ρ → p.side.opp.sign * r + p.side.sign * ρ ∈ p.side.ray := by
    intro r _ hr
    show 0 < p.side.sign * (p.side.opp.sign * r + p.side.sign * ρ)
    have e : p.side.sign * (p.side.opp.sign * r + p.side.sign * ρ) =
        p.side.sign * p.side.sign * (ρ - r) := by rw [opp_sign]; ring
    rw [e, sign_sq', one_mul]
    linarith
  have hsum0 : p.side.opp.sign * ρ + p.side.sign * ρ = 0 := by rw [opp_sign]; ring
  have hlam := (N4_3.lam_pos hk).ne'
  -- the flank value gives the cumulative `-2`
  have hflank : ∀ r, 0 ≤ r → outL (pst hp (b.word k u θ) k).value p.side.opp
      (p.side.opp.sign * r + p.side.sign * ρ) = p.side.sign * lam k →
      (pword hp (b.word k u θ) k ρ).cum p.side.opp r = -2 := by
    intro r hr h
    have h1 := cum_out hk hval (p.side.sign * ρ) 0 p.side.opp hr
    rw [h, opp_sign] at h1
    have h2 : p.side.sign * lam k ≠ 0 := by
      refine mul_ne_zero (fun h => ?_) hlam
      have := sign_sq' p.side
      rw [h, zero_mul] at this
      exact zero_ne_one this
    have h3 : p.side.sign * lam k * (2 + (pword hp (b.word k u θ) k ρ).cum p.side.opp r) = 0 := by
      show p.side.sign * lam k * (2 +
        ((pst hp (b.word k u θ) k).word k (p.side.sign * ρ) 0).cum p.side.opp r) = 0
      linear_combination (-1) * h1
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 h2
    · linarith
  refine ⟨ready_of_cum (word_ordered _ _ _ _) fun s =>
      pword_legal hp hk hb u θ hρ hy hleg le_rfl (hz0 s), hρ, word_abs_xL _ _ _ _,
    word_abs_xR _ _ _ _, mem_sites_word.2 (Or.inl rfl), ?_, fun x hx => ?_, fun r hr hrρ =>
      pword_legal hp hk hb u θ hρ hy hleg hr (hnear r hr hrρ), ?_, fun r hr => ?_⟩
  · -- a genuine jump at the origin of the pocket coordinate
    refine mem_sites_word.2 (Or.inr ⟨?_, ?_, ?_⟩)
    · rw [← mul_assoc, sign_sq', one_mul]; exact hρ
    · rw [hsum0]
      intro heq
      have h1 : outL (pst hp (b.word k u θ) k).value p.side 0 = p.side.sign * lam k := by
        rw [← pst_flank hp (k := k) (b.word k u θ)]
        unfold outL Side.select
        cases p.side <;> simp [Side.opp, heq]
      -- just inside, the data are the flank value
      have hev : ∀ᶠ r in 𝓝[<] ρ, p.side.sign * (ρ - r) ∉ (pst hp (b.word k u θ) k).changes ∧
          (pst hp (b.word k u θ) k).value (p.side.sign * (ρ - r)) = p.side.sign * lam k := by
        rw [← h1]
        have hc : ContinuousAt (fun r : ℝ => p.side.sign * (ρ - r)) ρ := by fun_prop
        have h0 : p.side.sign * (ρ - ρ) = 0 := by rw [sub_self, mul_zero]
        rcases hs : p.side with _ | _
        · have ht : Tendsto (fun r : ℝ => p.side.sign * (ρ - r)) (𝓝[<] ρ) (𝓝[<] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ρ))
              rwa [h0] at this
            · filter_upwards [self_mem_nhdsWithin] with r hr
              have : r < ρ := hr
              show p.side.sign * (ρ - r) < 0
              rw [hs]; simp only [Side.sign]; linarith
          have := ht.eventually (eventually_limL hval 0)
          rw [hs] at this
          simpa [outL, Side.select] using this
        · have ht : Tendsto (fun r : ℝ => p.side.sign * (ρ - r)) (𝓝[<] ρ) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio ρ))
              rwa [h0] at this
            · filter_upwards [self_mem_nhdsWithin] with r hr
              have : r < ρ := hr
              show 0 < p.side.sign * (ρ - r)
              rw [hs]; simp only [Side.sign]; linarith
          have := ht.eventually (eventually_limR hval 0)
          rw [hs] at this
          simpa [outL, Side.select] using this
      obtain ⟨r, ⟨hr1, hr2⟩, hr3, hr4⟩ := (hev.and
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (lt_mem_nhds hρ)))).exists
      have h2 := lim_eq_of_notMem hval hr1
      have h3 := pword_legal hp hk hb u θ hρ hy hleg (s := p.side.opp) (le_of_lt hr4)
        (hnear r (le_of_lt hr4) hr3)
      rw [hflank r (le_of_lt hr4) ?_] at h3
      · exact lt_irrefl _ h3
      · have e : p.side.opp.sign * r + p.side.sign * ρ = p.side.sign * (ρ - r) := by
          rw [opp_sign]; ring
        rw [e, ← hr2]
        unfold outL Side.select
        split_ifs
        · exact h2.1
        · exact h2.2
    · rw [hsum0]
      exact (changes_finite hp _).mem_toFinset.2 (mem_insert _ _)
  · rcases mem_sites_word.1 hx with h | ⟨h1, -, h3⟩
    · rw [h, abs_zero]; exact hρ.le
    · have h4 : 0 ≤ p.side.sign * (x + p.side.sign * ρ) := by
        rcases (changes_finite hp _).mem_toFinset.1 h3 with h | ⟨h, -⟩
        · rw [h, mul_zero]
        · exact le_of_lt h
      have h5 : |x| = p.side.opp.sign * x := by
        rw [opp_sign] at h1 ⊢
        rcases hs : p.side with _ | _ <;> rw [hs] at h1 <;> simp only [Side.sign] at h1 ⊢
        · rw [abs_of_pos (by linarith)]; ring
        · rw [abs_of_neg (by linarith)]; ring
      rw [h5, opp_sign]
      have e : p.side.sign * (x + p.side.sign * ρ) = p.side.sign * x + ρ := by
        rw [mul_add, ← mul_assoc, sign_sq', one_mul]
      rw [e] at h4
      linarith
  · refine hflank ρ hρ.le ?_
    rw [hsum0]
    exact pst_flank hp _
  · have hopp : p.side.opp.opp = p.side := by cases p.side <;> rfl
    rw [hopp]
    refine pword_legal hp hk hb u θ hρ hy hleg hr ?_
    show 0 < p.side.sign * (p.side.sign * r + p.side.sign * ρ)
    have e : p.side.sign * (p.side.sign * r + p.side.sign * ρ) =
        p.side.sign * p.side.sign * (r + ρ) := by ring
    rw [e, sign_sq', one_mul]
    linarith

end Read

end IGBlueprint.Lib.N5_2Fin
