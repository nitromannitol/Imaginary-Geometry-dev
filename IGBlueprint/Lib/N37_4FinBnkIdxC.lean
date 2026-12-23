import IGBlueprint.Lib.N37_4FinBnkTwB

/-!
# Node 37.4, `IndexStep`: valid heights from boundary values

`valid_left`: the boundary values of valid heights on the left side. `valid_near`: valid heights are bounded near the opening. `valid_of_vals`: a
harmonic function with the boundary values of two adjacent forces, which is bounded near the opening, has valid heights. `idx_heights`: valid heights
go to a view which is pulled back by an edge map.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open QuantumZipper (H)

/-- The boundary values of valid heights on the left side. -/
theorem valid_left {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) {x : ℝ} (hx : x ∈ d.I) (h0 : x < 0) :
    Tendsto u (𝓝[H] (x : ℂ)) (𝓝 (-lam d.k * (1 + d.l))) := by
  obtain ⟨ρ, hρ, h1⟩ := N37_3.tendsto_of_reflects hd.2.2.2.2.2.2.2 hx
  have h2 := h1 x ⟨by linarith, by linarith⟩
  have h3 := (N4_1.mean_spec' d.k d.word).2.2 x (by
    show x ∉ (Word.adjacent d.l d.r).marks
    rw [N6_3Nest.adj_marks]; exact h0.ne)
  have h4 : d.word.heights d.k x = -lam d.k * (1 + d.l) := by
    show (Word.adjacent d.l d.r).heights d.k x = _
    rw [N15_5Fin.heights_adjacent d.k d.l d.r h0.ne, ite_eq_left h0]
  rw [h4] at h3
  have h5 := h2.add h3
  rw [zero_add] at h5
  refine h5.congr fun z => ?_
  show u z - d.word.mean d.k z + d.word.mean d.k z = u z
  ring

/-- Valid heights are bounded near the opening. -/
theorem valid_near {d : RootData} {u : ℂ → ℝ} (hd : d.valid u) : ∃ K, ∀ᶠ z in 𝓝[H] ((0 : ℝ) : ℂ), |u z| ≤ K := by
  obtain ⟨ρ, hρ, h1⟩ := N37_3.tendsto_of_reflects hd.2.2.2.2.2.2.2 hd.2.2.2.1
  obtain ⟨-, ⟨Cm, m2⟩, -⟩ := N4_1.mean_spec' d.k d.word
  have h2 := (h1 0 ⟨by linarith, by linarith⟩).eventually (ball_mem_nhds 0 one_pos)
  refine ⟨1 + Cm, ?_⟩
  filter_upwards [h2, self_mem_nhdsWithin] with z a1 a2
  rw [Real.dist_eq, sub_zero] at a1
  have a3 : |u z - d.word.mean d.k z| < 1 := a1
  have a4 := abs_add_le (u z - d.word.mean d.k z) (d.word.mean d.k z)
  rw [sub_add_cancel] at a4
  linarith [m2 z a2]

/-- **Valid heights from the boundary values.** -/
theorem valid_of_vals {q l r : ℝ} {I : Set ℝ} {u : ℂ → ℝ} (hq : flowing q) (hI : IsOpen I) (hoc : OrdConnected I) (h0 : (0 : ℝ) ∈ I)
    (hl : -2 < l) (hr : -2 < r) (hu : Harmonic H u) (hR : ∀ x ∈ I, 0 < x → Tendsto u (𝓝[H] (x : ℂ)) (𝓝 (lam q * (1 + r))))
    (hL : ∀ x ∈ I, x < 0 → Tendsto u (𝓝[H] (x : ℂ)) (𝓝 (-lam q * (1 + l)))) (hK : ∃ K, ∀ᶠ z in 𝓝[H] ((0 : ℝ) : ℂ), |u z| ≤ K) :
    RootData.valid ⟨q, l, r, I⟩ u := by
  obtain ⟨K, hK⟩ := hK
  obtain ⟨ε, hε, hεI⟩ := Metric.isOpen_iff.1 hI 0 h0
  have hball : ∀ x : ℝ, |x| < ε → x ∈ I := fun x hx => hεI (by rw [mem_ball, Real.dist_eq, sub_zero]; exact hx)
  set w : Word := Word.adjacent l r with hw
  obtain ⟨m1, ⟨Cm, m2⟩, m3⟩ := N4_1.mean_spec' q w
  have hG : Harmonic H (u - w.mean q) := hu.sub m1
  have hGz : ∀ x ∈ I, x ≠ 0 → Tendsto (u - w.mean q) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    intro x hx hx0
    have h2 := m3 x (fun h => hx0 (N15_5Fin.adjacent_marks _ _ h))
    rw [hw, N15_5Fin.heights_adjacent _ _ _ hx0, ← hw] at h2
    have h3 : Tendsto u (𝓝[H] (x : ℂ)) (𝓝 (if x < 0 then -lam q * (1 + l) else lam q * (1 + r))) := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · rw [ite_eq_left h]; exact hL x hx h
      · rw [ite_eq_right (not_lt.2 h.le)]; exact hR x hx h
    have h4 := h3.sub h2
    rw [sub_self] at h4
    exact h4
  have hsh : ∀ (x : ℝ) {z : ℂ}, z ∈ H → z + x ∈ H := fun x z hz => by
    show 0 < (z + x).im
    simpa using (show 0 < z.im from hz)
  have hGs : ∀ x ρ : ℝ, Harmonic (halfDisk ρ) fun z => (u - w.mean q) (z + x) := fun x ρ z hz =>
    N4_1.harmonicAt_comp (f := fun z : ℂ => z + x) (hG _ (hsh x hz.1)) (by fun_prop)
  have hts : ∀ x y : ℝ, Tendsto (fun z : ℂ => z + x) (𝓝[H] (y : ℂ)) (𝓝[H] ((y + x : ℝ) : ℂ)) := fun x y => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with z hz using hsh x hz⟩
    push_cast
    exact ((by fun_prop : Continuous fun z : ℂ => z + x).tendsto (y : ℂ)).mono_left nhdsWithin_le_nhds
  refine ⟨hq, hI, hoc, h0, hl, hr, hu, fun x hx => ?_⟩
  show ∃ ρ > 0, oddAcross ρ fun z => (u - w.mean q) (z + x)
  by_cases hx0 : x = 0
  · subst hx0
    have h2 : ∀ᶠ z in 𝓝[H] ((0 : ℝ) : ℂ), |(u - w.mean q) z| ≤ K + Cm := by
      filter_upwards [hK, self_mem_nhdsWithin] with z hz hzH
      rw [Pi.sub_apply]
      exact (abs_sub _ _).trans (add_le_add hz (m2 z hzH))
    obtain ⟨ρ', hρ', hb⟩ := Metric.mem_nhdsWithin_iff.1 h2
    set ρ := min ρ' ε with hρ
    have hρ0 : 0 < ρ := lt_min hρ' hε
    refine ⟨ρ, hρ0, (N26_2.removable_access ρ hρ0 _ (hGs 0 ρ) (fun s hs => ⟨|K + Cm| + 1, by positivity, fun z hz => ?_⟩) 0 ⟨by linarith, hρ0⟩
      fun y hy hy0 => ?_).2⟩
    · have hzb : z + ((0 : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) ρ' ∩ H := by
        refine ⟨?_, hsh 0 hz.1⟩
        have := hz.2
        rw [Complex.ofReal_zero, add_zero]
        exact ball_subset_ball (hs.2.le.trans (min_le_left _ _)) this
      have h4 : |(u - w.mean q) (z + ((0 : ℝ) : ℂ))| ≤ K + Cm := hb hzb
      have h5 : (0 : ℝ) ≤ max 0 (-Real.log z.im) := le_max_left _ _
      have h6 := le_abs_self (K + Cm)
      have h7 := abs_nonneg (K + Cm)
      nlinarith
    · have hyI : y ∈ I := hball y ((abs_lt.2 hy).trans_le (min_le_right _ _))
      exact (hGz (y + 0) (by rwa [add_zero]) (by rwa [add_zero])).comp (hts 0 y)
  · obtain ⟨δ, hδ, hδI⟩ := Metric.isOpen_iff.1 (hI.sdiff (isClosed_singleton (x := (0 : ℝ)))) x ⟨hx, hx0⟩
    refine ⟨δ / 2, half_pos hδ, N30_4Fin.odd_of_tendsto (hGs x δ) (fun y hy => ?_) ⟨half_pos hδ, half_lt_self hδ⟩⟩
    have h2 : y + x ∈ I \ {0} := hδI (by rw [mem_ball, Real.dist_eq, add_sub_cancel_right]; exact abs_lt.2 hy)
    exact (hGz (y + x) h2.1 h2.2).comp (hts x y)

/-- **The heights go to a pulled back view.** `w` is the transition map, with the real values `y`. -/
theorem idx_heights {C : Window} {v c : SlitView} (hv : v.valid C) (hc : c.valid C) {w : ℂ → ℂ} {y : ℝ → ℝ} (E : Edge w c.I)
    (hlim : ∀ x ∈ c.I, Tendsto w (𝓝[H] (x : ℂ)) (𝓝[H] (y x : ℂ))) (hyI : ∀ x ∈ c.I, y x ∈ v.I) (hy : StrictMonoOn y c.I) (hy0 : y 0 = 0)
    (he : ∀ z ∈ H, localCoord c.f z = localCoord v.f (w z)) {p : Seed} {φ l r : ℝ} {L : ℂ → ℂ} {α : ℂ → ℝ} {M : Fld C}
    (hM : HarmonicDist M (points C)) (hL : bankHeights v p φ l r L α M) : ∃ L' α', bankHeights c p φ l r L' α' M := by
  obtain ⟨hL, hval⟩ := hL
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  have h0 : (0 : ℝ) ∈ c.I := hc.2.2.2.1
  obtain ⟨ω, o1, o2, o3⟩ := E.exists_turn ⟨0, h0⟩
  have hl : c.lifts (fun z => L (w z)) fun z => α (w z) + ω z := by
    have h1 := N14_1.lift_comp_on hHo hHo (view_conf hv).1 E.diff E.maps hL.2.2 ⟨o1, o2⟩
    refine ⟨hL.1.comp E.diff E.maps, fun z hz => ?_, h1.1, fun z hz => ?_⟩
    · rw [he z hz]; exact hL.2.1 _ (E.maps hz)
    · have h2 : localCoord c.f =ᶠ[𝓝 z] localCoord v.f ∘ w := by
        filter_upwards [hHo.mem_nhds hz] with u hu using he u hu
      rw [h2.deriv_eq]; exact h1.2 z hz
  refine ⟨_, _, hl, ?_⟩
  obtain ⟨-, -, k1⟩ := field_rep (p := p) (φ := φ) hv hL (N30_2Fin.HD.mono hM hv.1)
  obtain ⟨m1, -, k2⟩ := field_rep (p := p) (φ := φ) hc hl (N30_2Fin.HD.mono hM hc.1)
  set u := hvalue (viewField v p φ L α M) with hu
  set u' := hvalue (viewField c p φ (fun z => L (w z)) (fun z => α (w z) + ω z) M) with hu'
  have hval' : RootData.valid ⟨p.q, l, r, v.I⟩ u := hval
  have key : ∀ z ∈ H, u' z = u (w z) - p.σ * ω z := fun z hz => by
    rw [k2 z hz, k1 _ (E.maps hz), he z hz]
    unfold viewShift; ring
  have lim : ∀ x ∈ c.I, ∀ b : ℝ, Tendsto u (𝓝[H] (y x : ℂ)) (𝓝 b) → Tendsto u' (𝓝[H] (x : ℂ)) (𝓝 b) := fun x hx b hb => by
    have h1 := (hb.comp (hlim x hx)).sub ((o3 x hx).const_mul p.σ)
    rw [mul_zero, sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using (key z hz).symm
  show RootData.valid ⟨p.q, l, r, c.I⟩ u'
  refine valid_of_vals hval'.1 hc.2.1 hc.2.2.1 h0 hval'.2.2.2.2.1 hval'.2.2.2.2.2.1 m1 (fun x hx hx0 => ?_) (fun x hx hx0 => ?_) ?_
  · exact lim x hx _ (valid_right hval' (hyI x hx) (by rw [← hy0]; exact hy h0 hx hx0))
  · exact lim x hx _ (valid_left hval' (hyI x hx) (by rw [← hy0]; exact hy hx h0 hx0))
  · obtain ⟨K, hK⟩ := valid_near hval'
    have h1 := hlim 0 h0
    rw [hy0] at h1
    refine ⟨K + |p.σ| * 1, ?_⟩
    filter_upwards [h1.eventually hK, (o3 0 h0).eventually (ball_mem_nhds 0 one_pos), self_mem_nhdsWithin] with z a1 a2 hz
    rw [Real.dist_eq, sub_zero] at a2
    rw [key z hz]
    have a3 := mul_le_mul_of_nonneg_left a2.le (abs_nonneg p.σ)
    rw [← abs_mul] at a3
    exact (abs_sub _ _).trans (add_le_add a1 a3)

end IGBlueprint.Lib.N37_4Fin
