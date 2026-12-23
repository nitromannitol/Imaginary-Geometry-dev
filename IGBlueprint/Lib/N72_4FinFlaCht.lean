import IGBlueprint.Lib.N72_4FinMrgPts
import IGBlueprint.Lib.N39_2FinPtKoe
import IGBlueprint.Lib.N65_1FinArmCht

/-!
# Node 72.4, part 1 of `Merge` (`FlatStep`): charts of a window with a flat side

`Bd`: the half disc with its open diameter. `exists_K`: a window with the flat side `J` has a chart from `Bd` which sends `0` to a given point of `J`.
`sym_of_half`: a conformal map of the half disc which is continuous on `Bd` and real on the diameter is a real symmetric chart. `arg_eq`: its argument is the
one which goes to `0` at `0`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N72_4Fin.Mg.Fla

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N63_6Fin (Sym)
open IGBlueprint.Lib.N39_2Fin (mo mo_den mo_mem mo_neg mo_injOn hasDerivAt_mo mo_zero)

/-- The upper half of the unit disc with the open diameter. -/
def Bd : Set ℂ := {u | 0 ≤ u.im ∧ ‖u‖ < 1}

theorem half_Bd : halfDisk 1 ⊆ Bd := fun _ hu => ⟨le_of_lt hu.1, mem_ball_zero_iff.1 hu.2⟩
theorem Bd_ball {u : ℂ} (hu : u ∈ Bd) : u ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 hu.2
theorem zero_Bd : (0:ℂ) ∈ Bd := ⟨le_rfl, by simp⟩
theorem Bd_cases {u : ℂ} (hu : u ∈ Bd) : u ∈ halfDisk 1 ∨ ∃ t ∈ Ioo (-1:ℝ) 1, u = t := by
  rcases hu.1.lt_or_eq with h | h
  · exact .inl ⟨h, Bd_ball hu⟩
  · refine .inr ⟨u.re, abs_lt.1 ((abs_re_le_norm u).trans_lt hu.2), Complex.ext rfl (by simp [← h])⟩

theorem real_Bd {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) : (t:ℂ) ∈ Bd := ⟨by simp, by rw [norm_real, Real.norm_eq_abs]; exact abs_lt.2 ht⟩

theorem hbc_eq : hbc 0 1 = Bd := by unfold hbc Bd; simp
theorem hb_eq1 : points (hb 0 1) = halfDisk 1 := by
  ext u; rw [mem_hb]; simp only [ofReal_zero, sub_zero]
  exact ⟨fun h => ⟨h.1, mem_ball_zero_iff.2 h.2⟩, fun h => ⟨h.1, mem_ball_zero_iff.1 h.2⟩⟩

/-! ### The Möbius map -/

variable {t : ℝ}

theorem norm_t (ht : t ∈ Ioo (-1:ℝ) 1) : ‖(t:ℂ)‖ < 1 := (real_Bd ht).2

theorem mo_im (ht : t ∈ Ioo (-1:ℝ) 1) (u : ℂ) : (mo t u).im = u.im * (1 - t^2) / normSq (1 + (t:ℂ) * u) := by
  unfold mo
  rw [conj_ofReal, div_im]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re, one_im]
  ring

theorem mo_pos (ht : t ∈ Ioo (-1:ℝ) 1) {u : ℂ} (hu : ‖u‖ < 1) : 0 < (1 - t^2) / normSq (1 + (t:ℂ) * u) := by
  have h := mo_den (norm_t ht) hu
  rw [conj_ofReal] at h
  refine div_pos ?_ (normSq_pos.2 h)
  nlinarith [ht.1, ht.2]

theorem mo_Bd (ht : t ∈ Ioo (-1:ℝ) 1) {u : ℂ} (hu : u ∈ Bd) : mo t u ∈ Bd := by
  refine ⟨?_, mo_mem (norm_t ht) hu.2⟩
  rw [mo_im ht, mul_div_assoc]; exact mul_nonneg hu.1 (mo_pos ht hu.2).le

theorem mo_half (ht : t ∈ Ioo (-1:ℝ) 1) {u : ℂ} (hu : u ∈ halfDisk 1) : mo t u ∈ halfDisk 1 := by
  have h := half_Bd hu
  refine ⟨?_, mem_ball_zero_iff.2 (mo_mem (norm_t ht) h.2)⟩
  show 0 < (mo t u).im
  rw [mo_im ht, mul_div_assoc]; exact mul_pos hu.1 (mo_pos ht h.2)

theorem mo_real (ht : t ∈ Ioo (-1:ℝ) 1) {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) : ∃ s' ∈ Ioo (-1:ℝ) 1, mo t s = s' := by
  rcases Bd_cases (mo_Bd ht (real_Bd hs)) with h | h
  · have h1 : 0 < (mo t s).im := h.1
    rw [mo_im ht, ofReal_im, zero_mul, zero_div] at h1; exact absurd h1 (lt_irrefl _)
  · exact h

theorem neg_t (ht : t ∈ Ioo (-1:ℝ) 1) : -t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem mo_back (ht : t ∈ Ioo (-1:ℝ) 1) {u : ℂ} (hu : ‖u‖ < 1) : mo t (mo ((-t : ℝ) : ℂ) u) = u := by
  have h := mo_neg (norm_t (neg_t ht)) hu
  rwa [ofReal_neg, neg_neg, ← ofReal_neg] at h

/-! ### The chart -/

/-- A chart of the window `V` with the flat side `J`, with `0` at `y₀`. -/
structure Kh (V : Window) (J : Set ℝ) (y₀ : ℝ) (K : ℂ → ℂ) : Prop where
  cont : ContinuousOn K Bd
  inj : InjOn K Bd
  diff : DifferentiableOn ℂ K (halfDisk 1)
  im1 : K '' halfDisk 1 = points V
  im2 : K '' rj (Ioo (-1) 1) = rj J
  zero : K 0 = y₀

theorem exists_K {V : Window} {J : Set ℝ} (h : Flt V J) {y₀ : ℝ} (hy : y₀ ∈ J) : ∃ K, Kh V J y₀ K := by
  obtain ⟨κ, h1, h2, h3, h4, h5⟩ := h.chart
  rw [hbc_eq] at h1 h2
  rw [hb_eq1] at h3 h4
  obtain ⟨_, ⟨t, ht, rfl⟩, hty⟩ : (y₀:ℂ) ∈ κ '' rj (Ioo (-1) 1) := h5 ▸ ⟨y₀, hy, rfl⟩
  have hd : ∀ u ∈ Bd, HasDerivAt (mo t) _ u := fun u hu => hasDerivAt_mo (norm_t ht) hu.2
  refine ⟨κ ∘ mo t, h1.comp (fun u hu => (hd u hu).continuousAt.continuousWithinAt) fun u hu => mo_Bd ht hu,
    h2.comp ((mo_injOn (norm_t ht)).mono fun u hu => Bd_ball hu) fun u hu => mo_Bd ht hu,
    h3.comp (fun u hu => (hd u (half_Bd hu)).differentiableAt.differentiableWithinAt) fun u hu => mo_half ht hu, ?_, ?_, ?_⟩
  · rw [image_comp, ← h4]
    congr 1
    refine Subset.antisymm (image_subset_iff.2 fun u hu => mo_half ht hu) fun u hu => ⟨_, mo_half (neg_t ht) hu, mo_back ht (half_Bd hu).2⟩
  · rw [image_comp, ← h5]
    congr 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      obtain ⟨s', hs', e⟩ := mo_real ht hs
      exact ⟨s', hs', e.symm⟩
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨s', hs', e⟩ := mo_real (neg_t ht) hs
      exact ⟨s', ⟨s', hs', rfl⟩, by rw [← e]; exact mo_back ht (real_Bd hs).2⟩
  · show κ (mo t 0) = y₀
    rw [mo_zero]; exact hty

variable {V : Window} {J : Set ℝ} {y₀ : ℝ} {K : ℂ → ℂ}

theorem Kh.maps (h : Kh V J y₀ K) {u : ℂ} (hu : u ∈ halfDisk 1) : K u ∈ points V := h.im1 ▸ mem_image_of_mem K hu

theorem Kh.real (h : Kh V J y₀ K) {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) : ∃ y ∈ J, K s = y := by
  have : K s ∈ rj J := h.im2 ▸ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  obtain ⟨y, hy, e⟩ := this
  exact ⟨y, hy, e.symm⟩

theorem Kh.bd (h : Kh V J y₀ K) {u : ℂ} (hu : u ∈ Bd) : K u ∈ dJ V J := by
  rcases Bd_cases hu with h1 | ⟨s, hs, rfl⟩
  · exact .inl (h.maps h1)
  · obtain ⟨y, hy, e⟩ := h.real hs
    exact .inr ⟨y, hy, e.symm⟩

theorem Kh.surj (h : Kh V J y₀ K) {w : ℂ} (hw : w ∈ dJ V J) : ∃ u ∈ Bd, K u = w := by
  rcases hw with hw | hw
  · rw [← h.im1] at hw
    obtain ⟨u, hu, e⟩ := hw
    exact ⟨u, half_Bd hu, e⟩
  · rw [← h.im2] at hw
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := hw
    exact ⟨s, real_Bd hs, e⟩

/-! ### Symmetric charts -/

/-- **A conformal map of the half disc which is real on the diameter.** -/
theorem sym_of_half {F : ℂ → ℂ} (hc : ContinuousOn F Bd) (hi : InjOn F (halfDisk 1)) (hd : DifferentiableOn ℂ F (halfDisk 1)) (hm : MapsTo F (halfDisk 1) H)
    (hr : ∀ s ∈ Ioo (-1:ℝ) 1, (F s).im = 0) (h0 : F 0 = 0) : ∃ L θ, Sym L θ ∧ EqOn L F Bd := by
  have hb : ball ((0:ℝ):ℂ) 1 = ball (0:ℂ) 1 := by rw [ofReal_zero]
  have hh : H ∩ ball ((0:ℝ):ℂ) 1 = halfDisk 1 := by rw [hb]; rfl
  have hh' : ball ((0:ℝ):ℂ) 1 ∩ H = halfDisk 1 := by rw [inter_comm, hh]
  have mem : ∀ s : ℝ, (s:ℂ) ∈ ball ((0:ℝ):ℂ) 1 → s ∈ Ioo (-1:ℝ) 1 := fun s hs => by
    rw [hb, mem_ball_zero_iff, norm_real, Real.norm_eq_abs] at hs; exact abs_lt.1 hs
  have hlim : ∀ s ∈ Ioo (-1:ℝ) 1, Tendsto F (𝓝[halfDisk 1] (s:ℂ)) (𝓝 (F s)) := fun s hs =>
    (hc _ (real_Bd hs)).mono_left (nhdsWithin_mono _ half_Bd)
  obtain ⟨G, S, he⟩ := N27_1Fin.exists_flat_ext (φ := F) (x := 0) one_pos (by rwa [hh]) (by rwa [hh]) (by rwa [hh]) (fun s hs => by
    rw [hh']
    have h1 := (continuous_im.tendsto _).comp (hlim s (mem s hs))
    rwa [hr s (mem s hs)] at h1)
  rw [hh] at he
  have key : EqOn G F Bd := fun u hu => by
    rcases Bd_cases hu with h | ⟨s, hs, rfl⟩
    · exact he h
    · have hsb : (s:ℂ) ∈ ball (0:ℂ) 1 := Bd_ball hu
      have := N65_1Fin.disk_bot hsb
      have a1 : Tendsto G (𝓝[halfDisk 1] (s:ℂ)) (𝓝 (G s)) :=
        ((S.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (hb ▸ hsb))).tendsto).mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique a1 ((hlim s hs).congr' (eventually_nhdsWithin_of_forall fun w hw => (he hw).symm))
  obtain ⟨θ, hθ⟩ := N63_6Fin.to_sym (Q := G) ⟨one_pos, hb ▸ S.diff, hb ▸ S.inj, fun t ht => S.real _ (by
    rw [hb, mem_ball_zero_iff, norm_real, Real.norm_eq_abs]; exact ht) (ofReal_im t), fun z hz h => S.up z (hb ▸ hz) h, by rw [key zero_Bd, h0]⟩
  exact ⟨G, θ, hθ, key⟩

theorem half_open : IsOpen (halfDisk 1) := N1_1.isOpen_H.inter isOpen_ball

theorem half_conn : IsPreconnected (halfDisk 1) :=
  ((convex_halfSpace_gt Complex.imLm.isLinear 0).inter (convex_ball (0:ℂ) 1)).isPreconnected

theorem zero_bot : (𝓝[halfDisk 1] (0:ℂ)).NeBot := by
  have := N65_1Fin.disk_bot (t := 0) (by simp); rwa [ofReal_zero] at this

theorem sym_arg0 {L θ : ℂ → ℂ} (S : Sym L θ) : Tendsto (fun u => (θ u).im) (𝓝[halfDisk 1] (0:ℂ)) (𝓝 0) := by
  have h1 : ContinuousAt θ 0 := S.thol.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have h2 := (continuous_im.tendsto _).comp h1.tendsto
  have h3 := S.realT (x := 0) (by norm_num)
  rw [ofReal_zero] at h3
  rw [h3] at h2
  exact h2.mono_left nhdsWithin_le_nhds

theorem sym_lift {L θ F : ℂ → ℂ} (S : Sym L θ) (h : EqOn L F (halfDisk 1)) : Lift (halfDisk 1) F fun u => (θ u).im :=
  ⟨S.lift.1, fun u hu => by rw [← h.deriv half_open hu]; exact S.lift.2 u hu⟩

/-- **The argument which goes to `0`.** -/
theorem arg_eq {F : ℂ → ℂ} {a b : ℂ → ℝ} (ha : Lift (halfDisk 1) F a) (hb : Lift (halfDisk 1) F b) (h1 : Tendsto a (𝓝[halfDisk 1] (0:ℂ)) (𝓝 0))
    (h2 : Tendsto b (𝓝[halfDisk 1] (0:ℂ)) (𝓝 0)) : EqOn a b (halfDisk 1) := by
  intro u hu
  have := zero_bot
  have h3 := h1.sub h2
  have h4 : Tendsto (fun v => a v - b v) (𝓝[halfDisk 1] (0:ℂ)) (𝓝 (a u - b u)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun v hv =>
      N29_1.arg_lifts_sub_const half_conn ha.1 hb.1 (fun z hz => ⟨ha.2 z hz, hb.2 z hz⟩) hu hv)
  have h5 := tendsto_nhds_unique h4 h3
  linarith

end IGBlueprint.Lib.N72_4Fin.Mg.Fla
