import IGBlueprint.Lib.PrintedP16CutoffK6A

/-!
# Components cut off by the path: the closing end (piece `K6`)

The rest of the path, normalized, has a cluster point `P` as the time tends to the cut time. `P` is
on the circle, is never a good point, and so `F P` is the tip. Every other point `Z` of the circle
is good: take a chord between two good points which separates `Z` from `P`; at a time at which the
rest of the path is on the side of `P`, the normalized chart map, which is close to the identity on
the chord, sends the side of `Z` into itself, and it extends across the circle there.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib

theorem cis_mul_conj (u v : ℝ) : cis u * conj (cis v) = cis (u - v) := by
  unfold cis
  rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem re_cis (u : ℝ) : (cis u).re = Real.cos u := Complex.exp_ofReal_mul_I_re u

theorem im_cis (u : ℝ) : (cis u).im = Real.sin u := Complex.exp_ofReal_mul_I_im u

theorem norm_cis_sub (u v : ℝ) : ‖cis u - cis v‖ ≤ |u - v| := by
  have h1 : cis u - cis v = cis v * (cis (u - v) - 1) := by
    unfold cis
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, norm_cis_one, one_mul, cis, mul_comm]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u - v)).trans_eq (Real.norm_eq_abs _)

theorem re_conj_le {n : ℂ} (hn : ‖n‖ = 1) (x y : ℂ) :
    (x * conj n).re - (y * conj n).re ≤ ‖x - y‖ := by
  have h1 := Complex.re_le_norm ((x - y) * conj n)
  rwa [norm_mul, Complex.norm_conj, hn, mul_one, sub_mul, Complex.sub_re] at h1

theorem sq_norm_sub {y n : ℂ} (hn : ‖n‖ = 1) :
    ‖y - n‖ ^ 2 = ‖y‖ ^ 2 - 2 * (y * conj n).re + 1 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, hn]
  ring

theorem convex_re_conj (n : ℂ) (c : ℝ) :
    Convex ℝ {y : ℂ | c < (y * conj n).re} ∧ Convex ℝ {y : ℂ | c ≤ (y * conj n).re} ∧
      Convex ℝ {y : ℂ | (y * conj n).re ≤ c} := by
  have hl : IsLinearMap ℝ fun y : ℂ => (y * conj n).re :=
    ⟨fun x y => by simp only [add_mul, Complex.add_re],
      fun a x => by simp only [smul_mul_assoc, Complex.smul_re]⟩
  exact ⟨convex_halfSpace_gt hl c, convex_halfSpace_ge hl c, convex_halfSpace_le hl c⟩

/-- The chart map tends to the circle where the normalized one does. -/
theorem AtCut.norm_psi_of_hmap {e : PlaneRay} {F : ℂ → ℂ} {S t : ℝ} (h : AtCut e F S) (ht : t < S)
    {l : Filter ℂ} (hl : ∀ᶠ x in l, x ∈ D) (hlim : Tendsto (fun x => ‖hmap e F t x‖) l (𝓝 1)) :
    Tendsto (fun x => ‖psi e F t x‖) l (𝓝 1) := by
  obtain ⟨o, a, ho, ha, -, hna⟩ := h.norm_aut ht
  have hk : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hlow : Tendsto (fun x => 1 - 4 / (1 - ‖a‖ ^ 2) * (1 - ‖hmap e F t x‖ ^ 2)) l (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 4 / (1 - ‖a‖ ^ 2))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (hlim.pow 2)))
    simpa using h1
  have hsq : Tendsto (fun x => ‖psi e F t x‖ ^ 2) l (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hl] with x hx
      have hp := (h.psi_mem ht hx).1.1
      set p := psi e F t x with hpdef
      have hq : ‖hmap e F t x‖ = ‖p - a‖ / ‖1 - conj a * p‖ := by
        rw [hmap, hna, Cutoff.norm_aut ho]
      have hden := norm_pos_iff.2 (aut_den ha hp.le)
      have h2 : ‖1 - conj a * p‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, Complex.norm_conj]
        have := mul_le_mul ha.le hp.le (norm_nonneg p) zero_le_one
        linarith
      have h3 : ‖p - a‖ = ‖hmap e F t x‖ * ‖1 - conj a * p‖ := by
        rw [hq, div_mul_cancel₀ _ hden.ne']
      have h4 := aut_sq a p
      rw [h3] at h4
      have hm1 : ‖hmap e F t x‖ < 1 := mem_D.1 ((h.hmap_props ht).2.2 hx)
      have h5 : 0 ≤ 1 - ‖hmap e F t x‖ ^ 2 := by nlinarith [norm_nonneg (hmap e F t x)]
      have h6 : ‖1 - conj a * p‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - conj a * p)]
      have h7 : (1 - ‖a‖ ^ 2) * (1 - ‖p‖ ^ 2) ≤ 4 * (1 - ‖hmap e F t x‖ ^ 2) := by
        rw [← h4]
        nlinarith [mul_le_mul_of_nonneg_right h6 h5]
      have h8 : 1 - ‖p‖ ^ 2 ≤ 4 / (1 - ‖a‖ ^ 2) * (1 - ‖hmap e F t x‖ ^ 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hk, mul_comm]
        exact h7
      linarith
    · filter_upwards [hl] with x hx
      have hp := (h.psi_mem ht hx).1.1
      nlinarith [norm_nonneg (psi e F t x)]
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

theorem k6 (h3 : K3) (h4 : K4) (h5 : K5) (hR : RestOff) : K6 := by
  intro e F S h
  have hS1 : S - 1 < S := by linarith
  have hch : ∀ t : ℝ, ∃ y : ℂ, t < S → y ∈ norm e F t '' rest e t S := fun t => by
    by_cases ht : t < S
    · obtain ⟨y, hy⟩ := (h.norm_rest ht).2.1.nonempty
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => (ht h').elim⟩
  choose y hy using hch
  have hle : map y (𝓝[<] S) ≤ 𝓟 (closedBall (0 : ℂ) 1) :=
    le_principal_iff.2 (mem_map.2 (mem_of_superset self_mem_nhdsWithin fun t ht =>
      (h.norm_rest ht).2.2 (hy t ht)))
  obtain ⟨P, hP1, hcl⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_mapClusterPt hle
  have hvis : ∀ N ∈ 𝓝 P, ∃ᶠ t in 𝓝[<] S, (norm e F t '' rest e t S ∩ N).Nonempty := fun N hN =>
    ((mapClusterPt_iff_frequently.1 hcl N hN).and_eventually self_mem_nhdsWithin).mono
      fun t ht => ⟨y t, hy t ht.2, ht.1⟩
  have hbad : ∀ t₀ < S, P ∉ D ∪ good e F S t₀ := fun t₀ ht₀ hP => by
    obtain ⟨N, hN, hev⟩ := hR e F S t₀ h ht₀ P hP
    obtain ⟨t, ⟨z, hz, hzN⟩, hd⟩ := ((hvis N hN).and_eventually hev).exists
    exact disjoint_left.1 hd hz hzN
  have hPc : P ∈ circle := by
    rcases (mem_closedBall_zero_iff.1 hP1).lt_or_eq with hl | hq
    · exact (hbad _ hS1 (Or.inl (mem_D.2 hl))).elim
    · exact mem_sphere_zero_iff_norm.2 hq
  have hPn : ‖P‖ = 1 := mem_sphere_zero_iff_norm.1 hPc
  have hPF : F P = e.η S := by_contra fun hne => by
    obtain ⟨t, ht, hg⟩ := h.good_of_ne_tip hPc hne
    exact hbad t ht (Or.inr hg)
  have harg : ∀ Z ∈ circle, cis Z.arg = Z := fun Z hZ => by
    have h1 := Complex.norm_mul_exp_arg_mul_I Z
    rwa [mem_sphere_zero_iff_norm.1 hZ, Complex.ofReal_one, one_mul] at h1
  have hmain : ∀ Z ∈ circle, Z ≠ P → ∃ t < S, Z ∈ good e F S t := by
    intro Z hZ hne
    have hZ1 : ‖Z‖ = 1 := mem_sphere_zero_iff_norm.1 hZ
    obtain ⟨u₀, hu₀⟩ : ∃ u, cis u = Z := ⟨_, harg Z hZ⟩
    have hPZ : 0 < ‖P - Z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
    set θ := min (‖P - Z‖ / 3) 1 with hθ
    have hθ0 : 0 < θ := lt_min (by linarith) one_pos
    have hθ1 : θ ≤ 1 := min_le_right _ _
    have hθ3 : θ ≤ ‖P - Z‖ / 3 := min_le_left _ _
    obtain ⟨v₁, hv₁, t₁, ht₁, hg₁⟩ := exists_good_angle h4 h (show u₀ < u₀ + θ by linarith)
    obtain ⟨v₂, hv₂, t₂, ht₂, hg₂⟩ := exists_good_angle h4 h (show u₀ - θ < u₀ by linarith)
    set t₀ := max t₁ t₂ with ht₀def
    have ht₀ : t₀ < S := max_lt ht₁ ht₂
    have hg₁' := h3 e F S t₁ t₀ h (le_max_left _ _) ht₀ hg₁
    have hg₂' := h3 e F S t₂ t₀ h (le_max_right _ _) ht₀ hg₂
    set m := (v₁ + v₂) / 2 with hmdef
    set δ := (v₁ - v₂) / 2 with hδdef
    have hδ0 : 0 < δ := by rw [hδdef]; linarith [hv₁.1, hv₂.2]
    have hδθ : δ < θ := by rw [hδdef]; linarith [hv₁.2, hv₂.1]
    have hmu : |u₀ - m| < δ := by
      rw [abs_lt, hmdef, hδdef]
      constructor <;> linarith [hv₁.1, hv₂.2]
    have hnn : ‖cis m‖ = 1 := norm_cis_one m
    set φ : ℂ → ℝ := fun w => (w * conj (cis m)).re - Real.cos δ with hφ
    have hφc : Continuous φ := by rw [hφ]; fun_prop
    have hφl : ∀ x w : ℂ, φ x - φ w ≤ ‖x - w‖ := fun x w => by
      have := re_conj_le hnn x w
      simp only [hφ]; linarith
    have hφZ : φ Z = Real.cos (u₀ - m) - Real.cos δ := by
      simp only [hφ, ← hu₀, cis_mul_conj, re_cis]
    have hφZ0 : 0 < φ Z := by
      rw [hφZ, ← Real.cos_abs (u₀ - m), sub_pos]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_gt_three]) hmu
    have hφZ1 : φ Z ≤ 1 / 2 := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := δ)
      have h2 := Real.cos_le_one (u₀ - m)
      have h3' : δ ^ 2 ≤ 1 := by nlinarith
      rw [hφZ]; linarith
    have hcap : ∀ w : ℂ, ‖w‖ ≤ 1 → 0 ≤ φ w → ‖w - Z‖ ≤ 2 * θ := fun w hw hw0 => by
      have h1 : ‖w - cis m‖ ≤ δ := by
        refine (sq_le_sq₀ (norm_nonneg _) hδ0.le).1 ?_
        have h2 := Real.one_sub_sq_div_two_le_cos (x := δ)
        have h3' : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
        rw [sq_norm_sub hnn]
        simp only [hφ] at hw0
        linarith
      have h4' : ‖cis m - Z‖ ≤ δ := by
        rw [← hu₀]
        exact (norm_cis_sub _ _).trans (by rw [abs_sub_comm]; exact hmu.le)
      have := norm_sub_le_norm_sub_add_norm_sub w (cis m) Z
      linarith
    have hφP : φ P < 0 := by
      by_contra hc
      have := hcap P hPn.le (not_lt.1 hc)
      linarith
    have hends : ∀ c : ℂ, ‖c‖ ≤ 1 → φ c = 0 → c ∈ D ∪ good e F S t₀ := fun c hc hc0 => by
      rcases hc.lt_or_eq with hl | hq
      · exact Or.inl (mem_D.2 hl)
      right
      set w := c * conj (cis m) with hw
      have hwn : ‖w‖ = 1 := by rw [hw, norm_mul, Complex.norm_conj, hnn, hq, one_mul]
      have hwre : w.re = Real.cos δ := by
        simp only [hφ] at hc0; linarith
      have hcw : c = w * cis m := by
        rw [hw, mul_assoc, mul_comm (conj (cis m)), Complex.mul_conj,
          Complex.normSq_eq_norm_sq, hnn]
        simp
      have hwim : w.im ^ 2 = Real.sin δ ^ 2 := by
        have h1 : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hwn, one_pow]
        rw [Complex.normSq_apply, hwre] at h1
        nlinarith [Real.sin_sq_add_cos_sq δ]
      have hmul : ∀ a b : ℝ, cis a * cis b = cis (a + b) := fun a b => by
        unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hwim with h1 | h1
      · have h2 : w = cis δ := Complex.ext (by rw [re_cis, hwre]) (by rw [im_cis, h1])
        have h3' : c = cis v₁ := by
          rw [hcw, h2, hmul]; congr 1; rw [hδdef, hmdef]; ring
        rw [h3']; exact hg₁'
      · have h2 : w = cis (-δ) :=
          Complex.ext (by rw [re_cis, hwre, Real.cos_neg]) (by rw [im_cis, h1, Real.sin_neg])
        have h3' : c = cis v₂ := by
          rw [hcw, h2, hmul]; congr 1; rw [hδdef, hmdef]; ring
        rw [h3']; exact hg₂'
    set r₀ := φ Z / 4 with hr₀def
    have hr₀ : 0 < r₀ := by rw [hr₀def]; linarith
    have hLc : IsCompact (closedBall (0 : ℂ) 1 ∩ {w | φ w = 0}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_eq hφc continuous_const)
    have hLev : ∀ᶠ t in 𝓝[<] S, ∀ w ∈ closedBall (0 : ℂ) 1 ∩ {w | φ w = 0},
        w ∉ norm e F t '' rest e t S ∧
          (w ∈ D → ∃ x ∈ D, hmap e F t x = w ∧ ‖x - w‖ ≤ r₀) := by
      refine eventually_compact hLc _ fun c hc => ?_
      have hc1 := mem_closedBall_zero_iff.1 hc.1
      have hc' := hends c hc1 hc.2
      obtain ⟨N₁, hN₁, hunif, -, hev⟩ := h5 e F S t₀ h ht₀ c hc'
      obtain ⟨N₂, hN₂, hev₂⟩ := hR e F S t₀ h ht₀ c hc'
      obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (inter_mem hN₁ hN₂)
      set r' := min r r₀ with hr'def
      have hr' : 0 < r' := lt_min hr hr₀
      have hsub : ball c r' ⊆ N₁ ∩ N₂ := (ball_subset_ball (min_le_left _ _)).trans hrN
      refine ⟨ball c (r' / 2), ball_mem_nhds _ (by positivity), ?_⟩
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (r' / 4) (by positivity), hev, hev₂,
        self_mem_nhdsWithin] with t hu hs hd htS w hw
      refine ⟨fun hwK => disjoint_left.1 hd hwK (hsub (ball_subset_ball (by linarith) hw)).2,
        fun hwD => ?_⟩
      obtain ⟨hd', hi, hm'⟩ := h.hmap_props htS
      obtain ⟨x, hx, hxw, hn⟩ := near_preimage hd' hi hm' hr' hc1
        (fun x hx => by
          rw [norm_sub_rev, ← dist_eq_norm]; exact hu x ⟨(hsub hx.1).1, hx.2⟩)
        (fun x hx => hs.1 ⟨(hsub hx.1).1, hx.2⟩) w ⟨hw, hwD⟩
      have : r' ≤ r₀ := min_le_right _ _
      exact ⟨x, hx, hxw, by linarith⟩
    set x₀ : ℂ := ((1 - φ Z / 2 : ℝ) : ℂ) * Z with hx₀def
    have hx₀D : x₀ ∈ D := by
      rw [mem_D, hx₀def, norm_mul, hZ1, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
      linarith
    have hx₀φ : r₀ < φ x₀ := by
      have h1 : φ x₀ = φ Z - φ Z / 2 * (φ Z + Real.cos δ) := by
        simp only [hφ, hx₀def, mul_assoc, Complex.re_ofReal_mul]; ring
      have h2 : φ Z + Real.cos δ ≤ 1 := by
        rw [hφZ]; linarith [Real.cos_le_one (u₀ - m)]
      have h3' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ φ Z / 2 by linarith)
      rw [h1, hr₀def]; linarith
    have hx₀lim : Tendsto (fun t => hmap e F t x₀) (𝓝[<] S) (𝓝 x₀) := by
      obtain ⟨N, hN, hunif, -⟩ := h5 e F S t₀ h ht₀ x₀ (Or.inl hx₀D)
      exact hunif.tendsto_at ⟨mem_of_mem_nhds hN, hx₀D⟩
    have hfreq := hvis {w | φ w < 0} ((isOpen_lt hφc continuous_const).mem_nhds hφP)
    obtain ⟨t, hmeet, hL, hx₀t, htS⟩ := (hfreq.and_eventually (hLev.and
      ((hx₀lim.eventually ((isOpen_lt continuous_const hφc).mem_nhds
        (hr₀.trans hx₀φ))).and self_mem_nhdsWithin))).exists
    have htS' : t < S := htS
    obtain ⟨hd, hi, hmD⟩ := h.hmap_props htS'
    have hneg : norm e F t '' rest e t S ⊆ {w | φ w < 0} := by
      refine (h.norm_rest htS').2.1.isPreconnected.subset_left_of_subset_union
        (v := {w | 0 < φ w}) (isOpen_lt hφc continuous_const) (isOpen_lt continuous_const hφc)
        (disjoint_left.2 fun w (h1 : φ w < 0) (h2 : 0 < φ w) => lt_asymm h1 h2) (fun w hw => ?_)
        hmeet
      rcases lt_trichotomy (φ w) 0 with h1 | h1 | h1
      · exact Or.inl h1
      · exact ((hL w ⟨(h.norm_rest htS').2.2 hw, h1⟩).1 hw).elim
      · exact Or.inr h1
    have hgc : ContinuousOn (fun x => φ (hmap e F t x)) D := hφc.comp_continuousOn hd.continuousOn
    have hBpos : D ∩ {w | r₀ < φ w} ⊆ D ∩ (fun x => φ (hmap e F t x)) ⁻¹' Ioi 0 := by
      have hB : IsPreconnected (D ∩ {w | r₀ < φ w}) := by
        have h1 : {w | r₀ < φ w} = {w : ℂ | r₀ + Real.cos δ < (w * conj (cis m)).re} := by
          ext w; simp only [hφ, mem_ofPred_eq, lt_sub_iff_add_lt]
        rw [h1]
        exact ((convex_ball (0 : ℂ) 1).inter (convex_re_conj _ _).1).isPreconnected
      refine hB.subset_left_of_subset_union (v := D ∩ (fun x => φ (hmap e F t x)) ⁻¹' Iio 0)
        (hgc.isOpen_inter_preimage N24_3Fin.isOpen_D isOpen_Ioi)
        (hgc.isOpen_inter_preimage N24_3Fin.isOpen_D isOpen_Iio)
        (disjoint_left.2 fun w h1 h2 => lt_asymm (show 0 < φ (hmap e F t w) from h1.2) h2.2)
        (fun x hx => ?_) ⟨x₀, ⟨hx₀D, hx₀φ⟩, hx₀D, hx₀t⟩
      rcases lt_trichotomy (φ (hmap e F t x)) 0 with h1 | h1 | h1
      · exact Or.inr ⟨hx.1, h1⟩
      · have hwD := hmD hx.1
        obtain ⟨x', hx', he, hn⟩ := (hL _ ⟨ball_subset_closedBall hwD, h1⟩).2 hwD
        rw [hi hx' hx.1 he] at hn
        have h2 := hφl x (hmap e F t x)
        have h3' : r₀ < φ x := hx.2
        rw [h1] at h2
        linarith
      · exact Or.inl ⟨hx.1, h1⟩
    have hCim : D ∩ {w | 0 ≤ φ w} ⊆ hmap e F t '' D := by
      have h1 : {w | 0 ≤ φ w} = {w : ℂ | Real.cos δ ≤ (w * conj (cis m)).re} := by
        ext w; simp only [hφ, mem_ofPred_eq, sub_nonneg]
      refine h.image_conn htS' ?_ inter_subset_left (fun w hw hwK => ?_)
        ⟨hmap e F t x₀, ⟨hmD hx₀D, show 0 ≤ φ (hmap e F t x₀) from le_of_lt hx₀t⟩,
          x₀, hx₀D, rfl⟩
      · rw [h1]; exact ((convex_ball (0 : ℂ) 1).inter (convex_re_conj _ _).2.1).isPreconnected
      · exact absurd (show φ w < 0 from hneg hwK) (not_lt.2 hw.2)
    have htend : ∀ W ∈ circle, r₀ < φ W → Tendsto (fun x => ‖hmap e F t x‖) (𝓝[D] W) (𝓝 1) := by
      intro W hW hφW
      refine Metric.tendsto_nhds.2 fun ε hε => by_contra fun hfr => ?_
      rw [not_eventually] at hfr
      set s := {x : ℂ | x ∈ D ∧ r₀ < φ x ∧ ‖hmap e F t x‖ ≤ 1 - ε} with hsdef
      have hfr' : ∃ᶠ x in 𝓝[D] W, x ∈ s := by
        refine (hfr.and_eventually (eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const hφc).mem_nhds hφW)))).mono fun x hx => ?_
        refine ⟨hx.2.1, hx.2.2, ?_⟩
        have h1 : ‖hmap e F t x‖ < 1 := mem_D.1 (hmD hx.2.1)
        have h2 := hx.1
        rw [Real.dist_eq, abs_of_nonpos (by linarith)] at h2
        linarith [not_lt.1 h2]
      have : (𝓝[D] W ⊓ 𝓟 s).NeBot := frequently_mem_iff_neBot.1 hfr'
      have hs : ∀ᶠ x in 𝓝[D] W ⊓ 𝓟 s, x ∈ s := mem_inf_of_right (mem_principal_self s)
      obtain ⟨w, hw, hwcl⟩ := (isCompact_closedBall (0 : ℂ) (1 - ε)).exists_mapClusterPt
        (f := 𝓝[D] W ⊓ 𝓟 s) (u := hmap e F t)
        (le_principal_iff.2 (mem_map.2 (hs.mono fun x hx => mem_closedBall_zero_iff.2 hx.2.2)))
      have hwD : w ∈ D := mem_D.2 ((mem_closedBall_zero_iff.1 hw).trans_lt (by linarith))
      have hw0 : 0 ≤ φ w := by
        by_contra hc
        have h1 := mapClusterPt_iff_frequently.1 hwcl {w | φ w < 0}
          ((isOpen_lt hφc continuous_const).mem_nhds (not_le.1 hc))
        obtain ⟨x, hx, hxs⟩ := (h1.and_eventually hs).exists
        exact lt_asymm (show φ (hmap e F t x) < 0 from hx) (hBpos ⟨hxs.1, hxs.2.1⟩).2
      obtain ⟨x', hx', he⟩ := hCim ⟨hwD, hw0⟩
      have hx'1 := mem_D.1 hx'
      set ρ := (1 - ‖x'‖) / 2 with hρdef
      have hρ : 0 < ρ := by rw [hρdef]; linarith
      have hsub : ball x' ρ ⊆ D := fun z hz => by
        rw [mem_ball, dist_eq_norm] at hz
        refine mem_D.2 ?_
        have := norm_le_norm_add_norm_sub' z x'
        rw [hρdef] at hz
        linarith
      have hU := N24_3Fin.isOpen_image isOpen_ball (hd.mono hsub) (hi.mono hsub)
      have h1 := mapClusterPt_iff_frequently.1 hwcl _ (hU.mem_nhds ⟨x', mem_ball_self hρ, he⟩)
      have hnear : ∀ᶠ x in 𝓝[D] W ⊓ 𝓟 s, x ∈ ball W ρ :=
        mem_inf_of_left (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds W hρ))
      obtain ⟨x, ⟨x'', hx'', he'⟩, hxW, hxs⟩ := (h1.and_eventually (hnear.and hs)).exists
      rw [hi (hsub hx'') hxs.1 he'] at hx''
      rw [mem_ball] at hx'' hxW
      have h2 := dist_triangle_left x' W x
      have h3' := norm_le_norm_add_norm_sub' W x'
      rw [mem_sphere_zero_iff_norm.1 hW, ← dist_eq_norm, dist_comm] at h3'
      rw [hρdef] at hx'' hxW
      linarith
    have hZr : r₀ < φ Z := by rw [hr₀def]; linarith
    obtain ⟨r, hr, hrφ⟩ := Metric.isOpen_iff.1 (isOpen_lt (continuous_const (y := r₀)) hφc) Z hZr
    obtain ⟨N, G, hNo, hZN, hGd, hGe, hG1⟩ := extend_of_norm (g := psi e F t) (u := u₀) hr
      ((h.psi_diff htS').mono inter_subset_left) (fun x hx => (h.psi_mem htS' hx.1).1.2)
      fun W hW => h.norm_psi_of_hmap htS' self_mem_nhdsWithin
        (htend W hW.1 (hrφ (show W ∈ ball Z r from hu₀ ▸ hW.2)))
    rw [hu₀] at hZN
    refine ⟨t, htS', hZ, N, G, hNo, hZN, hGd, hGe,
      fun x hx => mem_sphere_zero_iff_norm.2 (hG1 x hx), fun hrest => ?_⟩
    have h1 : φ (norm e F t (G Z)) < 0 := hneg ⟨_, hrest, rfl⟩
    obtain ⟨o, a, ho, ha, -, hna⟩ := h.norm_aut htS'
    have hGZ : ‖G Z‖ = 1 := hG1 Z ⟨hZN, hZ⟩
    have h2 : Tendsto (hmap e F t) (𝓝[D] Z) (𝓝 (norm e F t (G Z))) := by
      rw [hna]
      refine ((aut_differentiableAt ha hGZ.le).continuousAt.tendsto.comp
        (tendsto_ext hNo hGd hGe hZN)).congr fun x => ?_
      rw [Function.comp_apply, hmap, hna]
    have := neBot_circle hZ
    have h3' : 0 ≤ φ (norm e F t (G Z)) := by
      refine ge_of_tendsto (hφc.continuousAt.tendsto.comp h2) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const hφc).mem_nhds hZr)] with x hx hxφ
      exact le_of_lt (hBpos ⟨hx, hxφ⟩).2
    exact not_lt.2 h3' h1
  have hrest : ∀ ε > 0, ∀ᶠ t in 𝓝[<] S, norm e F t '' rest e t S ⊆ ball P ε := by
    intro ε hε
    have h1 : ∀ᶠ t in 𝓝[<] S, ∀ w ∈ closedBall (0 : ℂ) 1 \ ball P ε,
        w ∉ norm e F t '' rest e t S := by
      refine eventually_compact ((isCompact_closedBall _ _).diff isOpen_ball) _ fun c hc => ?_
      obtain ⟨t₀, ht₀, hc'⟩ : ∃ t₀ < S, c ∈ D ∪ good e F S t₀ := by
        rcases (mem_closedBall_zero_iff.1 hc.1).lt_or_eq with hl | hq
        · exact ⟨_, hS1, Or.inl (mem_D.2 hl)⟩
        · obtain ⟨t, ht, hg⟩ := hmain c (mem_sphere_zero_iff_norm.2 hq)
            fun hcP => hc.2 (hcP ▸ mem_ball_self hε)
          exact ⟨t, ht, Or.inr hg⟩
      obtain ⟨N, hN, hev⟩ := hR e F S t₀ h ht₀ c hc'
      exact ⟨N, hN, hev.mono fun t ht w hw hwK => disjoint_left.1 ht hwK hw⟩
    filter_upwards [h1, self_mem_nhdsWithin] with t ht htS w hw
    exact by_contra fun hc => ht w ⟨(h.norm_rest htS).2.2 hw, hc⟩ hw
  have h0 : Tendsto (fun t => norm e F t 0) (𝓝[<] S) (𝓝 P) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set c := max (1 / 2 : ℝ) (1 - ε ^ 2 / 4) with hcdef
    have hc1 : c < 1 := max_lt (by norm_num) (by nlinarith)
    have hc0 : 0 ≤ c := le_trans (by norm_num) (le_max_left _ _)
    filter_upwards [hrest (1 - c) (by linarith), self_mem_nhdsWithin] with t ht htS
    have htS' : t < S := htS
    obtain ⟨o, a, ho, ha, hat, hna⟩ := h.norm_aut htS'
    have h00 : (0 : ℂ) ∈ D := mem_D.2 (by simp)
    have hh0 : hmap e F t 0 = 0 := by
      rw [hmap, hna, ← hat, aut, sub_self, zero_div, mul_zero]
    have hn0 : ‖norm e F t 0‖ < 1 := by
      rw [hna, norm_aut ho]
      simpa using ha
    have hre : c < (norm e F t 0 * conj P).re := by
      by_contra hcon
      have hC : D ∩ {w | (w * conj P).re ≤ c} ⊆ hmap e F t '' D := by
        refine h.image_conn htS'
          ((convex_ball (0 : ℂ) 1).inter (convex_re_conj P c).2.2).isPreconnected
          inter_subset_left (fun w hw hwK => ?_)
          ⟨0, ⟨h00, by simpa using hc0⟩, 0, h00, hh0⟩
        have h1 := ht hwK
        rw [mem_ball, dist_comm, dist_eq_norm] at h1
        have h2 := re_conj_le hPn P w
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hPn] at h2
        simp only [one_pow, Complex.ofReal_one, Complex.one_re] at h2
        have h3' : (w * conj P).re ≤ c := hw.2
        linarith
      obtain ⟨x, hx, he⟩ := hC ⟨mem_D.2 hn0, not_lt.1 hcon⟩
      have hp := (h.psi_mem htS' hx).1
      rw [hmap, hna] at he
      exact hp.2 (aut_injOn ho ha (mem_closedBall_zero_iff.2 hp.1.le)
        (mem_closedBall_zero_iff.2 (by simp)) he)
    rw [dist_eq_norm]
    refine (sq_lt_sq₀ (norm_nonneg _) hε.le).1 ?_
    rw [sq_norm_sub hPn]
    have h1 : ‖norm e F t 0‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (norm e F t 0)]
    have h2 : 1 - ε ^ 2 / 4 ≤ c := le_max_right _ _
    nlinarith
  obtain ⟨uP, huP, hcP⟩ : ∃ u ∈ Ico 0 fullTurn, cis u = P := by
    refine ⟨toIcoMod k6_fullTurn_pos 0 P.arg, ?_, ?_⟩
    · have := toIcoMod_mem_Ico k6_fullTurn_pos 0 P.arg
      rwa [zero_add] at this
    · rw [toIcoMod, cis_period.sub_zsmul_eq]
      exact harg P hPc
  subst hcP
  exact ⟨uP, huP, hPF, hmain, hrest, h0⟩

end IGBlueprint.PrintedIV.Cutoff
