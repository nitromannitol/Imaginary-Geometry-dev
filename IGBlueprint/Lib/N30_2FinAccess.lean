import IGBlueprint.Lib.N30_2FinCharts
import IGBlueprint.Lib.N30_1JordanChart

/-! A countable family of measurable charts reaches every point of every collar of a bank
(Lib for node 30.2). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function Bornology
open InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N30_2Fin

/-- A small collar of one bank point is a Jordan domain with a disc chart. -/
theorem exists_collar_chart (F : ℂ ≃ₜ ℂ) {t η : ℝ} (hη : 0 < η) :
    ∃ f₀ : ℂ → ℂ, ContinuousOn f₀ (closedBall 0 1) ∧
      BijOn f₀ (ball 0 1) (F '' (H ∩ ball (t : ℂ) η)) ∧ DifferentiableOn ℂ f₀ (ball 0 1) ∧
      MapsTo f₀ (sphere 0 1) (F '' frontier (H ∩ ball (t : ℂ) η)) := by
  have hη0 : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  let A : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (η : ℂ) hη0).trans (Homeomorph.addLeft (t : ℂ))
  have hA : ∀ z, A z = t + η * z := fun z => rfl
  have hAi : A '' (H ∩ D) = H ∩ ball (t : ℂ) η := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      rw [hA]
      refine ⟨?_, ?_⟩
      · change 0 < (((t:ℂ) + η * w)).im
        have : 0 < w.im := hw1
        simp; positivity
      · have h2 : ‖w‖ < 1 := by simpa [D] using hw2
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hη]
        nlinarith
    · rintro ⟨h1, h2⟩
      refine ⟨(z - t)/η, ⟨?_, ?_⟩, ?_⟩
      · change 0 < ((z - t)/(η:ℂ)).im
        have : 0 < z.im := h1
        rw [Complex.div_ofReal_im]
        simp; positivity
      · change (z - t)/(η:ℂ) ∈ ball (0:ℂ) 1
        rw [mem_ball, dist_eq_norm] at h2
        rw [mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη,
          div_lt_one hη]
        exact h2
      · rw [hA]; field_simp; ring
  let B : ℂ ≃ₜ ℂ := A.trans F
  have hBi : B '' (H ∩ D) = F '' (H ∩ ball (t:ℂ) η) := by
    change (F ∘ A) '' (H ∩ D) = _
    rw [image_comp, hAi]
  have hJ₀ := InteractingSLE.Foundations.ThetaCurve.isJordanCurve_arc_union
    N30_1Arc.isArc_u₀ N30_1Arc.isArc_v₀ N30_1Arc.disjoint_u₀_v₀
  obtain ⟨ho, hp, hbd, hne, -, -, -, hfr, -⟩ := InteractingSLE.WangWu.JordanSides hJ₀
  have hmod : InteractingSLE.WangWu.jordanIn N30_1Arc.Γ₀ = H ∩ D := N30_1Arc.jordanIn_model
  change IsOpen (InteractingSLE.WangWu.jordanIn N30_1Arc.Γ₀) at ho
  change IsPreconnected (InteractingSLE.WangWu.jordanIn N30_1Arc.Γ₀) at hp
  change IsBounded (InteractingSLE.WangWu.jordanIn N30_1Arc.Γ₀) at hbd
  change (InteractingSLE.WangWu.jordanIn N30_1Arc.Γ₀).Nonempty at hne
  change frontier (InteractingSLE.WangWu.jordanIn N30_1Arc.Γ₀) = N30_1Arc.Γ₀ at hfr
  rw [hmod] at ho hp hbd hne hfr
  have hJB : IsJordanCurve (B '' N30_1Arc.Γ₀) := by
    obtain ⟨γ, h1, h2, h3⟩ := hJ₀
    refine ⟨B ∘ γ, B.continuous.comp_continuousOn h1, B.injective.comp_injOn h2, ?_⟩
    rw [image_comp, h3]
    rfl
  have hcl : IsCompact (closure (B '' (H ∩ D))) := by
    rw [← B.image_closure]
    exact hbd.isCompact_closure.image B.continuous
  have hfrB : frontier (B '' (H ∩ D)) = B '' N30_1Arc.Γ₀ := by rw [← B.image_frontier, hfr]
  obtain ⟨G, hG⟩ := N30_1JordanChart.exists_extended_of_jordan_frontier hJB (B.isOpenMap _ ho)
    (IsConnected.image ⟨hne, hp⟩ B B.continuous.continuousOn) (hcl.isBounded.subset subset_closure) hfrB
  obtain ⟨h1, h2, h3, h4⟩ := N30_1Chart.coordinate_data hG hcl
  have hcD : closure D = closedBall (0:ℂ) 1 := closure_ball _ one_ne_zero
  have h5 := N30_1Chart.mapsTo_frontier hG isOpen_ball (B.isOpenMap _ ho) hcl
  have hfD : frontier D = sphere (0:ℂ) 1 := frontier_ball _ one_ne_zero
  rw [hcD] at h2
  rw [hfD, hBi, ← F.image_frontier] at h5
  rw [hBi] at h3
  exact ⟨localCoord G, h2, h3, h4, h5⟩

theorem im_eq_zero_of_mem_frontier {t η : ℝ} {z : ℂ} (hz : z ∈ frontier (H ∩ ball (t:ℂ) η))
    (hb : z ∈ ball (t:ℂ) η) : z.im = 0 := by
  have ho : IsOpen (H ∩ ball (t:ℂ) η) := QuantumZipper.isOpen_H.inter isOpen_ball
  rw [frontier, ho.interior_eq] at hz
  have h1 : 0 ≤ z.im := by
    have : z ∈ closure {z : ℂ | 0 < z.im} := closure_mono inter_subset_left hz.1
    rwa [Complex.closure_setOfPred_lt_im] at this
  rcases h1.lt_or_eq with h | h
  · exact absurd ⟨h, hb⟩ hz.2
  · exact h.symm

/-- Indices of the countable family of charts. -/
structure ChartIdx where
  big : ℕ
  small : ℕ
  centre : ℕ
  angle : ℚ
  radius : ℚ

/-- The chart with a given index in the normalized cell maps `Gs`. -/
def ChartIdx.map (Gs : ℕ → ℕ → ℂ → ℂ) (j : ChartIdx) (w : ℂ) : ℂ :=
  Gs j.big j.centre (discChart j.angle w)

/-- Cell maps of one closed set. -/
def CellMaps (K : Set ℂ) (Gs : ℕ → ℕ → ℂ → ℂ) :=
  ∀ k c, ratDiscCenter c ∈ ball (ratDiscCenter k) (ratDiscRadius k) \ K →
    ¬ K ⊆ closedBall (ratDiscCenter k) (ratDiscRadius k) →
    IsConformalBijection (Gs k c) (ball 0 1) (cell (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c) K)

/-- The admissible indices for the closed set. -/
def ChartIdx.ok (O K : Set ℂ) (Gs : ℕ → ℕ → ℂ → ℂ) (j : ChartIdx) : Prop :=
  0 < j.radius ∧ closedBall (ratDiscCenter j.small) (ratDiscRadius j.small) ⊆ O ∧
    closedBall (ratDiscCenter j.small) (ratDiscRadius j.small) ⊆
      ball (ratDiscCenter j.big) (ratDiscRadius j.big) ∧
    ratDiscCenter j.centre ∈ ball (ratDiscCenter j.big) (ratDiscRadius j.big) \ K ∧
    ¬ K ⊆ closedBall (ratDiscCenter j.big) (ratDiscRadius j.big) ∧
    MapsTo (j.map Gs) (halfDisk j.radius) (closedBall (ratDiscCenter j.small) (ratDiscRadius j.small))

theorem ratDisc_radius_pos {k : ℕ} {x : ℂ} (h : x ∈ ball (ratDiscCenter k) (ratDiscRadius k)) :
    0 < ratDiscRadius k := pos_of_mem_ball h

/-- A cell cut by a bank stays in the collar it meets. -/
theorem cell_subset_collar {K : Set ℂ} {F : ℂ ≃ₜ ℂ} {t η : ℝ} {q : ℂ} {s : ℝ} {c : ℂ}
    (hK : F '' (Complex.ofReal '' Ioo (t-η) (t+η)) ⊆ K) (hs : ball q s ⊆ F '' ball (t:ℂ) η)
    (hc : c ∈ F '' (H ∩ ball (t:ℂ) η)) (hcW : c ∈ ball q s \ K) :
    cell q s c K ⊆ F '' (H ∩ ball (t:ℂ) η) := by
  have hL : IsOpen {z : ℂ | z.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have hsub : cell q s c K ⊆ F '' (H ∩ ball (t:ℂ) η) ∪ F '' ({z | z.im < 0} ∩ ball (t:ℂ) η) := by
    intro z hz
    obtain ⟨h1, h2⟩ := cell_subset _ _ _ _ hz
    obtain ⟨w, hw, rfl⟩ := hs h1
    rcases lt_trichotomy w.im 0 with h | h | h
    · exact Or.inr ⟨w, ⟨h, hw⟩, rfl⟩
    · exfalso
      refine h2 (hK ⟨w, ⟨w.re, ?_, Complex.ext rfl h.symm⟩, rfl⟩)
      have h3 : |w.re - t| < η := by
        have : w - t = ((w.re - t : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
        rw [mem_ball, dist_eq_norm, this, Complex.norm_real] at hw
        exact hw
      rw [abs_lt] at h3
      exact ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨w, ⟨h, hw⟩, rfl⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (F.isOpenMap _ (QuantumZipper.isOpen_H.inter isOpen_ball)) (F.isOpenMap _ (hL.inter isOpen_ball)) ?_ hsub
    ⟨c, mem_connectedComponentIn hcW, hc⟩
  rw [Set.disjoint_left]
  rintro _ ⟨w, ⟨hw, -⟩, rfl⟩ ⟨v, ⟨hv, -⟩, he⟩
  rw [F.injective he] at hv
  exact absurd (show 0 < w.im from hw) (not_lt.2 (le_of_lt hv))

/-- **Countable detection of a bank.** Let `K` be a closed set containing the arc `F(-1,1)`, and
let the open collar `F(ℍ ∩ 𝔻)` lie in a set `B` off `K`. If `g` is odd across every admissible
chart of the countable family with image in `B`, then `g` tends to zero at every point of the arc
from the side of the collar. -/
theorem tendsto_of_charts {O K B : Set ℂ} (hOo : IsOpen O) (hKO : K ⊆ O) (hK : IsClosed K) {Gs : ℕ → ℕ → ℂ → ℂ} (hGs : CellMaps K Gs)
    {F : ℂ ≃ₜ ℂ} (hbank : F '' (Complex.ofReal '' Ioo (-1) 1) ⊆ K) (hT : F '' (H ∩ D) ⊆ B)
    (hB : Disjoint B K) {g : ℂ → ℝ}
    (hg : ∀ j : ChartIdx, j.ok O K Gs → MapsTo (j.map Gs) (halfDisk j.radius) B →
      ∀ u ∈ Ioo 0 (j.radius : ℝ), oddAcross u (g ∘ j.map Gs))
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : Tendsto g (𝓝[F '' (H ∩ D)] (F t)) (𝓝 0) := by
  set p := F t with hp
  -- the first scale and the big disc
  set η₀ := 1 - |t| with hη₀
  have hη₀0 : 0 < η₀ := by rw [hη₀]; linarith [abs_lt.2 ht]
  have hballD : ball (t:ℂ) η₀ ⊆ D := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    change z ∈ ball (0:ℂ) 1
    rw [mem_ball, dist_zero_right]
    calc ‖z‖ = ‖(z - t) + t‖ := by ring_nf
      _ ≤ ‖z - t‖ + ‖(t:ℂ)‖ := norm_add_le _ _
      _ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hreal : ∀ {η : ℝ}, η ≤ η₀ → F '' (Complex.ofReal '' Ioo (t-η) (t+η)) ⊆ K := fun {η} hη => by
    refine (image_mono (image_mono (Ioo_subset_Ioo ?_ ?_))).trans hbank
    · have := neg_abs_le t; linarith
    · have := le_abs_self t; linarith
  have hpK : p ∈ K := hbank ⟨t, ⟨t, ht, rfl⟩, rfl⟩
  obtain ⟨t', ht', hne⟩ : ∃ t' ∈ Ioo (-1:ℝ) 1, t' ≠ t := by
    obtain ⟨t', h1, h2⟩ := exists_between ht.2
    exact ⟨t', ⟨ht.1.trans h1, h2⟩, h1.ne'⟩
  have hO : IsOpen ((F '' ball (t:ℂ) η₀ \ {F t'}) ∩ O) := ((F.isOpenMap _ isOpen_ball).sdiff isClosed_singleton).inter hOo
  have hpO : p ∈ (F '' ball (t:ℂ) η₀ \ {F t'}) ∩ O := by
    refine ⟨⟨⟨t, mem_ball_self hη₀0, rfl⟩, fun h => hne ?_⟩, hKO hpK⟩
    exact_mod_cast (F.injective h).symm
  obtain ⟨k, hpk, hk⟩ := exists_ratDisc hO hpO
  obtain ⟨k', hpk', hk'⟩ := exists_ratDisc isOpen_ball hpk
  have hKout : ¬ K ⊆ closedBall (ratDiscCenter k) (ratDiscRadius k) := fun h =>
    (hk (h (hbank ⟨t', ⟨t', ht', rfl⟩, rfl⟩))).1.2 rfl
  -- the second scale
  obtain ⟨η₁, hη₁, hη₁b⟩ := Metric.mem_nhds_iff.1 (F.continuous.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds hpk'))
  set η := min η₁ η₀ with hη
  have hη0 : 0 < η := lt_min hη₁ hη₀0
  set J := F '' (H ∩ ball (t:ℂ) η) with hJ
  have hJk' : J ⊆ ball (ratDiscCenter k') (ratDiscRadius k') := by
    rintro _ ⟨z, hz, rfl⟩
    exact hη₁b (ball_subset_ball (min_le_left _ _) hz.2)
  have hJT : J ⊆ F '' (H ∩ D) := image_mono (inter_subset_inter_right _
    ((ball_subset_ball (min_le_right _ _)).trans hballD))
  have hJB : J ⊆ B := hJT.trans hT
  have hJo : IsOpen J := F.isOpenMap _ (QuantumZipper.isOpen_H.inter isOpen_ball)
  have hJne : J.Nonempty := by
    refine Nonempty.image _ ⟨(t:ℂ) + Complex.I * (η/2 : ℝ), ?_, ?_⟩
    · change 0 < ((t:ℂ) + Complex.I * (η/2 : ℝ)).im
      simp; positivity
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
  obtain ⟨x₁, hx₁⟩ := hJne
  obtain ⟨c, hcx, hc⟩ := exists_ratDisc hJo hx₁
  have hcJ : ratDiscCenter c ∈ J := hc (mem_closedBall_self (ratDisc_radius_pos hcx).le)
  have hJW : J ⊆ ball (ratDiscCenter k) (ratDiscRadius k) \ K := fun z hz =>
    ⟨hk' (ball_subset_closedBall (hJk' hz)), fun h => Set.disjoint_left.1 hB (hJB hz) h⟩
  have hcW := hJW hcJ
  set V := cell (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c) K with hV
  have hJc : IsPreconnected J := by
    have : Convex ℝ (H ∩ ball (t:ℂ) η) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
    exact this.isPreconnected.image F F.continuous.continuousOn
  have hJV : J ⊆ V := hJc.subset_connectedComponentIn hcJ hJW
  have hG := hGs k c hcW hKout
  obtain ⟨f₀, hfc, hfb, hfd, hfr⟩ := exists_collar_chart F (t := t) hη0
  have hpJ : p ∉ J := fun h => Set.disjoint_left.1 hB (hJB h) hpK
  -- reduce to the small collar
  have hle : 𝓝[F '' (H ∩ D)] p ≤ 𝓝[J] p := by
    have h1 : F '' ball (t:ℂ) η ∈ 𝓝 p := (F.isOpenMap _ isOpen_ball).mem_nhds ⟨t, mem_ball_self hη0, rfl⟩
    refine nhdsWithin_le_iff.2 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with z hz hz'
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨w', hw', he⟩ := hz'
    rw [F.injective he] at hw'
    exact ⟨w, ⟨hw.1, hw'⟩, rfl⟩
  refine Tendsto.mono_left ?_ hle
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hcon
  have hfreq : ∃ᶠ z in 𝓝[J] p, ¬ dist (g z) 0 < ε := Filter.not_eventually.1 hcon
  obtain ⟨z, hz, hzε⟩ := exists_seq_forall_of_frequently hfreq
  have hz' := tendsto_nhdsWithin_iff.1 hz
  obtain ⟨N, hN⟩ := eventually_atTop.1 hz'.2
  have hpre : ∀ n, ∃ w ∈ ball (0:ℂ) 1, f₀ w = z (n+N) := fun n => hfb.surjOn (hN _ (Nat.le_add_left _ _))
  choose w hw hwz using hpre
  obtain ⟨x₀, hx₀, φ, hφ, hφx⟩ := (isCompact_closedBall (0:ℂ) 1).tendsto_subseq
    (fun n => ball_subset_closedBall (hw n))
  have hwx : Tendsto (w ∘ φ) atTop (𝓝[closedBall 0 1] x₀) := tendsto_nhdsWithin_iff.2
    ⟨hφx, Eventually.of_forall fun n => ball_subset_closedBall (hw _)⟩
  have hf0 : f₀ x₀ = p := by
    have h1 := (hfc x₀ hx₀).tendsto.comp hwx
    have h2 : Tendsto (fun n => z (φ n + N)) atTop (𝓝 p) :=
      hz'.1.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    simp only [Function.comp, hwz]
  have hx1 : ‖x₀‖ = 1 := by
    refine le_antisymm (by simpa using hx₀) (not_lt.1 fun h => hpJ ?_)
    rw [← hf0]; exact hfb.mapsTo (by simpa using h)
  have hout : ∀ᶠ x in 𝓝 x₀, ‖x‖ = 1 → f₀ x ∉ V := by
    have h1 : Tendsto f₀ (𝓝[closedBall 0 1] x₀) (𝓝 p) := by rw [← hf0]; exact (hfc x₀ hx₀).tendsto
    have h2 : F '' ball (t:ℂ) η ∈ 𝓝 p := (F.isOpenMap _ isOpen_ball).mem_nhds ⟨t, mem_ball_self hη0, rfl⟩
    have h3 := eventually_nhdsWithin_iff.1 (h1.eventually h2)
    filter_upwards [h3] with x hx hxn hxV
    obtain ⟨v, hv, hvx⟩ := hx (by simp [hxn])
    obtain ⟨v', hv', hvx'⟩ := hfr (show x ∈ sphere (0:ℂ) 1 by simp [hxn])
    have hvv : v = v' := F.injective (hvx.trans hvx'.symm)
    subst hvv
    have him := im_eq_zero_of_mem_frontier hv' hv
    refine (cell_subset _ _ _ _ hxV).2 (hreal (min_le_right _ _ : η ≤ η₀) ⟨v, ⟨v.re, ?_, Complex.ext rfl him.symm⟩, hvx⟩)
    have h4 : |v.re - t| < η := by
      have : v - t = ((v.re - t : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
      rw [mem_ball, dist_eq_norm, this, Complex.norm_real] at hv
      exact hv
    rw [abs_lt] at h4
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ω, hω, hTω, δ, hδ, hsub⟩ := access_value (isOpen_cell hK) hG hJV hfc hfb hfd hx1 hout
  obtain ⟨a, ρ, w₀, hw₀, haω, hmaps⟩ := exists_discChart hω hδ
  let j : ChartIdx := ⟨k, k', c, a, ρ⟩
  have hjJ : MapsTo (j.map Gs) (halfDisk j.radius) J := fun v hv => hsub ⟨_, hmaps hv, rfl⟩
  have hρ : (0:ℝ) < ρ := (abs_nonneg _).trans_lt hw₀
  have hj : j.ok O K Gs := ⟨by exact_mod_cast hρ, fun v hv => (hk (ball_subset_closedBall (hk' hv))).2, hk', hcW, hKout, fun v hv =>
    ball_subset_closedBall (hJk' (hjJ hv))⟩
  obtain ⟨u, hu1, hu2⟩ := exists_between hw₀
  obtain ⟨U, hUh, hUg, hUo⟩ := hg j hj (hjJ.mono_right hJB) u ⟨(abs_nonneg _).trans_lt hu1, hu2⟩
  have hw₀u : (w₀:ℂ) ∈ ball (0:ℂ) u := by
    rw [mem_ball, dist_zero_right, Complex.norm_real]; exact hu1
  have hU0 : U w₀ = 0 := by
    have := hUo w₀ hw₀u
    rw [show star (w₀:ℂ) = w₀ from Complex.conj_ofReal w₀] at this
    linarith
  have hUc : ContinuousAt U w₀ := (hUh w₀ hw₀u).1.continuousAt
  -- the inverse chart
  have hden : 1 + cay w₀ ≠ 0 := cay_ne (by simp)
  have hωcis : ω * cis (-a) = cay w₀ := by
    rw [← haω, discChart, mul_right_comm, cis, cis, ← Complex.exp_add]; simp
  have hinvc : ContinuousAt (fun y => cayInv (y * cis (-a))) ω := by
    have h1 : ContinuousAt cayInv (ω * cis (-a)) := by
      rw [hωcis]; unfold cayInv
      exact (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
        (continuousAt_const.add continuousAt_id) hden
    exact ContinuousAt.comp (f := fun y : ℂ => y * cis (-a)) h1 (by fun_prop)
  have hinv0 : cayInv (ω * cis (-a)) = w₀ := by rw [hωcis, cayInv_cay (by simp)]
  have hTw : Tendsto (fun x => cayInv (invFunOn (Gs k c) (ball 0 1) (f₀ x) * cis (-a))) (𝓝[ball 0 1] x₀) (𝓝 (w₀:ℂ)) := by
    have := hinvc.tendsto.comp hTω
    rwa [hinv0] at this
  have hlim : Tendsto (fun x => g (f₀ x)) (𝓝[ball 0 1] x₀) (𝓝 0) := by
    have h1 : Tendsto (fun x => U (cayInv (invFunOn (Gs k c) (ball 0 1) (f₀ x) * cis (-a)))) (𝓝[ball 0 1] x₀) (𝓝 0) := by
      have := hUc.tendsto.comp hTw
      rwa [hU0] at this
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hTw.eventually (isOpen_ball.mem_nhds hw₀u)] with x hx hxu
    have hxV : f₀ x ∈ V := hJV (hfb.mapsTo hx)
    have hy : invFunOn (Gs k c) (ball 0 1) (f₀ x) ∈ ball (0:ℂ) 1 := invFunOn_mem (hG.2.surjOn hxV)
    have hyn : ‖invFunOn (Gs k c) (ball 0 1) (f₀ x) * cis (-a)‖ < 1 := by
      rw [norm_mul, norm_cis, mul_one]; simpa using hy
    rw [hUg ⟨cayInv_im hyn, hxu⟩]
    change g (Gs k c (cis a * cay (cayInv (invFunOn (Gs k c) (ball 0 1) (f₀ x) * cis (-a))))) = _
    rw [cay_cayInv (one_add_ne hyn), mul_left_comm, show cis a * cis (-a) = 1 by
      rw [cis, cis, ← Complex.exp_add]; simp, mul_one, invFunOn_eq (hG.2.surjOn hxV)]
  have hwx' : Tendsto (w ∘ φ) atTop (𝓝[ball 0 1] x₀) := tendsto_nhdsWithin_iff.2
    ⟨hφx, Eventually.of_forall fun n => hw _⟩
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 (hlim.comp hwx')) ε hε).exists
  simp only [Function.comp, hwz] at hn
  exact hzε _ hn

end IGBlueprint.Lib.N30_2Fin
