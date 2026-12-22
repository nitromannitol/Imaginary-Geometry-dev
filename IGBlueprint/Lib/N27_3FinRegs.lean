import IGBlueprint.Lib.N27_3FinTipO
import IGBlueprint.Lib.N27_3FinNest
import IGBlueprint.Lib.N27_3FinRead

/-!
# Node 27.3: two nests at a new tip and rational regions between them

`Tip.tip_at`: the value of a tip chart at the origin. `Tip.near_cap`: points close to a new tip and off the
past are images of a small cap. `exists_regions`: for an arc from the tip in the image of the chart there are
two scales `d₁ < d₂`, one height `a` and two rational regions: the first contains the arc and is covered by the
inner cap of the small nest; the second contains the middle cap of the small nest and is covered by the middle
cap of the large nest.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N29_1
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im

section Hat

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} (C : Tip K o G k₀ δ)
include C

theorem Tip.hat_im {u : ℂ} (hu : u ∈ S0 δ) (h : 0 ≤ u.im) : 0 ≤ (hat G k₀ u).im := by
  rcases eq_or_lt_of_le h with h1 | h1
  · have hb : u ∈ ball (0 : ℂ) δ := hu.resolve_left fun h2 => (ne_of_lt (show 0 < u.im from h2)) h1
    rw [C.chart.hat_ball hb, C.chart.flat.real u (by rw [Complex.ofReal_zero]; exact hb) h1.symm]
  · exact le_of_lt ((C.chart.im_pos hu).2 h1)

/-- The physical chart is continuous up to the base. -/
theorem Tip.phys_hat_cont : ContinuousOn (fun u => phys K o (hat G k₀ u)) (S0 δ ∩ {u | 0 ≤ u.im}) := by
  refine C.hull.F_cont.comp ((N24_1Fin.continuousOn_f C.hz).comp (C.hat_diff.continuousOn.mono inter_subset_left)
    fun u hu => C.hat_im hu.1 hu.2) fun u hu => ⟨?_, C.f_ne hu.1⟩
  have h1 := C.hat_im hu.1 hu.2
  rw [mem_closedBall_zero_iff]
  rcases eq_or_lt_of_le h1 with h2 | h2
  · have h3 : (((hat G k₀ u).re : ℝ) : ℂ) = hat G k₀ u := Complex.ext rfl (by simpa using h2)
    show ‖o.f (hat G k₀ u)‖ ≤ 1
    rw [← h3, N24_1Fin.norm_f_real C.hz]
  · exact (mem_ball_zero_iff.1 (N24_1Fin.f_mem_D C.hz h2)).le

omit C in
theorem Tip.phys_hat {u : ℂ} (hu : u ∈ H) : phys K o (hat G k₀ u) = phys K o (G u) := by rw [hat_up hu]

theorem Tip.isOpen_image {S : Set ℂ} (hS : IsOpen S) (h : S ⊆ H) : IsOpen ((fun u => phys K o (G u)) '' S) :=
  SmallGammaGeodesics.CC.isOpen_image_conf hS (C.phys_diff.mono h) (C.phys_inj.mono h)

end Hat

theorem kcap_H {a d : ℝ} : kcap a d ⊆ H := fun _ hz => hz.1

theorem kcap_le {a a' d d' : ℝ} (ha : a ≤ a') (hd : 0 ≤ d) (hdd : d ≤ d') : kcap a d ⊆ kcap a' d' := by
  rintro z ⟨h1, h2⟩
  exact ⟨h1, by nlinarith [mul_le_mul_of_nonneg_right ha h1.le, pow_le_pow_left₀ hd hdd 2]⟩

variable {e : PlaneRay} {T τ : ℝ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ}

/-- The value at the origin is the tip. -/
theorem Tip.tip_at (C : Tip (e.trace τ) o G k₀ δ) (hg : e.geometricTo T) (hτ : τ ≤ T) (ho : o.a.w = -e.U τ) :
    Tendsto (fun u => phys (e.trace τ) o (G u)) (𝓝[H] 0) (𝓝 (e.η τ)) := by
  have h0 : phys (e.trace τ) o (hat G k₀ 0) = e.η τ := by
    unfold phys
    rw [C.chart.hat_zero, N24_1Fin.f_zero C.hz, ho]; exact N24_3Fin.F_driver hg hτ
  have h1 := (C.phys_hat_cont 0 ⟨zero_mem_S0 C.chart.pos, le_refl (0 : ℝ)⟩).tendsto
  rw [h0] at h1
  refine (h1.mono_left (nhdsWithin_mono _ fun u hu => ⟨Or.inl hu, le_of_lt (show 0 < u.im from hu)⟩)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu using Tip.phys_hat hu

/-- **Points close to a new tip and off the past are images of a small cap.** -/
theorem Tip.near_cap (C : Tip (e.trace τ) o G k₀ δ) (hN : New e τ) (hg : e.geometricTo T) (hτ : τ ≤ T)
    (ho : o.a.w = -e.U τ) {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdδ : d < δ) :
    ∃ ρ > 0, ball (e.η τ) ρ \ e.trace τ ⊆ (fun u => phys (e.trace τ) o (G u)) '' kcap a d := by
  have hz := C.hz
  obtain ⟨ρ₀, hρ₀, hcap⟩ := nhd_cap C.chart ha hd hdδ (zero_mem_cap ha hd) (fun h =>
    (pow_pos hd 2).ne (by simpa using h.2))
  rw [C.chart.hat_zero] at hcap
  have hE0 : E ((0 : ℂ) - (e.U τ : ℂ)) = o.f 0 := by
    rw [N24_1Fin.f_zero hz, ho]; unfold E cis; congr 1; push_cast; ring
  have hc : ContinuousAt (fun y : ℂ => o.inv (E (y - (e.U τ : ℂ)))) 0 := by
    have h1 : ContinuousAt (fun y : ℂ => E (y - (e.U τ : ℂ))) 0 := by unfold E; fun_prop
    have h2 : ContinuousAt o.inv (E ((0 : ℂ) - (e.U τ : ℂ))) := by
      unfold Opening.inv
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 ?_)
      rw [hE0]; exact N24_1Fin.f_ne_pole' hz 0
    exact ContinuousAt.comp (f := fun y : ℂ => E (y - (e.U τ : ℂ))) h2 h1
  have h0 : o.inv (E ((0 : ℂ) - (e.U τ : ℂ))) = 0 := by rw [hE0, N24_1Fin.inv_f hz (by simp)]
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (hc.eventually (Metric.ball_mem_nhds _ hρ₀))
  obtain ⟨ρ, hρ, hnear⟩ := hN.near_bank hg hτ hr
  refine ⟨ρ, hρ, fun w hw => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hnear w hw.1 hw.2
  have h1 : u - (e.U τ : ℂ) ∈ H := by
    have : 0 < u.im := hu.1
    show 0 < (u - (e.U τ : ℂ)).im; simpa using this
  obtain ⟨h2, h3⟩ := N24_1Fin.f_inv_D hz (E_mem_D h1)
  have h4 := hb u hu.2
  beta_reduce at h4
  rw [h0] at h4
  obtain ⟨ζ, hζ, he⟩ := hcap _ h4 (le_of_lt h3)
  have h5 : ζ ∈ kcap a d := by
    rcases off_edge ha hd hζ.1 hζ.2 with h | ⟨h, h'⟩
    · exact h
    · exfalso
      have h6 : ζ ∈ ball (0 : ℂ) δ := by
        have : ζ = (ζ.re : ℂ) := by apply Complex.ext <;> simp [h]
        rw [this, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith
      have h7 : 0 < (hat G k₀ ζ).im := by rw [he]; exact h3
      rw [C.chart.hat_ball h6, C.chart.flat.real ζ (by rw [Complex.ofReal_zero]; exact h6) h] at h7
      exact lt_irrefl _ h7
  refine ⟨ζ, h5, ?_⟩
  show F (e.trace τ) (o.f (G ζ)) = _
  rw [← hat_up (g := G) (k := k₀) h5.1, he, h2]

/-- Closures of images of caps. -/
theorem Tip.close_sub (C : Tip (e.trace τ) o G k₀ δ) {a d d' r : ℝ} (ha : 0 < a) (hd : 0 < d) (hdd : d < d') {w : ℂ}
    (h : (fun u => phys (e.trace τ) o (G u)) '' (H ∩ ball 0 d') ⊆ ball w r) :
    IsCompact (closure ((fun u => phys (e.trace τ) o (G u)) '' kcap a d)) ∧
      closure ((fun u => phys (e.trace τ) o (G u)) '' kcap a d) ⊆
        closedBall w r ∪ (fun u => phys (e.trace τ) o (G u)) '' (H ∩ closure (kcap a d)) := by
  set P := fun u => phys (e.trace τ) o (G u) with hP
  set S₁ : Set ℂ := closure (kcap a d) \ ball 0 d' with hS₁
  have hS₁H : S₁ ⊆ H := by
    rintro z ⟨h1, h2⟩
    rw [closure_kcap ha hd] at h1
    obtain ⟨h3, h4⟩ := h1
    have h5 : d' ≤ ‖z‖ := by simpa using h2
    have h6 := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply] at h6
    have h7 : d' ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (hd.trans hdd).le h5 2
    have h8 : d ^ 2 < d' ^ 2 := pow_lt_pow_left₀ hdd hd.le two_ne_zero
    show 0 < z.im
    rcases eq_or_lt_of_le h3 with h9 | h9
    · exfalso; rw [← h9] at h4 h6; nlinarith
    · exact h9
  have hS₁c : IsCompact S₁ := (kcap_region ha hd).cpt.diff isOpen_ball
  have hc : IsCompact (closedBall w r ∪ P '' S₁) :=
    (isCompact_closedBall _ _).union (hS₁c.image_of_continuousOn (C.phys_diff.continuousOn.mono hS₁H))
  have hsub : P '' kcap a d ⊆ closedBall w r ∪ P '' S₁ := by
    rintro _ ⟨z, hz, rfl⟩
    by_cases h1 : z ∈ ball (0 : ℂ) d'
    · exact Or.inl (ball_subset_closedBall (h ⟨z, ⟨hz.1, h1⟩, rfl⟩))
    · exact Or.inr ⟨z, ⟨subset_closure hz, h1⟩, rfl⟩
  have hcl := closure_minimal hsub hc.isClosed
  exact ⟨hc.of_isClosed_subset isClosed_closure hcl, hcl.trans
    (union_subset_union_right _ (image_mono fun z hz => ⟨hS₁H hz, hz.1⟩))⟩

/-- **Two nests at a new tip and rational regions between them.** -/
theorem exists_regions (C : Tip (e.trace τ) o G k₀ δ) (hN : New e τ) (hg : e.geometricTo T) (hτ : τ ≤ T)
    (ho : o.a.w = -e.U τ) {δ₂ : ℝ} (hδ₂ : 0 < δ₂) {A : Set ℂ} (hA : IsCompact A)
    (hA' : ∀ w ∈ A, w = e.η τ ∨ w ∈ (fun u => phys (e.trace τ) o (G u)) '' H) {O : Set ℂ} (hO : IsOpen O)
    (hOP : closure ((fun u => phys (e.trace τ) o (G u)) '' H) ⊆ O) :
    ∃ (a d₁ d₂ : ℝ) (F₁ F₂ : Rat3), 0 < a ∧ 0 < d₁ ∧ d₁ < d₂ ∧ d₂ < δ ∧ d₂ < δ₂ ∧ A ⊆ points (Bq F₁) ∧
      closure (points (Bq F₁)) \ e.trace τ ⊆ (fun u => phys (e.trace τ) o (G u)) '' kcap a (d₁ / 4) ∧
      (fun u => phys (e.trace τ) o (G u)) '' kcap (a + 1) (d₁ / 3) ⊆ points (Bq F₂) ∧
      points (Bq F₂) \ e.trace τ ⊆ (fun u => phys (e.trace τ) o (G u)) '' kcap (a + 1) (d₂ / 3) ∧
      points (Bq F₂) ⊆ O := by
  set P := fun u => phys (e.trace τ) o (G u) with hP
  have hδ := C.chart.pos
  set d₂ := min δ δ₂ / 2 with hd₂
  have hm : 0 < min δ δ₂ := lt_min hδ hδ₂
  have h20 : 0 < d₂ := by positivity
  have h2δ : d₂ < δ := by linarith [min_le_left δ δ₂]
  have h2δ' : d₂ < δ₂ := by linarith [min_le_right δ δ₂]
  obtain ⟨ρ₂, hρ₂, hn₂⟩ := C.near_cap hN hg hτ ho (a := 1) (d := d₂ / 3) one_pos (by positivity) (by linarith)
  obtain ⟨d', hd', hsm⟩ : ∃ d' > 0, P '' (H ∩ ball 0 d') ⊆ ball (e.η τ) (ρ₂ / 2) := by
    have h1 := C.tip_at hg hτ ho (ball_mem_nhds _ (half_pos hρ₂))
    obtain ⟨d', hd', h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨d', hd', by rintro _ ⟨u, hu, rfl⟩; exact h2 ⟨hu.2, hu.1⟩⟩
  set d₁ := min d₂ d' / 2 with hd₁
  have hm' : 0 < min d₂ d' := lt_min h20 hd'
  have h10 : 0 < d₁ := by positivity
  have h12 : d₁ < d₂ := by linarith [min_le_left d₂ d']
  have h1' : d₁ < d' := by linarith [min_le_right d₂ d']
  obtain ⟨ρ₁, hρ₁, hn₁⟩ := C.near_cap hN hg hτ ho (a := 1) (d := d₁ / 4) one_pos (by positivity) (by linarith)
  -- the height
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A \ ball (e.η τ) ρ₁ ⊆ P '' kcap ((n : ℝ) + 1) (d₁ / 4) := by
    refine (hA.diff isOpen_ball).elim_directed_cover (fun n : ℕ => P '' kcap ((n : ℝ) + 1) (d₁ / 4))
      (fun n => C.isOpen_image (isOpen_kcap _ _) kcap_H) ?_ ?_
    · rintro w ⟨hw, hw'⟩
      rcases hA' w hw with rfl | ⟨u, hu, rfl⟩
      · exact absurd (mem_ball_self hρ₁) hw'
      · obtain ⟨n₀, h1⟩ := kcap_exhaust hu (d₁ / 4)
        obtain ⟨n, h2⟩ := exists_nat_ge n₀
        exact mem_iUnion.2 ⟨n, u, h1 _ (by linarith), rfl⟩
    · refine (monotone_nat_of_le_succ fun n => image_mono (kcap_le ?_ (by positivity) le_rfl)).directed_le
      push_cast; linarith
  set a : ℝ := (n : ℝ) + 1 with ha
  have ha1 : 1 ≤ a := by rw [ha]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha0 : 0 < a := by linarith
  obtain ⟨F₁, h1, h2⟩ := exists_Bq hA (isOpen_ball.union (C.isOpen_image (isOpen_kcap a (d₁ / 4)) kcap_H))
    (O := ball (e.η τ) ρ₁ ∪ P '' kcap a (d₁ / 4)) fun w hw => by
      by_cases h3 : w ∈ ball (e.η τ) ρ₁
      · exact Or.inl h3
      · exact Or.inr (hn ⟨hw, h3⟩)
  obtain ⟨hcc, hcs⟩ := C.close_sub (a := a + 1) (d := d₁ / 3) (d' := d') (by linarith) (by positivity) (by linarith) hsm
  obtain ⟨F₂, h3, h4⟩ := exists_Bq hcc
    ((isOpen_ball.union (C.isOpen_image (isOpen_kcap (a + 1) (d₂ / 3)) kcap_H)).inter hO)
    (O := (ball (e.η τ) ρ₂ ∪ P '' kcap (a + 1) (d₂ / 3)) ∩ O) fun w hw => by
      refine ⟨?_, hOP (closure_mono (image_mono kcap_H) hw)⟩
      rcases hcs hw with h | ⟨z, ⟨hz, hz'⟩, rfl⟩
      · exact Or.inl (closedBall_subset_ball (by linarith) h)
      · refine Or.inr ⟨z, ⟨hz, ?_⟩, rfl⟩
        rw [closure_kcap (by linarith) (by positivity)] at hz'
        have h5 : (d₁ / 3) ^ 2 < (d₂ / 3) ^ 2 := pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
        exact hz'.2.trans_lt h5
  refine ⟨a, d₁, d₂, F₁, F₂, ha0, h10, h12, h2δ, h2δ', h1, ?_, subset_closure.trans h3, ?_,
    fun w hw => (h4 (subset_closure hw)).2⟩
  · rintro w ⟨hw, hw'⟩
    rcases h2 hw with h | h
    · exact (hn₁.trans (image_mono (kcap_le ha1 (by positivity) le_rfl))) ⟨h, hw'⟩
    · exact h
  · rintro w ⟨hw, hw'⟩
    rcases (h4 (subset_closure hw)).1 with h | h
    · exact (hn₂.trans (image_mono (kcap_le (by linarith) (by positivity) le_rfl))) ⟨h, hw'⟩
    · exact h

end IGBlueprint.Lib.N27_3Fin
