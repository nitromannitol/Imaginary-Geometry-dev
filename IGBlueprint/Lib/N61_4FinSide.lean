import IGBlueprint.Lib.N61_4FinSid
import IGBlueprint.Lib.N52_1FinLawCell
import IGBlueprint.Lib.N29_5FinUnif

/-!
# Node 61.4: step 3, both sides of a contact

`off_first`, `off_second`: near a one-sided contact neither arc runs in the other one. **`sideStep : SideStep`.**
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N61_4Fin

open IGBlueprint IGBlueprint.Lib.N52_1Fin

variable {a b : Passage} {s t : ℝ} {X Y : Set ℂ}

theorem arc_cont {c : Passage} {u : ℝ} (h : c.localArc u) : ContinuousAt c.pos u := by
  obtain ⟨d, hd, -, h1, -⟩ := h
  exact h1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- The second arc leaves the first one. -/
theorem off_second {k d : ℝ} {e : Side} (hs : a.signed b k s t e d) (hX : Germ a s X) : ∃ᶠ u in 𝓝 t, b.pos u ∉ X := by
  obtain ⟨⟨-, hb, hst⟩, f, ⟨-, -, N, hN, -, hN0⟩, hfs, -⟩ := hs
  obtain ⟨O, hO, hXO⟩ := hX.2 N hN
  rw [hst] at hO
  refine ((hfs.2.filter_mono nhdsWithin_le_nhds).and_eventually ((arc_cont hb).eventually_mem hO)).mono ?_
  rintro u ⟨h1, h2⟩ h3
  obtain ⟨r, hr, he⟩ := hXO ⟨h3, h2⟩
  have h4 : 0 < -e.sign * (f.F (b.pos u)).im := h1
  rw [← he, hN0 r hr, mul_zero] at h4
  exact lt_irrefl _ h4

/-- The first arc leaves the second one. -/
theorem off_first (hp : a.pairedAt b s t) (hX : Germ a s X) (hY : Germ b t Y) (h : ∃ᶠ u in 𝓝 t, b.pos u ∉ X) :
    ∃ᶠ r in 𝓝 s, a.pos r ∉ Y := by
  intro h1
  simp only [not_not] at h1
  obtain ⟨⟨d, hd, -, ca, ia, -⟩, ⟨d', hd', -, cb, ib, -⟩, hst⟩ := hp
  set J := Icc (t - d') (t + d') with hJ
  obtain ⟨O, hO, hYO⟩ := hY.2 J (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨N, hN, hNX⟩ := hX.1
  have hca : ContinuousAt a.pos s := ca.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.and (hca.eventually_mem (by rwa [hst]))).and
    ((show ∀ᶠ r in 𝓝 s, r ∈ N from hN).and
      (show ∀ᶠ r in 𝓝 s, r ∈ Icc (s - d) (s + d) from Icc_mem_nhds (by linarith) (by linarith))))
  set I := Icc (s - ε / 2) (s + ε / 2) with hI
  have hIb : ∀ r ∈ I, r ∈ ball s ε := fun r hr => by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
  let R : ℝ → ℝ := Function.invFunOn b.pos J ∘ a.pos
  have hm : ∀ r ∈ I, a.pos r ∈ b.pos '' J := fun r hr => hYO ⟨(hball r (hIb r hr)).1.1, (hball r (hIb r hr)).1.2⟩
  have hR : ∀ r ∈ I, R r ∈ J ∧ b.pos (R r) = a.pos r := fun r hr => Function.invFunOn_pos (hm r hr)
  have htJ : t ∈ J := ⟨by linarith, by linarith⟩
  have hsI : s ∈ Ioo (s - ε / 2) (s + ε / 2) := ⟨by linarith, by linarith⟩
  have hRs : R s = t := ib (hR s (Ioo_subset_Icc_self hsI)).1 htJ ((hR s (Ioo_subset_Icc_self hsI)).2.trans hst)
  have hRc : ContinuousOn R I :=
    (N29_5Fin.continuousOn_invFunOn isCompact_Icc cb ib).comp (ca.mono fun r hr => (hball r (hIb r hr)).2.2) hm
  have hRi : InjOn R I := fun x hx y hy he => ia (hball x (hIb x hx)).2.2 (hball y (hIb y hy)).2.2 (by
    rw [← (hR x hx).2, ← (hR y hy).2, he])
  have hle : s - ε / 2 ≤ s + ε / 2 := by linarith
  have key : ∃ ε' > 0, ∀ u, |u - t| < ε' → ∃ r ∈ I, R r = u := by
    rcases hRc.strictMonoOn_of_injOn_Icc' hle hRi with h2 | h2
    · obtain ⟨ε', h3, h4⟩ := mono_surj hRc h2 hsI
      refine ⟨ε', h3, fun u hu => ?_⟩
      obtain ⟨r, hr, he⟩ := h4 u (by rwa [hRs])
      exact ⟨r, Ioo_subset_Icc_self hr, he⟩
    · obtain ⟨ε', h3, h4⟩ := mono_surj (τ := fun r => -R r) hRc.neg (fun x hx y hy hxy => neg_lt_neg (h2 hx hy hxy)) hsI
      refine ⟨ε', h3, fun u hu => ?_⟩
      obtain ⟨r, hr, he⟩ := h4 (-u) (by rw [hRs, ← abs_neg]; convert hu using 2; ring)
      exact ⟨r, Ioo_subset_Icc_self hr, neg_injective he⟩
  obtain ⟨ε', h3, h4⟩ := key
  refine h (Metric.eventually_nhds_iff_ball.2 ⟨ε', h3, fun u hu => ?_⟩)
  obtain ⟨r, hr, rfl⟩ := h4 u (by rwa [mem_ball, Real.dist_eq] at hu)
  show ¬ ¬ b.pos (R r) ∈ X
  rw [(hR r hr).2]
  exact not_not.2 (hNX ⟨r, (hball r (hIb r hr)).2.1, rfl⟩)

/-- The statement of `blind_local` for one neighbourhood. -/
def OneSide (X Y W : Set ℂ) : Prop :=
  ∀ D M : Set ℂ, D ⊆ M → M ⊆ W → closure D ⊆ W → IsPreconnected M → Disjoint M X → (M ∩ Y).Nonempty →
    ∀ q : ℂ → ℂ, DifferentiableOn ℂ q H → ContinuousOn q Hc → MapsTo q H D → volume {x : ℝ | q x ∈ X ∩ Y} = 0

/-- From the two sides to `NullAt`. -/
theorem two_sides {e : Side} {f : Flattening} (hp : a.pairedAt b s t) (hf : f.straight a s)
    (hone : ∀ᶠ u in 𝓝 t, 0 ≤ f.height e b u) (hX : Germ a s X) (hY : Germ b t Y) (hoff : ∃ᶠ u in 𝓝 t, b.pos u ∉ X)
    {W₁ W₂ : Set ℂ} (hW₁ : W₁ ∈ 𝓝 (a.pos s)) (hW₂ : W₂ ∈ 𝓝 (a.pos s)) (F₁ : OneSide X Y W₁) (F₂ : OneSide Y X W₂) :
    NullAt X (X ∩ Y) (a.pos s) := by
  obtain ⟨-, hf0, Ns, hNs, hmono, hreal⟩ := hf
  have hst := hp.2.2
  have hca : ContinuousAt a.pos s := arc_cont hp.1
  have hcb : ContinuousAt b.pos t := arc_cont hp.2.1
  -- the germs in the flattening
  obtain ⟨NX, hNX, hNXX⟩ := hX.1
  obtain ⟨O₁, hO₁, h1⟩ := hX.2 _ hNs
  obtain ⟨O₂, hO₂, h2⟩ := hY.2 _ hone
  rw [← hst] at hO₂
  have hσ : 0 < e.sign * e.sign := by cases e <;> simp [Side.sign]
  -- the points of the axis near the contact are on the first arc
  obtain ⟨ρ, hρ, hcov⟩ : ∃ ρ > 0, ∀ y, ‖f.F y‖ < ρ → (f.F y).im = 0 → y ∈ X := by
    obtain ⟨d, hd0, -, h3, -⟩ := hp.1
    obtain ⟨η, hη, hηb⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hNs hNX)
      (Icc_mem_nhds (by linarith : s - d < s) (by linarith : s < s + d)))
    have hsub : ∀ r ∈ Icc (s - η / 2) (s + η / 2), (r ∈ Ns ∧ r ∈ NX) ∧ r ∈ Icc (s - d) (s + d) := fun r hr => hηb (by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    have hc : ContinuousOn (fun r => (f.F (a.pos r)).re) (Icc (s - η / 2) (s + η / 2)) :=
      Complex.continuous_re.comp_continuousOn (f.F.continuous.comp_continuousOn (h3.mono fun r hr => (hsub r hr).2))
    obtain ⟨ρ, hρ, h4⟩ := mono_surj (r := s) hc (hmono.mono fun r hr => (hsub r hr).1.1) ⟨by linarith, by linarith⟩
    refine ⟨ρ, hρ, fun y h5 h6 => ?_⟩
    obtain ⟨r, hr, h7⟩ := h4 (f.F y).re (by
      rw [hf0, Complex.zero_re, sub_zero]; exact (Complex.abs_re_le_norm _).trans_lt h5)
    have hr' := hsub r (Ioo_subset_Icc_self hr)
    have h8 : a.pos r = y := f.F.injective (Complex.ext h7 ((hreal r hr'.1.1).trans h6.symm))
    exact h8 ▸ hNXX ⟨r, hr'.1.2, rfl⟩
  -- the size of the half discs
  obtain ⟨r₀, hr₀, hW⟩ : ∃ r₀ > 0, ∀ y, ‖f.F y‖ < r₀ → y ∈ W₁ ∩ W₂ ∩ (O₁ ∩ O₂) := by
    have h3 : f.F.symm ⁻¹' (W₁ ∩ W₂ ∩ (O₁ ∩ O₂)) ∈ 𝓝 (0 : ℂ) := f.F.symm.continuous.continuousAt.preimage_mem_nhds (by
      rw [← hf0, f.F.symm_apply_apply]; exact inter_mem (inter_mem hW₁ hW₂) (inter_mem hO₁ hO₂))
    obtain ⟨r₀, hr₀, h4⟩ := Metric.mem_nhds_iff.1 h3
    refine ⟨r₀, hr₀, fun y hy => ?_⟩
    have := h4 (show f.F y ∈ ball (0 : ℂ) r₀ by simpa using hy)
    rwa [mem_preimage, f.F.symm_apply_apply] at this
  set r := min ρ r₀ / 2 with hr
  have hr0 : 0 < r := half_pos (lt_min hρ hr₀)
  have hrρ : r < ρ := (half_lt_self (lt_min hρ hr₀)).trans_le (min_le_left _ _)
  have hrr₀ : r < r₀ := (half_lt_self (lt_min hρ hr₀)).trans_le (min_le_right _ _)
  set B : Set ℂ := f.F ⁻¹' ball 0 r with hB
  have hBm : ∀ {y}, y ∈ B ↔ ‖f.F y‖ < r := by intro y; simp [hB]
  have hBn : B ∈ 𝓝 (a.pos s) := f.F.continuous.continuousAt.preimage_mem_nhds (by rw [hf0]; exact ball_mem_nhds _ hr0)
  have hcl : ∀ κ, closure (f.F ⁻¹' hd κ r) ⊆ W₁ ∩ W₂ := fun κ y hy => by
    rw [← f.F.preimage_closure] at hy
    have h3 : f.F y ∈ closedBall (0 : ℂ) r := closure_ball_subset_closedBall (closure_mono inter_subset_left hy)
    exact (hW y ((mem_closedBall_zero_iff.1 h3).trans_lt hrr₀)).1
  have hsubB : ∀ κ, f.F ⁻¹' hd κ r ⊆ B := fun κ y hy => hy.1
  have hBW : ∀ y ∈ B, y ∈ W₁ ∩ W₂ ∩ (O₁ ∩ O₂) := fun y hy => hW y ((hBm.1 hy).trans hrr₀)
  have hpre : ∀ κ, IsPreconnected (f.F ⁻¹' hd κ r) := fun κ => by
    rw [← f.F.image_symm]; exact (hd_convex κ r).isPreconnected.image _ f.F.symm.continuous.continuousOn
  have hXim : ∀ y ∈ X, y ∈ B → (f.F y).im = 0 := fun y hy hyB => by
    obtain ⟨u, hu, rfl⟩ := h1 ⟨hy, (hBW y hyB).2.1⟩; exact hreal u hu
  have hYim : ∀ y ∈ Y, y ∈ B → 0 ≤ -e.sign * (f.F y).im := fun y hy hyB => by
    obtain ⟨u, hu, rfl⟩ := h2 ⟨hy, (hBW y hyB).2.2⟩; exact hu
  have hEim : ∀ y ∈ X ∩ Y ∩ B, ‖f.F y‖ < r ∧ (f.F y).im = 0 := fun y hy => ⟨hBm.1 hy.2, hXim y hy.1.1 hy.2⟩
  -- the side of the second arc
  have P₁ : Polar (f.F ⁻¹' hd (-e.sign) r) (X ∩ Y ∩ B) := by
    refine half_polar f.F (by rwa [neg_mul_neg]) hr0 hEim fun q q1 q2 q3 => measure_mono_null (fun x hx => hx.1)
      (F₁ _ _ Subset.rfl (fun y hy => (hBW y (hsubB _ hy)).1.1) (fun y hy => (hcl _ hy).1) (hpre _) ?_ ?_ q q1 q2 q3)
    · rw [disjoint_left]
      intro y hy hyX
      have h3 : 0 < -e.sign * (f.F y).im := hy.2
      rw [hXim y hyX (hsubB _ hy), mul_zero] at h3; exact lt_irrefl _ h3
    · obtain ⟨u, h3, h4, h5⟩ := (hoff.and_eventually ((hcb.eventually_mem (by rwa [← hst])).and
        (show ∀ᶠ u in 𝓝 t, b.pos u ∈ Y from by
          obtain ⟨N, hN, hNY⟩ := hY.1; exact mem_of_superset hN fun u hu => hNY ⟨u, hu, rfl⟩))).exists
      refine ⟨b.pos u, ⟨h4, lt_of_le_of_ne (hYim _ h5 h4) fun h6 => h3 (hcov _ ((hBm.1 h4).trans hrρ) ?_)⟩, h5⟩
      exact (mul_eq_zero.1 h6.symm).resolve_left fun h => by rw [neg_eq_zero] at h; simp [h] at hσ
  -- the other side
  have P₂ : Polar (f.F ⁻¹' hd e.sign r) (X ∩ Y ∩ B) := by
    obtain ⟨u, h3, h4, h5⟩ := ((off_first hp hX hY hoff).and_eventually ((hca.eventually_mem hBn).and
      (show ∀ᶠ u in 𝓝 s, a.pos u ∈ X from mem_of_superset hNX fun u hu => hNXX ⟨u, hu, rfl⟩))).exists
    have h6 : a.pos u ∈ closure (f.F ⁻¹' hd e.sign r) := by
      rw [← f.F.preimage_closure]; exact hd_near hσ (hBm.1 h4) (hXim _ h5 h4)
    refine half_polar f.F hσ hr0 hEim fun q q1 q2 q3 => measure_mono_null (t := {x : ℝ | q x ∈ Y ∩ X})
      (fun x hx => ⟨hx.1.2, hx.1.1⟩)
      (F₂ (f.F ⁻¹' hd e.sign r) (insert (a.pos u) (f.F ⁻¹' hd e.sign r)) (subset_insert _ _) ?_ (fun y hy => (hcl _ hy).2) ?_ ?_
        ⟨a.pos u, mem_insert _ _, h5⟩ q q1 q2 q3)
    · exact insert_subset (hBW _ h4).1.2 fun y hy => (hBW y (hsubB _ hy)).1.2
    · exact (hpre _).subset_closure (subset_insert _ _) (insert_subset h6 subset_closure)
    · rw [disjoint_left]
      rintro y (rfl | hy) hyY
      · exact h3 hyY
      · have h7 : 0 < e.sign * (f.F y).im := hy.2
        have h8 := hYim y hyY (hsubB _ hy)
        linarith
  refine ⟨B, hBn, fun i => f.F ⁻¹' hd (bif i then -e.sign else e.sign) r, fun i => ?_, fun M hM hMc hMX => ?_⟩
  · cases i
    exacts [P₂, P₁]
  · have hop : ∀ κ, IsOpen (f.F ⁻¹' hd κ r) := fun κ => (hd_open κ r).preimage f.F.continuous
    have hdj : Disjoint (f.F ⁻¹' hd (-e.sign) r) (f.F ⁻¹' hd e.sign r) := by
      rw [disjoint_left]
      intro y hy hy'
      have h7 : 0 < -e.sign * (f.F y).im := hy.2
      have h8 : 0 < e.sign * (f.F y).im := hy'.2
      linarith
    have hcov' : M ⊆ f.F ⁻¹' hd (-e.sign) r ∪ f.F ⁻¹' hd e.sign r := by
      intro y hy
      have hyB := hM hy
      have h3 : (f.F y).im ≠ 0 := fun h => disjoint_left.1 hMX hy (hcov y ((hBm.1 hyB).trans hrρ) h)
      have h4 : e.sign * (f.F y).im ≠ 0 := mul_ne_zero (fun h => by simp [h] at hσ) h3
      rcases h4.lt_or_gt with h5 | h5
      · exact Or.inl ⟨hyB, by show 0 < -e.sign * (f.F y).im; linarith⟩
      · exact Or.inr ⟨hyB, h5⟩
    rcases hMc.subset_or_subset (hop (-e.sign)) (hop e.sign) hdj hcov' with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩

/-- **Step 3.** -/
theorem sideStep : SideStep := by
  rintro k a b s t X Y hk ⟨e, ⟨hp, f, hf, hone⟩, hbox⟩ hst hX hY
  obtain ⟨g, H', C, O, s₀, s₁, t₀, t₁, τ, σ, -, hG, -, hgood, -, b2, b3, -, -, b6, b7, -, R₁, R₂, hsg⟩ := hbox 1 one_pos
  have hG : GateFine k e g H' := hG
  have hca : ContinuousAt a.pos s := arc_cont hp.1
  have hs : s ∈ Ioo s₀ s₁ := ⟨b2, b3⟩
  have ht : t ∈ Ioo t₀ t₁ := ⟨b6, b7⟩
  obtain ⟨-, -, -, -, B₁, B₂⟩ := hG
  generalize g.first k H' = v at *
  generalize g.second k H' = w at *
  have hcon : ∀ r ∈ Ioc s₀ s₁, ∀ r' ∈ Ioc t₀ t₁, a.pos r = b.pos r' → (τ r, σ r') ∈ v.gateContacts w := fun r hr r' hr' h =>
    ⟨R₁.arc hr, R₂.arc hr', hgood.2.2.2.1 (R₁.cap r hr) (R₂.cap r' hr') (by
      rw [R₁.pos r hr, R₂.pos r' hr', h])⟩
  by_cases hq : ∃ q ∈ v.gateContacts w, q.1 < τ s
  swap
  · -- no earlier contact
    left
    obtain ⟨O', hO', hYO⟩ := hY.2 (Ioo t₀ t₁) (Ioo_mem_nhds b6 b7)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((hca.eventually_mem (by rwa [hst])).and (show ∀ᶠ r in 𝓝 s, r ∈ Ioo s₀ s₁ from Ioo_mem_nhds b2 b3))
    refine ⟨ε, hε, fun r hr hrY => hq ?_⟩
    obtain ⟨h1, h2⟩ := hball r (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
    obtain ⟨r', hr', he⟩ := hYO ⟨hrY, h1⟩
    exact ⟨_, hcon r (Ioo_subset_Ioc_self h2) r' (Ioo_subset_Ioc_self hr') he.symm,
      R₁.mono (Ioo_subset_Icc_self h2) (Ioo_subset_Icc_self hs) hr.2⟩
  right
  have hpc := hcon s (Ioo_subset_Ioc_self hs) t (Ioo_subset_Ioc_self ht) hst
  have hfirst : ∀ r ∈ Ioc s₀ s₁, v.pos (τ r) ∈ points C.cap ∧ C.map (v.pos (τ r)) = a.pos r := fun r hr =>
    ⟨R₁.cap r hr, R₁.pos r hr⟩
  have hsecond : ∀ r ∈ Ioc t₀ t₁, w.pos (σ r) ∈ points C.cap ∧ C.map (w.pos (σ r)) = b.pos r := fun r hr =>
    ⟨R₂.cap r hr, R₂.pos r hr⟩
  obtain ⟨W₁, hW₁, F₁⟩ := blind_local (φ := C.map) C.cap.isOpen hgood.2.2.1 hgood.2.2.2.1 hs ht R₁.cont R₁.mono R₂.cont hfirst hsecond hcon
    hst hX hY (B₁ _ hpc hq)
  obtain ⟨W₂, hW₂, F₂⟩ := blind_local (φ := C.map) C.cap.isOpen hgood.2.2.1 hgood.2.2.2.1 ht hs R₂.cont R₂.mono R₁.cont hsecond hfirst
    (C := Prod.swap '' v.gateContacts w) (fun r hr r' hr' h => ⟨(τ r', σ r), hcon r' hr' r hr h.symm, rfl⟩) hst.symm hY hX (B₂ _ hpc hq)
  rw [← hst] at hW₂
  exact two_sides hp hf hone hX hY (off_second hsg hX) hW₁ hW₂ F₁ F₂

end IGBlueprint.Lib.N61_4Fin
