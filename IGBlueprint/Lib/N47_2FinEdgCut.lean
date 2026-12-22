import IGBlueprint.Lib.N47_2FinEdgSid
import IGBlueprint.Lib.N47_2FinEdgTop

/-!
# Node 47.2: an exposed arc has no contact inside

A contact `z` is visited once, and it splits the path into two pieces which meet only there (`cut_split`). If an exposed arc ran through
`z`, points of both pieces near `z` would be joined inside the filled path without `z`, which `no_cut` excludes.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N47_2Fin

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

variable {f : SphereMap} {U : Region} {x y z : Sph} {a X : Curve} {s : Side} {Z : BankPair} {K : ℝ}

theorem bank_disjoint (hf : StripChart f U x y) (h1 : z ∈ bank f .left) (h2 : z ∈ bank f .right) : False := by
  obtain ⟨_, ⟨t, ht, rfl⟩, e1⟩ := h1
  obtain ⟨_, ⟨u, hu, rfl⟩, e2⟩ := h2
  have h3 : t = u := by
    have := hf.2 (real_cl t) (real_cl u) (e1.trans e2.symm)
    exact_mod_cast OnePoint.coe_injective this
  simp only [Side.ray, Side.sign, mem_ofPred_eq] at ht hu
  linarith

theorem once {T : ℝ} (hv : X.visits z = 1) (hT : T ∈ I) (hz : X.run T = z) : ∀ t ∈ I, X.run t = z → t = T := by
  intro t ht h
  obtain ⟨u, hu⟩ := encard_eq_one.1 hv
  have h1 : t ∈ X.times z := ⟨ht, h⟩
  have h2 : T ∈ X.times z := ⟨hT, hz⟩
  rw [hu] at h1 h2
  exact (mem_singleton_iff.1 h1).trans (mem_singleton_iff.1 h2).symm

theorem once_first {T : ℝ} (hv : X.visits z = 1) (hT : T ∈ I) (hz : X.run T = z) : X.firstTime {z} = T :=
  once hv hT hz _ (N4_1.firstTime_mem X _) (first_run ⟨T, hT, hz⟩)

/-- A point between the two ends of a disk on both walks is one of the ends. -/
theorem between_ends {C : Chamber} (hs : ∀ s, (Z s).Simple) (hf : ∃ f, Z.fits C f) (hl : ∀ s, (Z s).precedes C.leave z)
    (he : ∀ s, (Z s).precedes z C.enter) : z = C.leave ∨ z = C.enter := by
  obtain ⟨f, hf, hb⟩ := hf
  by_contra hn
  rw [not_or] at hn
  have key : ∀ s, z ∈ bank f s := fun s => by
    obtain ⟨l, hl', τ, hτ, h1, e1, e2⟩ := N15_8Fin.order_times (hs s) (hl s) (Ne.symm hn.1)
    obtain ⟨τ', hτ', e, he', h2, e3, e4⟩ := N15_8Fin.order_times (hs s) (he s) hn.2
    have : τ' = τ := hs s hτ' hτ (e3.trans e2.symm)
    subst this
    rw [hb s]
    show z ∈ ((Z s).between C.leave C.enter).openTrace
    rw [← e1, ← e4, (N15_8Fin.run_arc (hs s) hl' he' (h1.trans h2)).2]
    exact ⟨τ', ⟨h1, h2⟩, e2⟩
  exact bank_disjoint hf (key .left) (key .right)

/-- **A contact splits the path.** -/
theorem cut_split (hZ : Z.ordered X) (hz : z ∈ Z.contacts) {T : ℝ} (hT : T ∈ I) (hzT : X.run T = z) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ I)
    (h₂ : t₂ ∈ I) (h1 : t₁ ≤ T) (h2 : T ≤ t₂) (h : X.run t₁ = X.run t₂) : X.run t₁ = z := by
  obtain ⟨hs, -, -, -, -, -, hback, -, hvis, hint, -⟩ := hZ
  have hzv := hvis z hz
  by_cases hw : X.run t₁ ∈ Z.contacts
  · have e := once (hvis _ hw) h₁ rfl t₂ h₂ h.symm
    have : t₁ = T := le_antisymm h1 (h2.trans e.le)
    rw [this, hzT]
  obtain ⟨C, ⟨hC, -, htimes⟩, -⟩ := hint _ ⟨run_mem X h₁, hw⟩
  have i1 : t₁ ∈ C.interval X := htimes ⟨h₁, rfl⟩
  have i2 : t₂ ∈ C.interval X := htimes ⟨h₂, h.symm⟩
  have hfT := once_first hzv hT hzT
  obtain ⟨he, hl, -, hf⟩ := hC
  have hsub : ∀ {w} (s : Side), w ∈ Z.contacts → w ∈ (Z s).trace := fun {w} s hw => by
    cases s; exacts [hw.1, hw.2]
  have p1 : ∀ s, (Z s).precedes C.leave z := fun s => ((hback s).2 _ (hsub s hl) _ (hsub s hz)).2
    ⟨(hback s).1 (hsub s hz), (hback s).1 (hsub s hl), by rw [hfT]; exact h2.trans i2.2⟩
  have p2 : ∀ s, (Z s).precedes z C.enter := fun s => ((hback s).2 _ (hsub s hz) _ (hsub s he)).2
    ⟨(hback s).1 (hsub s he), (hback s).1 (hsub s hz), by rw [hfT]; exact i1.1.trans h1⟩
  rcases between_ends (fun s => (hs s).1) hf p1 p2 with e | e
  · have : t₂ = T := le_antisymm (i2.2.trans (by show X.firstTime {C.leave} ≤ T; rw [← e, hfT])) h2
    rw [h, this, hzT]
  · have : t₁ = T := le_antisymm h1 (le_trans (by show T ≤ X.firstTime {C.enter}; rw [← e, hfT]) i1.1)
    rw [this, hzT]

theorem half_ball_conn (t ε : ℝ) (hε : 0 < ε) : IsPreconnected ((ball (t : ℂ) ε ∩ {w : ℂ | 0 ≤ w.im}) \ {(t : ℂ)}) := by
  have h1 : IsPreconnected (ball (t : ℂ) ε ∩ {w : ℂ | 0 < w.im}) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  refine h1.subset_closure (fun w hw => ⟨⟨hw.1, (show (0 : ℝ) < w.im from hw.2).le⟩, ?_⟩) ?_
  · rintro rfl
    have : (0 : ℝ) < ((t : ℝ) : ℂ).im := hw.2
    simp at this
  · rintro w ⟨⟨h2, h3⟩, -⟩
    rw [Metric.mem_closure_iff]
    intro r hr
    have hd : 0 < ε - dist w t := sub_pos.2 h2
    set δ := min (r / 2) ((ε - dist w t) / 2) with hδ
    have hδ0 : 0 < δ := by positivity
    have e : dist w (w + (δ : ℂ) * Complex.I) = δ := by
      rw [dist_self_add_right, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ0.le]
    refine ⟨w + (δ : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball]
      calc _ ≤ dist (w + (δ : ℂ) * Complex.I) w + dist w t := dist_triangle _ _ _
        _ < ε := by rw [dist_comm, e]; linarith [min_le_right (r / 2) ((ε - dist w t) / 2)]
    · show 0 < (w + (δ : ℂ) * Complex.I).im
      have h3' : 0 ≤ w.im := h3
      simp; linarith
    · rw [e]; linarith [min_le_left (r / 2) ((ε - dist w t) / 2)]

/-- **No contact inside an exposed arc.** -/
theorem no_contact (hZ : Z.bandLaw K X) (ha : exposedArc X s a) {t₀ : ℝ} (ht : t₀ ∈ Ioo (0 : ℝ) 1) : a.run t₀ ∉ Z.contacts := by
  intro hz
  obtain ⟨hs, hback, hdisc, hfr, U, f, hf, hbank, hU, G, hG, haG, hFG⟩ := ha
  have hIo : Ioo (0 : ℝ) 1 ⊆ I := Ioo_subset_Icc_self
  have hop : ∀ {t}, t ∈ Ioo (0 : ℝ) 1 → a.run t ∈ a.openTrace := fun h => mem_image_of_mem _ h
  have hpF : pole ∉ planarFill X.trace := pole_not_mem_fill ⟨_, hfr (run_mem a mem0)⟩
  have hpX : pole ∉ X.trace := fun h => hpF (subset_fill _ h)
  obtain ⟨T, hT, hzT⟩ := hback.1 (run_mem a (hIo ht))
  have hvis := hZ.1.2.2.2.2.2.2.2.2.1 _ hz
  have hun := once hvis hT hzT
  have hXc := N17_2Window.continuous_run X
  set A₁ := X.run '' Icc 0 T with hA₁
  set A₂ := X.run '' Icc T 1 with hA₂
  have hAu : A₁ ∪ A₂ = X.trace := by
    rw [hA₁, hA₂, ← image_union, Icc_union_Icc_eq_Icc hT.1 hT.2]; rfl
  have s₁ : Icc 0 T ⊆ I := Icc_subset_Icc le_rfl hT.2
  have s₂ : Icc T 1 ⊆ I := Icc_subset_Icc hT.1 le_rfl
  have hAi : A₁ ∩ A₂ = {a.run t₀} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨T, ⟨hT.1, le_rfl⟩, hzT⟩, ⟨T, ⟨le_rfl, hT.2⟩, hzT⟩⟩)
    rintro _ ⟨⟨t₁, h₁, rfl⟩, ⟨t₂, h₂, e⟩⟩
    exact cut_split hZ.1 hz hT hzT (s₁ h₁) (s₂ h₂) h₁.2 h₂.1 e.symm
  have c₁ : A₁ \ {a.run t₀} = X.run '' Ico 0 T := by
    ext w
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hne⟩
      exact ⟨t, ⟨ht.1, ht.2.lt_of_ne fun e => hne (by rw [e, hzT]; rfl)⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, Ico_subset_Icc_self ht, rfl⟩, fun e => ht.2.ne (hun t (s₁ (Ico_subset_Icc_self ht)) e)⟩
  have c₂ : A₂ \ {a.run t₀} = X.run '' Ioc T 1 := by
    ext w
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hne⟩
      exact ⟨t, ⟨ht.1.lt_of_ne fun e => hne (by rw [← e, hzT]; rfl), ht.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, Ioc_subset_Icc_self ht, rfl⟩, fun e => ht.1.ne' (hun t (s₂ (Ioc_subset_Icc_self ht)) e)⟩
  -- the chart near the contact
  obtain ⟨θ, hθ, hθ'⟩ := bank_order hs hf hbank
  obtain ⟨u₀, hu₀, e₀⟩ : ∃ u₀, 0 < u₀ ∧ t₀ = θ u₀ := by
    have h1 : a.run t₀ ∈ bank f s := hbank ▸ hop ht
    obtain ⟨_, ⟨_, hr, rfl⟩, e⟩ := h1
    obtain ⟨u, hu, rfl⟩ := ray_sign hr
    exact ⟨u, hu, hs (hIo ht) (hIo (hθ' u hu).1) (by rw [(hθ' u hu).2, e])⟩
  have hz₀ : f (realPt (s.sign * u₀)) = a.run t₀ := by rw [e₀, (hθ' u₀ hu₀).2]
  have hcl : ∀ w : ℂ, 0 ≤ w.im → pt w ∈ closure half := fun w hw => N4_5.pt_mem_closure_half hw
  have hfc : ContinuousOn (fun w : ℂ => f (pt w)) {w : ℂ | 0 ≤ w.im} :=
    hf.1.1.2.comp OnePoint.continuous_coe.continuousOn hcl
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball ((s.sign * u₀ : ℝ) : ℂ) ε ∩ {w : ℂ | 0 ≤ w.im} ⊆ (fun w : ℂ => f (pt w)) ⁻¹' G := by
    refine Metric.mem_nhdsWithin_iff.1 ((hfc _ (by simp)).preimage_mem_nhdsWithin (hG.mem_nhds ?_))
    show f (realPt (s.sign * u₀)) ∈ G
    rw [hz₀]; exact haG (hop ht)
  set N := (fun w : ℂ => f (pt w)) '' ((ball ((s.sign * u₀ : ℝ) : ℂ) ε ∩ {w : ℂ | 0 ≤ w.im}) \ {((s.sign * u₀ : ℝ) : ℂ)}) with hN
  have hNc : IsPreconnected N := (half_ball_conn _ _ hε).image _ (hfc.mono fun w hw => hw.1.2)
  have hNF : N ⊆ planarFill (A₁ ∪ A₂) \ {a.run t₀} := by
    rintro _ ⟨w, ⟨hw, hne⟩, rfl⟩
    refine ⟨?_, fun e => hne ?_⟩
    · rw [hAu]
      have h1 : f (pt w) ∈ closure U ∩ G := ⟨(N38_1Fin.frontier_strip hf).2.1 ▸ mem_image_of_mem f (hcl w hw.2), hball hw⟩
      rw [← hFG] at h1
      exact h1.1
    · exact OnePoint.coe_injective (hf.2 (hcl w hw.2) (real_cl _) ((mem_singleton_iff.1 e).trans hz₀.symm))
  set δ := min (ε / 2) (u₀ / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδu : δ < u₀ := (min_le_right _ _).trans_lt (by linarith)
  have hsg : |s.sign| = 1 := N14_1.abs_sign s
  have hNm : ∀ u : ℝ, u ≠ u₀ → |u - u₀| < ε → f (realPt (s.sign * u)) ∈ N := fun u hne hu => by
    refine ⟨((s.sign * u : ℝ) : ℂ), ⟨⟨?_, by simp⟩, fun e => hne ?_⟩, rfl⟩
    · rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, ← mul_sub, Real.norm_eq_abs, abs_mul, hsg, one_mul]
      exact hu
    · have h1 : s.sign * u = s.sign * u₀ := by exact_mod_cast mem_singleton_iff.1 e
      exact mul_left_cancel₀ (by cases s <;> simp [Side.sign]) h1
  have hfT := once_first hvis hT hzT
  have hmem : ∀ u, 0 < u → f (realPt (s.sign * u)) ∈ a.trace := fun u hu => (hθ' u hu).2 ▸ run_mem a (hIo (hθ' u hu).1)
  have hord : ∀ u v, 0 < u → 0 < v → u ≤ v → X.precedes (f (realPt (s.sign * v))) (f (realPt (s.sign * u))) := fun u v hu hv huv => by
    refine (hback.2 _ (hmem u hu) _ (hmem v hv)).1 ?_
    rw [← (hθ' u hu).2, ← (hθ' v hv).2]
    exact (prec_iff hs (hIo (hθ' u hu).1) (hIo (hθ' v hv).1)).2 (hθ.monotoneOn hu hv huv)
  have hu₁ : 0 < u₀ - δ := by linarith
  have hu₂ : 0 < u₀ + δ := by linarith
  have hxA : f (realPt (s.sign * (u₀ - δ))) ∈ A₂ := by
    have h1 := hord _ _ hu₁ hu₀ (by linarith)
    refine ⟨_, ⟨?_, (N4_1.firstTime_mem X _).2⟩, first_run h1.2.1⟩
    rw [← hfT, ← hz₀]; exact h1.2.2
  have hyA : f (realPt (s.sign * (u₀ + δ))) ∈ A₁ := by
    have h1 := hord _ _ hu₀ hu₂ (by linarith)
    refine ⟨_, ⟨(N4_1.firstTime_mem X _).1, ?_⟩, first_run h1.1⟩
    have h2 := h1.2.2
    rwa [hz₀, hfT] at h2
  have hcomp : ∀ {p q : ℝ}, IsClosed (X.run '' Icc p q) := (isCompact_Icc.image hXc).isClosed
  refine no_cut (A₁ := A₁) (A₂ := A₂) (N := N) hcomp hcomp (fun h => hpX (hAu ▸ Or.inl h)) (fun h => hpX (hAu ▸ Or.inr h)) hAi
    (c₁ ▸ (isPreconnected_Ico.image _ hXc.continuousOn)) (c₂ ▸ (isPreconnected_Ioc.image _ hXc.continuousOn)) hNc hNF
    ⟨hNm _ (by linarith) ?_, hyA⟩ (by rw [hAu]; exact hfr (hmem _ hu₂)) ⟨hNm _ (by linarith) ?_, hxA⟩
    (by rw [hAu]; exact hfr (hmem _ hu₁))
  · rw [add_sub_cancel_left, abs_of_pos hδ0]; exact hδε
  · rw [show u₀ - δ - u₀ = -δ by ring, abs_neg, abs_of_pos hδ0]; exact hδε

end IGBlueprint.Lib.N47_2Fin
