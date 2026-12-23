import IGBlueprint.Lib.RingGrowthDefs
import InteractingSLE.Foundations.Complex.RiemannMap
import QuantumZipper.Proofs.Complex.KoebeBasic

/-!
# Ring growth, from the pieces on the disc

`ring_growth_of` proves `Statement` from the six `Goal…` propositions: it moves `D` to the unit disc by a Riemann map which
sends a point of `K0` to `0`, gets strict decrease from `GoalGrow`, continuity from `GoalLeft` and `GoalRight` and the limit
from `GoalLength`, and moves the ring maps back.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open IGBlueprint.Lib.N30_1FinKoebe (Ann)

namespace IGBlueprint.Lib.RingGrowth

theorem outer_subset {D A : Set ℂ} : outer D A ⊆ D \ A := fun _ h => h.1

theorem isOpen_outer {D A : Set ℂ} (hD : IsOpen D) (hA : IsClosed A) : IsOpen (outer D A) := by
  have hO : IsOpen (D \ A) := hD.sdiff hA
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponentIn (D \ A) x, fun y hy => ?_, hO.connectedComponentIn, mem_connectedComponentIn hx.1⟩
  refine ⟨connectedComponentIn_subset _ _ hy, fun C hC hCD h => hx.2 C hC hCD ?_⟩
  rw [connectedComponentIn_eq hy]
  exact h

theorem image_outer_subset {D E A : Set ℂ} {φ ψ : ℂ → ℂ} (hφ : ContinuousOn φ D) (hψ : ContinuousOn ψ E)
    (hb : BijOn φ D E) (hbi : BijOn ψ E D) (hinv : InvOn ψ φ D E) (hA : A ⊆ D) :
    φ '' outer D A ⊆ outer E (φ '' A) := by
  have hmaps : φ '' (D \ A) ⊆ E \ φ '' A := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hb.mapsTo hy.1, ?_⟩
    rintro ⟨a, ha, he⟩
    exact hy.2 (hb.injOn (hA ha) hy.1 he ▸ ha)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨hmaps ⟨x, hx.1, rfl⟩, fun C hC hCE h => hx.2 (ψ '' C) (hC.image_of_continuousOn (hψ.mono hCE))
    ((image_mono hCE).trans hbi.mapsTo.image_subset) fun y hy => ?_⟩
  have hsub : connectedComponentIn (D \ A) x ⊆ D := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hpre : IsPreconnected (φ '' connectedComponentIn (D \ A) x) :=
    isPreconnected_connectedComponentIn.image _ (hφ.mono hsub)
  have hle : φ '' connectedComponentIn (D \ A) x ⊆ connectedComponentIn (E \ φ '' A) (φ x) :=
    hpre.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hx.1))
      ((image_mono (connectedComponentIn_subset _ _)).trans hmaps)
  exact ⟨φ y, h (hle (mem_image_of_mem _ hy)), hinv.1 (hsub hy)⟩

theorem image_fill {D E A : Set ℂ} {φ ψ : ℂ → ℂ} (hφ : ContinuousOn φ D) (hψ : ContinuousOn ψ E)
    (hb : BijOn φ D E) (hbi : BijOn ψ E D) (hinv : InvOn ψ φ D E) (hA : A ⊆ D) :
    φ '' fill D A = fill E (φ '' A) := by
  have h1 := image_outer_subset hφ hψ hb hbi hinv hA
  have hAE : φ '' A ⊆ E := (image_mono hA).trans hb.mapsTo.image_subset
  have h2 := image_outer_subset hψ hφ hbi hb ⟨hinv.2, hinv.1⟩ hAE
  rw [(hinv.1.mono hA).image_image] at h2
  have h3 : outer E (φ '' A) = φ '' outer D A := by
    refine Subset.antisymm (fun w hw => ?_) h1
    exact ⟨ψ w, h2 (mem_image_of_mem _ hw), hinv.2 hw.1.1⟩
  have hsub : outer D A ⊆ D := outer_subset.trans sdiff_subset
  unfold fill
  rw [h3, hb.injOn.image_sdiff_subset hsub, hb.image_eq]

theorem isOpen_ann (a b : ℝ) : IsOpen (Ann a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem differentiableOn_inv {f : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ f U)
    (hb : BijOn f U V) : DifferentiableOn ℂ (Function.invFunOn f U) V := by
  intro w hw
  obtain ⟨z, hz, rfl⟩ := hb.surjOn hw
  exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hU hd hb.injOn hz).differentiableAt.differentiableWithinAt

/-- A larger hull has a strictly smaller modulus. -/
theorem modulus_lt (hGrow : GoalGrow) {A B : Set ℂ} {a b : ℝ} {f g : ℂ → ℂ} (hA : Hull A) (hf : RingMap A a f)
    (hg : RingMap B b g) (hAB : A ⊆ B) (hne : ¬ B ⊆ A) (hBsub : B ⊆ ball 0 1) : b < a := by
  set U := Ann (Real.exp (-a)) 1 with hU
  set V := Ann (Real.exp (-b)) 1 with hV
  set h : ℂ → ℂ := Function.invFunOn f U ∘ g with hh
  have hsub : ball (0 : ℂ) 1 \ B ⊆ ball 0 1 \ A := sdiff_subset_sdiff_right hAB
  have hmem : ∀ z ∈ V, g z ∈ ball (0 : ℂ) 1 \ A := fun z hz => hsub (hg.bij.mapsTo hz)
  have hfh : ∀ z ∈ V, f (h z) = g z := fun z hz => hf.bij.surjOn.rightInvOn_invFunOn (hmem z hz)
  have hmaps : MapsTo h V U := fun z hz => hf.bij.surjOn.mapsTo_invFunOn (hmem z hz)
  have hdiff : DifferentiableOn ℂ h V :=
    (differentiableOn_inv (isOpen_ann _ _) hf.diff hf.bij).comp hg.diff hmem
  have hout : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ V, ρ < ‖z‖ → 1 - ε < ‖h z‖ := by
    intro ε hε
    obtain ⟨r, hr, hr'⟩ := hf.back (1 - ε) (by linarith)
    obtain ⟨ρ, hρ, hρ'⟩ := hg.out (1 - r) (by linarith)
    refine ⟨ρ, hρ, fun z hz hzρ => hr' _ (hmaps hz) ?_⟩
    rw [hfh z hz]
    have := hρ' z hz hzρ
    linarith
  have hexp : ∀ c : ℝ, 0 < c → Real.exp (-c) < 1 := fun c hc => Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨hle, heq⟩ := hGrow _ _ h (Real.exp_pos (-b)) (hexp b hg.pos) (Real.exp_pos (-a)) hdiff hmaps hout
  have hba : b ≤ a := by
    have := Real.exp_le_exp.1 hle
    linarith
  refine lt_of_le_of_ne hba fun he => hne fun x hx => ?_
  obtain ⟨c, hc, hcz⟩ := heq (by rw [he])
  by_contra hxA
  have hx1 : x ∈ ball (0 : ℂ) 1 \ A := ⟨hBsub hx, hxA⟩
  obtain ⟨y, hy, rfl⟩ := hf.bij.surjOn hx1
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hzV : c⁻¹ * y ∈ V := by
    rw [hV, he]
    have hn : ‖c⁻¹ * y‖ = ‖y‖ := by rw [norm_mul, norm_inv, hc, inv_one, one_mul]
    exact ⟨hn.symm ▸ hy.1, hn.symm ▸ hy.2⟩
  have h1 : h (c⁻¹ * y) = y := (hcz hzV).trans (mul_inv_cancel_left₀ hc0 y)
  have h2 := hfh _ hzV
  rw [h1] at h2
  exact (hg.bij.mapsTo hzV).2 (h2 ▸ hx)

theorem ring_growth_of (hMap : GoalMap) (hGrow : GoalGrow) (hLeft : GoalLeft) (hRight : GoalRight)
    (hLength : GoalLength) (hFill : GoalFill) : Statement := by
  intro D K0 γ K hDo hDs hDne hK0c hK0conn hK0nt hK0D hγc hγD hγ0 hK hmono htip
  obtain ⟨z0, hz0⟩ := hK0conn.nonempty
  obtain ⟨φ, hφ, hφ0, -, -⟩ := InteractingSLE.exists_isConformalBijection_ball hDo
    hDs.isPathConnected.isConnected hDs hDne (hK0D hz0)
  obtain ⟨hφd, hφb⟩ := hφ
  set ψ := Function.invFunOn φ D with hψ
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := differentiableOn_inv hDo hφd hφb
  have hinv : InvOn ψ φ D (ball 0 1) := hφb.invOn_invFunOn
  have hψb : BijOn ψ (ball 0 1) D := hφb.symm hinv.symm
  have hφc := hφd.continuousOn
  have hψc := hψd.continuousOn
  have hIcc : ∀ t ∈ Ico (0 : ℝ) 1, Icc 0 t ⊆ Ico (0 : ℝ) 1 := fun t ht s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hAD : ∀ t ∈ Ico (0 : ℝ) 1, K0 ∪ γ '' Icc 0 t ⊆ D := fun t ht =>
    union_subset hK0D ((image_mono (hIcc t ht)).trans hγD.image_subset)
  have hKD : ∀ t, K t ⊆ D := fun t => by rw [hK t]; exact sdiff_subset
  set K' : ℝ → Set ℂ := fun t => fill (ball 0 1) (φ '' K0 ∪ (φ ∘ γ) '' Icc 0 t) with hK'
  have hKK' : ∀ t ∈ Ico (0 : ℝ) 1, φ '' K t = K' t := by
    intro t ht
    rw [hK t, image_fill hφc hψc hφb hψb hinv (hAD t ht), image_union, ← image_comp]
  have hγ00 : γ 0 ∈ K0 := by
    have h00 : γ 0 ∈ D := hγD ⟨le_rfl, one_pos⟩
    have hOo : IsOpen (outer D K0) := isOpen_outer hDo hK0c.isClosed
    by_contra h
    have h0 : γ 0 ∈ D \ K0 := ⟨h00, h⟩
    have hopen : IsOpen (connectedComponentIn (D \ K0) (γ 0)) := (hDo.sdiff hK0c.isClosed).connectedComponentIn
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 (frontier_subset_closure hγ0) _ hopen (mem_connectedComponentIn h0)
    have hmem : γ 0 ∈ outer D K0 := by
      refine ⟨h0, fun C hC hCD hsub => hy2.2 C hC hCD ?_⟩
      rwa [← connectedComponentIn_eq hy1]
    exact hγ0.2 (hOo.interior_eq.symm ▸ hmem)
  have hfill := hFill (φ '' K0) (φ ∘ γ) K' (hK0c.image_of_continuousOn (hφc.mono hK0D))
    (hK0conn.image _ (hφc.mono hK0D)) (hK0nt.image_of_injOn (hφb.injOn.mono hK0D))
    ((image_mono hK0D).trans hφb.mapsTo.image_subset) ⟨z0, hz0, hφ0⟩ (hφc.comp hγc hγD) (hφb.mapsTo.comp hγD)
    (mem_image_of_mem φ hγ00) (fun t => rfl)
  obtain ⟨hHull, hmono', hpocket, hright⟩ := hfill
  have hex : ∀ t, ∃ (m : ℝ) (f : ℂ → ℂ), t ∈ Ico (0 : ℝ) 1 → RingMap (K' t) m f := by
    intro t
    by_cases ht : t ∈ Ico (0 : ℝ) 1
    · obtain ⟨m, f, h⟩ := hMap _ (hHull t ht).1
      exact ⟨m, f, fun _ => h⟩
    · exact ⟨0, id, fun h => absurd h ht⟩
  choose M F hMF using hex
  have hanti : StrictAntiOn M (Ico 0 1) := by
    intro s hs t ht hst
    have hss : K s ⊂ K t := hmono hs ht hst
    refine modulus_lt hGrow (hHull s hs).1 (hMF s hs) (hMF t ht) (hmono' hs ht hst.le) (fun h => hss.2 ?_)
      (hHull t ht).1.sub
    rw [← hKK' s hs, ← hKK' t ht] at h
    intro x hx
    obtain ⟨y, hy, hxy⟩ := h (mem_image_of_mem φ hx)
    rwa [hφb.injOn (hKD s hy) (hKD t hx) hxy] at hy
  have hcont : ContinuousOn M (Ico 0 1) := by
    intro t ht
    have hr : Tendsto M (𝓝[>] t) (𝓝 (M t)) := by
      have htb : t < (t + 1) / 2 := by linarith [ht.2]
      have hsub : Icc t ((t + 1) / 2) ⊆ Ico (0 : ℝ) 1 := fun s hs =>
        ⟨ht.1.trans hs.1, hs.2.trans_lt (by linarith [ht.2])⟩
      exact hRight K' t _ htb (fun s hs => (hHull s (hsub hs)).1) (hmono'.mono hsub) (hright t ht) M F
        (fun s hs => hMF s (hsub hs))
    have hl : 0 < t → Tendsto M (𝓝[<] t) (𝓝 (M t)) := by
      intro ht0
      exact hLeft K' 0 t ht0 (fun s hs => (hHull s (hIcc t ht hs)).1) (hmono'.mono (hIcc t ht))
        (hpocket t ⟨ht0, ht.2⟩) M F (fun s hs => hMF s (hIcc t ht hs))
    have h1 : 𝓝[≥] t = pure t ⊔ 𝓝[>] t := by rw [← Ioi_insert, nhdsWithin_insert]
    intro V hV
    rw [mem_map, mem_nhdsWithin_iff_eventually, ← nhdsLT_sup_nhdsGE t, eventually_sup, h1, eventually_sup,
      eventually_pure]
    refine ⟨?_, fun _ => show M t ∈ V from mem_of_mem_nhds hV, ?_⟩
    · rcases ht.1.lt_or_eq with ht0 | ht0
      · filter_upwards [hl ht0 hV] with s hs _
        exact hs
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s < t) hsI
        exact absurd hsI.1 (by linarith)
    · filter_upwards [hr hV] with s hs _
      exact hs
  refine ⟨M, fun t => ψ ∘ F t, fun t ht => ?_, hcont, hanti, fun u hu hlim => ?_⟩
  · have hR := hMF t ht
    have himg : ψ '' (ball 0 1 \ K' t) = D \ K t := by
      have hsub : K' t ⊆ ball 0 1 := (hHull t ht).1.sub
      rw [hψb.injOn.image_sdiff_subset hsub, hψb.image_eq, ← hKK' t ht, (hinv.1.mono (hKD t)).image_image]
    have hbij : BijOn ψ (ball 0 1 \ K' t) (D \ K t) := himg ▸ (hψb.injOn.mono sdiff_subset).bijOn_image
    refine ⟨hR.pos, hψd.comp hR.diff (fun z hz => (hR.bij.mapsTo hz).1), hbij.comp hR.bij, fun C hC hCD => ?_⟩
    have hC' : IsCompact (φ '' C) := hC.image_of_continuousOn (hφc.mono hCD)
    obtain ⟨r, hr, hCr⟩ : ∃ r < 1, φ '' C ⊆ closedBall (0 : ℂ) r := by
      rcases (φ '' C).eq_empty_or_nonempty with h | h
      · exact ⟨0, one_pos, h ▸ empty_subset _⟩
      obtain ⟨w, hw, hmax⟩ := hC'.exists_isMaxOn h continuous_norm.continuousOn
      refine ⟨‖w‖, ?_, fun y hy => mem_closedBall_zero_iff.2 (hmax hy)⟩
      exact mem_ball_zero_iff.1 ((image_mono hCD).trans hφb.mapsTo.image_subset hw)
    obtain ⟨ρ, hρ, hρ'⟩ := hR.out (1 - r) (by linarith)
    refine ⟨ρ, hρ, fun z hz hzρ hmem => ?_⟩
    have h1 : F t z ∈ φ '' C := ⟨_, hmem, hinv.2 (hR.bij.mapsTo hz).1⟩
    have h2 := mem_closedBall_zero_iff.1 (hCr h1)
    have h3 := hρ' z hz hzρ
    linarith
  · have hne : (Dᶜ : Set ℂ).Nonempty := nonempty_compl.2 hDne
    have hbdry : ∀ ε > 0, ε < 1 → ∀ᶠ n in atTop, 1 - ε < ‖φ (γ (u n))‖ := by
      intro ε hε hε1
      set C := ψ '' closedBall (0 : ℂ) (1 - ε) with hC
      have hsub : closedBall (0 : ℂ) (1 - ε) ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
      have hCc : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn (hψc.mono hsub)
      have hCne : C.Nonempty := (nonempty_closedBall.2 (by linarith)).image _
      obtain ⟨x, hx, hmin⟩ := hCc.exists_isMinOn hCne (continuous_infDist_pt (Dᶜ : Set ℂ)).continuousOn
      have hxD : x ∈ D := ((image_mono hsub).trans hψb.mapsTo.image_subset) hx
      have hpos : 0 < infDist x Dᶜ :=
        (hDo.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h => h hxD)
      filter_upwards [hlim.eventually_lt_const hpos] with n hn
      by_contra h
      have hmem : γ (u n) ∈ C :=
        ⟨φ (γ (u n)), mem_closedBall_zero_iff.2 (not_lt.1 h), hinv.1 (hγD (hu n))⟩
      exact not_lt.2 (hmin hmem) hn
    rw [Metric.tendsto_nhds]
    intro η hη
    have hA : 0 < 2 * Real.pi ^ 2 / η := by positivity
    set ε := Real.exp (-(2 * Real.pi ^ 2 / η)) / 2 with hε
    have he1 : Real.exp (-(2 * Real.pi ^ 2 / η)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have he0 : 0 < Real.exp (-(2 * Real.pi ^ 2 / η)) := Real.exp_pos _
    filter_upwards [hbdry ε (by positivity) (by rw [hε]; linarith)] with n hn
    have hR := hMF _ (hu n)
    have hb : φ (γ (u n)) ∈ K' (u n) := (hHull _ (hu n)).2
    have hb1 : ‖φ (γ (u n))‖ < 1 := mem_ball_zero_iff.1 ((hHull _ (hu n)).1.sub hb)
    set δ := 1 - ‖φ (γ (u n))‖ with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hδε : δ < ε := by rw [hδ]; linarith
    have hlen := hLength _ _ _ (hHull _ (hu n)).1 hR _ hb (by rw [hε] at hn; linarith)
    rw [← hδ] at hlen
    have hlog : 2 * Real.pi ^ 2 / η < Real.log (1 / (2 * δ)) := by
      rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by positivity)]
      have h2 : 2 * δ < Real.exp (-(2 * Real.pi ^ 2 / η)) := by rw [hε] at hδε; linarith
      calc Real.exp (2 * Real.pi ^ 2 / η) * (2 * δ)
          < Real.exp (2 * Real.pi ^ 2 / η) * Real.exp (-(2 * Real.pi ^ 2 / η)) :=
            mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.dist_eq, sub_zero, abs_of_pos hR.pos]
    have h3 : M (u n) * (2 * Real.pi ^ 2 / η) < 2 * Real.pi ^ 2 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left hlog hR.pos) hlen
    have h4 : M (u n) * (2 * Real.pi ^ 2 / η) = M (u n) / η * (2 * Real.pi ^ 2) := by ring
    rw [h4] at h3
    have h5 : M (u n) / η < 1 := by
      have hp : (0 : ℝ) < 2 * Real.pi ^ 2 := by positivity
      exact (mul_lt_iff_lt_one_left hp).1 h3
    exact (div_lt_one hη).1 h5

end IGBlueprint.Lib.RingGrowth
