import IGBlueprint.Lib.N33_2_Erase
import IGBlueprint.Lib.N33_2_CompactWindow
import IGBlueprint.Lib.N30_2AmbientCov
import QuantumZipper.Proofs.GFF.K3.MixedM7D2

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical InnerProductSpace RealInnerProductSpace

/-! Node 33.2, task 11: recorded orthonormal test families which exhaust the Green
covariance of the recorded window. -/

namespace IGBlueprint.Lib.N33_2

open QuantumZipper QuantumZipper.K3

variable {U : Window}

theorem test_mem_zeroSpace (f : Test U) {A : Set ℂ} (hf : tsupport (f : ℂ → ℝ) ⊆ A) :
    (f : ℂ → ℝ) ∈ zeroSpace A := ⟨f.contDiff, f.hasCompactSupport, hf⟩

/-- Dirichlet pairing of tests is the inner product of gradient features on any domain which
contains both supports. -/
theorem dirPair_eq_inner (f g : Test U) (A : Set ℂ) (hf : tsupport (f : ℂ → ℝ) ⊆ A)
    (hg : tsupport (g : ℂ → ℝ) ⊆ A) :
    dirPair (points U) f g = ⟪gradFeat A f, gradFeat A g⟫ := by
  have hV := isDNSpace_zeroSpace A
  have hfm := test_mem_zeroSpace f hf
  have hgm := test_mem_zeroSpace g hg
  have hfg := hV.add_mem _ hfm _ hgm
  have hE : ∀ u : ℂ → ℝ, u ∈ zeroSpace A → tsupport u ⊆ points U →
      energy (points U) u = ‖gradFeat A u‖ ^ 2 := by
    intro u hu huU
    rw [norm_gradFeat_sq (hV.smooth u hu) (hV.energy u hu)]
    change dirichletEnergyOn (points U) u = dirichletEnergyOn A u
    rw [energy_eq_of_tsupport_subset huU, energy_eq_of_tsupport_subset hu.2.2]
  have hsU : tsupport ((f : ℂ → ℝ) + (g : ℂ → ℝ)) ⊆ points U :=
    (tsupport_add _ _).trans (union_subset f.tsupport_subset g.tsupport_subset)
  unfold dirPair
  rw [hE _ hfg hsU, hE _ hfm f.tsupport_subset, hE _ hgm g.tsupport_subset,
    gradFeat_add hV hfm hgm, norm_add_sq_real]
  ring

/-- One Gram–Schmidt step: append the normalized residual of `f`, if it is not zero. -/
def gsStep (L : List (Test U)) (f : Test U) : List (Test U) :=
  let ρ : Test U := f - (L.map fun w : Test U => (dirPair (points U) w f • w : Test U)).sum
  if dirPair (points U) ρ ρ = 0 then L else L ++ [(Real.sqrt (dirPair (points U) ρ ρ))⁻¹ • ρ]

/-- Gram–Schmidt of the selected members of the sequence `u`, one bit per member. -/
def gsList (u : ℕ → Test U) (bits : List Bool) : List (Test U) :=
  (List.range bits.length).foldl
    (fun L i => if bits[i]? = some true then gsStep L (u i) else L) []

theorem gsList_nil (u : ℕ → Test U) : gsList u [] = [] := rfl

theorem gsList_snoc (u : ℕ → Test U) (bits : List Bool) (b : Bool) :
    gsList u (bits ++ [b]) =
      if b = true then gsStep (gsList u bits) (u bits.length) else gsList u bits := by
  unfold gsList
  rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append]
  have hfold : ∀ L₀ : List (Test U),
      (List.range bits.length).foldl
        (fun L i => if (bits ++ [b])[i]? = some true then gsStep L (u i) else L) L₀ =
      (List.range bits.length).foldl
        (fun L i => if bits[i]? = some true then gsStep L (u i) else L) L₀ := by
    intro L₀
    refine List.foldl_ext _ _ _ fun L i hi => ?_
    rw [List.getElem?_append_left (List.mem_range.1 hi)]
  rw [hfold]
  simp only [List.foldl_cons, List.foldl_nil, List.getElem?_append_right le_rfl,
    Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq]

theorem subset_gsStep (L : List (Test U)) (f : Test U) : L ⊆ gsStep L f := by
  unfold gsStep
  simp only
  split
  · exact List.Subset.refl _
  · exact List.subset_append_left _ _

theorem coe_list_sum (L : List (Test U)) (c : Test U → ℝ) (z : ℂ) :
    ((L.map fun w => c w • w).sum : Test U) z = (L.map fun w => c w * w z).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    rfl

/-- The invariant of the Gram–Schmidt construction. -/
structure GSInv (A : Set ℂ) (L : List (Test U)) : Prop where
  supp : ∀ w ∈ L, tsupport (w : ℂ → ℝ) ⊆ A
  nodup : L.Nodup
  norm : ∀ w ∈ L, dirPair (points U) w w = 1
  orth : ∀ w ∈ L, ∀ w' ∈ L, w ≠ w' → dirPair (points U) w w' = 0

theorem gsInv_nil (A : Set ℂ) : GSInv (U := U) A [] :=
  ⟨by simp, List.nodup_nil, by simp, by simp⟩

/-- The residual step keeps the invariant, and the new list spans `f`. -/
theorem gsStep_spec {A : Set ℂ} (hAU : A ⊆ points U) {L : List (Test U)} (hL : GSInv A L)
    {f : Test U} (hf : tsupport (f : ℂ → ℝ) ⊆ A) :
    GSInv A (gsStep L f) ∧
      gradFeat A f ∈ Submodule.span ℝ ((fun w : Test U => gradFeat A w) '' {w | w ∈ gsStep L f}) := by
  have hV := isDNSpace_zeroSpace A
  set c : Test U → ℝ := fun w => dirPair (points U) w f with hc
  set s : Test U := (L.map fun w => c w • w).sum with hs
  set ρ : Test U := f - s with hρ
  have hcl : ∀ M : List (Test U), (∀ w ∈ M, tsupport (w : ℂ → ℝ) ⊆ A) →
      tsupport (((M.map fun w => c w • w).sum : Test U) : ℂ → ℝ) ⊆ A ∧
      gradFeat A ((M.map fun w => c w • w).sum : Test U) =
        (M.map fun w => c w • gradFeat A w).sum := by
    intro M
    induction M with
    | nil =>
      intro _
      refine ⟨?_, ?_⟩
      · change tsupport (0 : ℂ → ℝ) ⊆ A
        simp [tsupport]
      · change gradFeat A (0 : ℂ → ℝ) = 0
        exact gradFeat_zero hV
    | cons a M ih =>
      intro hM
      obtain ⟨h1, h2⟩ := ih fun w hw => hM w (List.mem_cons_of_mem _ hw)
      have ha := hM a (List.mem_cons_self ..)
      have ha' : tsupport (c a • (a : ℂ → ℝ)) ⊆ A := (tsupport_smul_subset_right (fun _ : ℂ => c a) (a : ℂ → ℝ)).trans ha
      have e : (((a :: M).map fun w => c w • w).sum : Test U) =
          c a • a + (M.map fun w => c w • w).sum := by rw [List.map_cons, List.sum_cons]
      rw [e]
      refine ⟨?_, ?_⟩
      · change tsupport (c a • (a : ℂ → ℝ) + (((M.map fun w => c w • w).sum : Test U) : ℂ → ℝ)) ⊆ A
        exact (tsupport_add _ _).trans (union_subset ha' h1)
      · change gradFeat A (c a • (a : ℂ → ℝ) + (((M.map fun w => c w • w).sum : Test U) : ℂ → ℝ)) = _
        rw [gradFeat_add hV (hV.smul_mem _ _ (test_mem_zeroSpace a ha))
          (test_mem_zeroSpace _ h1), gradFeat_smul hV _ (test_mem_zeroSpace a ha), h2,
          List.map_cons, List.sum_cons]
  obtain ⟨hss, hsg⟩ := hcl L hL.supp
  rw [← hs] at hss hsg
  have hρs : tsupport (ρ : ℂ → ℝ) ⊆ A := by
    change tsupport ((f : ℂ → ℝ) - (s : ℂ → ℝ)) ⊆ A
    exact (tsupport_sub _ _).trans (union_subset hf hss)
  have hρg : gradFeat A ρ = gradFeat A f - gradFeat A s := by
    have e : (f : ℂ → ℝ) = (ρ : ℂ → ℝ) + (s : ℂ → ℝ) := by
      funext z
      change f z = (f z - s z) + s z
      ring
    have := gradFeat_add hV (test_mem_zeroSpace ρ hρs) (test_mem_zeroSpace s hss)
    rw [← e] at this
    rw [this, add_sub_cancel_right]
  have hspan : ∀ M : List (Test U), M ⊆ L →
      gradFeat A ((M.map fun w => c w • w).sum : Test U) ∈
        Submodule.span ℝ ((fun w : Test U => gradFeat A w) '' {w | w ∈ L}) := by
    intro M hM
    rw [(hcl M fun w hw => hL.supp w (hM hw)).2]
    refine list_sum_mem fun x hx => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hM hw, rfl⟩)
  have hsspan : gradFeat A s ∈
      Submodule.span ℝ ((fun w : Test U => gradFeat A w) '' {w | w ∈ L}) := hspan L (List.Subset.refl _)
  -- the residual is orthogonal to the list
  have hinner : ∀ w ∈ L, ∀ w' ∈ L, ⟪gradFeat A w, gradFeat A w'⟫ = if w = w' then 1 else 0 := by
    intro w hw w' hw'
    rw [← dirPair_eq_inner w w' A (hL.supp w hw) (hL.supp w' hw')]
    split_ifs with h
    · subst h
      exact hL.norm w hw
    · exact hL.orth w hw w' hw' h
  have horth : ∀ w ∈ L, ⟪gradFeat A w, gradFeat A ρ⟫ = 0 := by
    intro w hw
    have h1 : ⟪gradFeat A w, gradFeat A s⟫ = c w := by
      have : ∀ M : List (Test U), M.Nodup → M ⊆ L →
          ⟪gradFeat A w, (M.map fun w' => c w' • gradFeat A w').sum⟫ =
            if w ∈ M then c w else 0 := by
        intro M
        induction M with
        | nil => simp
        | cons a M ih =>
          intro hnd hM
          obtain ⟨haM, hnd'⟩ := List.nodup_cons.1 hnd
          have haL : a ∈ L := hM (List.mem_cons_self ..)
          rw [List.map_cons, List.sum_cons, inner_add_right, real_inner_smul_right,
            hinner w hw a haL, ih hnd' fun x hx => hM (List.mem_cons_of_mem _ hx)]
          by_cases h : w = a
          · subst h
            simp [haM]
          · simp [h]
      rw [hsg, this L hL.nodup (List.Subset.refl _), if_pos hw]
    have h2 : ⟪gradFeat A w, gradFeat A f⟫ = c w :=
      (dirPair_eq_inner w f A (hL.supp w hw) hf).symm
    rw [hρg, inner_sub_right, h1, h2, sub_self]
  have hρρ : dirPair (points U) ρ ρ = ‖gradFeat A ρ‖ ^ 2 := by
    rw [dirPair_eq_inner ρ ρ A hρs hρs, real_inner_self_eq_norm_sq]
  have hfsum : gradFeat A f = gradFeat A ρ + gradFeat A s := by rw [hρg, sub_add_cancel]
  unfold gsStep
  simp only [← hc, ← hs, ← hρ]
  split_ifs with h0
  · refine ⟨hL, ?_⟩
    have hz : gradFeat A ρ = 0 := by
      rw [← norm_eq_zero]
      exact pow_eq_zero_iff two_ne_zero |>.1 (hρρ ▸ h0)
    rw [hfsum, hz, zero_add]
    exact hsspan
  · set t : ℝ := Real.sqrt (dirPair (points U) ρ ρ) with ht
    have htn : t = ‖gradFeat A ρ‖ := by rw [ht, hρρ, Real.sqrt_sq (norm_nonneg _)]
    have ht0 : t ≠ 0 := by
      intro h
      exact h0 (by rw [hρρ, ← htn, h]; simp)
    set q : Test U := t⁻¹ • ρ with hq
    have hqs : tsupport (q : ℂ → ℝ) ⊆ A := by
      change tsupport (t⁻¹ • (ρ : ℂ → ℝ)) ⊆ A
      exact (tsupport_smul_subset_right (fun _ : ℂ => t⁻¹) (ρ : ℂ → ℝ)).trans hρs
    have hqg : gradFeat A q = t⁻¹ • gradFeat A ρ := by
      change gradFeat A (t⁻¹ • (ρ : ℂ → ℝ)) = _
      exact gradFeat_smul hV _ (test_mem_zeroSpace ρ hρs)
    have hqq : dirPair (points U) q q = 1 := by
      rw [dirPair_eq_inner q q A hqs hqs, hqg, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ← htn]
      field_simp
    have hqL : ∀ w ∈ L, dirPair (points U) w q = 0 ∧ dirPair (points U) q w = 0 := by
      intro w hw
      have h1 : ⟪gradFeat A w, gradFeat A q⟫ = 0 := by
        rw [hqg, real_inner_smul_right, horth w hw, mul_zero]
      refine ⟨?_, ?_⟩
      · rw [dirPair_eq_inner w q A (hL.supp w hw) hqs, h1]
      · rw [dirPair_eq_inner q w A hqs (hL.supp w hw), real_inner_comm, h1]
    have hqn : q ∉ L := by
      intro h
      have := (hqL q h).1
      rw [hqq] at this
      exact one_ne_zero this
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro w hw
      rcases List.mem_append.1 hw with h | h
      · exact hL.supp w h
      · rw [List.mem_singleton.1 h]
        exact hqs
    · exact List.nodup_append.2 ⟨hL.nodup, List.nodup_singleton _, fun a ha b hb h =>
        hqn (by rw [← List.mem_singleton.1 hb, ← h]; exact ha)⟩
    · intro w hw
      rcases List.mem_append.1 hw with h | h
      · exact hL.norm w h
      · rw [List.mem_singleton.1 h]
        exact hqq
    · intro w hw w' hw' hne
      rcases List.mem_append.1 hw with h | h <;> rcases List.mem_append.1 hw' with h' | h'
      · exact hL.orth w h w' h' hne
      · rw [List.mem_singleton.1 h']
        exact (hqL w h).1
      · rw [List.mem_singleton.1 h]
        exact (hqL w' h').2
      · exact absurd ((List.mem_singleton.1 h).trans (List.mem_singleton.1 h').symm) hne
    · rw [hfsum]
      refine add_mem ?_ (Submodule.span_mono (image_mono fun w hw => List.mem_append_left _ hw) hsspan)
      have : gradFeat A ρ = t • gradFeat A q := by rw [hqg, smul_inv_smul₀ ht0]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨q, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩)

/-- Gram–Schmidt of the members selected by the predicate `p`. -/
theorem gsList_spec {A : Set ℂ} (hAU : A ⊆ points U) (u : ℕ → Test U) (bits : List Bool)
    (hb : ∀ i, bits[i]? = some true → tsupport (u i : ℂ → ℝ) ⊆ A) :
    GSInv A (gsList u bits) ∧ ∀ i, bits[i]? = some true →
      gradFeat A (u i) ∈
        Submodule.span ℝ ((fun w : Test U => gradFeat A w) '' {w | w ∈ gsList u bits}) := by
  induction bits using List.reverseRecOn with
  | nil => exact ⟨gsInv_nil A, by simp⟩
  | append_singleton bits b ih =>
    have hb' : ∀ i, bits[i]? = some true → tsupport (u i : ℂ → ℝ) ⊆ A := by
      intro i hi
      have hlt : i < bits.length := (List.getElem?_eq_some_iff.1 hi).1
      exact hb i (by rw [List.getElem?_append_left hlt]; exact hi)
    obtain ⟨h1, h2⟩ := ih hb'
    have hlast : (bits ++ [b])[bits.length]? = some b := by simp
    have hsplit : ∀ i, (bits ++ [b])[i]? = some true →
        bits[i]? = some true ∨ (i = bits.length ∧ b = true) := by
      intro i hi
      rcases lt_trichotomy i bits.length with h | h | h
      · exact Or.inl (by rwa [List.getElem?_append_left h] at hi)
      · subst h
        rw [hlast] at hi
        exact Or.inr ⟨rfl, Option.some.inj hi⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at hi
        exact absurd hi (by simp)
    rw [gsList_snoc]
    by_cases hbt : b = true
    · rw [if_pos hbt]
      have hf : tsupport (u bits.length : ℂ → ℝ) ⊆ A := hb _ (by rw [hlast, hbt])
      obtain ⟨h3, h4⟩ := gsStep_spec hAU h1 hf
      refine ⟨h3, fun i hi => ?_⟩
      rcases hsplit i hi with h | ⟨rfl, _⟩
      · exact Submodule.span_mono (image_mono fun w hw => subset_gsStep _ _ hw) (h2 i h)
      · exact h4
    · rw [if_neg hbt]
      refine ⟨h1, fun i hi => ?_⟩
      rcases hsplit i hi with h | ⟨_, h⟩
      · exact h2 i h
      · exact absurd h hbt

/-- A compact subset of an open set is covered by finitely many rational balls inside it. -/
def ratBall (s : Finset (ℚ × ℚ × ℚ)) : Set ℂ :=
  ⋃ p ∈ s, ball (⟨(p.1 : ℝ), (p.2.1 : ℝ)⟩ : ℂ) (p.2.2 : ℝ)

theorem isOpen_ratBall (s : Finset (ℚ × ℚ × ℚ)) : IsOpen (ratBall s) :=
  isOpen_biUnion fun _ _ => isOpen_ball

theorem exists_ratBall {K A : Set ℂ} (hK : IsCompact K) (hA : IsOpen A) (hKA : K ⊆ A) :
    ∃ s : Finset (ℚ × ℚ × ℚ), K ⊆ ratBall s ∧ ratBall s ⊆ A := by
  have h : ∀ z ∈ K, ∃ p : ℚ × ℚ × ℚ, z ∈ ball (⟨(p.1 : ℝ), (p.2.1 : ℝ)⟩ : ℂ) (p.2.2 : ℝ) ∧
      ball (⟨(p.1 : ℝ), (p.2.1 : ℝ)⟩ : ℂ) (p.2.2 : ℝ) ⊆ A := by
    intro z hz
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hA z (hKA hz)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε/8 < z.re + ε/8 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - ε/8 < z.im + ε/8 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
    have hd : dist z (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) < ε/4 := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h1 : |z.re - a| < ε/8 := abs_lt.2 ⟨by linarith, by linarith⟩
      have h2 : |z.im - b| < ε/8 := abs_lt.2 ⟨by linarith, by linarith⟩
      simp only [Complex.sub_re, Complex.sub_im]
      linarith
    refine ⟨(a, b, r), mem_ball.2 (hd.trans hr1), fun w hw => hsub (mem_ball.2 ?_)⟩
    have h1 := dist_triangle w (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) z
    rw [dist_comm (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) z] at h1
    have h2 := mem_ball.1 hw
    simp only at h2
    linarith
  choose p hp1 hp2 using h
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun z : K => ball (⟨((p z z.2).1 : ℝ), ((p z z.2).2.1 : ℝ)⟩ : ℂ) ((p z z.2).2.2 : ℝ))
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hp1 z hz⟩)
  refine ⟨t.image fun z : K => p z z.2, fun w hw => ?_, ?_⟩
  · obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (ht hw)
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hz, hwz⟩
  · refine iUnion₂_subset fun q hq => ?_
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.1 hq
    exact hp2 z z.2

/-- A sequence of tests on `U` which is Dirichlet-dense below every open subset. -/
theorem exists_dense_tests (U : Window) : ∃ u : ℕ → Test U,
    ∀ A : Set ℂ, IsOpen A → A ⊆ points U → ∀ f ∈ zeroSpace A, ∀ ε > (0:ℝ),
      ∃ i, tsupport (u i : ℂ → ℝ) ⊆ A ∧ dist (gradFeat A (u i)) (gradFeat A f) < ε := by
  have hsmem : ∀ f : ℂ → ℝ, f ∈ zeroSpace (points U) → ∃ g : Test U, (g : ℂ → ℝ) = f :=
    fun f hf => ⟨⟨f, hf.1, hf.2.1, hf.2.2⟩, rfl⟩
  have hsub : ∀ s : Finset (ℚ × ℚ × ℚ), ∃ c : Set (Test U), c.Countable ∧
      (∀ g ∈ c, tsupport (g : ℂ → ℝ) ⊆ ratBall s ∩ points U) ∧
      (fun f => gradFeat (points U) f) '' zeroSpace (ratBall s ∩ points U) ⊆
        closure ((fun g : Test U => gradFeat (points U) g) '' c) := by
    intro s
    set S := (fun f => gradFeat (points U) f) '' zeroSpace (ratBall s ∩ points U) with hS
    obtain ⟨t, htS, htc, htd⟩ :=
      (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
    have hpre : ∀ y ∈ t, ∃ g : Test U, tsupport (g : ℂ → ℝ) ⊆ ratBall s ∩ points U ∧
        gradFeat (points U) g = y := by
      intro y hy
      obtain ⟨f, hf, rfl⟩ := htS hy
      obtain ⟨g, hg⟩ := hsmem f ⟨hf.1, hf.2.1, hf.2.2.trans inter_subset_right⟩
      exact ⟨g, hg ▸ hf.2.2, by rw [hg]⟩
    choose g hg1 hg2 using hpre
    haveI := htc.to_subtype
    refine ⟨range fun y : t => g y y.2, countable_range _, ?_, htd.trans (closure_mono ?_)⟩
    · rintro _ ⟨y, rfl⟩
      exact hg1 _ _
    · intro y hy
      exact ⟨g y hy, ⟨⟨y, hy⟩, rfl⟩, hg2 y hy⟩
  choose c hcc hcs hcd using hsub
  obtain ⟨z0, hz0⟩ := hsmem 0 ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  have hF : (insert z0 (⋃ s, c s)).Countable := (countable_iUnion hcc).insert _
  obtain ⟨u, hu⟩ := hF.exists_eq_range (insert_nonempty _ _)
  refine ⟨u, fun A hA hAU f hf ε hε => ?_⟩
  obtain ⟨s, hs1, hs2⟩ := exists_ratBall hf.2.1.isCompact hA hf.2.2
  have hf' : f ∈ zeroSpace (ratBall s ∩ points U) :=
    ⟨hf.1, hf.2.1, subset_inter hs1 (hf.2.2.trans hAU)⟩
  obtain ⟨y, hy, hdy⟩ := Metric.mem_closure_iff.1 (hcd s ⟨f, hf', rfl⟩) ε hε
  obtain ⟨g, hg, rfl⟩ := hy
  have hgm : g ∈ range u := hu ▸ mem_insert_of_mem _ (mem_iUnion.2 ⟨s, hg⟩)
  obtain ⟨i, hi⟩ := hgm
  have hgA : tsupport (g : ℂ → ℝ) ⊆ A := (hcs s g hg).trans (inter_subset_left.trans hs2)
  refine ⟨i, hi ▸ hgA, ?_⟩
  rw [hi]
  -- distances of gradient features do not depend on the domain
  have hdist : ∀ B : Set ℂ, (g : ℂ → ℝ) ∈ zeroSpace B → f ∈ zeroSpace B →
      dist (gradFeat B g) (gradFeat B f) ^ 2 =
        (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ ((g : ℂ → ℝ) - f) z‖ ^ 2 := by
    intro B hgB hfB
    have hV := isDNSpace_zeroSpace B
    have hneg : (-1 : ℝ) • f ∈ zeroSpace B := hV.smul_mem _ _ hfB
    have hdiff : (g : ℂ → ℝ) - f = (g : ℂ → ℝ) + (-1 : ℝ) • f := by
      rw [neg_one_smul, sub_eq_add_neg]
    have hmem : (g : ℂ → ℝ) - f ∈ zeroSpace B := hdiff ▸ hV.add_mem _ hgB _ hneg
    have e : gradFeat B g - gradFeat B f = gradFeat B ((g : ℂ → ℝ) - f) := by
      rw [hdiff, gradFeat_add hV hgB hneg, gradFeat_smul hV _ hfB, neg_one_smul, sub_eq_add_neg]
    rw [dist_eq_norm, e, norm_gradFeat_sq (hV.smooth _ hmem) (hV.energy _ hmem),
      energy_eq_of_tsupport_subset hmem.2.2]
  have h1 := hdist A (test_mem_zeroSpace g hgA) hf
  have h2 := hdist (points U) (test_mem_zeroSpace g g.tsupport_subset)
    ⟨hf.1, hf.2.1, hf.2.2.trans hAU⟩
  have heq : dist (gradFeat A g) (gradFeat A f) =
      dist (gradFeat (points U) g) (gradFeat (points U) f) :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (h1.trans h2.symm)
  rw [heq, dist_comm]
  exact hdy

theorem Cores {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (U : Window) (m : ℂ → ℝ) (h : Ω → Fld U) (G : MeasurableSpace Ω) (W : Ω → Window)
    (hG : G ≤ mΩ) (hw : ∀ᵐ x ∂P, W x ≤ U) (hr : letI := mΩ; Recorded P G W) (hu : Greenian U) :
    ∃ (d : ℕ → ℕ) (v : ∀ i, Fin (d i) → Test U) (r : ℕ → Ω → ℕ),
    (∀ i, OrthonormalTests (v i)) ∧ (∀ n, Measurable[G] (r n)) ∧
    (∀ᵐ x ∂P, ∀ n, (∀ i, tsupport (v (r n x) i) ⊆ points (W x)) ∧
      range (v (r n x)) ⊆ range (v (r (n+1) x))) ∧
    ∀ φ : Test U, ∀ᵐ x ∂P,
      Tendsto (fun n => ∑ i, (against (v (r n x) i) φ)^2)
        atTop (𝓝 (greenCov (points (W x)) φ φ)) := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨u, hu_dense⟩ := exists_dense_tests U
  have hB : ∀ i, ∃ B : Set Ω, MeasurableSet[G] B ∧
      ∀ᵐ x ∂P, (tsupport (u i : ℂ → ℝ) ⊆ points (W x) ↔ x ∈ B) := by
    intro i
    obtain ⟨B, hB, hae⟩ := hr.2 {V : Window | tsupport (u i : ℂ → ℝ) ⊆ points V}
      (CompactWindow _ (u i).hasCompactSupport.isCompact)
    exact ⟨B, hB, hae⟩
  choose B hBm hBae using hB
  -- the lists of bits and their Gram–Schmidt families
  set enc : List Bool → ℕ := Encodable.encode with henc
  set dec : ℕ → List Bool := fun k => (Encodable.decode k : Option (List Bool)).getD [] with hdec
  have hde : ∀ l, dec (enc l) = l := by
    intro l
    simp only [hdec, henc, Encodable.encodek, Option.getD_some]
  set good : ℕ → Prop := fun k => ∃ A : Set ℂ, A ⊆ points U ∧
    ∀ i, (dec k)[i]? = some true → tsupport (u i : ℂ → ℝ) ⊆ A with hgood
  have hinv : ∀ k, GSInv (points U) (gsList u (dec k)) := fun k =>
    (gsList_spec (A := points U) subset_rfl u (dec k) fun i _ => (u i).tsupport_subset).1
  set d : ℕ → ℕ := fun k => (gsList u (dec k)).length with hd
  set v : ∀ k, Fin (d k) → Test U := fun k i => (gsList u (dec k)).get i with hv
  have hrange : ∀ k, range (v k) = {w | w ∈ gsList u (dec k)} := by
    intro k
    ext w
    exact List.mem_iff_get.symm
  set bits : ℕ → Ω → List Bool := fun n x => (List.range n).map fun i => decide (x ∈ B i)
    with hbits
  set r : ℕ → Ω → ℕ := fun n x => enc (bits n x) with hrdef
  have hsnoc : ∀ n x, bits (n+1) x = bits n x ++ [decide (x ∈ B n)] := by
    intro n x
    simp only [hbits, List.range_succ, List.map_append, List.map_cons, List.map_nil]
  have hrm : ∀ n, Measurable[G] (r n) := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      have hb : Measurable[G] fun x => decide (x ∈ B n) := by
        letI := G
        refine measurable_to_countable' fun b => ?_
        cases b
        · have : (fun x => decide (x ∈ B n)) ⁻¹' {false} = (B n)ᶜ := by ext x; simp
          rw [this]
          exact (hBm n).compl
        · have : (fun x => decide (x ∈ B n)) ⁻¹' {true} = B n := by ext x; simp
          rw [this]
          exact hBm n
      have e : r (n+1) = (fun p : ℕ × Bool => enc (dec p.1 ++ [p.2])) ∘
          fun x => (r n x, decide (x ∈ B n)) := by
        funext x
        simp only [hrdef, Function.comp_apply, hde, hsnoc]
      rw [e]
      letI := G
      exact (measurable_of_countable _).comp (ih.prodMk hb)
  have hbit : ∀ n x i, (bits n x)[i]? = some true ↔ i < n ∧ x ∈ B i := by
    intro n x i
    simp only [hbits, List.getElem?_map]
    by_cases hin : i < n
    · rw [List.getElem?_range hin]
      simp [hin]
    · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hin)]
      simp [hin]
  have hall : ∀ᵐ x ∂P, W x ≤ U ∧ ∀ i, (tsupport (u i : ℂ → ℝ) ⊆ points (W x) ↔ x ∈ B i) :=
    hw.and (ae_all_iff.2 hBae)
  have hspec : ∀ x, W x ≤ U → (∀ i, (tsupport (u i : ℂ → ℝ) ⊆ points (W x) ↔ x ∈ B i)) → ∀ n,
      GSInv (points (W x)) (gsList u (dec (r n x))) ∧ ∀ i, i < n → x ∈ B i →
        gradFeat (points (W x)) (u i) ∈ Submodule.span ℝ
          ((fun w : Test U => gradFeat (points (W x)) w) '' {w | w ∈ gsList u (dec (r n x))}) := by
    intro x hWU hx n
    have h := gsList_spec (A := points (W x)) (show points (W x) ⊆ points U from hWU) u (bits n x)
      fun i hi => (hx i).2 ((hbit n x i).1 hi).2
    simp only [hrdef, hde]
    exact ⟨h.1, fun i hin hi => h.2 i ((hbit n x i).2 ⟨hin, hi⟩)⟩
  refine ⟨d, v, r, fun k i j => ?_, hrm, ?_, fun φ => ?_⟩
  · have h := hinv k
    split_ifs with hij
    · subst hij
      exact h.norm _ (List.get_mem _ _)
    · exact h.orth _ (List.get_mem _ _) _ (List.get_mem _ _)
        fun e => hij (h.nodup.get_inj_iff.1 e)
  · filter_upwards [hall] with x hx n
    refine ⟨fun i => (hspec x hx.1 hx.2 n).1.supp _ (List.get_mem _ _), ?_⟩
    rw [hrange, hrange]
    intro w hw'
    simp only [hrdef, hde] at hw' ⊢
    rw [hsnoc, gsList_snoc]
    split_ifs
    · exact subset_gsStep _ _ hw'
    · exact hw'
  · filter_upwards [hall] with x hx
    obtain ⟨hWU, hx⟩ := hx
    set A : Set ℂ := points (W x) with hA
    have hAU : A ⊆ points U := hWU
    have hAo : IsOpen A := (W x).isOpen
    set a : GradSpace A := N30_2AmbientCov.ambientRiesz (W x) φ with ha
    have hcov : greenCov A φ φ = ‖a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      exact N30_2AmbientCov.ambient_cov_eq_inner hu.2 hAU φ φ
    rw [hcov]
    set e : ∀ n, Fin (d (r n x)) → GradSpace A := fun n i => gradFeat A (v (r n x) i) with he
    have hsupp : ∀ n i, tsupport (v (r n x) i : ℂ → ℝ) ⊆ A := fun n i =>
      (hspec x hWU hx n).1.supp _ (List.get_mem _ _)
    have hon : ∀ n, Orthonormal ℝ (e n) := by
      intro n
      rw [orthonormal_iff_ite]
      intro i j
      have h := (hspec x hWU hx n).1
      rw [he]
      simp only
      rw [← dirPair_eq_inner _ _ A (hsupp n i) (hsupp n j)]
      split_ifs with hij
      · subst hij
        exact h.norm _ (List.get_mem _ _)
      · exact h.orth _ (List.get_mem _ _) _ (List.get_mem _ _)
          fun e => hij (h.nodup.get_inj_iff.1 e)
    have himg : ∀ n, (fun w : Test U => gradFeat A w) '' {w | w ∈ gsList u (dec (r n x))} =
        range (e n) := by
      intro n
      rw [← hrange, ← range_comp]
      rfl
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · have hz : ∀ y : GradSpace A, y = 0 := by
        intro y
        have h0 : gradMeasure A = 0 := by
          unfold gradMeasure
          rw [hAe, Measure.restrict_empty, Measure.zero_prod]
        refine (Lp.eq_zero_iff_ae_eq_zero).2 (ae_iff.2 (measure_mono_null (subset_univ _) ?_))
        rw [h0]
        rfl
      have h0 : ∀ n, ∑ i, (against (v (r n x) i) φ) ^ 2 = 0 := by
        intro n
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 := (hon n).1 i
        rw [hz (e n i), norm_zero] at h1
        exact absurd h1 zero_ne_one
      simp only [h0]
      have ha0 : ‖a‖ = 0 := norm_eq_zero.2 (hz a)
      rw [ha0, zero_pow two_ne_zero]
      exact tendsto_const_nhds
    have hpos : ∃ g ∈ zeroSpace A, 0 < dirichletEnergyOn A g :=
      exists_pos_energy_zeroSpace_m7d hAo hAne
    have hpair : ∀ n i, ⟪a, e n i⟫ = against (v (r n x) i) φ := by
      intro n i
      exact N30_2AmbientCov.inner_ambientRiesz_gradFeat hu.2 hAU hpos φ (test_mem_zeroSpace _ (hsupp n i))
    -- Bessel: the defect is the squared distance to the projection
    have hbessel : ∀ n, ∀ y ∈ Submodule.span ℝ (range (e n)),
        ‖a‖ ^ 2 - ∑ i, (against (v (r n x) i) φ) ^ 2 ≤ ‖a - y‖ ^ 2 := by
      intro n y hy
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
      have hyy : ‖∑ i, c i • e n i‖ ^ 2 = ∑ i, c i ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, (hon n).inner_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [sq]
      have hay : ⟪a, ∑ i, c i • e n i⟫ = ∑ i, c i * against (v (r n x) i) φ := by
        rw [inner_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, hpair]
      rw [norm_sub_sq_real, hyy, hay]
      have h0 : 0 ≤ ∑ i, (c i - against (v (r n x) i) φ) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have h1 : ∑ i, (c i - against (v (r n x) i) φ) ^ 2 =
          (∑ i, c i ^ 2) - 2 * (∑ i, c i * against (v (r n x) i) φ) +
            ∑ i, (against (v (r n x) i) φ) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hupper : ∀ n, ∑ i, (against (v (r n x) i) φ) ^ 2 ≤ ‖a‖ ^ 2 := by
      intro n
      have := (hon n).sum_inner_products_le (s := Finset.univ) a
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) this
      rw [real_inner_comm, hpair, Real.norm_eq_abs, sq_abs]
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hmem : a ∈ closure (Submodule.span ℝ (gradFeat A '' zeroSpace A) : Set (GradSpace A)) :=
      N30_2AmbientCov.ambientRiesz_mem (W x) φ
    have hη : 0 < Real.sqrt ε / 2 := div_pos (Real.sqrt_pos.2 hε) two_pos
    obtain ⟨y, hy, hay⟩ := Metric.mem_closure_iff.1 hmem _ hη
    obtain ⟨f, hf, rfl⟩ := mem_image_of_mem_span (isDNSpace_zeroSpace A) hy
    obtain ⟨i, hiA, hid⟩ := hu_dense A hAo hAU f hf _ hη
    refine ⟨i + 1, fun n hn => ?_⟩
    have hin : i < n := hn
    have hiB : x ∈ B i := (hx i).1 hiA
    have hmemspan : gradFeat A (u i) ∈ Submodule.span ℝ (range (e n)) := by
      rw [← himg]
      exact (hspec x hWU hx n).2 i hin hiB
    have h1 := hbessel n _ hmemspan
    have h2 : ‖a - gradFeat A (u i)‖ < Real.sqrt ε := by
      rw [← dist_eq_norm]
      have := dist_triangle a (gradFeat A f) (gradFeat A (u i))
      rw [dist_comm (gradFeat A f) (gradFeat A (u i))] at this
      linarith
    have h3 : ‖a - gradFeat A (u i)‖ ^ 2 < ε := by
      have := pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt hε.le] at this
    have h4 := hupper n
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

end IGBlueprint.Lib.N33_2
