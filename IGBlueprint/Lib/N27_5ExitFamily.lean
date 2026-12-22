import IGBlueprint.Lib.N27_5ExitSymm

/-! # Node 27.5, exit light: countably many symmetric simply connected domains

Fill in the holes of the component of `0` of a finite union of rational disks and their mirror
images. Every compact connected symmetric set inside a symmetric simply connected domain lies in
one of these countably many domains, and each of them has a fixed normalized chart. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology Complex
open scoped ComplexConjugate
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib

/-- The points that cannot be joined to infinity off `W`. -/
def fillHoles (W : Set ℂ) : Set ℂ :=
  {z | ¬∃ R : Set ℂ, z ∈ R ∧ R ⊆ Wᶜ ∧ IsPreconnected R ∧ ¬Bornology.IsBounded R}

theorem subset_fillHoles (W : Set ℂ) : W ⊆ fillHoles W :=
  fun _ hz ⟨_, hzR, hR, _⟩ => hR hzR hz

theorem fillHoles_subset {W Ω : Set ℂ} (h : W ⊆ Ω) (he : Escapes Ω) : fillHoles W ⊆ Ω := by
  intro z hz
  by_contra hn
  obtain ⟨R, hzR, hR, hRp, hRb⟩ := he z hn
  exact hz ⟨R, hzR, hR.trans (compl_subset_compl.2 h), hRp, hRb⟩

theorem escapes_fillHoles (W : Set ℂ) : Escapes (fillHoles W) := by
  intro a ha
  obtain ⟨R, haR, hR, hRp, hRb⟩ := not_not.1 ha
  exact ⟨R, haR, fun x hx h => h ⟨R, hx, hR, hRp, hRb⟩, hRp, hRb⟩

theorem not_isBounded_ray (z v : ℂ) (hv : v ≠ 0) :
    ¬Bornology.IsBounded ((fun t : ℝ => z + t • v) '' Ici 0) := by
  intro hb
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set t := (|M| + ‖z‖ + 1) / ‖v‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 := hM _ (mem_image_of_mem (fun t : ℝ => z + t • v) (mem_Ici.2 ht0))
  have h2 : ‖t • v‖ ≤ ‖z + t • v‖ + ‖z‖ := by
    have := norm_sub_le (z + t • v) z
    rwa [add_sub_cancel_left] at this
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, ht, div_mul_cancel₀ _ hv'.ne'] at h2
  have h3 := le_abs_self M
  linarith

theorem fillHoles_subset_closedBall {W : Set ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hW : W ⊆ closedBall 0 M) : fillHoles W ⊆ closedBall 0 M := by
  intro z hz
  by_contra hn
  rw [mem_closedBall_zero_iff, not_le] at hn
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hM.trans_lt hn)
  refine hz ⟨(fun t : ℝ => z + t • z) '' Ici 0, ⟨0, self_mem_Ici, by simp⟩, ?_,
    isPreconnected_Ici.image _ (by fun_prop : Continuous _).continuousOn, not_isBounded_ray z z hz0⟩
  rintro _ ⟨t, ht, rfl⟩ h
  have h1 := mem_closedBall_zero_iff.1 (hW h)
  have h2 : z + t • z = (1 + t) • z := by rw [add_smul, one_smul]
  have ht0 : (0:ℝ) ≤ t := ht
  dsimp only at h1
  rw [h2, norm_smul, Real.norm_of_nonneg (by linarith)] at h1
  nlinarith [norm_nonneg z]

theorem isOpen_fillHoles {W : Set ℂ} (hW : IsOpen W) (hb : Bornology.IsBounded W) :
    IsOpen (fillHoles W) := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ W ⊆ closedBall 0 M := by
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    exact ⟨max M 0, le_max_right _ _, hM.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  set O : Set ℂ := (fun p : ℝ × ℂ => p.1 • p.2) '' (Ioi M ×ˢ sphere (0:ℂ) 1) with hO
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact_mod_cast (one_lt_two : (1:ℕ) < 2)
  have hOp : IsPreconnected O :=
    (isPreconnected_Ioi.prod (isPreconnected_sphere hrank 0 1)).image _
      (continuous_fst.smul continuous_snd).continuousOn
  have hOmem : ∀ x : ℂ, M < ‖x‖ → x ∈ O := by
    intro x hx
    have h0 : 0 < ‖x‖ := hM0.trans_lt hx
    refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, smul_inv_smul₀ h0.ne' x⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']
  have hOW : O ⊆ Wᶜ := by
    rintro _ ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩ h
    have h1 := mem_closedBall_zero_iff.1 (hM h)
    have hr' : M < r := hr
    dsimp only at h1
    rw [norm_smul, Real.norm_of_nonneg (hM0.trans hr'.le), mem_sphere_zero_iff_norm.1 hu,
      mul_one] at h1
    linarith
  set x0 : ℂ := ((M+1 : ℝ) : ℂ) with hx0
  have hx0n : M < ‖x0‖ := by
    rw [hx0, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  set E := connectedComponentIn Wᶜ x0 with hE
  have hOE : O ⊆ E := hOp.subset_connectedComponentIn (hOmem _ hx0n) hOW
  have hx0W : x0 ∈ Wᶜ := hOW (hOmem _ hx0n)
  have hEu : ¬Bornology.IsBounded E := by
    intro h
    obtain ⟨C, hC⟩ := h.exists_norm_le
    set y : ℂ := ((max C M + 1 : ℝ) : ℂ) with hy
    have hyn : ‖y‖ = max C M + 1 := by
      rw [hy, Complex.norm_real, Real.norm_of_nonneg]
      linarith [le_max_right C M]
    have h1 := hC y (hOE (hOmem y (by rw [hyn]; linarith [le_max_right C M])))
    rw [hyn] at h1
    linarith [le_max_left C M]
  have hcompl : (fillHoles W)ᶜ = E := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨R, hzR, hR, hRp, hRb⟩ := not_not.1 hz
      obtain ⟨x, hxR, hxM⟩ : ∃ x ∈ R, M < ‖x‖ := by
        by_contra! h
        exact hRb (isBounded_closedBall.subset fun x hx => mem_closedBall_zero_iff.2 (h x hx))
      have hun : IsPreconnected (R ∪ O) := hRp.union x hxR (hOmem x hxM) hOp
      exact hun.subset_connectedComponentIn (Or.inr (hOmem _ hx0n)) (union_subset hR hOW)
        (Or.inl hzR)
    · intro z hz h
      exact h ⟨E, hz, connectedComponentIn_subset _ _, isPreconnected_connectedComponentIn, hEu⟩
  have hEc : IsClosed E := by
    refine closure_subset_iff_isClosed.1 ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx0W))
      (closure_minimal (connectedComponentIn_subset _ _) hW.isClosed_compl)
  rw [← compl_compl (fillHoles W), hcompl]
  exact hEc.isOpen_compl

theorem isPreconnected_fillHoles {W : Set ℂ} (hW : IsOpen W) (hp : IsPreconnected W)
    {x0 : ℂ} (hx0 : x0 ∈ W) : IsPreconnected (fillHoles W) := by
  refine isPreconnected_of_forall x0 fun z hz => ?_
  by_cases hzW : z ∈ W
  · exact ⟨W, subset_fillHoles W, hx0, hzW, hp⟩
  set T : Set ℝ := {t | 0 ≤ t ∧ z + t • (1:ℂ) ∈ W} with hT
  have hTne : T.Nonempty := by
    by_contra h
    refine hz ⟨(fun t : ℝ => z + t • (1:ℂ)) '' Ici 0, ⟨0, self_mem_Ici, by simp⟩, ?_,
      isPreconnected_Ici.image _ (by fun_prop : Continuous _).continuousOn,
      not_isBounded_ray z 1 one_ne_zero⟩
    rintro _ ⟨t, ht, rfl⟩ hw
    exact h ⟨t, ht, hw⟩
  have hTb : BddBelow T := ⟨0, fun t ht => ht.1⟩
  set t0 := sInf T with ht0
  have ht00 : 0 ≤ t0 := le_csInf hTne fun t ht => ht.1
  have hcont : Continuous fun t : ℝ => z + t • (1:ℂ) := by fun_prop
  set b := z + t0 • (1:ℂ) with hb
  have hbcl : b ∈ closure W := by
    have h1 : t0 ∈ closure T := csInf_mem_closure hTne hTb
    have h2 := image_closure_subset_closure_image (s := T) hcont (mem_image_of_mem _ h1)
    exact closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) h2
  have hbW : b ∉ W := by
    intro h
    have hpos : 0 < t0 := by
      rcases ht00.eq_or_lt with h0 | h0
      · exact absurd h (by rw [hb, ← h0, zero_smul, add_zero]; exact hzW)
      · exact h0
    have h1 : ∀ᶠ t in 𝓝 t0, z + t • (1:ℂ) ∈ W := hcont.continuousAt.preimage_mem_nhds
      (hW.mem_nhds h)
    have h2 : ∀ᶠ t in 𝓝[<] t0, z + t • (1:ℂ) ∈ W ∧ 0 < t := nhdsWithin_le_nhds
      (h1.and (eventually_gt_nhds hpos))
    obtain ⟨t, ⟨htW, htp⟩, htl⟩ := (h2.and self_mem_nhdsWithin).exists
    exact (csInf_le hTb (show t ∈ T from ⟨htp.le, htW⟩)).not_gt htl
  set C := connectedComponentIn Wᶜ z with hC
  have hzC : z ∈ C := mem_connectedComponentIn hzW
  have hseg : (fun t : ℝ => z + t • (1:ℂ)) '' Icc 0 t0 ⊆ Wᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hw
    rcases ht.2.eq_or_lt with h | h
    · exact hbW (by rw [hb, ← h]; exact hw)
    · exact (csInf_le hTb (show t ∈ T from ⟨ht.1, hw⟩)).not_gt h
  have hbC : b ∈ C := by
    have h := (isPreconnected_Icc.image _ hcont.continuousOn).subset_connectedComponentIn
      (x := z) ⟨0, ⟨le_rfl, ht00⟩, by simp⟩ hseg
    exact h ⟨t0, ⟨ht00, le_rfl⟩, rfl⟩
  have hCf : C ⊆ fillHoles W := by
    rintro x hx ⟨R, hxR, hR, hRp, hRb⟩
    have hun : IsPreconnected (C ∪ R) :=
      IsPreconnected.union x hx hxR isPreconnected_connectedComponentIn hRp
    exact hz ⟨C ∪ R, Or.inl hzC, union_subset (connectedComponentIn_subset _ _) hR, hun,
      fun h => hRb (h.subset subset_union_right)⟩
  have hW' : IsPreconnected (insert b W) :=
    hp.subset_closure (subset_insert _ _) (insert_subset hbcl subset_closure)
  refine ⟨insert b W ∪ C, union_subset (insert_subset (hCf hbC) (subset_fillHoles W)) hCf,
    Or.inl (mem_insert_of_mem _ hx0), Or.inr hzC, ?_⟩
  exact hW'.union b (mem_insert _ _) hbC isPreconnected_connectedComponentIn

theorem conj_fillHoles {W : Set ℂ} (hW : ∀ z ∈ W, conj z ∈ W) :
    ∀ z ∈ fillHoles W, conj z ∈ fillHoles W := by
  rintro z hz ⟨R, hzR, hR, hRp, hRb⟩
  refine hz ⟨conj '' R, ⟨_, hzR, Complex.conj_conj z⟩, ?_,
    hRp.image _ continuous_conj.continuousOn, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ h
    exact hR hx (by simpa using hW _ h)
  · intro hb
    apply hRb
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨M, fun x hx => ?_⟩
    simpa using hM _ (mem_image_of_mem conj hx)

/-- The index of a domain: finitely many rational disks. -/
abbrev FamIndex := Finset (ℚ × ℚ × ℚ)

def famBall (c : ℚ × ℚ × ℚ) : Set ℂ := ball ⟨c.1, c.2.1⟩ c.2.2

def famU (F : FamIndex) : Set ℂ := ⋃ c ∈ F, famBall c ∪ conj ⁻¹' famBall c

def famW (F : FamIndex) : Set ℂ := connectedComponentIn (famU F) 0

def famSet (F : FamIndex) : Set ℂ := fillHoles (famW F)

theorem isOpen_famU (F : FamIndex) : IsOpen (famU F) :=
  isOpen_biUnion fun _ _ => isOpen_ball.union (isOpen_ball.preimage continuous_conj)

theorem conj_famU (F : FamIndex) : ∀ z ∈ famU F, conj z ∈ famU F := by
  intro z hz
  simp only [famU, mem_iUnion, mem_union, mem_preimage, exists_prop] at hz ⊢
  obtain ⟨c, hc, h | h⟩ := hz
  · exact ⟨c, hc, Or.inr (by rwa [Complex.conj_conj])⟩
  · exact ⟨c, hc, Or.inl h⟩

theorem isBounded_famU (F : FamIndex) : Bornology.IsBounded (famU F) := by
  refine (Bornology.isBounded_biUnion_finset F).2 fun c _ => isBounded_ball.union ?_
  have h : Bornology.IsBounded (famBall c) := isBounded_ball
  obtain ⟨M, hM⟩ := h.exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨M, fun x hx => ?_⟩
  simpa using hM _ hx

theorem famSet_props {F : FamIndex} (h0 : (0:ℂ) ∈ famU F) :
    IsOpen (famSet F) ∧ IsConnected (famSet F) ∧ IsSimplyConnected (famSet F) ∧
      Bornology.IsBounded (famSet F) ∧ (0:ℂ) ∈ famSet F ∧ (∀ z ∈ famSet F, conj z ∈ famSet F) := by
  have hWo : IsOpen (famW F) := (isOpen_famU F).connectedComponentIn
  have hWp : IsPreconnected (famW F) := isPreconnected_connectedComponentIn
  have h0W : (0:ℂ) ∈ famW F := mem_connectedComponentIn h0
  have hWU : famW F ⊆ famU F := connectedComponentIn_subset _ _
  have hWb : Bornology.IsBounded (famW F) := (isBounded_famU F).subset hWU
  have hWs : ∀ z ∈ famW F, conj z ∈ famW F := by
    have h1 : conj '' famW F ⊆ famW F := by
      refine (hWp.image _ continuous_conj.continuousOn).subset_connectedComponentIn
        ⟨0, h0W, map_zero _⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact conj_famU F z (hWU hz)
    exact fun z hz => h1 (mem_image_of_mem _ hz)
  have ho : IsOpen (famSet F) := isOpen_fillHoles hWo hWb
  have h0S : (0:ℂ) ∈ famSet F := subset_fillHoles _ h0W
  have hc : IsConnected (famSet F) := ⟨⟨0, h0S⟩, isPreconnected_fillHoles hWo hWp h0W⟩
  have hsc : IsSimplyConnected (famSet F) := by
    refine InteractingSLE.isSimplyConnected_of_forall_not_isBounded ho hc fun a ha hb => ?_
    obtain ⟨R, haR, hRΩ, hRp, hRb⟩ := escapes_fillHoles (famW F) a ha
    exact hRb (hb.subset (hRp.subset_connectedComponentIn haR hRΩ))
  have hb : Bornology.IsBounded (famSet F) := by
    obtain ⟨M, hM⟩ := hWb.subset_closedBall 0
    exact isBounded_closedBall.subset (fillHoles_subset_closedBall (le_max_right M 0)
      (hM.trans (closedBall_subset_closedBall (le_max_left _ _))))
  exact ⟨ho, hc, hsc, hb, h0S, conj_fillHoles hWs⟩

theorem exists_famBall {Ω : Set ℂ} (hΩ : IsOpen Ω) {x : ℂ} (hx : x ∈ Ω) :
    ∃ c : ℚ × ℚ × ℚ, x ∈ famBall c ∧ famBall c ⊆ Ω := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x.re - ε/8 < x.re + ε/8 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x.im - ε/8 < x.im + ε/8 by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
  have hd : dist x ⟨a, b⟩ ≤ ε/4 := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 : |x.re - a| ≤ ε/8 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |x.im - b| ≤ ε/8 := abs_le.2 ⟨by linarith, by linarith⟩
    simp only [sub_re, sub_im]
    linarith
  refine ⟨(a, b, r), mem_ball.2 (hd.trans_lt hr1), fun y hy => hball (mem_ball.2 ?_)⟩
  have h1 : dist y ⟨a, b⟩ < r := mem_ball.1 hy
  have h2 := dist_triangle_right y x ⟨a, b⟩
  linarith

theorem exists_fam {Ω K : Set ℂ} (hΩ : IsOpen Ω) (he : Escapes Ω) (hs : ∀ z ∈ Ω, conj z ∈ Ω)
    (hK : IsCompact K) (hKp : IsPreconnected K) (hK0 : (0:ℂ) ∈ K) (hKs : ∀ z ∈ K, conj z ∈ K)
    (hKΩ : K ⊆ Ω) : ∃ F : FamIndex, (0:ℂ) ∈ famU F ∧ K ⊆ famSet F ∧ famSet F ⊆ Ω := by
  let ι := {c : ℚ × ℚ × ℚ // famBall c ⊆ Ω ∧ (famBall c ∩ K).Nonempty}
  have hcov : K ⊆ ⋃ i : ι, famBall i.1 := by
    intro x hx
    obtain ⟨c, hxc, hc⟩ := exists_famBall hΩ (hKΩ hx)
    exact mem_iUnion.2 ⟨⟨c, hc, x, hxc, hx⟩, hxc⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : ι => famBall i.1) (fun _ => isOpen_ball) hcov
  set F : FamIndex := t.image Subtype.val with hF
  have hKU : K ⊆ famU F := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion₂.2 ⟨i.1, Finset.mem_image_of_mem _ hi, Or.inl hxi⟩
  have hUΩ : famU F ⊆ Ω := by
    intro z hz
    obtain ⟨c, hc, h⟩ := mem_iUnion₂.1 hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    rcases h with h | h
    · exact i.2.1 h
    · have h1 := hs _ (i.2.1 h)
      rwa [Complex.conj_conj] at h1
  have hUp : IsPreconnected (famU F) := by
    refine isPreconnected_of_forall 0 fun z hz => ?_
    obtain ⟨c, hc, h⟩ := mem_iUnion₂.1 hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    have hsub1 : famBall i.1 ⊆ famU F := fun y hy => mem_iUnion₂.2 ⟨i.1, hc, Or.inl hy⟩
    have hsub2 : conj ⁻¹' famBall i.1 ⊆ famU F := fun y hy =>
      mem_iUnion₂.2 ⟨i.1, hc, Or.inr hy⟩
    obtain ⟨y, hyb, hyK⟩ := i.2.2
    rcases h with h | h
    · refine ⟨K ∪ famBall i.1, union_subset hKU hsub1, Or.inl hK0, Or.inr h, ?_⟩
      exact hKp.union y hyK hyb (convex_ball _ _).isPreconnected
    · have e : conj ⁻¹' famBall i.1 = conj '' famBall i.1 := by
        ext w
        constructor
        · exact fun hw => ⟨_, hw, Complex.conj_conj w⟩
        · rintro ⟨u, hu, rfl⟩
          rwa [mem_preimage, Complex.conj_conj]
      refine ⟨K ∪ conj ⁻¹' famBall i.1, union_subset hKU hsub2, Or.inl hK0, Or.inr h, ?_⟩
      refine hKp.union (conj y) (hKs _ hyK) (by rwa [mem_preimage, Complex.conj_conj]) ?_
      rw [e]
      exact (convex_ball _ _).isPreconnected.image _ continuous_conj.continuousOn
  have hW : famW F = famU F :=
    (connectedComponentIn_subset _ _).antisymm
      (hUp.subset_connectedComponentIn (hKU hK0) subset_rfl)
  refine ⟨F, hKU hK0, ?_, ?_⟩
  · unfold famSet
    rw [hW]
    exact hKU.trans (subset_fillHoles _)
  · unfold famSet
    rw [hW]
    exact fillHoles_subset hUΩ he

/-- A normalized symmetric disk chart of the domain `F`. -/
def FamChart (F : FamIndex) (ψ φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ψ (ball 0 1) ∧ BijOn ψ (ball 0 1) (famSet F) ∧
    ContinuousOn φ (famSet F) ∧ MapsTo φ (famSet F) (ball 0 1) ∧ (∀ z ∈ famSet F, ψ (φ z) = z) ∧
    (∀ z ∈ ball (0:ℂ) 1, φ (ψ z) = z) ∧ ψ 0 = 0 ∧ 0 < (deriv ψ 0).re ∧ (deriv ψ 0).im = 0 ∧
    ∀ z ∈ ball (0:ℂ) 1, ψ (conj z) = conj (ψ z)

open Classical in
def famPsi (F : FamIndex) : ℂ → ℂ :=
  if h : ∃ ψ φ, FamChart F ψ φ then h.choose else 0

theorem famChart_famPsi {F : FamIndex} (h0 : (0:ℂ) ∈ famU F) : ∃ φ, FamChart F (famPsi F) φ := by
  obtain ⟨ho, hc, hsc, hb, h0S, hs⟩ := famSet_props h0
  have h : ∃ ψ φ, FamChart F ψ φ := exists_symm_chart ho hc hsc hb h0S hs
  rw [famPsi, dif_pos h]
  exact h.choose_spec

/-- A logarithm of the derivative of the chart, real on the real axis. -/
def FamLog (F : FamIndex) (L : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ L (ball 0 1) ∧ (∀ z ∈ ball (0:ℂ) 1, exp (L z) = deriv (famPsi F) z) ∧
    ∀ t ∈ Ioo (-1:ℝ) 1, (L t).im = 0

open Classical in
def famLog (F : FamIndex) : ℂ → ℂ :=
  if h : ∃ L, FamLog F L then h.choose else 0

theorem fam_real {F : FamIndex} (h0 : (0:ℂ) ∈ famU F) :
    (∀ t ∈ Ioo (-1:ℝ) 1,
        (famPsi F t).im = 0 ∧ (deriv (famPsi F) t).im = 0 ∧ 0 < (deriv (famPsi F) t).re) ∧
      StrictMonoOn (fun t : ℝ => (famPsi F t).re) (Ioo (-1) 1) ∧
      (∀ z ∈ ball (0:ℂ) 1, 0 < z.im → 0 < (famPsi F z).im) ∧ FamLog F (famLog F) := by
  obtain ⟨φ, hd, hbij, -, -, -, -, hψ0, hre, him, hs⟩ := famChart_famPsi h0
  obtain ⟨h1, h2, h3, h4⟩ := symm_chart_real hd hbij.injOn hψ0 hre him hs
  have h4' : ∃ L, FamLog F L := h4
  refine ⟨h1, h2, h3, ?_⟩
  rw [famLog, dif_pos h4']
  exact h4'.choose_spec

end IGBlueprint.Lib.N27_5
