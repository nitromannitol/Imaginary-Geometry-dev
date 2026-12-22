import IGBlueprint.Lib.N27_3ReportDomain
import IGBlueprint.Lib.N27_1_DiscFiber
import IGBlueprint.Lib.HydroTrack

/-! The disk chart of the launch domain of node 27.3 extends to the closed disk,
and a tip of one of the two pasts has one preimage, read measurably. -/

set_option autoImplicit false
noncomputable section
open Set Topology Metric Filter MeasureTheory

namespace IGBlueprint.Lib.N27_3
open IGBlueprint

theorem locConn_image_Icc {g : ℝ → ℂ} {a b : ℝ} (hg : ContinuousOn g (Icc a b)) :
    Lib.SphereRiemann.LocConn (g '' Icc a b) := by
  have : LocallyPathConnectedSpace (Icc a b) := (convex_Icc a b).locallyPathConnectedSpace
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  have h := InteractingSLE.locallyConnectedSpace_range
    (continuousOn_iff_continuous_domRestrict.1 hg)
  rw [range_domRestrict] at h
  exact @Lib.SphereRiemann.locConn_of_locallyConnectedSpace _ _ _ h

/-- A path from a limit point at minus infinity up to a finite time is locally connected. -/
theorem locConn_insert_Iic {g : ℝ → ℂ} {l : ℂ} (hg : Continuous g)
    (hl : Tendsto g atBot (𝓝 l)) (N : ℝ) :
    Lib.SphereRiemann.LocConn (insert l (g '' Iic N)) := by
  set φ : ℝ → ℂ := fun s => if 0 < s then g (N + 1 - s⁻¹) else l with hφ
  have hpos : ∀ s : ℝ, 0 < s → φ =ᶠ[𝓝 s] fun t => g (N + 1 - t⁻¹) := fun s hs => by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact if_pos ht
  have hc : ContinuousOn φ (Icc 0 1) := by
    intro s hs
    rcases hs.1.lt_or_eq with h | rfl
    · refine (ContinuousAt.congr ?_ (hpos s h).symm).continuousWithinAt
      exact hg.continuousAt.comp (continuousAt_const.sub (continuousAt_inv₀ h.ne'))
    · have h0 : φ 0 = l := if_neg (lt_irrefl _)
      have ht : Tendsto φ (𝓝[>] 0) (𝓝 l) := by
        have h1 : Tendsto (fun t : ℝ => N + 1 - t⁻¹) (𝓝[>] 0) atBot := by
          simp only [sub_eq_add_neg]
          exact tendsto_atBot_add_const_left _ _
            (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
        refine (hl.comp h1).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (if_pos ht).symm
      have h2 : ContinuousWithinAt φ (Ici 0) 0 := by
        refine continuousWithinAt_Ioi_iff_Ici.1 ?_
        unfold ContinuousWithinAt
        rw [h0]
        exact ht
      exact h2.mono Icc_subset_Ici_self
  have he : φ '' Icc 0 1 = insert l (g '' Iic N) := by
    refine Subset.antisymm ?_ (insert_subset ?_ ?_)
    · rintro _ ⟨s, hs, rfl⟩
      rcases hs.1.lt_or_eq with h | rfl
      · have h1 : 1 ≤ s⁻¹ := (one_le_inv₀ h).2 hs.2
        exact mem_insert_of_mem _ ⟨N + 1 - s⁻¹, mem_Iic.2 (by linarith), (if_pos h).symm⟩
      · exact Or.inl (if_neg (lt_irrefl _))
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, if_neg (lt_irrefl _)⟩
    · rintro _ ⟨t, ht, rfl⟩
      have h1 : 1 ≤ N + 1 - t := by linarith [mem_Iic.1 ht]
      have h0 : (0 : ℝ) < (N + 1 - t)⁻¹ := inv_pos.2 (by linarith)
      refine ⟨(N + 1 - t)⁻¹, ⟨h0.le, inv_le_one_of_one_le₀ h1⟩, ?_⟩
      have hv : φ (N + 1 - t)⁻¹ = g (N + 1 - ((N + 1 - t)⁻¹)⁻¹) := if_pos h0
      rw [hv, inv_inv, sub_sub_cancel]
  rw [← he]
  exact locConn_image_Icc hc

/-- A closed set is locally connected once a set carrying its frontier is. -/
theorem locConn_of_frontier {K S : Set ℂ} (hK : IsClosed K) (hSK : S ⊆ K)
    (hfr : frontier K ⊆ S) (hS : Lib.SphereRiemann.LocConn S) :
    Lib.SphereRiemann.LocConn K := by
  intro x hx O hO
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  have hint : ∀ y ∈ K, y ∉ S → y ∈ interior K := fun y hy hyS => by
    by_contra h
    exact hyS (hfr ⟨subset_closure hy, h⟩)
  by_cases hxi : x ∈ interior K
  · obtain ⟨s, hs, hsK⟩ := Metric.isOpen_iff.1 isOpen_interior x hxi
    refine ⟨ball x (min r s), fun y hy => ?_, (convex_ball _ _).isPreconnected,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (lt_min hr hs))⟩
    exact ⟨interior_subset (hsK (ball_subset_ball (min_le_right _ _) hy)),
      hrO (ball_subset_ball (min_le_left _ _) hy)⟩
  have hxS : x ∈ S := by
    by_contra h
    exact hxi (hint x hx h)
  obtain ⟨W, hWs, hWc, hWn⟩ := hS x hxS (ball x r) (ball_mem_nhds _ hr)
  obtain ⟨s, hs, hsW⟩ := Metric.mem_nhdsWithin_iff.1 hWn
  set V := connectedComponentIn (K ∩ ball x r) x with hV
  have hxV : x ∈ K ∩ ball x r := ⟨hx, mem_ball_self hr⟩
  have hxW : x ∈ W := hsW ⟨mem_ball_self hs, hxS⟩
  have hWV : W ⊆ V := hWc.subset_connectedComponentIn hxW fun y hy =>
    ⟨hSK (hWs hy).1, (hWs hy).2⟩
  refine ⟨V, fun y hy => ?_, isPreconnected_connectedComponentIn, ?_⟩
  · have := connectedComponentIn_subset _ _ hy
    exact ⟨this.1, hrO this.2⟩
  rw [Metric.mem_nhdsWithin_iff]
  refine ⟨min r s, lt_min hr hs, fun y ⟨hy, hyK⟩ => ?_⟩
  have hys : y ∈ ball x s := ball_subset_ball (min_le_right _ _) hy
  have hyr : y ∈ ball x r := ball_subset_ball (min_le_left _ _) hy
  by_cases hyS : y ∈ S
  · exact hWV (hsW ⟨hys, hyS⟩)
  set f : ℝ → ℂ := fun t => AffineMap.lineMap y x t with hf
  have hfc : Continuous f := AffineMap.lineMap_continuous
  set T : Set ℝ := Icc 0 1 ∩ f ⁻¹' (interior K)ᶜ with hT
  have hTc : IsCompact T :=
    isCompact_Icc.inter_right (isOpen_interior.isClosed_compl.preimage hfc)
  have hf0 : f 0 = y := AffineMap.lineMap_apply_zero _ _
  have hf1 : f 1 = x := AffineMap.lineMap_apply_one _ _
  have h1T : (1 : ℝ) ∈ T := by
    refine ⟨⟨zero_le_one, le_rfl⟩, fun h => ?_⟩
    rw [hf1] at h
    exact hxi h
  set t₀ := sInf T with ht₀
  have ht₀T : t₀ ∈ T := hTc.sInf_mem ⟨1, h1T⟩
  have hbelow : ∀ t, 0 ≤ t → t < t₀ → f t ∈ interior K := fun t h0 ht => by
    by_contra h
    have : t₀ ≤ t :=
      csInf_le hTc.bddBelow ⟨⟨h0, ht.le.trans ht₀T.1.2⟩, h⟩
    exact absurd ht (not_lt.2 this)
  have ht₀0 : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀T.1.1 fun h => ?_
    exact ht₀T.2 (show f t₀ ∈ interior K by rw [← h, hf0]; exact hint y hyK hyS)
  have hseg : f '' Icc 0 t₀ ⊆ segment ℝ y x := by
    rw [segment_eq_image_lineMap]
    exact image_mono (Icc_subset_Icc le_rfl ht₀T.1.2)
  have hsub : segment ℝ y x ⊆ ball x (min r s) :=
    (convex_ball x (min r s)).segment_subset hy (mem_ball_self (lt_min hr hs))
  have hcl : f t₀ ∈ closure (interior K) := by
    have h : f t₀ ∈ closure (f '' Ico 0 t₀) := by
      refine hfc.continuousAt.continuousWithinAt.mem_closure_image ?_
      rw [closure_Ico ht₀0.ne]
      exact ⟨ht₀0.le, le_rfl⟩
    refine closure_mono ?_ h
    rintro _ ⟨t, ht, rfl⟩
    exact hbelow t ht.1 ht.2
  have hpK : f t₀ ∈ K := closure_minimal interior_subset hK hcl
  have hpS : f t₀ ∈ S :=
    hfr ⟨subset_closure hpK, ht₀T.2⟩
  have hpW : f t₀ ∈ W := by
    refine hsW ⟨ball_subset_ball (min_le_right _ _)
      (hsub (hseg (mem_image_of_mem _ ⟨ht₀0.le, le_rfl⟩))), hpS⟩
  have hpath : IsPreconnected (f '' Icc 0 t₀ ∪ W) :=
    (isPreconnected_Icc.image f hfc.continuousOn).union (f t₀)
      (mem_image_of_mem _ ⟨ht₀0.le, le_rfl⟩) hpW hWc
  have hmem : f '' Icc 0 t₀ ∪ W ⊆ V := by
    refine hpath.subset_connectedComponentIn (Or.inr hxW) (union_subset ?_ ?_)
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨?_, ball_subset_ball (min_le_left _ _)
        (hsub (hseg (mem_image_of_mem _ ht)))⟩
      rcases ht.2.lt_or_eq with h | rfl
      · exact interior_subset (hbelow t ht.1 h)
      · exact hpK
    · exact fun w hw => ⟨hSK (hWs hw).1, (hWs hw).2⟩
  exact hmem (Or.inl ⟨0, ⟨le_rfl, ht₀0.le⟩, hf0⟩)

theorem locConn_round {R : ℝ} (hR : 0 < R) :
    Lib.SphereRiemann.LocConn (sphere (0 : ℂ) R) := by
  have he : circleMap 0 R '' Icc 0 (2 * Real.pi) = sphere (0 : ℂ) R := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨t, -, rfl⟩
      exact circleMap_mem_sphere 0 hR.le t
    · rw [← abs_of_pos hR, ← image_circleMap_Ioc 0 R] at hx
      exact image_mono Ioc_subset_Icc_self hx
  rw [← he]
  exact locConn_image_Icc (continuous_circleMap 0 R).continuousOn

theorem locConn_disk_frontier {V : Window} (hV : ConformalDisk V) :
    Lib.SphereRiemann.LocConn (frontier (points V)) := by
  obtain ⟨-, f, -, hc, hi, hf⟩ := hV
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  rw [hcl] at hc hi
  have hK : IsCompact (f '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn hc
  have hclim : closure (points V) = f '' closedBall (0 : ℂ) 1 := by
    rw [← hf]
    refine Subset.antisymm
      (closure_minimal (image_mono ball_subset_closedBall) hK.isClosed) ?_
    have := ContinuousOn.image_closure (s := ball (0 : ℂ) 1) (f := f) (by rwa [hcl])
    rwa [hcl] at this
  have hfr : frontier (points V) = f '' sphere (0 : ℂ) 1 := by
    rw [(isOpen_points V).frontier_eq, hclim, ← hf,
      ← hi.image_sdiff_subset ball_subset_closedBall, closedBall_sdiff_ball]
  have he : (fun t => f (circleMap 0 1 t)) '' Icc 0 (2 * Real.pi) = frontier (points V) := by
    rw [hfr]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, -, rfl⟩
      exact ⟨_, circleMap_mem_sphere 0 zero_le_one t, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [← abs_one (α := ℝ), ← image_circleMap_Ioc 0 1] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact ⟨t, Ioc_subset_Icc_self ht, rfl⟩
  rw [← he]
  refine locConn_image_Icc (hc.comp (continuous_circleMap 0 1).continuousOn fun t _ => ?_)
  exact sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one t)

/-- Torhorst for the launch domain: its frontier is locally connected. -/
theorem locallyConnected_frontier_domain {V : Window} (hV : ConformalDisk V)
    {P₀ P₁ : Set ℂ} (h₀ : Arm V P₀) (h₁ : Arm V P₁)
    (hl₀ : Lib.SphereRiemann.LocConn P₀) (hl₁ : Lib.SphereRiemann.LocConn P₁) {a : ℂ}
    (ha : a ∈ points V \ (P₀ ∪ P₁)) :
    LocallyConnectedSpace
      (frontier (connectedComponentIn (points V \ (P₀ ∪ P₁)) a)) := by
  have hbd : Bornology.IsBounded (closure (points V) ∪ P₀ ∪ P₁) :=
    ((hV.1.union h₀.1).union h₁.1).isBounded
  obtain ⟨R, hR, hsub⟩ := hbd.subset_ball_lt 0 0
  have hVR : closure (points V) ⊆ ball 0 R :=
    subset_union_left.trans (subset_union_left.trans hsub)
  set K : Set ℂ := closedBall 0 R \ points V with hKdef
  have hKc : IsCompact K := (isCompact_closedBall _ _).diff (isOpen_points V)
  have hmax : ∀ z : ℂ, 0 < max R ‖z‖ := fun z => lt_max_of_lt_left hR
  set ρ : ℂ → ℂ := fun z => (R / max R ‖z‖) • z with hρ
  have hρc : Continuous ρ :=
    (continuous_const.div (continuous_const.max continuous_norm)
      fun z => (hmax z).ne').smul continuous_id
  have hρid : ∀ z : ℂ, ‖z‖ ≤ R → ρ z = z := fun z hz => by
    simp only [hρ, max_eq_left hz, div_self hR.ne', one_smul]
  have hρK : ρ '' (points V)ᶜ = K := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, hz, rfl⟩
      rcases le_total ‖z‖ R with h | h
      · rw [hρid z h]
        exact ⟨mem_closedBall_zero_iff.2 h, hz⟩
      have hn : ‖ρ z‖ = R := by
        have h0 : 0 < ‖z‖ := hR.trans_le h
        simp only [hρ, max_eq_right h, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hR h0)]
        exact div_mul_cancel₀ R h0.ne'
      refine ⟨mem_closedBall_zero_iff.2 hn.le, fun hV' => ?_⟩
      have := mem_ball_zero_iff.1 (hVR (subset_closure hV'))
      rw [hn] at this
      exact lt_irrefl _ this
    · exact ⟨z, hz.2, hρid z (mem_closedBall_zero_iff.1 hz.1)⟩
  have hKpre : IsPreconnected K := by
    rw [← hρK]
    exact (Lib.N8_2Jordan.isPreconnected_compl (isOpen_points V)
      (disk_frontier_connected hV)).image _ hρc.continuousOn
  have hmeet : ∀ P : Set ℂ, P ⊆ ball 0 R → Arm V P → ∃ z ∈ P, z ∈ K := by
    intro P hPR hP
    obtain ⟨z, hz, hzV⟩ := hP.2.2
    exact ⟨z, hz, ball_subset_closedBall (hPR hz), hzV⟩
  obtain ⟨z₀, hz₀, hz₀K⟩ := hmeet P₀
    (subset_union_right.trans (subset_union_left.trans hsub)) h₀
  obtain ⟨z₁, hz₁, hz₁K⟩ := hmeet P₁ (subset_union_right.trans hsub) h₁
  set C : Set ℂ := K ∪ P₀ ∪ P₁ with hC
  have hCc : IsCompact C := (hKc.union h₀.1).union h₁.1
  have hCcon : IsConnected C :=
    ⟨⟨z₀, Or.inl (Or.inl hz₀K)⟩,
      (hKpre.union z₀ hz₀K hz₀ h₀.2.1).union z₁ (Or.inl hz₁K) hz₁ h₁.2.1⟩
  have hKl : Lib.SphereRiemann.LocConn K := by
    set S : Set ℂ := frontier (points V) ∪ sphere 0 R with hS
    have hfrV : frontier (points V) ⊆ ball 0 R := frontier_subset_closure.trans hVR
    have hSK : S ⊆ K := by
      rintro z (hz | hz)
      · refine ⟨ball_subset_closedBall (hfrV hz), fun h => ?_⟩
        rw [(isOpen_points V).frontier_eq] at hz
        exact hz.2 h
      · refine ⟨sphere_subset_closedBall hz, fun h => ?_⟩
        exact (mem_ball_zero_iff.1 (hVR (subset_closure h))).ne
          (mem_sphere_zero_iff_norm.1 hz)
    refine locConn_of_frontier hKc.isClosed hSK (fun z hz => ?_)
      (Lib.HydroTrack.locConn_union isClosed_frontier isClosed_sphere
        (locConn_disk_frontier hV) (locConn_round hR))
    have hzK : z ∈ K := hKc.isClosed.frontier_subset hz
    by_contra hzS
    rw [hS, mem_union, not_or] at hzS
    have hlt : ‖z‖ < R :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.1 hzK.1)
        fun h => hzS.2 (mem_sphere_zero_iff_norm.2 h)
    have hcl : z ∉ closure (points V) := fun h =>
      hzS.1 (by
        rw [(isOpen_points V).frontier_eq]
        exact ⟨h, hzK.2⟩)
    refine hz.2 (interior_maximal (t := ball 0 R ∩ (closure (points V))ᶜ) ?_
      (isOpen_ball.inter isClosed_closure.isOpen_compl)
      ⟨mem_ball_zero_iff.2 hlt, hcl⟩)
    exact fun w hw => ⟨ball_subset_closedBall hw.1, fun h => hw.2 (subset_closure h)⟩
  have hCl : LocallyConnectedSpace C :=
    Lib.SphereRiemann.locallyConnectedSpace_of_locConn
      (Lib.HydroTrack.locConn_union (hKc.union h₀.1).isClosed h₁.1.isClosed
        (Lib.HydroTrack.locConn_union hKc.isClosed h₀.1.isClosed hKl hl₀) hl₁)
  have haC : a ∉ C := by
    rintro ((h | h) | h)
    · exact h.2 ha.1
    · exact ha.2 (Or.inl h)
    · exact ha.2 (Or.inr h)
  have heq : connectedComponentIn Cᶜ a =
      connectedComponentIn (points V \ (P₀ ∪ P₁)) a := by
    have hA : points V \ (P₀ ∪ P₁) ⊆ Cᶜ := by
      rintro z hz ((h | h) | h)
      · exact h.2 hz.1
      · exact hz.2 (Or.inl h)
      · exact hz.2 (Or.inr h)
    refine Subset.antisymm ?_ (connectedComponentIn_mono _ hA)
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn haC) ?_
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (u := points V \ (P₀ ∪ P₁)) (v := (closedBall 0 R)ᶜ \ (P₀ ∪ P₁))
      ((isOpen_points V).sdiff (h₀.1.isClosed.union h₁.1.isClosed))
      (isClosed_closedBall.isOpen_compl.sdiff (h₀.1.isClosed.union h₁.1.isClosed))
      ?_ ?_ ⟨a, mem_connectedComponentIn haC, ha⟩
    · refine disjoint_left.2 fun z hz hz' => hz'.1 ?_
      exact ball_subset_closedBall (hVR (subset_closure hz.1))
    · intro z hz
      have hzC := connectedComponentIn_subset _ _ hz
      have hP : z ∉ P₀ ∪ P₁ := fun h =>
        hzC (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)
      by_cases hzV : z ∈ points V
      · exact Or.inl ⟨hzV, hP⟩
      · exact Or.inr ⟨fun h => hzC (Or.inl (Or.inl ⟨h, hzV⟩)), hP⟩
  have h := (InteractingSLE.isLocallyConnected_frontier_of_peano hCc hCcon hCl haC).2.2
  rwa [heq] at h

/-- The disk chart of the launch domain extends to the closed disk. -/
theorem chart_extension {V : Window} (hV : ConformalDisk V) {P₀ P₁ : Set ℂ}
    (h₀ : Arm V P₀) (h₁ : Arm V P₁) (hl₀ : Lib.SphereRiemann.LocConn P₀)
    (hl₁ : Lib.SphereRiemann.LocConn P₁) {a : ℂ} (ha : a ∈ points V \ (P₀ ∪ P₁))
    {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F D)
    (hFb : BijOn F D (connectedComponentIn (points V \ (P₀ ∪ P₁)) a)) :
    EqOn (extendFrom D F) F D ∧ ContinuousOn (extendFrom D F) (closedBall 0 1) ∧
      MapsTo (extendFrom D F) (sphere 0 1)
        (frontier (connectedComponentIn (points V \ (P₀ ∪ P₁)) a)) ∧
      extendFrom D F '' closedBall 0 1 =
        closure (connectedComponentIn (points V \ (P₀ ∪ P₁)) a) := by
  set W := connectedComponentIn (points V \ (P₀ ∪ P₁)) a with hW
  have hWo : IsOpen W :=
    ((isOpen_points V).sdiff (h₀.1.isClosed.union h₁.1.isClosed)).connectedComponentIn
  have hWb : Bornology.IsBounded W :=
    hV.1.isBounded.subset
      (((connectedComponentIn_subset _ _).trans sdiff_subset).trans subset_closure)
  obtain ⟨heq, hc, hm⟩ := InteractingSLE.Sec6.continuousOn_extendFrom_ball hWo hWb
    (locallyConnected_frontier_domain hV h₀ h₁ hl₀ hl₁ ha) (f := F) ⟨hFd, hFb⟩
  change EqOn (extendFrom D F) F D at heq
  change ContinuousOn (extendFrom D F) (closedBall 0 1) at hc
  have hcl : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have hD : extendFrom D F '' D = W := (image_congr heq).trans hFb.image_eq
  refine ⟨heq, hc, hm, Subset.antisymm ?_ ?_⟩
  · have := ContinuousOn.image_closure (s := D) (f := extendFrom D F) (by rwa [hcl])
    rwa [hcl, hD] at this
  · refine closure_minimal ?_
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc).isClosed
    rw [← hD]
    exact image_mono ball_subset_closedBall

/-- A tip of a past whose removal leaves the past connected has one preimage
under the extended chart. -/
theorem tip_unique {V : Window} (hV : ConformalDisk V) {P₀ P₁ : Set ℂ}
    (h₀ : Arm V P₀) (h₁ : Arm V P₁) (hl₀ : Lib.SphereRiemann.LocConn P₀)
    (hl₁ : Lib.SphereRiemann.LocConn P₁) {a : ℂ} (ha : a ∈ points V \ (P₀ ∪ P₁))
    {F : ℂ → ℂ} (hFd : DifferentiableOn ℂ F D)
    (hFb : BijOn F D (connectedComponentIn (points V \ (P₀ ∪ P₁)) a))
    {p : ℂ} (hp : p ∈ P₀) (hpV : p ∈ points V) (hp₁ : p ∉ P₁)
    (hd : IsPreconnected (P₀ \ {p})) :
    ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      extendFrom D F x = p → extendFrom D F y = p → x = y := by
  intro x hx y hy hxp hyp
  set W := connectedComponentIn (points V \ (P₀ ∪ P₁)) a with hW
  set C : Set Sph := (onSphere V)ᶜ ∪ pt '' P₀ ∪ pt '' P₁ with hC
  have hopen : IsOpen (onSphere V) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_points V)
  have hcl : ∀ P : Set ℂ, IsCompact P → IsClosed (pt '' P) := fun P hP =>
    (hP.image OnePoint.continuous_coe).isClosed
  have hCc : IsClosed C :=
    (hopen.isClosed_compl.union (hcl _ h₀.1)).union (hcl _ h₁.1)
  have hmem : ∀ (z : ℂ) (P : Set ℂ), pt z ∈ pt '' P ↔ z ∈ P := fun z P =>
    OnePoint.coe_injective.mem_set_image
  have hWo : IsOpen W :=
    ((isOpen_points V).sdiff (h₀.1.isClosed.union h₁.1.isClosed)).connectedComponentIn
  have hWb : Bornology.IsBounded W :=
    hV.1.isBounded.subset
      (((connectedComponentIn_subset _ _).trans sdiff_subset).trans subset_closure)
  have hCcompl : Cᶜ = pt '' (points V \ (P₀ ∪ P₁)) := by
    ext q
    induction q using OnePoint.rec with
    | infty =>
      refine ⟨fun h => (h (Or.inl (Or.inl ?_))).elim, ?_⟩
      · rintro ⟨z, -, hz⟩
        exact OnePoint.coe_ne_infty z hz
      · rintro ⟨z, -, hz⟩
        exact (OnePoint.coe_ne_infty z hz).elim
    | coe z =>
      change pt z ∈ Cᶜ ↔ pt z ∈ pt '' (points V \ (P₀ ∪ P₁))
      have h1 : pt z ∈ onSphere V ↔ z ∈ points V := hmem z _
      simp only [hC, mem_compl_iff, mem_union, Set.mem_sdiff, hmem, h1, not_or, not_not,
        and_assoc]
  have hU : pt '' W = connectedComponentIn Cᶜ (pt a) := by
    rw [hCcompl, hW, Lib.HydroTrack.pt_image_connectedComponentIn]
  have hreg : IsRegion (pt '' W) :=
    ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ hWo,
      ⟨⟨pt a, mem_image_of_mem _ (mem_connectedComponentIn ha)⟩,
        isPreconnected_connectedComponentIn.image _
          OnePoint.continuous_coe.continuousOn⟩⟩
  have hg := Lib.SphereRiemann.extended_of_conformal (O := W) (φ := F) (Φ := id)
    (U := pt '' W) hWo hWb (locallyConnected_frontier_domain hV h₀ h₁ hl₀ hl₁ ha)
    ⟨hFd, hFb⟩ continuous_id (bijOn_id _) hreg
    (fun w _ _ => show DifferentiableAt ℂ (fun z => value (pt z)) w from differentiableAt_id)
  have hdis : IsConnected (C \ {pt p}) := by
    obtain ⟨z₀, hz₀, hz₀V⟩ := h₀.2.2
    obtain ⟨z₁, hz₁, hz₁V⟩ := h₁.2.2
    have hout : ∀ z, z ∉ points V → pt z ∈ (onSphere V)ᶜ := fun z hz h =>
      hz ((hmem z _).1 h)
    have he : C \ {pt p} = (onSphere V)ᶜ ∪ pt '' P₁ ∪ pt '' (P₀ \ {p}) := by
      have himg : pt '' (P₀ \ {p}) = pt '' P₀ \ {pt p} := by
        rw [image_sdiff (f := pt) OnePoint.coe_injective, image_singleton]
      have h1 : pt p ∉ (onSphere V)ᶜ := fun h => h ((hmem p _).2 hpV)
      have h2 : pt p ∉ pt '' P₁ := fun h => hp₁ ((hmem p _).1 h)
      rw [himg, hC, union_sdiff_distrib, union_sdiff_distrib,
        sdiff_singleton_eq_self h1, sdiff_singleton_eq_self h2, union_right_comm]
    rw [he]
    have hz₀p : z₀ ∈ P₀ \ {p} := ⟨hz₀, fun h => hz₀V (by
      rw [mem_singleton_iff.1 h]; exact hpV)⟩
    have h1 : IsPreconnected ((onSphere V)ᶜ ∪ pt '' P₁) :=
      (disk_compl_connected hV).isPreconnected.union (pt z₁) (hout z₁ hz₁V)
        (mem_image_of_mem _ hz₁) (h₁.2.1.image _ OnePoint.continuous_coe.continuousOn)
    exact ⟨⟨pt z₀, Or.inr (mem_image_of_mem _ hz₀p)⟩,
      h1.union (pt z₀) (Or.inl (hout z₀ hz₀V)) (mem_image_of_mem _ hz₀p)
        (hd.image _ OnePoint.continuous_coe.continuousOn)⟩
  have hsole := Lib.N27_1.DiscFiber hCc
    ⟨pt a, by rw [hCcompl]; exact mem_image_of_mem _ ha, hU⟩ hg
    (show pt p ∈ C from Or.inl (Or.inr (mem_image_of_mem _ hp))) hdis
  have hmd : ∀ w ∈ closedBall (0 : ℂ) 1, pt w ∈ closure disc := fun w hw => by
    have hwD : w ∈ closure D := by
      change w ∈ closure (ball (0 : ℂ) 1)
      rwa [closure_ball _ one_ne_zero]
    exact image_closure_subset_closure_image OnePoint.continuous_coe
      (mem_image_of_mem _ hwD)
  have hval : ∀ w : ℂ, (id ∘ pt ∘ extendFrom (ball 0 1) F ∘ value) (pt w) =
      pt (extendFrom D F w) := fun w => rfl
  exact OnePoint.coe_injective (hsole (pt x) (hmd x hx) (pt y) (hmd y hy)
    ((hval x).trans (congrArg pt hxp)) ((hval y).trans (congrArg pt hyp)))

/-- A point with one preimage in the closed disk has a preimage which depends
measurably on the sample. -/
theorem exists_measurable_preimage {Ω : Type*} [MeasurableSpace Ω]
    {F ψ : Ω → ℂ → ℂ} {p : Ω → ℂ} {G : Set Ω}
    (hF : ∀ z, Measurable fun r => F r z) (hp : Measurable p)
    (heq : ∀ r ∈ G, EqOn (ψ r) (F r) D)
    (hc : ∀ r ∈ G, ContinuousOn (ψ r) (closedBall 0 1))
    (hex : ∀ r ∈ G, ∃ x ∈ closedBall (0 : ℂ) 1, ψ r x = p r)
    (hun : ∀ r ∈ G, ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      ψ r x = p r → ψ r y = p r → x = y) :
    ∃ x : Ω → ℂ, Measurable x ∧
      ∀ r ∈ G, x r ∈ closedBall (0 : ℂ) 1 ∧ ψ r (x r) = p r := by
  classical
  have hne : Nonempty (ball (0 : ℂ) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  set d : ℕ → ℂ := fun k => (TopologicalSpace.denseSeq (ball (0 : ℂ) 1) k : ℂ) with hd
  have hdD : ∀ k, d k ∈ D := fun k => (TopologicalSpace.denseSeq (ball (0 : ℂ) 1) k).2
  have hdense : ball (0 : ℂ) 1 ⊆ closure (range d) := by
    intro z hz
    have h := TopologicalSpace.denseRange_denseSeq (ball (0 : ℂ) 1) ⟨z, hz⟩
    have h' := image_closure_subset_closure_image
      (f := ((↑) : ball (0 : ℂ) 1 → ℂ)) continuous_subtype_val (mem_image_of_mem _ h)
    rwa [← range_comp] at h'
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with he
  have hepos : ∀ n, 0 < e n := fun n => Nat.one_div_pos_of_nat
  set Q : ℕ → Ω → ℕ → Prop := fun n r k =>
    ‖F r (d k) - p r‖ < e n ∨ ¬ ∃ j, ‖F r (d j) - p r‖ < e n with hQ
  have hQex : ∀ n r, ∃ k, Q n r k := fun n r => by
    by_cases h : ∃ j, ‖F r (d j) - p r‖ < e n
    · exact h.imp fun k hk => Or.inl hk
    · exact ⟨0, Or.inr h⟩
  have hQm : ∀ n k, MeasurableSet {r | Q n r k} := by
    intro n k
    have h1 : ∀ j, MeasurableSet {r | ‖F r (d j) - p r‖ < e n} := fun j =>
      measurableSet_lt ((hF _).sub hp).norm measurable_const
    have h2 : {r | Q n r k} = {r | ‖F r (d k) - p r‖ < e n} ∪
        (⋃ j, {r | ‖F r (d j) - p r‖ < e n})ᶜ := by
      ext r
      simp only [hQ, mem_setOf_eq, mem_union, mem_compl_iff, mem_iUnion]
    rw [h2]
    exact (h1 k).union (MeasurableSet.iUnion h1).compl
  set q : ℕ → Ω → ℂ := fun n r => d (Nat.find (hQex n r)) with hq
  have hqm : ∀ n, Measurable (q n) := fun n =>
    (measurable_from_nat (f := d)).comp (measurable_find (hQex n) (hQm n))
  refine ⟨fun r => ((liminf (fun n => (q n r).re) atTop : ℝ) : ℂ) +
    ((liminf (fun n => (q n r).im) atTop : ℝ) : ℂ) * Complex.I, ?_, fun r hr => ?_⟩
  · have h1 : Measurable fun r => liminf (fun n => (q n r).re) atTop :=
      Measurable.liminf fun n => Complex.measurable_re.comp (hqm n)
    have h2 : Measurable fun r => liminf (fun n => (q n r).im) atTop :=
      Measurable.liminf fun n => Complex.measurable_im.comp (hqm n)
    exact (Complex.measurable_ofReal.comp h1).add
      ((Complex.measurable_ofReal.comp h2).mul_const _)
  obtain ⟨x, hx, hxp⟩ := hex r hr
  have hfound : ∀ n, ‖F r (q n r) - p r‖ < e n := by
    intro n
    have hex' : ∃ j, ‖F r (d j) - p r‖ < e n := by
      have hxD : x ∈ closure (range d) := by
        have : closedBall (0 : ℂ) 1 ⊆ closure (range d) := by
          rw [← closure_ball (0 : ℂ) one_ne_zero]
          exact closure_minimal hdense isClosed_closure
        exact this hx
      have hsub : range d ⊆ closedBall (0 : ℂ) 1 := by
        rintro _ ⟨k, rfl⟩
        exact ball_subset_closedBall (hdD k)
      have hcw : ContinuousWithinAt (ψ r) (range d) x := (hc r hr x hx).mono hsub
      have : (𝓝[range d] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxD
      have hev : ∀ᶠ w in 𝓝[range d] x, ψ r w ∈ ball (p r) (e n) :=
        hcw (show ball (p r) (e n) ∈ 𝓝 (ψ r x) by
          rw [hxp]; exact ball_mem_nhds _ (hepos n))
      obtain ⟨w, hw, hwd⟩ := (hev.and self_mem_nhdsWithin).exists
      obtain ⟨k, rfl⟩ := hwd
      refine ⟨k, ?_⟩
      rwa [mem_ball, dist_eq_norm, heq r hr (hdD k)] at hw
    rcases Nat.find_spec (hQex n r) with h | h
    · exact h
    · exact (h hex').elim
  have hqD : ∀ n, q n r ∈ D := fun n => hdD _
  have hlim : Tendsto (fun n => q n r) atTop (𝓝 x) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨y, hy, φ, hφ, hyl⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
      (x := fun n => q (ns n) r) fun n => ball_subset_closedBall (hqD _)
    have h1 : Tendsto (fun n => ψ r (q (ns (φ n)) r)) atTop (𝓝 (ψ r y)) := by
      refine (hc r hr y hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hyl, ?_⟩)
      exact Eventually.of_forall fun n => ball_subset_closedBall (hqD _)
    have h2 : Tendsto (fun n => ψ r (q (ns (φ n)) r)) atTop (𝓝 (p r)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (hns.comp hφ.tendsto_atTop))
      rw [heq r hr (hqD _)]
      exact (hfound _).le
    have hyx : y = x := hun r hr y hy x hx (tendsto_nhds_unique h1 h2) hxp
    exact ⟨φ, hyx ▸ hyl⟩
  have hre : liminf (fun n => (q n r).re) atTop = x.re :=
    ((Complex.continuous_re.tendsto x).comp hlim).liminf_eq
  have him : liminf (fun n => (q n r).im) atTop = x.im :=
    ((Complex.continuous_im.tendsto x).comp hlim).liminf_eq
  simp only [hre, him, Complex.re_add_im]
  exact ⟨hx, hxp⟩

end IGBlueprint.Lib.N27_3
