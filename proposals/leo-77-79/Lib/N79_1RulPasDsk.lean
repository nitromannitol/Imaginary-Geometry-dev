import IGBlueprint.Lib.N79_1RulPasFrm

/-!
# Step 1b of 79.1, `PassStep`: the disks of a tame line and the contacts of its two walls

`Stage`: all data of one held line. `complete_spec`: a complete disk is the room between two consecutive contacts. `last_spec`: a last disk begins at
the last contact and is bounded. `complete_exists`: there is a complete disk between any two consecutive contacts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N79_1RulPas

open IGBlueprint N29_1 N29_5Fin N79_1Rul N79_1RulHld

structure Stage (I : AnnularCut) (A : Curve) (second : Bool) (f g : ℝ → ℂ) (e e' s₀ s₀' H Y Y' ρ σ : ℝ) : Prop where
  frame : N79_1RulHld.Frame I (I.pieces A second).1 (I.pieces A second).2 f g e e' s₀ s₀' H Y Y'
  disks : I.disks A second = chambers I (I.pieces A second).1 (I.pieces A second).2 (Gap f g)
  gap : I.gap A second = Gap f g
  start : I.start second = pt ((H : ℂ) * Complex.I)
  off : ∀ s, (f s).re = 0 → (f s).im ∉ Ioc (f s₀).im H
  off' : ∀ s, (g s).re = 0 → (g s).im ∉ Ico H (g s₀').im
  simple : (I.pieces A second).1.Simple
  begin_ : (I.pieces A second).1.start = pt ((H : ℂ) * Complex.I)
  two : Two (dev f s₀ H) (dev g s₀' H) I.modulus ρ σ
  capf : ∀ t ∈ Icc 0 s₀, (f t).re ≤ ρ
  capg : ∀ t ∈ Icc 0 s₀', (g t).re ≤ ρ

variable {I : AnnularCut} {A : Curve} {second : Bool} {f g : ℝ → ℂ} {e e' s₀ s₀' H Y Y' ρ σ : ℝ}

theorem dev_pos (D : Dev f e s₀ H) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (dev f s₀ H t).re := by
  rcases le_total t 1 with h | h
  · rw [dev_mid ht h]; simp
  · rw [dev_right D.re0 h]; exact D.pos _ (by linarith [D.s0])

/-- A bounded slab of the gap is bounded. -/
theorem gap_bounded {F K : ℝ → ℂ} (hF : ProperLine F) (hK : ProperLine K) {U : Set ℂ} {M : ℝ} (hU : U ⊆ Gap F K) (h : ∀ z ∈ U, z.re ∈ Icc 0 M) :
    IsBounded U := by
  obtain ⟨a, ha⟩ := hF.exists_im_bound 0 M
  obtain ⟨b, hb⟩ := hK.exists_im_bound 0 M
  have key : ∀ z ∈ U, -a < z.im ∧ z.im < b := by
    intro z hz
    constructor
    · by_contra hc
      refine Set.disjoint_left.1 hF.sides.2.2.1 (hU hz).1 (hF.mem_downSet_of_ray fun t ht ⟨u, hu⟩ => ?_)
      have h1 := ha u (by rw [hu]; simpa using h z hz)
      rw [hu, abs_lt] at h1
      simp at h1; linarith [h1.1]
    · by_contra hc
      refine Set.disjoint_left.1 hK.sides.2.2.1 (hK.mem_upSet_of_ray fun t ht ⟨u, hu⟩ => ?_) (hU hz).2
      have h1 := hb u (by rw [hu]; simpa using h z hz)
      rw [hu, abs_lt] at h1
      simp at h1; linarith [h1.2]
  refine isBounded_iff_forall_norm_le.2 ⟨|M| + (|a| + |b|), fun z hz => ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (h z hz).1]; exact (h z hz).2.trans (le_abs_self M)
  · obtain ⟨h1, h2⟩ := key z hz
    rw [abs_le]
    constructor
    · linarith [le_abs_self a, abs_nonneg b]
    · linarith [le_abs_self b, abs_nonneg a]

namespace Stage

variable (S : Stage I A second f g e e' s₀ s₀' H Y Y' ρ σ)
include S

/-- A contact with the first wall in the closed strip has a nonnegative time. -/
theorem contact {x : Sph} (h : x ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace) :
    ∃ t, 0 ≤ t ∧ dev f s₀ H t ∈ range (dev g s₀' H) ∧ x = pt (dev f s₀ H t) := by
  obtain ⟨z, rfl⟩ := exists_pt (fun h' => S.frame.B.pole (h' ▸ h.1) : x ≠ pole)
  obtain ⟨⟨t, rfl⟩, h1, -⟩ := (S.frame.B.mem z).1 h.1
  refine ⟨t, ?_, ((S.frame.C.mem _).1 h.2).1, rfl⟩
  by_contra h2
  linarith [S.two.neg t (not_le.1 h2)]

theorem contact_mem {t : ℝ} (h0 : 0 ≤ t) (h : dev f s₀ H t ∈ range (dev g s₀' H)) :
    pt (dev f s₀ H t) ∈ (I.pieces A second).1.trace ∩ (I.pieces A second).2.trace := by
  obtain ⟨u, hu⟩ := h
  have h1 : (dev f s₀ H t).re ∈ Icc 0 I.modulus :=
    ⟨dev_pos S.frame.X.D h0, ((S.two.cap t u h0 hu.symm).1 t ⟨h0, le_rfl⟩).trans S.two.ρM.le⟩
  exact ⟨(S.frame.B.mem _).2 ⟨⟨t, rfl⟩, h1⟩, (S.frame.C.mem _).2 ⟨⟨u, hu⟩, h1⟩⟩

/-- The region of a disk, read in the plane. -/
theorem read_disk {D : Chamber} (hD : D ∈ I.disks A second) : ∃ U W : Set ℂ, D.U = pt '' U ∧ U ⊆ W ∧ U ⊆ {z | z.re ∈ Ioo 0 I.modulus} ∧
    U ⊆ Gap (dev f s₀ H) (dev g s₀' H) ∧ ((∃ s s', Room (dev f s₀ H) (dev g s₀' H) s s' W ∧ W = U) ∨
      ∀ t, dev f s₀ H t ∈ closure W → dev f s₀ H t ∈ range (dev g s₀' H) → t = σ) := by
  rw [S.disks] at hD
  obtain ⟨hc, hm, hG, -⟩ := hD
  obtain ⟨U, hUD, z, hz, hUz⟩ := S.frame.read hc
  have hGU : U ⊆ Gap f g := fun z hz => by
    obtain ⟨w, hw, he⟩ := hG (hUD ▸ ⟨z, hz, rfl⟩ : pt z ∈ D.U)
    rwa [← pt_emb.injective he]
  have hmax : ∀ V : Set ℂ, IsPreconnected V → V ⊆ Duo.room f g s₀ s₀' H I.modulus → (V ∩ U).Nonempty → V ⊆ U := by
    rintro V hV hVR ⟨w, hw1, hw2⟩
    rw [hUz] at hw2 ⊢
    rw [connectedComponentIn_eq hw2]
    exact hV.subset_connectedComponentIn hw1 hVR
  have hUR : U ⊆ Duo.room f g s₀ s₀' H I.modulus := by rw [hUz]; exact connectedComponentIn_subset _ _
  have hUp : IsPreconnected U := by rw [hUz]; exact isPreconnected_connectedComponentIn
  have hUG := S.frame.X.comp_gap hUR hGU hmax
  have hzU : z ∈ U := by rw [hUz]; exact mem_connectedComponentIn hz
  have hUW := hUp.subset_connectedComponentIn hzU hUG
  refine ⟨U, _, hUD, hUW, fun z hz => (hUR hz).1, hUG, (S.two.region_cases (hUG hzU)).imp ?_ id⟩
  rintro ⟨s, s', hR⟩
  refine ⟨s, s', hR, Subset.antisymm (hmax _ isPreconnected_connectedComponentIn (fun w hw => ?_) ⟨z, hUW hzU, hzU⟩) hUW⟩
  have R := S.two.room_facts hR
  have hwG := R.sub hw
  refine ⟨⟨S.two.gap w hwG, (R.left w hw).trans_lt S.two.ρM⟩, ?_, ?_⟩
  · rintro ⟨t, rfl⟩; exact (range_notMem_sides S.two.pF t).1 hwG.1
  · rintro ⟨t, rfl⟩; exact (range_notMem_sides S.two.pK t).2 hwG.2

/-- **A complete disk is a room.** -/
theorem complete_spec {D : Chamber} (hD : D ∈ complete I A second) : ∃ s s' W, Room (dev f s₀ H) (dev g s₀' H) s s' W ∧ D.U = pt '' W ∧
    D.enter = pt (dev f s₀ H s) ∧ D.leave = pt (dev f s₀ H s') := by
  obtain ⟨U, W, hUD, hUW, -, -, h⟩ := S.read_disk hD.1
  have hD' := hD.1
  rw [S.disks] at hD'
  obtain ⟨-, hm, -, hx, hy⟩ := hD'
  have hcl := Nea.ends_closure hm
  replace hy := hy.resolve_left (Set.disjoint_left.1 hD.2 hcl.2)
  obtain ⟨t, ht0, htK, ht⟩ := S.contact hx
  obtain ⟨t', ht0', htK', ht'⟩ := S.contact hy.1
  have hlt : t < t' := first_order S.frame S.simple S.begin_ ht0 ht0' (ht ▸ hx.1) (ht' ▸ hy.1.1) (by rw [← ht, ← ht']; exact hy.2)
  have c1 : dev f s₀ H t ∈ closure W := closure_mono hUW (closure_pt.1 (by rw [← ht, ← hUD]; exact hcl.1))
  have c2 : dev f s₀ H t' ∈ closure W := closure_mono hUW (closure_pt.1 (by rw [← ht', ← hUD]; exact hcl.2))
  rcases h with ⟨s, s', hR, rfl⟩ | h
  · have R := S.two.room_facts hR
    have hs := R.lt
    rcases R.contact t c1 htK with rfl | rfl <;> rcases R.contact t' c2 htK' with rfl | rfl
    · exact absurd hlt (lt_irrefl _)
    · exact ⟨_, _, _, hR, hUD, ht, ht'⟩
    · exact absurd hlt hs.not_gt
    · exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (by rw [h t c1 htK, h t' c2 htK']; exact lt_irrefl _)

/-- **A last disk begins at the last contact.** -/
theorem last_spec {D : Chamber} (hD : IsLast I A second D) : D.enter = pt (dev f s₀ H σ) ∧ pole ∉ closure D.U ∧ D.enter ∉ I.oneEdge := by
  obtain ⟨U, W, hUD, hUW, hUs, hUG, h⟩ := S.read_disk hD.1
  have hD' := hD.1
  rw [S.disks] at hD'
  obtain ⟨-, hm, -, hx, -⟩ := hD'
  have hcl := Nea.ends_closure hm
  obtain ⟨t, ht0, htK, ht⟩ := S.contact hx
  have he : D.enter = pt (dev f s₀ H σ) := by
    rcases h with ⟨s, s', hR, rfl⟩ | h
    · exfalso
      obtain ⟨w, hw, hw'⟩ := hD.2
      have hw : w.re = I.modulus := hw
      have h1 : w ∈ closure W := closure_pt.1 (by rw [hw', ← hUD]; exact hcl.2)
      have h2 : w.re ≤ ρ := closure_minimal (S.two.room_facts hR).left (isClosed_le Complex.continuous_re continuous_const) h1
      linarith [S.two.ρM]
    · rw [ht, h t (closure_mono hUW (closure_pt.1 (by rw [← ht, ← hUD]; exact hcl.1))) htK]
  refine ⟨he, fun h => ?_, ?_⟩
  · have hbd := gap_bounded S.two.pF S.two.pK hUG fun z hz => ⟨(hUs hz).1.le, (hUs hz).2.le⟩
    have h1 : IsClosed (pt '' closure U) := (hbd.isCompact_closure.image OnePoint.continuous_coe).isClosed
    rw [hUD] at h
    obtain ⟨w, -, hw⟩ := closure_minimal (image_mono subset_closure) h1 h
    exact OnePoint.coe_ne_infty w hw
  · rw [he]
    rintro ⟨w, hw, hw'⟩
    have hw : w.re = I.modulus := hw
    rw [pt_emb.injective hw'] at hw
    obtain ⟨u, hu⟩ := S.two.meet
    linarith [(S.two.cap σ u S.two.pos hu.symm).1 σ ⟨S.two.pos, le_rfl⟩, S.two.ρM]

/-- **There is a complete disk between two consecutive contacts.** -/
theorem complete_exists {s s' : ℝ} (hs : 0 ≤ s) (hss : s < s') (h1 : dev f s₀ H s ∈ range (dev g s₀' H))
    (h2 : dev f s₀ H s' ∈ range (dev g s₀' H)) (h3 : ∀ t ∈ Ioo s s', dev f s₀ H t ∉ range (dev g s₀' H)) :
    ∃ D ∈ complete I A second, D.enter = pt (dev f s₀ H s) ∧ D.leave = pt (dev f s₀ H s') := by
  obtain ⟨W, hR⟩ := S.two.room_exists hs hss h1 h2 h3
  have R := S.two.room_facts hR
  obtain ⟨Γ, hΓ, g1, g2, z₀, hz₀, hW, hWb⟩ := R.jordan
  have hne : dev f s₀ H s ≠ dev f s₀ H s' := fun h => hss.ne (S.two.pF.inj h)
  obtain ⟨φ, hφ, -⟩ := N4_5.exists_stripChart hΓ hz₀ (hW ▸ hWb) g1 g2 hne
  rw [hW] at hφ
  have hroom : W ⊆ Duo.room f g s₀ s₀' H I.modulus := fun w hw => by
    have hwG := R.sub hw
    refine ⟨⟨S.two.gap w hwG, (R.left w hw).trans_lt S.two.ρM⟩, ?_, ?_⟩
    · rintro ⟨t, rfl⟩; exact (range_notMem_sides S.two.pF t).1 hwG.1
    · rintro ⟨t, rfl⟩; exact (range_notMem_sides S.two.pK t).2 hwG.2
  obtain ⟨z, hz⟩ := R.ne
  have c1 := S.contact_mem hs h1
  have c2 := S.contact_mem (hs.trans hss.le) h2
  refine ⟨⟨pt '' W, pt (dev f s₀ H s), pt (dev f s₀ H s')⟩, ⟨?_, ?_⟩, rfl, rfl⟩
  · rw [S.disks]
    refine ⟨?_, ⟨φ, hφ⟩, image_mono (R.sub.trans S.frame.X.out), c1, Or.inr ⟨c2, ?_⟩⟩
    · show IsComp (I.strip \ ((I.pieces A second).1.trace ∪ (I.pieces A second).2.trace)) (pt '' W)
      rw [S.frame.strip_eq]
      refine ⟨pt z, ⟨z, hroom hz, rfl⟩, Subset.antisymm ((preconn_pt.2 R.pre).subset_connectedComponentIn ⟨z, hz, rfl⟩ (image_mono hroom)) ?_⟩
      have h1 : connectedComponentIn (pt '' Duo.room f g s₀ s₀' H I.modulus) (pt z) =
          pt '' (pt ⁻¹' connectedComponentIn (pt '' Duo.room f g s₀ s₀' H I.modulus) (pt z)) :=
        (image_preimage_eq_of_subset ((connectedComponentIn_subset _ _).trans (image_subset_range _ _))).symm
      rw [h1]
      have hV : IsPreconnected (pt ⁻¹' connectedComponentIn (pt '' Duo.room f g s₀ s₀' H I.modulus) (pt z)) := by
        rw [← preconn_pt, ← h1]; exact isPreconnected_connectedComponentIn
      have hVR : pt ⁻¹' connectedComponentIn (pt '' Duo.room f g s₀ s₀' H I.modulus) (pt z) ⊆ Duo.room f g s₀ s₀' H I.modulus := by
        intro w hw
        obtain ⟨w', hw', he⟩ := connectedComponentIn_subset _ _ hw
        rwa [← pt_emb.injective he]
      have hzV : z ∈ pt ⁻¹' connectedComponentIn (pt '' Duo.room f g s₀ s₀' H I.modulus) (pt z) :=
        mem_connectedComponentIn ⟨z, hroom hz, rfl⟩
      -- off the two lines and connected to a point of the gap
      have sF := S.two.pF.sides
      have sK := S.two.pK.sides
      refine image_mono (R.max _ hV (fun w hw => ⟨?_, ?_⟩) ⟨z, hzV, hz⟩)
      · exact hV.subset_left_of_subset_union sF.1 sF.2.1 sF.2.2.1 (fun w hw => by rw [sF.2.2.2.1]; exact (hVR hw).2.1)
          ⟨z, hzV, (R.sub hz).1⟩ hw
      · exact hV.subset_right_of_subset_union sK.1 sK.2.1 sK.2.2.1 (fun w hw => by rw [sK.2.2.2.1]; exact (hVR hw).2.2)
          ⟨z, hzV, (R.sub hz).2⟩ hw
    · show (I.pieces A second).1.firstTime _ < (I.pieces A second).1.firstTime _
      rcases lt_trichotomy ((I.pieces A second).1.firstTime {pt (dev f s₀ H s)}) ((I.pieces A second).1.firstTime {pt (dev f s₀ H s')}) with h | h | h
      · exact h
      · exfalso
        have a1 := (N17_2Step.firstTime_spec c1.1).2
        have a2 := (N17_2Step.firstTime_spec c2.1).2
        rw [h, a2] at a1
        exact hne (pt_emb.injective a1).symm
      · exact absurd (first_order S.frame S.simple S.begin_ (hs.trans hss.le) hs c2.1 c1.1 h) hss.not_gt
  · refine Set.disjoint_left.2 ?_
    rintro _ h ⟨w, hw, rfl⟩
    have hw : w.re = I.modulus := hw
    have h2 : w.re ≤ ρ := closure_minimal R.left (isClosed_le Complex.continuous_re continuous_const) (closure_pt.1 h)
    linarith [S.two.ρM]

end Stage

end IGBlueprint.Lib.N79_1RulPas
