import IGBlueprint.Lib.N71_3FinDefs

/-!
# Node 71.3: the assembly

`concl`: the conclusion at one field, from the picture near the target. `statement_of`: `Statement` from the steps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N71_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_1Fin (Grm Pr Mid Fi Om trn ctr ctr_mem over_mm fi_cont fi_inj)
open IGBlueprint.Lib.N29_1 (ProperLine)

variable {u : ℂ} {Z : BankPair} {X : Curve} {P A : Set Sph} {a c : Passage} {ϑ : ℝ → ℂ} {b T T' : ℝ} {κ : Side → ℝ → ℝ} {ζ : ℂ}

/-- The pair of the other two sheets. -/
theorem pr_opp (H : Pr a c) : Pr c (trn 1 a) :=
  ⟨H.lc, N29_2.properLine_deck H.la 1, H.h2, N40_4Fin.below_shift H.la H.lc H.h1 1⟩

/-- The projection of the logarithmic plane. -/
def Vi (u ζ : ℂ) : ℂ := -(ctr u + Complex.exp ζ)⁻¹

theorem om_ne (h : ζ ∈ Om u) : ctr u + Complex.exp ζ ≠ 0 := fun e => by
  have h1 : 0 < (ctr u + Complex.exp ζ).im := h
  rw [e] at h1; exact lt_irrefl _ h1

theorem in_fi (hu : u ∈ H) (h : ζ ∈ Om u) : coverIn u (Fi u ζ) = pt (Vi u ζ) := by
  have h1 : coverOut u (Fi u ζ) = pt (ctr u + Complex.exp ζ) := over_mm hu h
  have h2 : coverIn u (Fi u ζ) = exchange (coverOut u (Fi u ζ)) := (N3_2.exchange_exchange _).symm
  rw [h2, h1, N33_1Fin.exchange_pt (om_ne h)]; rfl

theorem vi_half (h : ζ ∈ Om u) : Vi u ζ ∈ H := N57_2Fin.neg_inv_mem h

theorem vi_eq {ζ' : ℂ} (h : Vi u ζ = Vi u ζ') : Complex.exp ζ = Complex.exp ζ' :=
  add_left_cancel (inv_injective (neg_injective h))

theorem vi_diff (u : ℂ) : DifferentiableOn ℂ (Vi u) (Om u) := fun ζ h => by
  have h1 : DifferentiableAt ℂ (fun ζ => ctr u + Complex.exp ζ) ζ := by fun_prop
  exact ((h1.inv (om_ne h)).neg).differentiableWithinAt

/-- Far to the left the projection is near the target. -/
theorem vi_near (hu : u ∈ H) {ε : ℝ} (hε : 0 < ε) : ∃ B : ℝ, ∀ ζ : ℂ, ζ.re < B → Vi u ζ ∈ Metric.ball u ε := by
  have h0 : ctr u ≠ 0 := fun e => by have : 0 < (ctr u).im := ctr_mem hu; rw [e] at this; exact lt_irrefl _ this
  have h1 : ContinuousAt (fun w : ℂ => -(ctr u + w)⁻¹) 0 := by
    refine (ContinuousAt.inv₀ (by fun_prop) (by simpa using h0)).neg
  have h2 : -(ctr u + 0)⁻¹ = u := by simp [ctr]
  obtain ⟨δ, hδ, h3⟩ := Metric.continuousAt_iff.1 h1 ε hε
  refine ⟨Real.log δ, fun ζ hζ => ?_⟩
  have h4 := h3 (x := Complex.exp ζ) (by rw [dist_zero_right, Complex.norm_exp]; exact (Real.lt_log_iff_exp_lt hδ).1 hζ)
  simp only [h2] at h4
  exact h4

/-- **The conclusion at one field.** -/
theorem concl (hu : u ∈ H) (hL : LensStep) (hD : DiskStep) (hO : OffStep) {Q : Curve} (N : Near u Z X Q.trace A a c ϑ b T T' κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ∈ (oppositeBank' Z).disks,
        let V := coverIn u '' C.U
        V ⊆ pt '' Metric.ball u ε ∧ V.Nonempty ∧
        InjOn (coverIn u) C.U ∧ Disjoint C.U Z.occupied ∧
        IsComp (half \ (coverIn u '' Z.rim)) V ∧
        Disjoint V ((Q.map (diskToHalf u)).trace) ∧ (V ∩ A).Nonempty := by
  have G := N.grm
  have H := pr_opp G.pr
  obtain ⟨B₁, h1⟩ := vi_near hu hε
  obtain ⟨B₂, h2⟩ := hO u Z X a c b T T' κ G N.fin
  obtain ⟨R₀, h3⟩ := N.ray
  obtain ⟨j, hj, hK, hB, r, hr, hrj⟩ := hL c (trn 1 a) ϑ H N.mid N.cpt N.con (min b (min B₁ B₂)) R₀
  have b0 : ∀ ζ ∈ closure (points j.dom), ζ.re < b := fun ζ h => (hB ζ h).trans_le (min_le_left _ _)
  have b1 : ∀ ζ ∈ closure (points j.dom), ζ.re < B₁ := fun ζ h => (hB ζ h).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have b2 : ∀ ζ ∈ closure (points j.dom), ζ.re < B₂ := fun ζ h => (hB ζ h).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C, hC, hU⟩ := hD u Z X a c b T T' κ G j hj hK b0
  set D := points j.dom with hDd
  have hcl : D ⊆ closure D := subset_closure
  have om : ∀ ζ ∈ closure D, ζ ∈ Om u := fun ζ h => G.om ζ (b0 ζ h)
  have hgap : D ⊆ c.gapRegion (trn 1 a) := N69_1Fin.dom_gap hj
  have hV : coverIn u '' C.U = pt '' (Vi u '' D) := by
    rw [hU, image_image, image_image]; exact image_congr fun ζ h => in_fi hu (om ζ (hcl h))
  have hinj : InjOn Complex.exp D := (N40_4Fin.gap_injOn H.la H.h1 H.h2).mono hgap
  have hvi : InjOn (Vi u) D := fun x hx y hy e => hinj hx hy (vi_eq e)
  have hDo : IsOpen D := j.dom.isOpen
  have hvo : IsOpen (Vi u '' D) := QuantumZipper.CA.isOpen_image_of_injOn' hDo ((vi_diff u).mono fun ζ h => om ζ (hcl h)) hvi
  have hoff : ∀ ζ ∈ D, ∀ y ∈ Z.closed, coverDisk u y ≠ coverDisk u (Fi u ζ) := fun ζ h => h2 ζ (hgap h) (b2 ζ (hcl h))
  have hoff' : ∀ ζ ∈ D, ∀ y ∈ Z.closed, coverIn u y ≠ coverIn u (Fi u ζ) := fun ζ h y hy e => hoff ζ h y hy (N36_2Fin.inj_toHalf hu e)
  have hDc : IsPreconnected D := by
    obtain ⟨z, -, e⟩ := hj.2.1
    show IsPreconnected (points j.dom); rw [e]; exact isPreconnected_connectedComponentIn
  have hsub : coverIn u '' C.U ⊆ half \ coverIn u '' Z.rim := by
    rw [hU]
    rintro _ ⟨_, ⟨ζ, h, rfl⟩, rfl⟩
    refine ⟨by rw [in_fi hu (om ζ (hcl h))]; exact ⟨_, vi_half (om ζ (hcl h)), rfl⟩, ?_⟩
    rintro ⟨y, hy, e⟩
    exact hoff' ζ h y (N66_1Fin.rim_closed Z hy) e
  have hzU : Fi u (ϑ r) ∈ C.U := by rw [hU]; exact ⟨_, hrj, rfl⟩
  have hz : coverIn u (Fi u (ϑ r)) ∈ coverIn u '' C.U := ⟨_, hzU, rfl⟩
  refine ⟨C, hC, ?_, ⟨_, hz⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hV]; exact image_mono (by rintro _ ⟨ζ, h, rfl⟩; exact h1 ζ (b1 ζ (hcl h)))
  · rw [hU]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [in_fi hu (om x (hcl hx)), in_fi hu (om y (hcl hy))] at e
    rw [hvi hx hy (OnePoint.coe_injective e)]
  · rw [hU, disjoint_left]
    rintro _ ⟨ζ, h, rfl⟩ hy
    exact hoff ζ h _ (Or.inl hy) rfl
  · -- a component
    refine ⟨_, hsub hz, Subset.antisymm (IsPreconnected.subset_connectedComponentIn ?_ hz hsub) ?_⟩
    · rw [hV]
      exact (hDc.image _ (((vi_diff u).mono fun ζ h => om ζ (hcl h)).continuousOn)).image _ OnePoint.continuous_coe.continuousOn
    · have ho : IsOpen (coverIn u '' C.U) := by rw [hV]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hvo
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ho ⟨_, mem_connectedComponentIn (hsub hz), hz⟩ fun w hw => ?_
      have hwn := (connectedComponentIn_subset _ _ hw.2).2
      have hkc : IsClosed (pt '' (Vi u '' closure D)) :=
        ((hK.image_of_continuousOn ((vi_diff u).mono om).continuousOn).image OnePoint.continuous_coe).isClosed
      obtain ⟨_, ⟨ζ, h, rfl⟩, rfl⟩ := closure_minimal (hV ▸ image_mono (image_mono hcl)) hkc hw.1
      by_cases hin : ζ ∈ D
      · rw [hV]; exact ⟨_, ⟨ζ, hin, rfl⟩, rfl⟩
      · exfalso
        -- a boundary point is on one of the lines
        have hline : ζ ∈ range c.pos ∨ ζ ∈ range (trn 1 a).pos := by
          by_contra hn
          rw [not_or] at hn
          have k1 : ζ ∈ N29_1.upSet c.pos := by
            by_contra k
            exact hn.1 (N29_5Fin.mem_range_of_notMem H.la k ((N29_5Fin.mem_closure_upSet H.la).1 (closure_mono (fun z hz => (hgap hz).1) h)))
          have k2 : ζ ∈ N29_1.downSet (trn 1 a).pos := by
            by_contra k
            exact hn.2 (N29_5Fin.mem_range_of_notMem H.lc ((N29_5Fin.mem_closure_downSet H.lc).1 (closure_mono (fun z hz => (hgap hz).2) h)) k)
          obtain ⟨z, hz', e⟩ := hj.2.1
          refine hin ?_
          have hDe : D = connectedComponentIn (c.gapRegion (trn 1 a)) z := e
          have hins : IsPreconnected (insert ζ D) := hDc.subset_closure (subset_insert _ _) (insert_subset h hcl)
          have hzD : z ∈ D := by rw [hDe]; exact mem_connectedComponentIn hz'
          rw [hDe]
          exact hins.subset_connectedComponentIn (mem_insert_of_mem _ hzD) (insert_subset (show ζ ∈ c.gapRegion (trn 1 a) from ⟨k1, k2⟩) hgap) (mem_insert _ _)
        have hrim : ∀ s : Side, ∀ x : ℝ, (N69_1Fin.sh a c 0 s x).re < b → Complex.exp (N69_1Fin.sh a c 0 s x) = Complex.exp ζ → False := fun s x hx e => by
          obtain ⟨t, ht, rfl⟩ := G.sur s x hx
          refine hwn ⟨(Z s).run t, ?_, ?_⟩
          · have h7 : (Z s).run t ∈ (Z s).trace := N47_2Fin.run_mem _ ⟨ht.1.le, (ht.2.trans G.T1).le⟩
            cases s
            · exact Or.inl h7
            · exact Or.inr h7
          · have h8 : (Z s).run t = Fi u (N69_1Fin.sh a c 0 s (κ s t)) := (G.run s t ht).2
            rw [h8, in_fi hu (G.run s t ht).1]
            show pt (-(ctr u + Complex.exp _)⁻¹) = _
            rw [e]; rfl
        rcases hline with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · refine hrim .left x ?_ (N29_5Fin.exp_deck 0 _)
          show (deck 0 (c.pos x)).re < b
          rw [N69_1Fin.dk0]; exact b0 _ h
        · refine hrim .right x ?_ (N29_5Fin.exp_deck 1 (a.pos x)).symm
          have := b0 _ h
          rwa [show (trn 1 a).pos x = deck 1 (a.pos x) from rfl, N69_4Fin.deck_re] at this
  · rw [N6_3Fin.map_trace_of (N59_2Fin.continuous_diskToHalf u hu), hU, disjoint_left]
    rintro _ ⟨_, ⟨ζ, h, rfl⟩, rfl⟩ ⟨q, hq, e⟩
    obtain ⟨y, hy, rfl⟩ := N.rad hq
    exact hoff ζ h y hy (N36_2Fin.inj_toHalf hu e)
  · exact ⟨_, hz, h3 r hr (om _ (hcl hrj))⟩

/-- **71.3 from the steps.** -/
theorem statement_of (hN : NearStep) (hL : LensStep) (hD : DiskStep) (hO : OffStep) (h66 : Used66_3) : Statement := fun u hu => by
  refine ⟨letter, ?_⟩
  filter_upwards [hN h66 u hu] with g ⟨a, c, ϑ, b, T, T', κ, N⟩
  intro Z Y X A ε hε
  exact concl hu hL hD hO N hε

end IGBlueprint.Lib.N71_3Fin
