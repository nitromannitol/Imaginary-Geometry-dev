import IGBlueprint.Lib.N57_2FinClo
import IGBlueprint.Lib.N47_2FinStb
import IGBlueprint.Lib.N49_2FinMov
import IGBlueprint.Lib.N9_4FinMob

/-!
# Node 57.2: the complement of the glued band

`jan_all`: Janiszewski's theorem for compact sets which miss the point `north (-1)`. `glue_ordered`: the glued banks are banks.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin

local notation "I" => unitInterval

/-- A homeomorphism of the sphere which takes `north (-1)` to infinity. -/
def southHomeo : Sph ≃ₜ Sph where
  toFun := exchange ∘ translate Complex.I
  invFun := translate (-Complex.I) ∘ exchange
  left_inv := fun x => by
    show translate (-Complex.I) (exchange (exchange (translate Complex.I x))) = x
    rw [N3_2.exchange_exchange, N49_2Fin.translate_neg]
  right_inv := fun x => by
    show exchange (translate Complex.I (translate (-Complex.I) (exchange x))) = x
    have h := N49_2Fin.translate_neg (-Complex.I) (exchange x)
    rw [neg_neg] at h
    rw [h, N3_2.exchange_exchange]
  continuous_toFun := N17_2Rev.continuous_exchange.comp (N5_2.continuous_translate _)
  continuous_invFun := (N5_2.continuous_translate _).comp N17_2Rev.continuous_exchange

theorem south_pole : southHomeo (north (-1)) = pole := by
  show exchange (pt (((-1:ℝ):ℂ) * Complex.I + Complex.I)) = pole
  rw [show ((-1:ℝ):ℂ) * Complex.I + Complex.I = 0 by push_cast; ring]; exact N59_2Fin.exchange_zero

theorem jan_all {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B) (hAB : IsPreconnected (A ∩ B)) {x y : Sph} (h0 : north (-1) ∉ A ∪ B)
    (hx : x ∉ A ∪ B) (hy : y ∉ A ∪ B) (h1 : y ∈ connectedComponentIn Aᶜ x) (h2 : y ∈ connectedComponentIn Bᶜ x) :
    y ∈ connectedComponentIn (A ∪ B)ᶜ x := by
  let M := southHomeo
  let P : Set Sph → Set ℂ := fun K => pt ⁻¹' (M '' K)
  have hP : ∀ K : Set Sph, north (-1) ∉ K → pt '' P K = M '' K := fun K hK => by
    refine Subset.antisymm (image_preimage_subset _ _) ?_
    rintro _ ⟨k, hk, rfl⟩
    have hne : M k ≠ pole := fun e => hK (by
      have e1 : k = north (-1) := M.injective (e.trans south_pole.symm)
      exact e1 ▸ hk)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
    exact ⟨z, show pt z ∈ M '' K from (show pt z = M k from hz) ▸ ⟨k, hk, rfl⟩, hz⟩
  have hc : ∀ K : Set Sph, north (-1) ∉ K → IsClosed K → IsCompact (P K) := fun K hK hcl => by
    have h3 : IsCompact (pt '' P K) := by rw [hP K hK]; exact hcl.isCompact.image M.continuous
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff).2 h3
  have ha : north (-1) ∉ A := fun h => h0 (Or.inl h)
  have hb : north (-1) ∉ B := fun h => h0 (Or.inr h)
  have hcomp : ∀ (K : Set Sph) (u v : Sph), u ∉ K → (v ∈ connectedComponentIn Kᶜ u ↔ M v ∈ connectedComponentIn (M '' K)ᶜ (M u)) := fun K u v hu => by
    have e : (M '' K)ᶜ = M '' Kᶜ := (image_compl_eq M.bijective).symm
    rw [e, ← M.image_connectedComponentIn (show u ∈ Kᶜ from hu)]
    exact (M.injective.mem_set_image).symm
  have hPi : P A ∩ P B = P (A ∩ B) := by
    show pt ⁻¹' _ ∩ pt ⁻¹' _ = pt ⁻¹' _
    rw [← preimage_inter, ← image_inter M.injective]
  have hPu : P A ∪ P B = P (A ∪ B) := by
    show pt ⁻¹' _ ∪ pt ⁻¹' _ = pt ⁻¹' _
    rw [← preimage_union, ← image_union]
  have hi : IsPreconnected (P A ∩ P B) := by
    rw [hPi]
    have h3 : IsPreconnected (pt '' P (A ∩ B)) := by
      rw [hP _ fun h => ha h.1]; exact hAB.image _ M.continuous.continuousOn
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image).1 h3
  have key := jan_sph (x := M x) (y := M y) (hc A ha hA) (hc B hb hB) hi (by rw [hPu, hP _ h0]; exact fun h => hx (M.injective.mem_set_image.1 h))
    (by rw [hPu, hP _ h0]; exact fun h => hy (M.injective.mem_set_image.1 h)) (by rw [hP _ ha]; exact (hcomp A x y fun h => hx (Or.inl h)).1 h1)
    (by rw [hP _ hb]; exact (hcomp B x y fun h => hx (Or.inr h)).1 h2)
  rw [hPu, hP _ h0] at key
  exact (hcomp _ x y hx).2 key

theorem south_out : north (-1) ∉ closure half := fun h => by
  have h1 := N9_4Fin.mem_shut.1 h
  norm_num at h1

variable {Z : BankPair} {X : Curve} {a : ℝ} {w z : Sph} {C : Chamber}

theorem tb_closed_sub (h : Ends Z X) (g : Good Z X a) : (Tb Z X a).closed ⊆ Z.closed :=
  union_subset_union (biUnion_subset_biUnion_left fun _ hC => tb_disk h g hC) (union_subset_union (tb_sub h g) (tb_sub h g))

/-- A good time at which the cut banks are banks in the half-plane. -/
structure Fine (Z : BankPair) (X : Curve) (a : ℝ) : Prop where
  good : Good Z X a
  ord : (Tb Z X a).ordered (X.part a 1)
  sub : (Tb Z X a).closed ⊆ closure half
  disk : ∀ C ∈ (Tb Z X a).disks, C.U ⊆ half

/-- **The glued banks are banks.** -/
theorem glue_ordered (h : Ends Z X) (hp : X.start = pole) (hg : ∀ ε > 0, ∃ a < ε, Fine Z X a) :
    Z.ordered X ∧ Z.closed ⊆ closure half ∧ Z.disks = gdisks Z X ∧ ∀ C ∈ Z.disks, C.U ⊆ half := by
  have hP := pre_glue h fun ε hε => (hg ε hε).imp fun a ha => ⟨ha.1, ha.2.good⟩
  have hd := disks_eq hP
  have hU : ∀ C ∈ Z.disks, C.U ⊆ half := fun C hC => by
    rw [hd] at hC
    obtain ⟨a, g, hC⟩ := hC
    obtain ⟨b, hb, f⟩ := hg a g.cut.1.1
    exact f.disk C (nest h g f.good hb.le hC)
  have hrim : Z.rim ⊆ closure half := by
    intro w hw
    by_cases hn : w = X.start
    · rw [hn, hp]; exact N17_2Chart.pole_mem
    obtain ⟨s, hs⟩ := of_rim hw
    obtain ⟨δ, hδ, h1⟩ := reach_pt h hs hn
    obtain ⟨b, hb, f⟩ := hg δ hδ
    exact f.sub (walk_closed s (h1 b f.good hb))
  have hcl : Z.closed ⊆ closure half := union_subset (iUnion₂_subset fun C hC => (hU C hC).trans subset_closure) hrim
  have hq : north (-1) ∉ closure half := south_out
  refine ⟨ordered_of hP (band_closed Z) ⟨⟨_, fun h => hq (hcl h)⟩, isPreconnected_of_forall (north (-1)) fun p hpZ => ?_⟩, hcl, hd, hU⟩
  suffices hqp : north (-1) ∈ connectedComponentIn Z.closedᶜ p from
    ⟨_, connectedComponentIn_subset _ _, hqp, mem_connectedComponentIn hpZ, isPreconnected_connectedComponentIn⟩
  have hp0 : p ≠ pole := fun e => hpZ (by rw [e, ← hp]; exact walk_closed .left (start_con h).1)
  obtain ⟨p', rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp0
  -- a large disc
  set R := ‖p'‖ + 1 with hR
  set K := pt '' closedBall (0:ℂ) R with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image OnePoint.continuous_coe
  have hKn : IsPreconnected K := ((convex_closedBall (0:ℂ) R).isPreconnected).image _ OnePoint.continuous_coe.continuousOn
  have pK : pt p' ∈ K := ⟨p', by rw [mem_closedBall_zero_iff]; linarith, rfl⟩
  have qK : north (-1) ∈ K := ⟨_, by rw [mem_closedBall_zero_iff]; simp; linarith [norm_nonneg p'], rfl⟩
  have h0K : X.run 0 ∉ K := by
    rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z (e.trans hp)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hKc.isClosed.isOpen_compl.preimage (N17_2Window.continuous_run X)) 0 h0K
  obtain ⟨a, ha, f⟩ := hg δ hδ
  have hearly : ∀ t ∈ Icc 0 a, X.run t ∉ K := fun t ht => hb (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt ha)
  have g := f.good
  have tr := g.tr h
  have hXs : ∀ w ∈ Z.rim, w ∈ X.trace := fun w hw => rim_trace hP hw
  have hlate : late (gdisks Z X) X a = (Tb Z X a).disks := (disks_eq (pre_trunc hP tr)).symm
  -- the far part of the band
  set A : Set Chamber := {C ∈ Z.disks | C.last X ≤ a} with hA
  set b : Side → ℝ := fun s => (Z s).firstTime {X.run a} with hb'
  set T : Set Sph := (Z .left).run '' Icc (b .left) 1 ∪ (Z .right).run '' Icc (b .right) 1 with hT
  have hTc : IsClosed T := (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed.union (isCompact_Icc.image (N17_2Window.continuous_run _)).isClosed
  have inT : ∀ {s w}, w ∈ (Z s).trace → b s ≤ (Z s).firstTime {w} → w ∈ T := fun {s w} hw h1 => by
    have h2 : w ∈ (Z s).run '' Icc (b s) 1 := ⟨_, ⟨h1, (fmem _ _).2⟩, first_run hw⟩
    cases s; exacts [Or.inl h2, Or.inr h2]
  have ofT : ∀ {w}, w ∈ T → ∃ s, w ∈ (Z s).trace ∧ X.firstTime {w} ≤ a ∧ (w ∈ (Tb Z X a s).trace → w = X.run a) := fun {w} hw => by
    obtain ⟨s, t, ht, rfl⟩ : ∃ s, w ∈ (Z s).run '' Icc (b s) 1 := hw.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    have ht' : t ∈ I := ⟨(fmem _ _).1.trans ht.1, ht.2⟩
    have e : (Z s).firstTime {(Z s).run t} = t := N15_1.firstTime_run (h.walk s).1 ht'
    refine ⟨s, run_mem _ ht', ?_, fun h1 => ?_⟩
    · have h2 := (back_iff hP tr (bz hP tr s) (run_mem _ ht')).1 (by rw [e]; exact ht.1)
      rwa [cut_first g.cut] at h2
    · have h2 := (tb_mem h g (run_mem _ ht')).1 h1
      rw [e] at h2
      have h3 : t = b s := le_antisymm h2 ht.1
      rw [h3]; exact first_run (g.mem s)
  have hfA : ∀ C ∈ A, frontier C.U ⊆ T := by
    rintro C ⟨hC, hl⟩ w hw
    have hCG : C ∈ gdisks Z X := hd ▸ hC
    obtain ⟨he', hl', hlt, -⟩ := (hP.tiled.1 C hCG).2
    have key : ∀ s, w ∈ (Z s).trace → (Z s).firstTime {C.leave} ≤ (Z s).firstTime {w} → w ∈ T := fun s h1 h2 => by
      refine inT h1 (le_trans ?_ h2)
      exact (back_iff hP tr (bz hP tr s) (contact_on s hC.2.1)).2 (by rw [cut_first g.cut]; exact hl)
    rcases front_cases hC hw with rfl | rfl | ⟨s, h1⟩
    · exact key .left hC.2.1.1 le_rfl
    · exact key .left hC.1.1 (hC.2.2.1 .left).2.2
    · obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (h.walk s).1 hC
      rw [e3] at h1
      obtain ⟨u, hu, rfl⟩ := h1
      have hu' : u ∈ I := ⟨hl.1.trans hu.1.le, hu.2.le.trans he.2⟩
      exact key s (run_mem _ hu') (by rw [← e1, N15_1.firstTime_run (h.walk s).1 hl, N15_1.firstTime_run (h.walk s).1 hu']; exact hu.1.le)
  have hFc := family_closed (Z := Z) (A := A) (fun C hC => hC.1) hTc hfA
  set F := (⋃ C ∈ A, C.U) ∪ T with hF
  have hun : Z.closed = (Tb Z X a).closed ∪ F := by
    refine Subset.antisymm ?_ (union_subset (tb_closed_sub h g) ?_)
    · rintro w (hw | hw)
      · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 hw
        rcases chamber_side hP tr (hd ▸ hC) with h1 | h1
        · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨C, ⟨hC, h1⟩, hwC⟩))
        · exact Or.inl (Or.inl (mem_iUnion₂.2 ⟨C, hlate ▸ ⟨hd ▸ hC, h1⟩, hwC⟩))
      · obtain ⟨s, hs⟩ := of_rim hw
        rcases le_total ((Z s).firstTime {w}) (b s) with h1 | h1
        · exact Or.inl (walk_closed s ((tb_mem h g hs).2 h1))
        · exact Or.inr (Or.inr (inT hs h1))
    · refine union_subset (iUnion₂_subset fun C hC w hw => Or.inl (mem_iUnion₂.2 ⟨C, hC.1, hw⟩)) fun w hw => ?_
      obtain ⟨s, hs, -⟩ := ofT hw
      exact walk_closed s hs
  have hdr : ∀ C ∈ Z.disks, Disjoint C.U Z.rim := by
    intro C hC
    refine disjoint_left.2 fun w hwC hw => ?_
    by_cases hn : w = X.start
    · have := hU C hC hwC
      rw [hn, hp] at this
      exact N17_2Comp.pole_not_mem_half this
    obtain ⟨s, hs⟩ := of_rim hw
    obtain ⟨δ', hδ', h1⟩ := reach_pt h hs hn
    obtain ⟨c, gc, hCc⟩ : C ∈ gdisks Z X := hd ▸ hC
    obtain ⟨c', hc', f'⟩ := hg _ (lt_min hδ' gc.cut.1.1)
    exact disjoint_left.1 (disk_rim f'.ord (nest h gc f'.good (hc'.trans_le (min_le_right _ _)).le hCc)) hwC
      (rim_of (h1 c' f'.good (hc'.trans_le (min_le_left _ _))))
  have hint : (Tb Z X a).closed ∩ F = {X.run a} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨walk_closed .left ((tb_mem h g (g.mem _)).2 le_rfl), Or.inr (inT (g.mem .left) le_rfl)⟩)
    rintro w ⟨h1, h2⟩
    have hTZ : ∀ {w}, w ∈ T → w ∈ Z.rim := fun hw => by obtain ⟨s, hs, -⟩ := ofT hw; exact rim_of hs
    rcases h1 with h1 | h1
    · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 h1
      have hC' : C ∈ late (gdisks Z X) X a := hlate ▸ hC
      exfalso
      rcases h2 with h2 | h2
      · obtain ⟨B, hB, hwB⟩ := mem_iUnion₂.1 h2
        have hBG : B ∈ gdisks Z X := hd ▸ hB.1
        refine disjoint_left.1 (hP.apart C hC'.1 B hBG fun e => ?_) hwC hwB
        have h3 := (hP.tiled.1 B hBG).2.2.2.1
        have h4 := hC'.2
        rw [e] at h4
        linarith [hB.2]
      · exact disjoint_left.1 (hdr C (tb_disk h g hC)) hwC (hTZ h2)
    · obtain ⟨s, hs⟩ := of_rim h1
      rcases h2 with h2 | h2
      · obtain ⟨B, hB, hwB⟩ := mem_iUnion₂.1 h2
        exact absurd (rim_of (tb_sub h g hs)) (disjoint_left.1 (hdr B hB.1) hwB)
      · obtain ⟨s', hs', h3, -⟩ := ofT h2
        have h4 := (tb_on h g hs).2.1
        exact first_inj (hXs w (rim_of hs')) (xz hP tr) ((le_antisymm h3 h4).trans (cut_first g.cut).symm)
  have hFK : ∀ w ∈ K, w ∉ F := by
    have hTK : ∀ w ∈ K, w ∉ T := fun w hw h1 => by
      obtain ⟨s, hs, h2, -⟩ := ofT h1
      exact hearly _ ⟨(fmem _ _).1, h2⟩ (by rw [first_run (hXs w (rim_of hs))]; exact hw)
    rintro w hw (h1 | h1)
    · obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.1 h1
      have h2 := N14_1.subset_of_frontier hKn (disk_open hC.1) (fun v hv h3 => hTK v hv (hfA C hC h3)) ⟨w, hw, hwC⟩ qK
      exact hq (subset_closure (hU C hC.1 h2))
    · exact hTK w hw h1
  have hTcon := f.ord.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hun]
  have hpZ' : pt p' ∉ (Tb Z X a).closed ∪ F := hun ▸ hpZ
  have hqZ' : north (-1) ∉ (Tb Z X a).closed ∪ F := hun ▸ fun h => hq (hcl h)
  refine jan_all (band_closed _) hFc (by rw [hint]; exact isPreconnected_singleton) hqZ' hpZ' hqZ' ?_ ?_
  · exact hTcon.isPreconnected.subset_connectedComponentIn (fun h => hpZ' (Or.inl h)) Subset.rfl fun h => hqZ' (Or.inl h)
  · exact hKn.subset_connectedComponentIn pK (fun w hw => hFK w hw) qK

end IGBlueprint.Lib.N57_2Fin
