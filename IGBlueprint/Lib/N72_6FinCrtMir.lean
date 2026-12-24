import IGBlueprint.Lib.N72_6FinJoi

/-!
# Node 72.6, `CritStep`: the reflection

`joins_image`: under the reflection the joining disk is the image of the joining disk (`joins_mirror` with the disk named). `prior_image`: the reflection keeps
the disks after it. `strip_image`: the traced points of a chart and of the reflected chart. No condition on `p.c`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem Whole)
open IGBlueprint.Lib.N60_4Fin (ft ft_mem)
open IGBlueprint.Lib.N72_3Fin (cj cj_pt flipB)

local notation "I" => unitInterval

variable {p : ConeProfile} {x : DiskPair}

/-- **The joining disk of the reflected pair is the image of the joining disk.** (ADAPTED COPY of `joins_mirror`, with the disk named.) -/
theorem joins_image {q : ConeProfile} {g : DiskField} (hw : Whole x.1) (h : shape p x (banks p x))
    (hT : collisionTime q (reverseDriver p x.1, g) = collisionTime p x) (hl : q.lift (reverseDriver p x.1, g) = (p.lift x).map mirror)
    (hB : ∀ s, banks q (reverseDriver p x.1, g) s = (banks p x s.opp).map mirror) {D : Chamber} (hD : joinsAt q (reverseDriver p x.1, g) D) :
    ∃ C, joinsAt p x C ∧ C.image mirror = D := by
  have hB' : banks q (reverseDriver p x.1, g) = flipB (banks p x) := funext hB
  obtain ⟨-, -, -, h3⟩ := lift_facts h
  obtain ⟨hD1, t', ht', et⟩ := hD
  have hord := h.2.2.1.1
  have hd := (N72_3Fin.flip_ordered hord fun C hC hp => N17_2Comp.pole_not_mem_half (h.2.2.1.2.2.2 C hC hp)).2.2.1
  rw [hB', hd] at hD1
  obtain ⟨C, hC, rfl⟩ := hD1
  refine ⟨C, ?_, rfl⟩
  obtain ⟨τ, hτ⟩ := N47_2Fin.exists_seen (c := p.lift x) (Φ := mirror) N3_2.continuous_mirror.continuousOn N72_3Fin.M_inj.injOn
  rw [hl] at ht' et
  have h4 := (hord.2.2.2.2.2.1.1 C hC).2
  have e1 : (C.image mirror).first ((p.lift x).map mirror) = τ (C.first (p.lift x)) := hτ.first h4.1
  have e2 : (C.image mirror).last ((p.lift x).map mirror) = τ (C.last (p.lift x)) := hτ.first h4.2.1
  have ht2 : t' ∈ Ioo (τ (C.first (p.lift x))) (τ (C.last (p.lift x))) := by rw [← e1, ← e2]; exact ht'
  have hle : C.first (p.lift x) ≤ C.last (p.lift x) := by
    by_contra hn
    exact absurd (ht2.1.trans ht2.2) (not_lt.2 (hτ.mono.monotoneOn (ft_mem _ _) (ft_mem _ _) (not_le.1 hn).le))
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hle hτ.cont.continuousOn ⟨ht2.1.le, ht2.2.le⟩
  have htI : t ∈ I := ⟨(ft_mem _ _).1.trans ht.1, ht.2.trans (ft_mem _ _).2⟩
  refine ⟨hC, t, ⟨ht.1.lt_of_ne fun e => ht2.1.ne (by rw [e]), ht.2.lt_of_ne fun e => ht2.2.ne (by rw [e])⟩, ?_⟩
  have hsub : Icc 0 t ⊆ I := Icc_subset_Icc le_rfl htI.2
  have e3 : ((p.lift x).map mirror).part 0 (τ t) = ((p.lift x).part 0 t).map mirror := by
    have e := N47_2Fin.part_of (d := (p.lift x).map mirror) (σ := τ) htI.1 hτ.cont.continuousOn (hτ.mono.monotoneOn.mono hsub) fun u hu => hτ.run u (hsub hu)
    rw [hτ.zero] at e
    rw [e, N60_4Fin.part_map le_rfl htI.1 htI.2 N3_2.continuous_mirror.continuousOn]
  have hsubt : ((p.lift x).part 0 t).trace ⊆ (p.lift x).trace := by
    rw [N15_1.trace_part _ le_rfl htI.1 htI.2]; exact image_mono hsub
  have e4 : (((p.lift x).part 0 t).map coneProjection).map cj = (x.1.arc (collisionTime p x)).map cj := by
    rw [N60_4Fin.map_comp (h3.mono hsubt) cj.continuous.continuousOn]
    rw [show (cj ∘ coneProjection : SphereMap) = coneProjection ∘ mirror from funext fun z => (cone_mir z).symm]
    have hc2 : ContinuousOn coneProjection (mirror '' ((p.lift x).part 0 t).trace) := by
      rintro _ ⟨z, hz, rfl⟩
      have k0 : ContinuousWithinAt coneProjection ((p.lift x).part 0 t).trace (mirror (mirror z)) := by rw [N72_3Fin.M_M]; exact (h3.mono hsubt) z hz
      have k1 : ContinuousWithinAt (coneProjection ∘ mirror) (mirror '' ((p.lift x).part 0 t).trace) (mirror z) :=
        k0.comp N3_2.continuous_mirror.continuousWithinAt (by rintro _ ⟨w, hw', rfl⟩; rw [N72_3Fin.M_M]; exact hw')
      replace k1 := cj.continuous.continuousAt.comp_continuousWithinAt k1
      refine k1.congr (fun w _ => ?_) ?_ <;> (show _ = cj (coneProjection (mirror _)); rw [← cone_mir, N72_3Fin.M_M])
    rw [← N60_4Fin.map_comp N3_2.continuous_mirror.continuousOn hc2, ← e3, et, hT, arc_mir hw]
  have e5 := congrArg (fun B : Curve => B.map cj) e4
  have hcc : ∀ B : Curve, (B.map cj).map cj = B := fun B => by
    rw [N60_4Fin.map_comp cj.continuous.continuousOn cj.continuous.continuousOn]
    exact N60_4Fin.map_self fun z _ => N72_3Fin.cj_cj z
  simpa only [hcc] using e5

/-- **The reflection keeps the disks and their order.** -/
theorem prior_image (h : shape p x (banks p x)) {B C : Chamber} (hB : B ∈ (banks p x).disks) (hC : C ∈ (banks p x).disks) (hpr : B.prior C (p.lift x)) :
    C.image mirror ∈ (flipB (banks p x)).disks ∧ (B.image mirror).prior (C.image mirror) ((p.lift x).map mirror) := by
  have hord := h.2.2.1.1
  have hd := (N72_3Fin.flip_ordered hord fun C hC hp => N17_2Comp.pole_not_mem_half (h.2.2.1.2.2.2 C hC hp)).2.2.1
  obtain ⟨τ, hτ⟩ := N47_2Fin.exists_seen (c := p.lift x) (Φ := mirror) N3_2.continuous_mirror.continuousOn N72_3Fin.M_inj.injOn
  refine ⟨by rw [hd]; exact ⟨C, hC, rfl⟩, ?_⟩
  have h1 := (hord.2.2.2.2.2.1.1 B hB).2
  have h2 := (hord.2.2.2.2.2.1.1 C hC).2
  have e1 : (B.image mirror).last ((p.lift x).map mirror) = τ (B.last (p.lift x)) := hτ.first h1.2.1
  have e2 : (C.image mirror).first ((p.lift x).map mirror) = τ (C.first (p.lift x)) := hτ.first h2.1
  show (B.image mirror).last _ ≤ (C.image mirror).first _
  rw [e1, e2]
  exact hτ.mono.monotoneOn (ft_mem _ _) (ft_mem _ _) hpr

theorem cj_circle {z : Sph} (h : z ∈ frontier disc) : cj z ∈ frontier disc := by
  have hs : ∀ z ∈ disc, cj z ∈ disc := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨star w, mem_ball_zero_iff.2 ?_, (cj_pt w).symm⟩
    rw [norm_star]; exact mem_ball_zero_iff.1 hw
  have hi : cj '' disc = disc := Subset.antisymm (image_subset_iff.2 hs) fun z hz => ⟨cj z, hs z hz, N72_3Fin.cj_cj z⟩
  rw [← hi, ← cj.image_frontier]; exact mem_image_of_mem _ h

/-- **The traced points of the reflected chart.** -/
theorem strip_image {U : Region} (hU : pole ∉ U) {f : SphereMap} {a b : Sph} (hf : StripChart f U a b)
    (h : ∀ g : SphereMap, StripChart g (mirror '' U) (mirror a) (mirror b) → interior {y : ℝ | coneProjection (g (realPt y)) ∈ frontier disc} = ∅) :
    interior {y : ℝ | coneProjection (f (realPt y)) ∈ frontier disc} = ∅ := by
  have h1 := h _ (N72_3Fin.strip_M hU hf)
  by_contra hne
  refine hne (eq_empty_iff_forall_notMem.2 fun y hy => ?_)
  have h2 : -y ∈ interior {y : ℝ | coneProjection ((mirror ∘ f ∘ mirror) (realPt y)) ∈ frontier disc} := by
    refine interior_maximal (t := (fun t : ℝ => -t) ⁻¹' interior {y : ℝ | coneProjection (f (realPt y)) ∈ frontier disc}) (fun t ht => ?_)
      (isOpen_interior.preimage continuous_neg) (by rw [mem_preimage, neg_neg]; exact hy)
    show coneProjection (mirror (f (mirror (realPt t)))) ∈ frontier disc
    rw [cone_mir, N5_4.mirror_realPt]
    exact cj_circle (show -t ∈ {y : ℝ | coneProjection (f (realPt y)) ∈ frontier disc} from interior_subset ht)
  rw [h1] at h2; exact h2

end IGBlueprint.Lib.N72_6Fin
