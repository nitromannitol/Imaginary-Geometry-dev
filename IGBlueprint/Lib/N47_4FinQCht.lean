import IGBlueprint.Lib.N47_4FinQMap
import IGBlueprint.Lib.N47_4FinQCon
import IGBlueprint.Lib.N47_4FinIns
import IGBlueprint.Lib.N64_6FinDsk
import IGBlueprint.Lib.N60_4FinMod

/-!
# Node 47.4: `ChartStep`

The chart `f ∘ diskToHalf u` embeds the closed disc in the sphere. It may take the value infinity; a Möbius map `S` which moves an outer point to
infinity makes it finite, so it carries charts to charts, and `pre_mapS` applies.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Pre pre_of_ordered disks_eq ordered_of disk_closed trace_closed exists_seen strip_after)

variable {u : ℂ} {f g : SphereMap} {U V : Region} {a b x y : Sph}

theorem dth_half (hu : u ∈ H) {z : ℂ} (hz : z ∈ IGBlueprint.D) : diskToHalf u (pt z) ∈ half := by
  obtain ⟨h1, h2⟩ := N36_2Fin.toHalf_mem hu hz
  rw [h1]; exact ⟨_, h2, rfl⟩

theorem dth_disc (hu : u ∈ H) : MapsTo (diskToHalf u) (closure disc) (closure half) := fun q hq => by
  rw [← N47_2Fin.image_dth hu]; exact mem_image_of_mem _ hq

/-- **The chart of a domain after the round chart carries charts inside the disc to charts.** -/
theorem strip_chart (hu : u ∈ H) (hf : StripChart f U a b) (hg : StripChart g V x y) (hV : V ⊆ disc) :
    StripChart ((f ∘ diskToHalf u) ∘ g) ((f ∘ diskToHalf u) '' V) ((f ∘ diskToHalf u) x) ((f ∘ diskToHalf u) y) := by
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 (closure_ne hu hf)
  obtain ⟨S, S', -, -, h1, h2, hS, hS', hSp⟩ := N64_5Fin.to_pole p
  have hSf := hS.strip hf
  have hcU := N38_1Fin.frontier_strip hf
  have hfin : ∀ q ∈ closure half, (S ∘ f) q ≠ pole := fun q hq e => hp (by
    rw [hcU.2.1, show p = f q from hS.inj (hSp.trans e.symm)]
    exact mem_image_of_mem f hq)
  have hVc : closure V ⊆ closure disc := closure_mono hV
  have hO : IsOpen IGBlueprint.D := isOpen_ball
  have h3 : StripChart (((S ∘ f) ∘ diskToHalf u) ∘ g) (((S ∘ f) ∘ diskToHalf u) '' V) (((S ∘ f) ∘ diskToHalf u) x) (((S ∘ f) ∘ diskToHalf u) y) := by
    refine strip_after hg (fun h => ?_) ?_ ?_ (fun z hz => ?_)
    · obtain ⟨z, -, e⟩ := hV h; exact OnePoint.coe_ne_infty _ e
    · exact hSf.1.1.2.comp (N59_2Fin.continuous_diskToHalf u hu).continuousOn ((dth_disc hu).mono_left hVc)
    · exact hSf.2.comp ((N47_2Fin.injOn_dth hu).mono hVc) ((dth_disc hu).mono_left hVc)
    · obtain ⟨z', hzD, e⟩ := hV hz
      obtain rfl : z' = z := OnePoint.coe_injective e
      have h4 := dth_half hu hzD
      refine ⟨hfin _ (subset_closure h4), ?_⟩
      have h5 : diskToHalf u (pt z') = pt (localCoord (diskToHalf u) z') := (N36_2Fin.toHalf_mem hu hzD).1.trans (by
        rw [N33_1Fin.localCoord_diskToHalf hzD])
      have p1 : z' ∈ points dWin := by rw [N33_1Fin.points_dWin]; exact hzD
      have p2 : points dWin ∈ 𝓝 z' := by rw [N33_1Fin.points_dWin]; exact hO.mem_nhds hzD
      have h6 : DifferentiableAt ℂ (localCoord (diskToHalf u)) z' := ((N51_1Fin.dh_conf hu).1 z' p1).differentiableAt p2
      rw [h5] at h4
      have h7 := hSf.1.1.1.2.2.2.2 _ h4 (hfin _ (subset_closure h4))
      refine (h7.comp z' h6).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hzD] with w hw
      show value ((S ∘ f) (diskToHalf u (pt w))) = value ((S ∘ f) (pt (localCoord (diskToHalf u) w)))
      rw [(N36_2Fin.toHalf_mem hu hw).1, N33_1Fin.localCoord_diskToHalf hw]
  have h4 := hS'.strip h3
  have e : ∀ q, S' (((S ∘ f) ∘ diskToHalf u) q) = (f ∘ diskToHalf u) q := fun q => h1 _
  have e1 : S' ∘ (((S ∘ f) ∘ diskToHalf u) ∘ g) = (f ∘ diskToHalf u) ∘ g := funext fun q => e _
  rw [e1, e, e, image_image] at h4
  simp only [e] at h4
  exact h4

theorem dth_bij (hu : u ∈ H) : Function.Bijective (diskToHalf u) :=
  ⟨N36_2Fin.inj_toHalf hu, fun q => by
    obtain ⟨v, hv⟩ := out_surj hu (exchange q)
    exact ⟨v, by rw [← N3_2.exchange_exchange (diskToHalf u v)]; show exchange (toOut u v) = q; rw [hv, N3_2.exchange_exchange]⟩⟩

/-- **A band in another domain.** -/
theorem chartStep : ChartStep := by
  intro K Z X u U a b f hK hu hZ hf F
  have hpre := pre_of_ordered hZ.1
  obtain ⟨hord, -, hsub, hfull⟩ := hZ
  obtain ⟨hc, hn⟩ := N60_4Fin.closed_facts hord
  have hd := N59_2Fin.continuous_diskToHalf u hu
  have hFc : ContinuousOn F (closure disc) := hf.1.1.2.comp hd.continuousOn (dth_disc hu)
  have hFi : InjOn F (closure disc) := hf.2.comp (N47_2Fin.injOn_dth hu) (dth_disc hu)
  have hemb : EmbS F Z Z.disks := by
    refine ⟨hFc.mono hsub, hFi.mono hsub, fun C hC g x y hg => ?_⟩
    exact strip_chart hu hf hg (N60_4Fin.open_disc hg.1.1.1.2.1.1 (subset_closure.trans ((disk_closed hC).trans hsub)))
  have hpm := pre_mapS hpre hemb
  have hcm := closed_mapS hpre hemb
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 (closure_ne hu hf)
  have h1 : IsClosed (diskToHalf u '' Z.closed) := (hc.isCompact.image hd).isClosed
  have h2 : IsPreconnected (F '' Z.closed)ᶜ := by
    show IsPreconnected ((f ∘ diskToHalf u) '' Z.closed)ᶜ
    rw [image_comp]
    refine image_conn' hf hp h1 (by rintro _ ⟨q, hq, rfl⟩; exact dth_disc hu (hsub hq)) ?_
    rw [← image_compl_eq (dth_bij hu)]
    exact hn.isPreconnected.image _ hd.continuousOn
  have h3 : p ∈ (F '' Z.closed)ᶜ := by
    rintro ⟨q, hq, rfl⟩
    refine hp ?_
    rw [(N38_1Fin.frontier_strip hf).2.1]
    exact ⟨_, dth_disc hu (hsub hq), rfl⟩
  refine ⟨ordered_of hpm ?_ ?_, ?_, disks_eq hpm⟩
  · rw [hcm]; exact (hc.isCompact.image_of_continuousOn hemb.cont).isClosed
  · rw [hcm]; exact ⟨⟨p, h3⟩, h2⟩
  · have hXc : X.trace ⊆ Z.closed := trace_closed hpre
    obtain ⟨σ, hσ⟩ := exists_seen (hemb.cont.mono hXc) (hemb.inj.mono hXc)
    rw [hcm, hσ.trace, hfull hK]

end IGBlueprint.Lib.N47_4Fin
