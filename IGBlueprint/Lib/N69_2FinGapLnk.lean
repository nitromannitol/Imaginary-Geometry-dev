import IGBlueprint.Lib.N69_2FinGapDat

/-!
# Node 69.2, `GapStep`: the event and the property `GapAt`

`code_of_gap`: each disk between the walks has a code. **`draw_of`**: if `GapAt` holds for one lift `Ψ` of the slit chart, the data are in the event of `um_draw'`.
**`gap_of`**: if the data are in the event, `GapAt` holds for each lift.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N47_2Fin (gaps)
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)

attribute [-instance] IGBlueprint.curveTopology

variable {K : ℝ} {w : Word} {u : ℂ} {i : ℕ} {l : ℝ} {Ψ : SphereMap} {p : Word × ℝ} {Z : BankPair} {Y : Curve} {ν : Measure HField} {D : Chamber}

/-- **A disk between the walks has a code**, and all codes of its first point have this disk. -/
theorem code_of_gap (hO : frontierOrder (Z .left) (Z .right) Y) (hI : Into (Z .left) (Z .right)) (hG : GoodAt K p (Z .left) (Z .right) ν) (hD : D ∈ gaps Z) :
    ∃ n, Btw (Z .left) (Z .right) n ∧ (∃ c, Rel K p (Z .left) (Z .right) n c) ∧ ∀ c, Rel K p (Z .left) (Z .right) n c → c.cham = D := by
  have hD' := hD
  obtain ⟨⟨f₀, hf₀⟩, ⟨V, hV, hU⟩, -⟩ := hD'
  have hm := first_mem hf₀.1.1.1.2.1.1 hf₀.1.1.1.2.1.2.nonempty fun h1 => N17_2Comp.pole_not_mem_half ((N47_2Fin.gap_sub hD).1 h1)
  set j := sInf {i | pt (planeList i) ∈ D.U} with hj
  have hjV : planeList j ∈ V := by
    rw [hU] at hm; obtain ⟨w, hw, e⟩ := hm
    rw [← OnePoint.coe_injective e]; exact hw
  have hB : Btw (Z .left) (Z .right) j := ⟨V, hV, hjV⟩
  obtain ⟨i, hi, c, hc, z, hz, e⟩ := hG.ex hI j hB
  have h1 : ∀ m, planeList m ∈ c.f '' H → pt (planeList m) ∈ D.U := fun m ⟨w, hw, e1⟩ => by
    have e2 : c.f '' H = V := by
      obtain ⟨z', -, -, -, rfl⟩ := hV
      rw [hc.geom.comp hz, e, connectedComponentIn_eq hjV]
    rw [hU, ← e1]; exact ⟨_, e2 ▸ mem_image_of_mem _ hw, rfl⟩
  have h2 : i = j := le_antisymm hi (Nat.sInf_le (h1 i hc.base))
  subst h2
  exact ⟨_, hB, ⟨c, hc⟩, fun c' hc' => cham_eq hO hc' hD hm⟩

section Lnk

variable {g : HField}

/-- **The property for one lift gives the event.** -/
theorem draw_of (hu : u ∈ H) (hS : StemGood u (low K w u g) (stm K w u g) l) (hU : Unfold u (low K w u g) (stm K w u g) l Ψ)
    (hT : N47_2Fin.Wal.Tri (wlkV K (low K w u g) (cpyN (low K w u g) i) .left) (wlkV K (low K w u g) (cpyN (low K w u g) i) .right)
      (chdV (low K w u g) (cpyN (low K w u g) i) K))
    (hG : GapAt K (low K w u g) (cpyN (low K w u g) i) Ψ (fullLift K w u g)) : ∀ n Φ c, Cnd u n (datC K w u i g) Φ c → Draw (datC K w u i g) Φ c := by
  intro n Φ c h
  set a := low K w u g with ha
  set j := cpyN a i with hj
  have hgap : gapV a j ≠ 0 := gap_ne hS.slit.mid
  have hF := outF_strip hgap hU
  have mH : ∀ z ∈ H, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have mC : ∀ z ∈ H, pt z ∈ closure half := fun z hz => subset_closure (mH z hz)
  have mF : MapsTo (outF a j Ψ) half half := fun x hx => region_sub hU (hF.1.1.1.2.2.1.mapsTo hx)
  have hpt : ContinuousOn pt H := OnePoint.continuous_coe.continuousOn
  have hcov : ∀ z ∈ H, coverOut u (evC Φ (pt z)) = a.stem.hydroChart (Rm a j (pt z)) := by
    have h1 : EqOn (fun z => coverOut u (evC Φ (pt z))) (fun z => coverOut u (outF a j Ψ (pt z))) H := by
      refine zz_ext ((out_contH hu).comp ((evC_cont Φ).comp hpt mC) h.maps) ((out_contH hu).comp (hF.1.1.2.comp hpt mC) fun z hz => mF (mH z hz)) fun k => ?_
      have h2 := h.cov k
      unfold Tc at h2
      rw [ite_eq_left (h.maps _ (zz_mem k))] at h2
      show coverOut u (evC Φ (pt (zz k))) = coverOut u (outF a j Ψ (pt (zz k)))
      rw [h2]
      exact (cht_out hgap hU (mC _ (zz_mem k))).symm
    exact fun z hz => (h1 hz).trans (cht_out hgap hU (mC z hz))
  have hE : EqOn (evC Φ) (outF a j Ψ) (closure half) := lift_uni hu hS hU (evC_cont Φ) (by rintro _ ⟨z, hz, rfl⟩; exact h.maps z hz) hcov h.lap
  obtain ⟨hp, hcl⟩ := own_pre hT
  have hcht : ChtRel (wlkV K a j .left) (wlkV K a j .right) n c := h.cht
  have hs : ∀ s, (wlkV K a j s).Simple := by intro s; cases s; exacts [hT.sL, hT.sR]
  have hgp := N64_6Fin.cht_geom hcht
  have hC : c.cham ∈ gaps (wlkV K a j) := by rw [← N47_2Fin.disks_eq hp]; exact (N64_6Fin.cham_mem hs hgp).1
  have h3 := hG _ hC
  obtain ⟨-, t2, t3, t4, -⟩ := hp.tiled.1 _ hC
  have htr : ((outC K a j).between (c.sp pole) (c.sp (pt 0))).trace ⊆ closure half :=
    (N56_7Fin.between_sub (c := outC K a j) ⟨t2, t3, t4.le⟩).trans ((N47_2Fin.trace_closed hp).trans hcl)
  have m1 : c.sp pole ∈ closure half := hcl (N47_2Fin.trace_closed hp t2)
  have m2 : c.sp (pt 0) ∈ closure half := hcl (N47_2Fin.trace_closed hp t3)
  show (fullLift K w u g).between (evC Φ (c.sp pole)) (evC Φ (c.sp (pt 0))) = mapOn (evC Φ) (closure half) ((outC K a j).between (c.sp pole) (c.sp (pt 0)))
  rw [mapOn_eq htr, hE m1, hE m2, N67_1Fin.map_congr' ((evC_cont Φ).mono htr) (hE.mono htr)]
  exact h3

/-- **The event gives the property for each lift.** -/
theorem gap_of (hS : StemGood u (low K w u g) (stm K w u g) l) (hU : Unfold u (low K w u g) (stm K w u g) l Ψ)
    (hT : N47_2Fin.Wal.Tri (wlkV K (low K w u g) (cpyN (low K w u g) i) .left) (wlkV K (low K w u g) (cpyN (low K w u g) i) .right)
      (chdV (low K w u g) (cpyN (low K w u g) i) K))
    (hI : Into (wkC K w u i g).1 (wkC K w u i g).2) (hG : GoodAt K p (wkC K w u i g).1 (wkC K w u i g).2 ν)
    (h : ∀ n Φ c, Cnd u n (datC K w u i g) Φ c → Draw (datC K w u i g) Φ c) : GapAt K (low K w u g) (cpyN (low K w u g) i) Ψ (fullLift K w u g) := by
  intro D hD
  set a := low K w u g with ha
  set j := cpyN a i with hj
  have hgap : gapV a j ≠ 0 := gap_ne hS.slit.mid
  have hF := outF_strip hgap hU
  have hO : frontierOrder (wlkV K a j .left) (wlkV K a j .right) (outC K a j) := hT.order
  obtain ⟨n, -, ⟨c, hc⟩, hn⟩ := code_of_gap (Z := wlkV K a j) hO hI hG hD
  obtain rfl := hn c hc
  let Φ : C(Cp, Sph) := ⟨fun x => outF a j Ψ x.1, continuousOn_iff_continuous_domRestrict.1 hF.1.1.2⟩
  have hE : EqOn (evC Φ) (outF a j Ψ) (closure half) := fun x hx => evC_in Φ hx
  have mF : MapsTo (outF a j Ψ) half half := fun x hx => region_sub hU (hF.1.1.1.2.2.1.mapsTo hx)
  have mH : ∀ z ∈ H, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have mC : ∀ z ∈ H, pt z ∈ closure half := fun z hz => subset_closure (mH z hz)
  have h1 := h n Φ c ⟨fun k => by
      rw [hE (mC _ (zz_mem k))]
      unfold Tc
      rw [ite_eq_left (mF (mH _ (zz_mem k)))]
      exact cht_out hgap hU (mC _ (zz_mem k)), fun z hz => by rw [hE (mC z hz)]; exact mF (mH z hz), by
      obtain ⟨y, hy, e⟩ := outF_lap (i := j) hS hU
      exact ⟨y, hy, (hE hy).trans e⟩, (rel_iff.1 hc).1⟩
  obtain ⟨hp, hcl⟩ := own_pre hT
  obtain ⟨-, t2, t3, t4, -⟩ := hp.tiled.1 _ hD
  have htr : ((outC K a j).between (c.sp pole) (c.sp (pt 0))).trace ⊆ closure half :=
    (N56_7Fin.between_sub (c := outC K a j) ⟨t2, t3, t4.le⟩).trans ((N47_2Fin.trace_closed hp).trans hcl)
  have m1 : c.sp pole ∈ closure half := hcl (N47_2Fin.trace_closed hp t2)
  have m2 : c.sp (pt 0) ∈ closure half := hcl (N47_2Fin.trace_closed hp t3)
  have h2 : (fullLift K w u g).between (evC Φ (c.sp pole)) (evC Φ (c.sp (pt 0))) = mapOn (evC Φ) (closure half) ((outC K a j).between (c.sp pole) (c.sp (pt 0))) := h1
  rw [mapOn_eq htr, hE m1, hE m2, N67_1Fin.map_congr' ((evC_cont Φ).mono htr) (hE.mono htr)] at h2
  exact h2

end Lnk

end IGBlueprint.Lib.N69_2Fin
