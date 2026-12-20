import IGBlueprint.Lib.N5_3PairCellGeometry

set_option autoImplicit false
noncomputable section
open Set Topology

namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N6_6Region

def pocketBankHeight (c : Curve) (p : Pocket) (t : ℝ) : ℝ :=
  heightOf (InverseOn p.chart (closure half) (c.run t))

/-- The normalized bank coordinate of a holder arc is strictly increasing
along the original directed holder clock. -/
theorem pocket_bank_height_mono {c : Curve} (hc : c.Simple) {p : Pocket} (hp : p.ofChord c) :
    StrictMonoOn (pocketBankHeight c p) (Icc p.first p.last) := by
  let K := InverseOn p.chart (closure half)
  have hK (t : ℝ) (ht : t ∈ Icc p.first p.last) :
      K (c.run t) ∈ sideShore p.side.opp ∧ p.chart (K (c.run t)) = c.run t := by
    rcases ht.1.eq_or_lt with he | hlt
    · subst t
      have h0 : K (c.run p.first) = pt 0 := by
        rw [←hp.2.2.2.2.1.1.2.1]
        exact N6_6Branch.inverse_at hp N6_6.pt_zero_mem_closure_half
      rw [h0]
      refine ⟨?_,hp.2.2.2.2.1.1.2.1⟩
      rw [←show realPt 0 = pt 0 from rfl]
      exact N14_1.zero_mem_closure_ray _
    rcases ht.2.eq_or_lt with he | hlt'
    · subst t
      have h1 : K (c.run p.last) = pole := by
        rw [←hp.2.2.2.2.1.1.2.2]
        exact N6_6Branch.inverse_at hp N4_5.pole_mem_closure_half
      rw [h1]
      exact ⟨N14_1.pole_mem_closure_ray _,hp.2.2.2.2.1.1.2.2⟩
    have hmem : c.run t ∈ (p.arc c).openTrace := by
      rw [Pocket.arc,N4_5B.openTrace_part hc hp.1 hp.2.1 hp.2.2.1]
      have hpos : 0 < p.last-p.first := sub_pos.mpr hp.2.1
      refine ⟨(t-p.first)/(p.last-p.first),⟨div_pos (sub_pos.mpr hlt) hpos,
        (div_lt_one hpos).2 (by linarith)⟩,?_⟩
      congr 1
      field_simp
      ring
    rw [←hp.2.2.2.2.2.2.2.1] at hmem
    obtain ⟨z,hz,he⟩ := hmem
    have hz' : z ∈ sideShore p.side.opp := subset_closure hz
    have h : K (p.chart z) = z := N6_6Branch.inverse_at hp (shore_subset _ hz')
    rw [←he,h]
    exact ⟨hz',rfl⟩
  have htc (t : ℝ) (ht : t ∈ Icc p.first p.last) : t ∈ unitInterval :=
    Icc_subset_Icc hp.1 hp.2.2.1 ht
  have hcontK : ContinuousOn (K ∘ c.run) (Icc p.first p.last) :=
    (N6_6Branch.inverse_continuous hp).comp (N17_2Window.continuous_run c).continuousOn
      (fun t ht => (run_mem hp hc (htc t ht)).2 ht)
  have hcont : ContinuousOn (pocketBankHeight c p) (Icc p.first p.last) :=
    height_cont.comp hcontK (fun t ht => shore_subset _ (hK t ht).1)
  have hinj : InjOn (pocketBankHeight c p) (Icc p.first p.last) := by
    intro u hu v hv he
    have h := shore_height_inj (hK u hu).1 (hK v hv).1 he
    apply hc (htc u hu) (htc v hv)
    rw [←(hK u hu).2,←(hK v hv).2,h]
  have h0 : K (c.run p.first) = pt 0 := by
    rw [←hp.2.2.2.2.1.1.2.1]
    exact N6_6Branch.inverse_at hp N6_6.pt_zero_mem_closure_half
  have h1 : K (c.run p.last) = pole := by
    rw [←hp.2.2.2.2.1.1.2.2]
    exact N6_6Branch.inverse_at hp N4_5.pole_mem_closure_half
  refine ContinuousOn.strictMonoOn_of_injOn_Icc hp.2.1.le ?_ hcont hinj
  change heightOf (K (c.run p.first)) ≤ heightOf (K (c.run p.last))
  rw [h0,h1,←show realPt 0 = pt 0 from rfl,height_real,height_infty]
  norm_num

end IGBlueprint.Lib.N5_3
