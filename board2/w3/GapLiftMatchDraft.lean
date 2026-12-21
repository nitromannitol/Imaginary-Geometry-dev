import IGBlueprint.Lib.N5_3GapComparison
import IGBlueprint.Lib.N5_3RoundScale
import IGBlueprint.Lib.N5_3CellChart

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N3_2 N6_6Region N4_2 N5_3LiftBase N5_3LiftDivide N5_3LiftComposition N5_3LiftTransport N5_3LiftRoundBase
open QuantumZipper.CA (cayley cayleyInv)

theorem roundPocket_maps {c : Curve} {p : Pocket} (hp : p.ofChord c) :
    MapsTo (roundPocket p) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
    MapsTo (roundPocket p) (closure (ball (0 : ℂ) 1)) (closure (ball (0 : ℂ) 1)) := by
  have hm : MapsTo (roundPocket p) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro z hz
    rw [(roundPocket_facts hp).2.2 hz]
    exact QuantumZipper.CA.cayley_mem_ball ((N4_5J.pocket_facts hp).2.1 (QuantumZipper.CA.cayleyInv_mem_H hz))
  exact ⟨hm,hm.closure_of_continuousOn (by rw [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]; exact (roundPocket_facts hp).1)⟩

private theorem roundPocket_at_cayley {c : Curve} {p : Pocket} (hp : p.ofChord c) {z : ℂ} (hz : z ∈ H) :
    roundPocket p (cayley z) = cayley (localCoord p.chart z) := by
  rw [(roundPocket_facts hp).2.2 (QuantumZipper.CA.cayley_mem_ball hz)]
  simp [Function.comp_apply,QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz.le)]

private theorem roundScale_at_cayley {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ H) :
    roundScale a (cayley z) = cayley ((a : ℂ)*z) := by
  rw [(roundScale_facts ha).2.2.2.2.1 (QuantumZipper.CA.cayley_mem_ball hz)]
  simp [Function.comp_apply,QuantumZipper.CA.cayleyInv_cayley (QuantumZipper.CA.add_I_ne_zero_of_im_nonneg hz.le)]

/-- The calibrated derivative lifts of the two actual composite charts
agree exactly after the positive-scale identification of a matched gap. -/
theorem matched_gap_lift {c y : Curve} {side : Side}
    (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hm : SideThin side c) (hn : SideThin side.opp y)
    (hcy : Pasted c y side) (hyc : Pasted y c side.opp)
    {p q r v : Pocket} (hp : p.ofChord c) (hs : p.side = side)
    (hq : q.ofChord (p.branch y)) (hg : q.side = p.side.opp)
    (hr : r.ofChord y) (hrs : r.side = side.opp)
    (hv : v.ofChord (r.branch c)) (hvg : v.side = r.side.opp)
    (he : p.chart '' onSphere q.dom = r.chart '' onSphere v.dom) :
    ∃ a : ℝ, 0 < a ∧
      EqOn (nestedCoord p q) (fun z => nestedCoord r v ((a : ℂ)*z)) H ∧
      EqOn (nestedArg p q) (fun z => nestedArg r v ((a : ℂ)*z)) H := by
  obtain ⟨a,ha,hchart⟩ := matched_gap_chart hc hy hm hn hcy hyc hp hs hq hg hr hrs hv hvg he
  have hscaleH : MapsTo (fun z : ℂ => (a : ℂ)*z) H H := by
    intro z hz
    change 0 < ((a : ℂ)*z).im
    simpa [Complex.mul_im] using mul_pos ha hz
  have hCoord : EqOn (nestedCoord p q) (fun z => nestedCoord r v ((a : ℂ)*z)) H := by
    intro z hz
    have h := hchart (N1_1.pt_mem_cl hz.le)
    change p.chart (q.chart (pt z)) = r.chart (v.chart (pt ((a : ℂ)*z))) at h
    rw [←pocket_coord_pt hq hz,←pocket_coord_pt hv (hscaleH hz),
      ←pocket_coord_pt hp ((N4_5J.pocket_facts hq).2.1 hz),
      ←pocket_coord_pt hr ((N4_5J.pocket_facts hv).2.1 (hscaleH hz))] at h
    exact OnePoint.coe_injective h
  refine ⟨a,ha,hCoord,?_⟩
  let D := ball (0 : ℂ) 1
  let P := roundPocket p
  let Q := roundPocket q
  let R := roundPocket r
  let V := roundPocket v
  let S := roundScale a
  obtain ⟨hB,hB₀,hB₁,hBtrace,_⟩ := N6_6Branch.branch_geometry hp hcy.2.1 (hcy.2.2.2.1 p hp hs)
  obtain ⟨hG,hG₀,hG₁,hGtrace,_⟩ := N6_6Branch.branch_geometry hr hyc.2.1 (hyc.2.2.2.1 r hr hrs)
  obtain ⟨B,hBc,hBa,hBe,hBd⟩ := actual_round_pocket_lift hc hp
  obtain ⟨C,hCc,hCa,hCe,hCd⟩ := actual_round_pocket_lift ⟨hB,hB₀,hB₁,hBtrace⟩ hq
  obtain ⟨E,hEc,hEa,hEe,hEd⟩ := actual_round_pocket_lift hy hr
  obtain ⟨F,hFc,hFa,hFe,hFd⟩ := actual_round_pocket_lift ⟨hG,hG₀,hG₁,hGtrace⟩ hv
  obtain ⟨J,hJc,hJa,hJe,hJd⟩ := roundScale_lift ha
  have hEnd := matched_gap_end_lift hc hy hm hn hcy hyc hp hs hq hg hr hrs hv hvg he hBc hBa hBe hCe hEc hEa hEe hFe
  let L := fun z : ℂ × ℂ => E (V z.1,V z.2)+F z
  have hD : Convex ℝ D := convex_ball _ _
  have hDo : IsOpen D := isOpen_ball
  have hcl : closure D = closedBall (0 : ℂ) 1 := closure_ball _ (by norm_num)
  have hPc : ContinuousOn P (closure D) := hcl.symm ▸ (roundPocket_facts hp).1
  have hQc : ContinuousOn Q (closure D) := hcl.symm ▸ (roundPocket_facts hq).1
  have hRc : ContinuousOn R (closure D) := hcl.symm ▸ (roundPocket_facts hr).1
  have hVc : ContinuousOn V (closure D) := hcl.symm ▸ (roundPocket_facts hv).1
  have hSc : ContinuousOn S (closure D) := hcl.symm ▸ (roundScale_facts ha).1
  have hPi : InjOn P (closure D) := hcl.symm ▸ (roundPocket_facts hp).2.1
  have hQi : InjOn Q (closure D) := hcl.symm ▸ (roundPocket_facts hq).2.1
  have hRi : InjOn R (closure D) := hcl.symm ▸ (roundPocket_facts hr).2.1
  have hVi : InjOn V (closure D) := hcl.symm ▸ (roundPocket_facts hv).2.1
  have hSi : InjOn S (closure D) := hcl.symm ▸ (roundScale_facts ha).2.1
  obtain ⟨hPm,hPm'⟩ := roundPocket_maps hp
  obtain ⟨hQm,hQm'⟩ := roundPocket_maps hq
  obtain ⟨hRm,hRm'⟩ := roundPocket_maps hr
  obtain ⟨hVm,hVm'⟩ := roundPocket_maps hv
  obtain ⟨_,_,hSm,hSm',_,hS₀,hS₁⟩ := roundScale_facts ha
  have hSm'' : MapsTo S (closure D) (closure D) := hcl.symm ▸ hSm'
  have hPd := roundPocket_differentiable hp
  have hQd := roundPocket_differentiable hq
  have hRd := roundPocket_differentiable hr
  have hVd := roundPocket_differentiable hv
  have hSd := roundScale_differentiable ha
  have hx : (-1 : ℂ) ∈ closure D := by rw [hcl]; norm_num
  have hy' : (1 : ℂ) ∈ closure D := by rw [hcl]; norm_num
  have hxy : (-1 : ℂ) ≠ 1 := by norm_num
  have hLcont : ContinuousOn L (D ×ˢ D) :=
    (hEc.comp ((hVd.continuousOn.comp continuous_fst.continuousOn fun _ hz => hz.1).prodMk
      (hVd.continuousOn.comp continuous_snd.continuousOn fun _ hz => hz.2)) fun _ hz => ⟨hVm hz.1,hVm hz.2⟩).add hFc
  have hLarg := composite_dd_arg hDo hDo hVd hRd hVm (hVi.mono subset_closure) hFa hEa
  have hLlim := composite_dd_limit hD hDo hD hDo hVd hRd hVc hRc hVi hRi hVm hVm' hFc hEc hFa hEa hx hy' hxy
  have hLend := extendFrom_eq (show ((-1 : ℂ),1) ∈ closure (D ×ˢ D) from by rw [closure_prod_eq]; exact ⟨hx,hy'⟩) hLlim
  have hEq : EqOn (P ∘ Q) ((R ∘ V) ∘ S) D := by
    intro w hw
    have hz := QuantumZipper.CA.cayleyInv_mem_H hw
    have he' : cayley (cayleyInv w) = w := QuantumZipper.CA.cayley_cayleyInv (fun h => by simpa [h,D] using hw)
    rw [←he']
    change roundPocket p (roundPocket q (cayley (cayleyInv w))) =
      roundPocket r (roundPocket v (roundScale a (cayley (cayleyInv w))))
    rw [roundPocket_at_cayley hq hz,roundPocket_at_cayley hp ((N4_5J.pocket_facts hq).2.1 hz),
      roundScale_at_cayley ha hz,roundPocket_at_cayley hv (hscaleH hz),
      roundPocket_at_cayley hr ((N4_5J.pocket_facts hv).2.1 (hscaleH hz))]
    exact congrArg cayley (hCoord hz)
  have hEnd' : extendFrom (D ×ˢ D) B (Q (-1),Q 1)+extendFrom (D ×ˢ D) C (-1,1) =
      extendFrom (D ×ˢ D) L (S (-1),S 1)+extendFrom (D ×ˢ D) J (-1,1) := by
    rw [show S (-1) = -1 from hS₀,show S 1 = 1 from hS₁,hJe,add_zero,hLend]
    exact hEnd
  have hdiag := composed_derivative_lifts_eq hD hDo hD hDo hD hDo
    hQd hSd hPd (hRd.comp hVd hVm) hQc hSc hPc (hRc.comp hVc hVm')
    hQi hSi hPi (hRi.comp hVi hVm') hQm hSm hQm' hSm'' hEq
    hCc hJc hBc hLcont hCa hJa hBa hLarg hx hy' hxy hEnd'
  intro z hz
  have h := hdiag (cayley z) (QuantumZipper.CA.cayley_mem_ball hz)
  change B (roundPocket q (cayley z),roundPocket q (cayley z))+C (cayley z,cayley z) =
    (E (roundPocket v (roundScale a (cayley z)),roundPocket v (roundScale a (cayley z)))+
      F (roundScale a (cayley z),roundScale a (cayley z)))+J (cayley z,cayley z) at h
  rw [roundPocket_at_cayley hq hz, roundScale_at_cayley ha hz,
    roundPocket_at_cayley hv (hscaleH hz), hBd _ ((N4_5J.pocket_facts hq).2.1 hz),
    hCd _ hz, hEd _ ((N4_5J.pocket_facts hv).2.1 (hscaleH hz)),
    hFd _ (hscaleH hz),hJd _ hz] at h
  have he' := hCoord hz
  change localCoord p.chart (localCoord q.chart z) =
    localCoord r.chart (localCoord v.chart ((a : ℂ)*z)) at he'
  rw [he'] at h
  change p.arg (localCoord q.chart z)+q.arg z = r.arg (localCoord v.chart ((a : ℂ)*z))+v.arg ((a : ℂ)*z)
  linarith

end IGBlueprint.Lib.N5_3
