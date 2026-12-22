import IGBlueprint.Lib.N28_2P3FibField
import IGBlueprint.Lib.N28_2P3FibSeg
import IGBlueprint.Lib.N28_2P2Strands
import IGBlueprint.Lib.N27_5FinTipB
import IGBlueprint.Lib.N28_2P3Opn
import IGBlueprint.Lib.N1_1Join

/-!
# Node 28.2, piece P3, step 3: the reading in a fibre

`fibre_of_open`: given the past, almost surely the curve and the field of the interior test are the ones of a chord with
one force at the root (`Opening.tested`); the reading function reads this chord through the inlay
(`N28_2P1.landG_launch`); the segment of the chord is the one of the ray after the landing (`seg_through`,
`tail_through`), and its field is the field on the sheet in the chart `χ`, up to a constant (`field_const`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint.Lib.N24_3Fin (F)
open IGBlueprint.Lib.N27_1Fin (phys)
open IGBlueprint.Lib.N22_1Fin (Adm)
open IGBlueprint.Lib.N25_6Fin (tm)

/-- The image of the inner cap does not meet the inner edge of the second nest. -/
theorem off_edge {N N' : Nest} (hN : N.valid) (hN' : N'.valid) {G : ℂ → ℂ} {β : ℂ → ℝ} {w : Word}
    (hin : MapsTo G (closure (points N.inner.inside))
      (points N'.inner.inside ∪ Complex.ofReal '' Ioo N'.inner.l N'.inner.r)) :
    ∀ y ∈ closure (onSphere N.inner.inside), (launchOf w G β).embed y ∉ N'.inner.edge.trace := fun y hy hE => by
  obtain ⟨h1, h2⟩ := mem_closure_points hN.1 hy
  have h3 : (launchOf w G β).embed y = pt (G (value y)) := by
    conv_lhs => rw [← h1]
    rfl
  rw [h3] at hE
  rcases hin h2 with h4 | ⟨x, hx, h4⟩
  · have h5 : pt (G (value y)) ∈ frontier (onSphere N'.inner.inside) := by
      rw [N37_3.frontier_of_valid hN'.1]; exact Or.inl hE
    rw [(N37_3.isOpen_onSphere _).frontier_eq] at h5
    exact h5.2 ⟨_, h4, rfl⟩
  · rw [← h4] at hE
    rcases N4_1Chain.real_edge hN'.1 hE with h5 | h5
    · exact hx.1.ne' h5
    · exact hx.2.ne h5

/-- **One sample.** The curve and the field of the interior test are the ones of a chord which the reading function reads
through the inlay `G`: then the ray after the landing is read from the field on the sheet in the chart `χ`. -/
theorem reads_sample {U V O : Window} {p : Seed} {l : Sheet} {e a : PlaneRay} {T τ : ℝ} {s : Side} {o : Opening}
    {W : Set ℂ} {N N' : Nest} {G χ : ℂ → ℂ} {β α : ℂ → ℝ} {c : ℂ} (hp : p.good) (hl0 : l.z = 0) (hl : l.over O)
    (hOU : O ≤ U) (hg : e.geometricTo T) (hτ : τ ≤ T) (ho : o.a = e.lifted p.ρ τ) (hu : o.usable N') (hN : N.valid)
    (hW : W ⊆ Hp o) (hG : Inlay N W c G β) (hχ : EqOn (fun z => phys (e.trace τ) o (G z)) χ H)
    (hα : Lift H χ α) (hO : MapsTo χ H (points O))
    (hmap : MapsTo (phys (e.trace τ) o) (closure (points N'.outer.inside)) (points O ∩ points V))
    (hin : MapsTo G (closure (points N.inner.inside))
      (points N'.inner.inside ∪ Complex.ofReal '' Ioo N'.inner.l N'.inner.r))
    (hmid : MapsTo G (points N.middle.inside) (points N'.middle.inside)) {h : Fld U}
    (ha : a.absolute τ = e.absolute τ) (hA : Adm p V a) (hS : τ < a.exitTime V) {w : Curve × HField}
    (hs : w.1.Simple) (hc : halfChord w.1)
    (hL : landG p.q p.ρ s N ((launchOf (.one s 0 p.ρ) G β).localField N p.q w.2) =
      (launchOf (.one s 0 p.ρ) G β).segment N w.1)
    (hb : ∀ i : Side, BankVal N i ((launchOf (.one s 0 p.ρ) G β).localField N p.q w.2)
      ((Word.one s 0 p.ρ).heights p.q i.sign))
    (he : o.fromExit N' p τ (a, h) = (w.1.through N'.inner.edge.trace, restrictField N'.middle.inside w.2)) :
    ReadsIn p.q p.ρ s N G χ α (tail o a τ (a.exitTime V)) (l.field O p h) := by
  have hz : 0 < o.z.im := (N24_1Fin.geo_of_valid hu.1).z_pos
  have hN' := hu.2.1
  have hWH : W ⊆ H := hW.trans (Hp_sub o)
  set B := launchOf (.one s 0 p.ρ) G β with hB
  have hBv : B.valid N := hG.valid hN hWH (N4_6.ready_one s hp.2)
  have hoff : ∀ y ∈ closure (onSphere N.inner.inside), B.embed y ∉ N'.inner.edge.trace := off_edge hN hN' hin
  have hE : IsClosed N'.inner.edge.trace := (N37_3.isCompact_trace _).isClosed
  -- the ray
  have hga : a.geometricTo (a.exitTime V) := hA.2.1.1
  have htr : a.trace τ = e.trace τ := trace_of_past ha
  have hUa : a.U τ = e.U τ := by
    have h1 := congrArg (fun b : PlaneRay => b.U τ) ha
    have h2 : a.U (min τ τ) = e.U (min τ τ) := h1
    rwa [min_self] at h2
  obtain ⟨-, hlt, hedge, hclos⟩ := clock_of hga hS hz (o := o) (by rw [ho, hUa]; rfl) hN' hA.1.1
    (V := V) fun z hz' => by
      show F (a.trace τ) (o.f z) ∈ points V
      rw [htr]; exact (hmap hz').2
  obtain ⟨q, hq, hqu, hthr, hhit⟩ := tail_through hz hS (hga.2.2.2 τ hS.le).2.2.1 hlt hedge fun t ht => (hclos t ht).1
  set d := tail o a τ (a.exitTime V) with hd
  have he1 : d.through N'.inner.edge.trace = w.1.through N'.inner.edge.trace := hthr.trans (congrArg Prod.fst he)
  have hd0 : d.start = pt 0 := by
    have h1 : (d.part 0 (d.firstTime N'.inner.edge.trace)).start = (w.1.part 0 (w.1.firstTime N'.inner.edge.trace)).start :=
      congrArg Curve.start he1
    rw [N1_1J.part_start, N1_1J.part_start] at h1
    exact h1.trans hc.1
  have hdH : d.trace ⊆ closure half := by
    rw [hq, N4_1.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    rw [hqu]
    refine sinv_half hz (N27_1Fin.inward_tip_spec hga ?_).1
    have hb' : 0 ≤ a.exitTime V - τ := (sub_pos.2 hS).le
    rw [Real.coe_toNNReal _ (mul_nonneg hb' u.2.1)]
    nlinarith [u.2.2]
  -- the curves
  obtain ⟨y, hy, hyE⟩ := not_disjoint_iff.1 hhit
  have h1 := seg_through hN hBv hE hoff hd0 hdH (hits_edge hN hBv hd0 hdH hy fun ⟨x, hx, hxy⟩ => hoff x hx (hxy ▸ hyE))
  have h2 := seg_through hN hBv hE hoff hc.1 hc.2.2 (hits_edge hN hBv hc.1 hc.2.2 (y := pole)
    ⟨1, ⟨zero_le_one, le_rfl⟩, hc.2.1⟩ fun h => hBv.2.2.2.2.2.1 (image_mono (N4_1.closure_inner_subset hN) h))
  have hseg : B.segment N d = B.segment N w.1 := by rw [← h1, he1, h2]
  obtain ⟨g1, g2⟩ := seg_good hN hBv hs hc
  -- the fields
  have hM : points N.middle.inside ⊆ H := N4_1.inside_le_hWin hN.2.1
  obtain ⟨κ, hκ⟩ := field_const hg hτ hp ho hu hN hW hG hmid hχ hα hl hl0 hO hOU (fun z hz' =>
    hOU (hmap (subset_closure (N4_1.middle_subset_outer hN' hz'))).1) h
  have h3 : pullAdd N'.middle.inside (phys (e.trace τ) o) (tm p e τ o N') h = restrictField N'.middle.inside w.2 :=
    (Seat.read_eq (x' := (a, h)) ha hg hτ).symm.trans (congrArg Prod.snd he)
  have h4 : B.localField N p.q w.2 = shift (coordField N.middle.inside χ α (chi p.q) (l.field O p h)) κ := by
    rw [← hκ, h3]
    exact (N14_1.coordField_restrict_ambient (N4_1.inside_le_hWin hN'.2.1) (chi p.q) (hG.holo.mono hM)
      (hG.bij.injOn.mono hM) hmid (hG.lift.1.mono hM) w.2).symm
  show (B.segment N d).Simple ∧ (B.segment N d).finish ∈ N.inner.edge.trace ∧ ∃ κ : ℝ, _
  rw [hseg]
  refine ⟨g1, g2, κ, ?_, ?_⟩
  · intro i
    rw [← h4]; exact hb i
  · rw [← h4, hL]
    exact hseg.symm

/-- **Step 3 from the opening at a return.** -/
theorem fibre_of_open {k : ℝ} (hOpen : OpenGoal) : FibreGoal k := by
  intro U V O p l κ _ e T τ r s D N N' G χ β α hk hp hq hl0 hl hOU hDO hDV hg hτ hr hX hrec hN hN' hG hχ hα hcl hin hmid ht
  subst hq
  obtain ⟨hv, -, hw⟩ := hOpen p.ρ r s e τ hp.2 hr hX
  set o := opn p.ρ r s e τ with ho
  have hready := N4_6.ready_one s hp.2
  have hHb : H ⊆ Hb N.outer := subset_union_left
  have hu : o.usable N' := ⟨hv, hN', fun h => by
    obtain ⟨z, hz, he⟩ := hcl h
    exact (hχ z hz).1 he⟩
  have hW : seen D (e.trace τ) o ⊆ Hp o := fun z hz => hz.1
  have hmap : MapsTo (phys (e.trace τ) o) (closure (points N'.outer.inside)) (points O ∩ points V) := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hcl hz
    obtain ⟨-, h1, h2⟩ := hχ y hy
    rw [h1]; exact ⟨hDO h2, hDV h2⟩
  have hBv : (launchOf (.one s 0 p.ρ) G β).valid N := hG.valid hN (hW.trans (Hp_sub o)) hready
  have hm : o.model = N37_3.idLaunch (.one s 0 p.ρ) := by unfold Opening.model; rw [hw]; rfl
  have hA := N37_3.idLaunch_valid hN' hready
  have hexp := N4_1.experiment_aemeasurable hN' hA hp.1
  have hpr : IsProbabilityMeasure (paired p.q (.one s 0 p.ρ)) := N4_1.isProbabilityMeasure_paired hp.1 hready.1
  have hpr' : IsFiniteMeasure (paired p.q (N37_3.idLaunch (.one s 0 p.ρ)).word) := by
    show IsFiniteMeasure (paired p.q (.one s 0 p.ρ)); infer_instance
  -- the good chords
  have hgood : ∀ᵐ w ∂paired p.q (.one s 0 p.ρ), (w.1.Simple ∧ halfChord w.1) ∧
      landG p.q p.ρ s N ((launchOf (.one s 0 p.ρ) G β).localField N p.q w.2) =
        (launchOf (.one s 0 p.ρ) G β).segment N w.1 ∧
      ∀ i : Side, BankVal N i ((launchOf (.one s 0 p.ρ) G β).localField N p.q w.2)
        ((Word.one s 0 p.ρ).heights p.q i.sign) := by
    have h1 := N5_3Fin.legal_good ⟨hk.1, hk.2.le⟩ (N27_4Fin.one_legal (s := s) hp.2)
    rw [← N15_6.paired_fst hk.1 hready.1] at h1
    have h2 : ∀ᵐ w ∂paired p.q (.one s 0 p.ρ), N5_3Fin.Good w.1 := ae_of_ae_map measurable_fst.aemeasurable h1
    exact h2.and (N28_2P1.landG_launch hk hp.2 s hN hBv (hG.matches hN p.q p.ρ s))
  have h1 : ∀ᵐ u ∂(N37_3.idLaunch (.one s 0 p.ρ)).experiment N' p.q, ∃ w : Curve × HField,
      ((w.1.Simple ∧ halfChord w.1) ∧ landG p.q p.ρ s N ((launchOf (.one s 0 p.ρ) G β).localField N p.q w.2) =
        (launchOf (.one s 0 p.ρ) G β).segment N w.1 ∧
      ∀ i : Side, BankVal N i ((launchOf (.one s 0 p.ρ) G β).localField N p.q w.2)
        ((Word.one s 0 p.ρ).heights p.q i.sign)) ∧
      u = ((N37_3.idLaunch (.one s 0 p.ρ)).segment N' w.1, (N37_3.idLaunch (.one s 0 p.ρ)).localField N' p.q w.2) :=
    ae_map_ae hexp (hgood.mono fun w hw => ⟨w, hw, rfl⟩)
  have hF : AEMeasurable (o.fromExit (U := U) N' p τ) κ := by
    by_contra hn
    have h1 := ht.1.2
    simp only [Measure.map_of_not_aemeasurable_of_ne_zero hn (IsProbabilityMeasure.ne_zero κ)] at h1
    exact N27_1Fin.experiment_no_atom hp.1 hN' (by rw [hw]; exact hready) _ h1
  have h2 := ht.1.1
  rw [hm] at h2
  filter_upwards [ae_of_ae_map hF (h2.ae_le h1), hrec] with x ⟨w, ⟨⟨hs, hc⟩, hL, hb⟩, he⟩ ⟨hx1, hx2, hx3⟩
  rw [N37_3.segment_id hN' _ hc.1 hc.2.2, N37_3.localField_id] at he
  exact reads_sample hp hl0 hl hOU hg hτ rfl hu hN hW hG (fun z hz => (hχ z (hHb hz)).2.1) hα
    (fun z hz => hDO (hχ z (hHb hz)).2.2) hmap hin hmid hx1 hx2 hx3 hs hc hL hb he
  exact hN'

/-- **Step 3. The reading in a fibre.** -/
theorem fibre_goal {k : ℝ} : FibreGoal k := fibre_of_open open_goal

end IGBlueprint.Lib.N28_2P3
