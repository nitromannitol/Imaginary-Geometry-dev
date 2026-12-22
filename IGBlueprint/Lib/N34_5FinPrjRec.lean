import IGBlueprint.Lib.N34_5FinPrjGau
import IGBlueprint.Lib.N34_5FinPrjGeo
import IGBlueprint.Lib.N34_5FinSam
import IGBlueprint.Lib.N32_3FinWs
import IGBlueprint.Lib.N32_3FinKe
import IGBlueprint.Lib.N28_4FinNode
import IGBlueprint.S27Common
import IGBlueprint.S28Returns

/-!
# Node 34.5: the disk of a mark is read from the walls and from the past

`meas_winW`, `meas_winA`: the window of a chart and the complement of its closure are measurable functions of the domain.
`prep`: the hypotheses of `proj_seen` at a mark. `pst_win`: the disk is read from the past curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_5FinPrj

open IGBlueprint IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr sideStep kernelStep recd gfld std_plaw good_ae)
open N2_3

section Win

variable {A : Type} [MeasurableSpace A]

theorem meas_of_sub {f : A → Window} (h : ∀ K : Set ℂ, IsCompact K → MeasurableSet {a | K ⊆ points (f a)}) : Measurable f := by
  refine measurable_generateFrom ?_
  rintro _ ⟨G, hG, rfl⟩
  have e : f ⁻¹' {V : Window | (G \ points V).Nonempty} = (⋂ n, {a | kSet (sn ⟨G, hG⟩ n) ⊆ points (f a)})ᶜ := by
    ext a
    simp only [mem_preimage, mem_compl_iff, mem_iInter, mem_ofPred_eq]
    rw [← not_iff_not, not_not, not_nonempty_iff_eq_empty, sdiff_eq_empty]
    refine ⟨fun h n => (kSet_sn_subset ⟨G, hG⟩ n).trans h, fun h z hz => ?_⟩
    obtain ⟨n, hn⟩ := exists_sn (V := ⟨G, hG⟩) (C := {z}) isCompact_singleton (singleton_subset_iff.2 hz)
    exact h n (oSet_subset_kSet _ (hn rfl))
  rw [e]
  exact (MeasurableSet.iInter fun n => h _ (isCompact_kSet _)).compl

/-- The window of the chart at `z` with the domain `V`. -/
def winW (z : ℂ) (V : Window) : Window := win ((fun x => x + z) '' (Complex.exp '' points V))

def winA (V : Window) : Window := win (closure (points V))ᶜ

theorem meas_winW (z : ℂ) : Measurable (winW z) := by
  have ho : ∀ {G : Set ℂ}, IsOpen G → IsOpen ((fun x => x + z) '' (Complex.exp '' G)) := fun hG =>
    (Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _ hG)
  refine meas_of_sub fun K hK => ?_
  have e : {V : Window | K ⊆ points (winW z V)} =
      ⋃ s : Finset ℕ, {V : Window | K ⊆ (fun x => x + z) '' (Complex.exp '' oSet s) ∧ kSet s ⊆ points V} := by
    ext V
    rw [mem_iUnion]
    have h0 : points (winW z V) = (fun x => x + z) '' (Complex.exp '' points V) := (ho V.isOpen).interior_eq
    constructor
    · intro h
      obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => (fun x => x + z) '' (Complex.exp '' oSet (sn V n)))
        (fun n => ho (isOpen_oSet _)) (by
          rintro _ hp
          obtain ⟨_, ⟨p, hpV, rfl⟩, rfl⟩ := h0 ▸ h hp
          obtain ⟨n, hn⟩ := exists_sn (V := V) (C := {p}) isCompact_singleton (singleton_subset_iff.2 hpV)
          exact mem_iUnion.2 ⟨n, _, ⟨p, hn rfl, rfl⟩, rfl⟩)
        (Monotone.directed_le fun a b hab => image_mono (image_mono (oSet_mono (sn_mono V hab))))
      exact ⟨_, hn, kSet_sn_subset V n⟩
    · rintro ⟨s, h1, h2⟩
      show K ⊆ points (winW z V)
      rw [h0]
      exact h1.trans (image_mono (image_mono ((oSet_subset_kSet s).trans h2)))
  rw [e]
  refine MeasurableSet.iUnion fun s => ?_
  have : {V : Window | K ⊆ (fun x => x + z) '' (Complex.exp '' oSet s) ∧ kSet s ⊆ points V} =
    {_V : Window | K ⊆ (fun x => x + z) '' (Complex.exp '' oSet s)} ∩ {V : Window | kSet s ⊆ points V} := rfl
  rw [this]
  exact (MeasurableSet.const _).inter (measurableSet_subset_window (isCompact_kSet s))

theorem meas_winA : Measurable winA := by
  refine measurable_generateFrom ?_
  rintro _ ⟨G, hG, rfl⟩
  have e : winA ⁻¹' {V : Window | (G \ points V).Nonempty} =
      ⋃ s : Finset ℕ, {V : Window | (G ∩ oSet s).Nonempty ∧ kSet s ⊆ points V} := by
    ext V
    rw [mem_iUnion]
    have h0 : points (winA V) = (closure (points V))ᶜ := isClosed_closure.isOpen_compl.interior_eq
    show (G \ points (winA V)).Nonempty ↔ _
    rw [h0, sdiff_compl]
    constructor
    · rintro ⟨x, hx, hxc⟩
      obtain ⟨p, hp, hpV⟩ := mem_closure_iff.1 hxc G hG hx
      obtain ⟨n, hn⟩ := exists_sn (V := V) (C := {p}) isCompact_singleton (singleton_subset_iff.2 hpV)
      exact ⟨_, ⟨p, hp, hn rfl⟩, kSet_sn_subset V n⟩
    · rintro ⟨s, ⟨p, hp, hps⟩, h2⟩
      exact ⟨p, hp, subset_closure (h2 (oSet_subset_kSet s hps))⟩
  rw [e]
  refine MeasurableSet.iUnion fun s => ?_
  have : {V : Window | (G ∩ oSet s).Nonempty ∧ kSet s ⊆ points V} =
    {_V : Window | (G ∩ oSet s).Nonempty} ∩ {V : Window | kSet s ⊆ points V} := rfl
  rw [this]
  exact (MeasurableSet.const _).inter (measurableSet_subset_window (isCompact_kSet s))

end Win

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

theorem act_ae (B : Base k u q L R) (j : ℕ) :
    ∀ᵐ h ∂plaw (sd k), h ∈ act k u q j ↔ u ∈ points ((ctr k h).openSide (q j) .right) :=
  B.geo.mono fun _ G => G.prj_act B.sites j

theorem lawAt_eq (B : Base k u q L R) (j : ℕ) :
    lawAt k u q j = (plaw (sd k)).restrict {h | u ∈ points ((ctr k h).openSide (q j) .right)} :=
  Measure.restrict_congr_set ((act_ae B j).mono fun _ h => propext h)

theorem prob (B : Base k u q L R) : IsProbabilityMeasure (plaw (sd k)) := isProb_plaw (good B.flow)

/-- The disk at a mark. -/
def dsk (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (j : ℕ) (h : PlaneField) : Window := (len k u q L R j h).window (q j)

/-- **The disk is read from the walls**, and the hypotheses of the projection test hold. -/
theorem prep (B : Base k u q L R) (hE : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j : ℕ) :
    ∃ (α β : Walls → Window) (M : PlaneField → PlaneField) (O : PlaneField → Window), Measurable α ∧ Measurable β ∧
      Hyp (plaw (sd k)) (wal L R j) (sec k L j) M O (fun h => α (wal L R j h)) (fun h => β (wal L R j h)) (act k u q j) ∧
      ∀ᵐ h ∂plaw (sd k), h ∈ act k u q j → β (wal L R j h) = dsk k u q L R j h ∧
        α (wal L R j h) = winA (dsk k u q L R j h) := by
  have hk := B.flow
  have hP := prob B
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hl := (B.left j).2
  have hr := (B.right j).2
  obtain ⟨M, hM, hh⟩ := N32_3Fin.ker_two hk hF hl hr kernelStep
  have hH : AEMeasurable (sec k L j) (plaw (sd k)) := (kernelStep hk hF (q j) (L j) (R j) hl hr).1
  have hZ : AEMeasurable (wal L R j) (plaw (sd k)) := ((B.walls j).1 .right).1
  -- the event is known from the walls
  obtain ⟨C, hC, hCe⟩ : ∃ C : Set Walls, MeasurableSet C ∧ ∀ᵐ h ∂plaw (sd k), h ∈ act k u q j ↔ wal L R j h ∈ C := by
    obtain ⟨-, g, hg, hge⟩ := (B.walls j).1 .right
    refine ⟨g ⁻¹' {V : Window | {u} ⊆ points V}, hg (measurableSet_subset_window isCompact_singleton), ?_⟩
    filter_upwards [hge, act_ae B j] with h h1 h2
    rw [h2, mem_preimage, mem_ofPred_eq, singleton_subset_iff]
    exact iff_of_eq (congrArg (fun V : Window => u ∈ points V) h1.symm)
  have hkn : Known (plaw (sd k)) (readSigma (plaw (sd k)) (wal L R j)) (act k u q j) := N30_4FinFld.known_of hZ hC hCe
  -- the domain of the chart
  obtain ⟨-, f, hf, hfe⟩ := (B.cells j u).1
  rw [← lawAt_eq B j, ae_act B j] at hfe
  let β : Walls → Window := fun x => if x ∈ C then winW (q j) (f x).1 else ⊥
  let α : Walls → Window := fun x => if x ∈ C then winA (β x) else ⊥
  have hβ : Measurable β := Measurable.ite hC ((meas_winW _).comp (measurable_fst.comp hf)) measurable_const
  have hα : Measurable α := Measurable.ite hC (meas_winA.comp hβ) measurable_const
  have hv : ∀ᵐ h ∂plaw (sd k), h ∈ act k u q j → β (wal L R j h) = dsk k u q L R j h ∧
      α (wal L R j h) = winA (dsk k u q L R j h) := by
    filter_upwards [hCe, hfe] with h h1 h2 h3
    have h4 : wal L R j h ∈ C := h1.1 h3
    have h5 : β (wal L R j h) = dsk k u q L R j h := by
      show (if _ then _ else _) = _
      rw [ite_eq_left h4, h2 h3]; rfl
    refine ⟨h5, ?_⟩
    show (if _ then _ else _) = _
    rw [ite_eq_left h4, h5]
  refine ⟨α, β, M, _, hα, hβ, ⟨hH, hM, hh, hkn, ⟨hZ, α, hα, ae_of_all _ fun _ => rfl⟩, ⟨hZ, β, hβ, ae_of_all _ fun _ => rfl⟩, ?_⟩, hv⟩
  filter_upwards [hv, B.geo, hE, good_ae hk hF hl hr] with h h1 h2 ⟨e, h3⟩ h4 h5
  rw [(h1 h5).1, (h1 h5).2]
  constructor
  · obtain ⟨x, hx, he⟩ := h3.prj_comp h2 j h5
    have h6 : points (dsk k u q L R j h) ⊆ points ((ctr k h).openSide (q j) .right) := by
      show points ((len k u q L R j h).window (q j)) ⊆ _
      rw [show points ((len k u q L R j h).window (q j)) = _ from he]
      exact connectedComponentIn_subset _ _
    exact h6.trans ((subset_union_left).trans (h4.parts sideStep Fin.elim0 .right).1.symm.subset)
  · exact disjoint_left.2 fun p hp hp' => interior_subset hp (subset_closure hp')

theorem std_at (j : ℕ) : N22_1Fin.StdAe (lawAt k u q j) := by
  obtain ⟨S, i1, i2, c, d, h1, h2, h3⟩ := std_plaw k
  exact ⟨S, i1, i2, c, d, h1, h2, (law_ac j).ae_le h3⟩

/-- **The disk is read from the past curve.** -/
theorem pst_win (B : Base k u q L R) (hf : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j : ℕ) :
    Recovers (lawAt k u q j) (pst k q j) (dsk k u q L R j) := by
  have hP := prob B
  have hfin : IsFiniteMeasure (lawAt k u q j) := by unfold lawAt; infer_instance
  obtain ⟨α, β, M, O, hα, hβ, H, hv⟩ := prep B hf j
  have hm : AEMeasurable (dsk k u q L R j) (lawAt k u q j) :=
    ((hβ.comp_aemeasurable H.readA.1).mono_ac (law_ac j)).congr ((ae_act B j).2 (hv.mono fun _ h1 h2 => (h1 h2).1))
  refine N32_3Fin.recovers_inj measurable_wcode measurable_wdec wdec_wcode (std_at j) ((B.past j).1.mono_ac (law_ac j)) hm
    (D := {h | h ∈ act k u q j ∧ Geo k q (L · h) (R · h) (ctr k h) ∧ ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e})
    ((mem_act_ae B j).and ((law_ac j).ae_le (B.geo.and hf))) ?_
  rintro h ⟨h1, h2, e, h3⟩ h' ⟨h1', h2', e', h3'⟩ he
  have h4 := same_wls B.sites.dy h2 h2' j he ⟨_, (h3.ident j h1).1⟩ ⟨_, (h3'.ident j h1').1⟩
  have h5 : wal L R j h' = wal L R j h := h4
  unfold dsk len
  rw [h5]

end IGBlueprint.Lib.N34_5FinPrj
