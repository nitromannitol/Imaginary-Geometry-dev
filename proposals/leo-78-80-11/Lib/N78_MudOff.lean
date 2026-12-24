import IGBlueprint.Lib.N78_MudWid
import IGBlueprint.Lib.N78_MhdInt
import IGBlueprint.Lib.N79_1RulLocMea
import IGBlueprint.Lib.N78_1Image
import IGBlueprint.Lib.N72_9FinCovCor
import IGBlueprint.Lib.N81_2FinGmkC

/-!
# Node 78.1: `pair_agree_off`

Off the domain of the pair the two descriptions of the mean agree almost everywhere: outside the region neither path has a chamber or a pocket
(`pair_out`), so both are the same constant, and the points of the region on one of the two paths have area zero: for the held path by
`N78_MudWid.pair_null`, for the moving path since it visits a fixed point of the strip only where the held path does
(`flowPart_misses`, first clause) (`moved_null`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mud

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mhd
open IGBlueprint.Lib.N79_1PosSta (E map_facts)

variable {p : PairParameters} {I : AnnularCut} {A B F : Curve} {second j : Bool}

/-- The constant where no chamber or pocket gives a value. -/
def off : ℝ := Classical.epsilon fun _ : ℝ => False

theorem in_strip {D : Chamber} {S : Set Sph} (hD : IsComp (I.strip \ S) D.U) {w : ℂ} (hw : pt w ∈ D.U) : w ∈ I.openStrip := by
  obtain ⟨y, -, h2⟩ := hD
  rw [h2] at hw
  obtain ⟨v, hv, e⟩ := (connectedComponentIn_subset _ _ hw).1
  rwa [← N79_1RulHld.pt_emb.injective e]

theorem value_region (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) : pt (value (I.logPoint w)) ∈ I.region := by
  have h2 := mem_image_of_mem (E I) hw
  rw [(map_facts hI).2.2] at h2
  exact h2

/-- Outside the region the held value is the constant. -/
theorem held_out' (hI : I.marked) {x : ℂ} (hx : pt x ∉ I.region) : heldValue p I A second x = off := by
  have key : ∀ y, ¬ HeldValueAt p I A second x y := by
    rintro y (⟨D, hD, v, -, τ, -, ζ, hζ, w, e1, e2, -⟩ | ⟨-, r, D, hD, τ, -, ζ, hζ, w, e1, e2, -⟩)
    · have h1 : pt w ∈ D.U := by rw [e1]; exact (N79_1Rul.chart_strip hD.2.1).1.1.1.2.2.1.mapsTo ⟨ζ, hζ, rfl⟩
      exact hx (e2 ▸ value_region hI (in_strip hD.1 h1))
    · have h1 : pt w ∈ D.U := by rw [e1]; exact (N79_1Rul.chart_strip hD.2.1).1.1.1.2.2.1.mapsTo ⟨ζ, hζ, rfl⟩
      exact hx (e2 ▸ value_region hI (in_strip hD.1 h1))
  have e : HeldValueAt p I A second x = fun _ => False := funext fun y => propext ⟨key y, False.elim⟩
  show Classical.epsilon _ = _
  rw [e]; rfl

/-- Outside the region there is no correction. -/
theorem corr_out (hI : I.marked) {x : ℂ} (hx : pt x ∉ I.region) : cellCorr p I A second B x = 0 := by
  unfold cellCorr
  rw [dite_eq_right]
  rintro ⟨D, hD, ⟨w, hw, e⟩, -⟩
  have h := value_region hI (in_strip hD.1 hw)
  rw [e] at h
  exact hx h

theorem pair_out (hI : I.marked) {x : ℂ} (hx : pt x ∉ I.region) (X : DirectedPair) (j : Bool) : pairValue p I j X x = off := by
  unfold pairValue
  rw [held_out' hI hx, corr_out hI hx, add_zero]

/-- The crossing read in the region runs along the full path. -/
theorem cross_sub (hI : I.marked) (hA : HeldCross I j F A) : inRegion I A ⊆ F.trace := by
  obtain ⟨⟨B, o⟩, hl, -⟩ := hA
  obtain ⟨-, -, ⟨y, P⟩, -⟩ := exists_seat hI o
  have hc : ContinuousOn (I.logPoint ∘ value) A.trace := by
    refine (GrownStub.logPoint_cont I hI.2.2.2.1 hI.2.2.2.2.1).comp (GrownStub.continuousOn_value.mono fun s hs h => P.pole (h ▸ hs)) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact P.re t ht
  have h1 : (A.map (I.logPoint ∘ value)).trace = inRegion I A := N61_3Fin.map_trace hc
  rw [← h1, hl]
  exact N72_9FinCov.part_sub F (N77_4StubsSplit.firstTime_mem _ _) (N77_4StubsSplit.firstTime_mem _ _)

/-- A null set of the region is read from a null set of the strip. -/
theorem strip_null (hI : I.marked) {N : Set ℂ} (hN : volume N = 0) : volume {w | w ∈ I.openStrip ∧ E I w ∈ N} = 0 := by
  obtain ⟨hd, hinj, -⟩ := map_facts hI
  have ho : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  let W : ℤ → Set ℂ := fun n => I.openStrip ∩ Complex.im ⁻¹' Ioo (n : ℝ) (n + 2)
  have hW : ∀ n, IsOpen (W n) := fun n => ho.inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hi : ∀ n, InjOn (E I) (W n) := by
    intro n w hw w' hw' e
    obtain ⟨k, hk⟩ := hinj w hw.1 w' hw'.1 e
    have h1 : w'.im = w.im + k * (2 * π) := by rw [hk]; simp
    have h2 := hw.2; have h3 := hw'.2
    simp only [mem_preimage, mem_Ioo] at h2 h3
    have hpi := Real.pi_gt_three
    have h4 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
        nlinarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h
        nlinarith
    rw [hk, h4]; simp
  have key : ∀ n, volume {w | w ∈ W n ∧ E I w ∈ N} = 0 := by
    intro n
    have hdn := hd.mono (inter_subset_left (s := I.openStrip) (t := Complex.im ⁻¹' Ioo (n : ℝ) (n + 2)))
    have h1 := QuantumZipper.CA.differentiableOn_univalentOPH_symm (hW n) hdn (hi n)
    refine measure_mono_null (t := (QuantumZipper.CA.univalentOPH (hW n) hdn (hi n)).symm '' (N ∩ E I '' W n)) ?_
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ((h1.restrictScalars ℝ).mono inter_subset_right)
        (measure_mono_null inter_subset_left hN))
    rintro w ⟨hw, hwN⟩
    exact ⟨E I w, ⟨hwN, w, hw, rfl⟩, QuantumZipper.CA.univalentOPH_symm_apply_apply (hW n) hdn (hi n) hw⟩
  refine measure_mono_null (t := ⋃ n, {w | w ∈ W n ∧ E I w ∈ N}) ?_ (measure_iUnion_null key)
  rintro w ⟨hw, hwN⟩
  refine mem_iUnion.2 ⟨⌈w.im⌉ - 1, ⟨hw, ?_⟩, hwN⟩
  simp only [mem_preimage, mem_Ioo]; push_cast
  exact ⟨by linarith [Int.ceil_lt_add_one w.im], by linarith [Int.le_ceil w.im]⟩

/-- If the held path has area zero in the region, so has the moving one, almost surely. -/
theorem moved_null (hp : p.good) (hI : I.marked) {ν : Measure Curve} [IsProbabilityMeasure ν] (h : FlowPart I p A second ν)
    (hA : volume {x : ℂ | pt x ∈ I.region ∧ pt x ∈ inRegion I A} = 0) :
    ∀ᵐ B ∂ν, volume {x : ℂ | pt x ∈ I.region ∧ pt x ∈ inRegion I B} = 0 := by
  obtain ⟨hd, -, him⟩ := map_facts hI
  have ho : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re
  have hs := strip_null hI hA
  have hE : ∀ w ∈ I.openStrip, pt (E I w) = I.logPoint w := fun w hw => by
    have hr : I.logPoint w ∈ I.region := N78_LshFin.logPoint_region hI hw.1 hw.2
    have hpl : I.logPoint w ≠ pole := fun h => N78_Member.pole_notMem_region I hI (h ▸ hr).1
    obtain ⟨v, hv⟩ := N79_1RulHld.exists_pt hpl
    show pt (value (I.logPoint w)) = _
    rw [hv]; rfl
  -- the strip
  have h1 : ∀ᵐ w ∂(volume : Measure ℂ).restrict I.openStrip, ∀ᵐ B ∂ν, w ∉ B.finiteTrace := by
    refine (ae_restrict_iff' ho.measurableSet).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hs] with w hw hws
    filter_upwards [misses_strip hp hI h hws] with B hB hB'
    refine hw ⟨hws, ?_⟩
    show pt (E I w) ∈ I.region ∧ pt (E I w) ∈ inRegion I A
    exact ⟨value_region hI hws, by rw [hE w hws]; exact ⟨pt w, (hB hB').1, rfl⟩⟩
  have h2 := (Measure.ae_ae_comm (p := fun (w : ℂ) (B : Curve) => w ∉ B.finiteTrace) N35_4FinCho.measurableSet_finite.compl).1 h1
  filter_upwards [h2, h.2.2.2] with B hB o
  have hB := measure_eq_zero_iff_ae_notMem.2 hB
  rw [Measure.restrict_apply₀' ho.measurableSet.nullMeasurableSet] at hB
  refine measure_mono_null (t := E I '' (B.finiteTrace ∩ I.openStrip)) ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ((hd.restrictScalars ℝ).mono inter_subset_right) hB)
  rintro x ⟨hx, s, hsB, e⟩
  have hw : value s ∈ I.openStrip := N79_1Rul.Loc.strip_of_region hI (by rw [show I.logPoint (value s) = pt x from e]; exact hx)
  have hsp : s ≠ pole := by
    rintro rfl
    have h3 : (0 : ℝ) < (value pole).re := hw.1
    exact lt_irrefl _ h3
  obtain ⟨v, rfl⟩ := N79_1RulHld.exists_pt hsp
  refine ⟨v, ⟨hsB, hw⟩, ?_⟩
  show value (I.logPoint v) = x
  rw [show I.logPoint v = pt x from e]; rfl

end IGBlueprint.Lib.N78_Mud

namespace IGBlueprint.E3

open IGBlueprint.Lib.N78_Mud IGBlueprint.Lib.N78_Mhd

variable (p : PairParameters) (P : Measure DirectedPair)

/-- Off the domain of the pair the two descriptions agree. -/
theorem pair_agree_off (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) (δ : Decor)
    (hm : ∀ e, Measurable (δ e)) (ht : TrueData p P δ) (J : Measure DirectedPair) (hJ : J = P) (e : Exp)
    (S : Source p J e) (D : ℝ) (hae : AEMeasurable (S.trial δ u D) S.μ) (j : Bool) (ρ : Measure Seen)
    (κ : AnnularCut × Curve → Measure Curve) (hML : MovingLaw p (S.R δ u D) j ρ κ) :
    ∀ᵐ z ∂ρ, 0 < κ (z.1, z.2.2) (Tests z.1 z.2.2 (!j)) →
      ∀ᵐ B ∂κ (z.1, z.2.2), ∀ᵐ x ∂(volume : Measure ℂ), x ∉ pairDomain (z.1, pairAt j z.2.2 B) →
        pairValue p z.1 false (pairAt j z.2.2 B) x = pairValue p z.1 true (pairAt j z.2.2 B) x := by
  have _ := hu; have _ := hm; have _ := ht
  subst hJ
  have h0 : ∀ᵐ ω ∂S.μ, volume (pr (S.X ω) j).finiteTrace = 0 := by
    have h1 := pair_null hp hP
    rw [← S.law] at h1
    filter_upwards [ae_of_ae_map S.hX h1] with ω h
    cases j
    · exact h.1
    · exact h.2
  have h1 := succ_rho hae hML (fun z => volume z.2.1.finiteTrace = 0) (h0.mono fun ω h hT => by
    have e1 : (S.trial δ u D ω).full = S.X ω := by
      show (trialMap e δ u D (S.X ω) (S.Γ ω) (S.U ω)).full = _
      unfold trialMap; split_ifs <;> rfl
    show volume (pr (S.trial δ u D ω).full j).finiteTrace = 0
    rw [e1]; exact h)
  have hm' : Measurable fun z : Seen => (z.1, z.2.2) := measurable_fst.prodMk measurable_snd.snd
  filter_upwards [h1, rho_facts hae hML, ae_of_ae_map hm'.aemeasurable hML.2.2.2.2] with z z1 z2 z3 hpos
  have := hML.2.1 (z.1, z.2.2)
  obtain ⟨hI, hA⟩ := z2 hpos
  have hA0 : volume {x : ℂ | pt x ∈ z.1.region ∧ pt x ∈ inRegion z.1 z.2.2} = 0 :=
    measure_mono_null (fun x hx => cross_sub hI hA hx.2) (z1 hpos)
  filter_upwards [moved_null hp hI (z3 hpos) hA0] with B hB
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hA0, measure_eq_zero_iff_ae_notMem.1 hB] with x x1 x2 hx
  have hr : pt x ∉ z.1.region := fun hr => hx ⟨hr, by
    cases j
    · rintro (h | h)
      · exact x1 ⟨hr, h⟩
      · exact x2 ⟨hr, h⟩
    · rintro (h | h)
      · exact x2 ⟨hr, h⟩
      · exact x1 ⟨hr, h⟩⟩
  rw [pair_out hI hr, pair_out hI hr]

end IGBlueprint.E3
