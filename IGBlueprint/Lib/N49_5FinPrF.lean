import IGBlueprint.Lib.N49_5FinPrD
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N27_3K7Corr
import IGBlueprint.Lib.N21_2PullRestrict
import IGBlueprint.Lib.N36_2FinReaHlf

/-!
# Node 49.5, `ProdStep`: the events of the field over a cell

`On u U`: the image in the half-plane of a disk `U` of the cover. `cover_sig`: the field of the cell and the restriction of the original field to that
image have the same events. `evA`: countably many events of restrictions to finite unions of rational balls. `gen_evA`: they generate the events of the
restriction to any open set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N42_1Fin (Conf)
open IGBlueprint.Lib.N57_2Fin (gi Cht)

variable {K : ℝ} {u : ℂ} {d : RoundCell} {U : Region}

/-- The image in the half-plane of a disk of the cover. -/
def On (u : ℂ) (U : Region) : Window := win (gi u '' {ζ | ζ ∈ H ∧ pt ζ ∈ U})

/-- What is used of the chart of a cell. -/
structure Sh (u : ℂ) (d : RoundCell) (U : Region) : Prop where
  hu : u ∈ H
  half : U ⊆ half
  inj : InjOn (coverDisk u) U
  strip : BijOn d.f IGBlueprint.half U
  diff : DifferentiableOn ℂ (localCoord d.f) H
  arg : ContinuousOn (d.projected u).arg H

namespace Sh

variable (h : Sh u d U)
include h

theorem cht : Cht u d (localCoord d.f) := by
  refine cht_cover h.hu h.half h.inj (fun z hz => h.strip.mapsTo ⟨z, hz, rfl⟩) h.diff fun z hz y hy e => ?_
  obtain ⟨a, ha, e1⟩ := h.half (h.strip.mapsTo ⟨z, hz, rfl⟩)
  obtain ⟨b, hb, e2⟩ := h.half (h.strip.mapsTo ⟨y, hy, rfl⟩)
  have e3 : value (d.f (pt z)) = value (d.f (pt y)) := e
  rw [← e1, ← e2, show value (pt a) = a from N59_2Fin.value_pt a, show value (pt b) = b from N59_2Fin.value_pt b] at e3
  exact OnePoint.coe_injective (h.strip.injOn ⟨z, hz, rfl⟩ ⟨y, hy, rfl⟩ (e1.symm.trans ((congrArg pt e3).trans e2)))

/-- The total chart. -/
theorem total : Conf fun z => gi u (localCoord d.f (-z⁻¹)) := by
  have h1 := h.cht.conf h.hu
  have hn := N47_2FinLaw.conf_neginv
  exact ⟨h1.hol.comp hn.hol hn.maps, h1.inj.comp hn.inj hn.maps, h1.maps.comp hn.maps⟩

theorem image_eq : (fun z => gi u (localCoord d.f (-z⁻¹))) '' H = gi u '' {ζ | ζ ∈ H ∧ pt ζ ∈ U} := by
  have hc := h.cht
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' := N57_2Fin.neg_inv_mem hz
    exact ⟨_, ⟨hc.maps hz', by rw [← hc.eq _ hz']; exact h.strip.mapsTo ⟨_, hz', rfl⟩⟩, rfl⟩
  · rintro ⟨ζ, ⟨hζ, hU⟩, rfl⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h.strip.surjOn hU
    refine ⟨-z⁻¹, N57_2Fin.neg_inv_mem hz, ?_⟩
    show gi u (localCoord d.f (-(-z⁻¹)⁻¹)) = _
    rw [N57_2Fin.neg_inv_inv]
    rw [hc.eq z hz] at e
    exact congrArg _ (OnePoint.coe_injective e)

theorem points_on : points (On u U) = (fun z => gi u (localCoord d.f (-z⁻¹))) '' H := by
  rw [h.image_eq]
  show interior _ = _
  refine IsOpen.interior_eq ?_
  rw [← h.image_eq]
  exact SmallGammaGeodesics.CC.isOpen_image_conf QuantumZipper.isOpen_H h.total.hol h.total.inj

/-- The field of the cell is one coordinate change of the original field. -/
theorem field_eq : ∃ c : ℂ → ℝ, ContinuousOn c H ∧ ∀ g, d.coverField K u g = pullAdd hWin (fun z => gi u (localCoord d.f (-z⁻¹))) c g := by
  have h1 := h.cht.conf h.hu
  have hn := N47_2FinLaw.conf_neginv
  have hb : ContinuousOn (fun z => -(-chi (dual K) * ((d.projected u).arg z - π + 2 * (gi u (localCoord d.f z)).arg))) H :=
    (continuousOn_const.mul ((h.arg.sub continuousOn_const).add (continuousOn_const.mul (N57_2Fin.arg_contH.comp h1.hol.continuousOn h1.maps)))).neg
  have hk : ContinuousOn (fun z : ℂ => chi (dual K) * (π - 2 * z.arg)) H := N47_2FinLaw.arg_cont
  refine ⟨_, (hb.comp hn.hol.continuousOn hn.maps).add hk, fun g => ?_⟩
  rw [N57_2Fin.coverField_eq h.cht h.hu h.arg]
  show pullAdd hWin (fun z => -z⁻¹) _ (-pullAdd hWin _ _ (-g)) = _
  have hb0 : ContinuousOn (fun z => -chi (dual K) * ((d.projected u).arg z - π + 2 * (gi u (localCoord d.f z)).arg)) H := by
    exact hb.neg.congr fun z _ => (neg_neg _).symm
  rw [N34_5FinDsk.pull_neg (U := hWin) (V := hWin) h1.hol h1.inj h1.maps (b := fun z => -chi (dual K) * ((d.projected u).arg z - π + 2 * (gi u (localCoord d.f z)).arg)) hb0, neg_neg]
  exact N4_6FieldCompose.pullAdd_comp h1.hol h1.inj h1.maps hb hn.hol hn.inj hn.maps hk g

/-- **The events of the field of the cell** are those of the restriction to its image. -/
theorem sig : MeasurableSpace.comap (d.coverField K u) inferInstance = MeasurableSpace.comap (restrictField (On u U) : HField → _) inferInstance := by
  obtain ⟨c, hc, hf⟩ := h.field_eq (K := K)
  have hT := h.total
  have hp := h.points_on
  have hO : On u U ≤ hWin := by
    show points (On u U) ⊆ H
    rw [hp]; exact image_subset_iff.2 hT.maps
  set Θ := fun z => gi u (localCoord d.f (-z⁻¹)) with hΘ
  have hcb : SupercriticalConformalCovariance.IsConformalBijection Θ H (Θ '' H) := ⟨hT.hol, hT.inj.bijOn_image⟩
  obtain ⟨e1, e2⟩ := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H hcb
  set e := Function.invFunOn Θ H
  rw [← hp] at e1 e2
  have he : ∀ z ∈ points (On u U), Θ (e z) = z := fun z hz => Function.invFunOn_eq (s := H) (f := Θ) (show z ∈ Θ '' H by rw [← hp]; exact hz)
  apply le_antisymm
  · -- forward
    have k : ∀ g, d.coverField K u g = pullAdd hWin Θ c (restrictField (On u U) g) := fun g => by
      have h1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := On u U) (W := hWin) (f := id) (a := fun _ => 0) differentiableOn_id (injOn_id _) hO
        continuousOn_const hT.hol hT.inj (by intro z hz; rw [hp]; exact ⟨z, hz, rfl⟩) hc g
      rw [N21_2.pullAdd_id_restrict hO] at h1
      rw [h1, hf]
      exact N14_1.pullAdd_congrOn (fun z _ => rfl) (fun z _ => (zero_add _).symm) g
    have hm : Measurable (pullAdd hWin Θ c : Fld (On u U) → HField) := N27_3K7.meas_pull hT.hol hT.inj (by intro z hz; rw [hp]; exact ⟨z, hz, rfl⟩) hc
    rintro _ ⟨E, hE, rfl⟩
    exact ⟨_, hm hE, by ext g; show _ ∈ E ↔ _ ∈ E; rw [k]⟩
  · have hb : ContinuousOn (fun z => -c (e z)) (points (On u U)) := (hc.comp e1.continuousOn e2.mapsTo).neg
    have k : ∀ g, restrictField (On u U) g = pullAdd (On u U) e (fun z => -c (e z)) (d.coverField K u g) := fun g => by
      rw [hf]; exact (N27_3Fin.pull_back hO hT.hol hT.inj hT.maps hc e1 (V := hWin) e2.mapsTo he g).symm
    have hm : Measurable (pullAdd (On u U) e (fun z => -c (e z)) : HField → _) := N27_3K7.meas_pull e1 e2.injOn e2.mapsTo hb
    rintro _ ⟨E, hE, rfl⟩
    exact ⟨_, hm hE, by ext g; show _ ∈ E ↔ _ ∈ E; rw [k]⟩

theorem meas : Measurable (d.coverField K u) := by
  obtain ⟨c, hc, hf⟩ := h.field_eq (K := K)
  rw [show d.coverField K u = _ from funext hf]
  exact N27_3K7.meas_pull h.total.hol h.total.inj h.total.maps hc

end Sh

/-! ### Countably many events -/

open LQGMetric (measurable_distOn_iff)
open TopologicalSpace (countableBasis isBasis_countableBasis countable_countableBasis)

/-- Labels for the finite unions of sets of a countable basis. -/
abbrev Bx := Finset (countableBasis ℂ)

/-- The window of a label. -/
def Vw (s : Bx) : Window := ⟨⋃ b ∈ s, b.1, isOpen_biUnion fun b _ => (isBasis_countableBasis ℂ).isOpen b.2⟩

instance bx_count : Countable Bx := by
  have := (countable_countableBasis ℂ).to_subtype
  infer_instance

/-- Countably many events which generate all events of the fields on a window. -/
def gs (V : Window) : ℕ → Set (Fld V)
  | 0 => ∅
  | k + 1 => haveI : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
             MeasurableSpace.natGeneratingSequence (Fld V) k

theorem gs_meas (V : Window) (k : ℕ) : MeasurableSet (gs V k) := by
  cases k with
  | zero => exact MeasurableSet.empty
  | succ k =>
    have : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
    exact MeasurableSpace.measurableSet_natGeneratingSequence k

theorem gs_gen (V : Window) : (inferInstance : MeasurableSpace (Fld V)) ≤ MeasurableSpace.generateFrom (range (gs V)) := by
  have : StandardBorelSpace (Fld V) := LQGMetric.standardBorelSpace_distOn V
  refine le_of_eq_of_le (MeasurableSpace.generateFrom_natGeneratingSequence (Fld V)).symm (MeasurableSpace.generateFrom_mono ?_)
  rintro _ ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩

/-- The event of a finite list. -/
def evA (l : List (Bx × ℕ)) : Set HField := {g | ∀ p ∈ l, restrictField (Vw p.1) g ∈ gs (Vw p.1) p.2}

/-- The windows of the list lie in `O`. -/
def Adm (O : Window) (l : List (Bx × ℕ)) : Prop := ∀ p ∈ l, Vw p.1 ≤ O

theorem evA_append (l l' : List (Bx × ℕ)) : evA (l ++ l') = evA l ∩ evA l' := by
  ext g; simp only [evA, List.mem_append, mem_ofPred_eq, mem_inter_iff]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩, fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

theorem evA_nil : evA [] = univ := by ext g; simp [evA]

/-- A compact subset of an open set lies in one of the windows. -/
theorem exists_vw {A : Set ℂ} (hA : IsCompact A) {O : Window} (h : A ⊆ points O) : ∃ s : Bx, A ⊆ points (Vw s) ∧ Vw s ≤ O := by
  have h1 : ∀ x : ℂ, ∃ b : countableBasis ℂ, x ∈ A → x ∈ b.1 ∧ b.1 ⊆ points O := fun x => by
    by_cases hx : x ∈ A
    · obtain ⟨b, hb, h2, h3⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open (h hx) O.isOpen
      exact ⟨⟨b, hb⟩, fun _ => ⟨h2, h3⟩⟩
    · obtain ⟨b, hb, -⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open (mem_univ x) isOpen_univ
      exact ⟨⟨b, hb⟩, fun h => absurd h hx⟩
  choose b hb using h1
  obtain ⟨t, ht, hc⟩ := hA.elim_nhds_subcover (fun x => (b x).1) fun x hx => ((isBasis_countableBasis ℂ).isOpen (b x).2).mem_nhds (hb x hx).1
  classical
  refine ⟨t.image b, fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, h2⟩ := mem_iUnion₂.1 (hc hx)
    exact mem_iUnion₂.2 ⟨b y, Finset.mem_image_of_mem b hy, h2⟩
  · intro x hx
    obtain ⟨c, hc', h2⟩ := mem_iUnion₂.1 hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc'
    exact (hb y (ht y hy)).2 h2

/-- The events of the lists in `O`. -/
def Ev (O : Window) : Set (Set HField) := {A | ∃ l, Adm O l ∧ A = evA l}

theorem ev_pi (O : Window) : IsPiSystem (Ev O) := by
  rintro _ ⟨l, h, rfl⟩ _ ⟨l', h', rfl⟩ -
  exact ⟨l ++ l', fun p hp => (List.mem_append.1 hp).elim (h p) (h' p), (evA_append l l').symm⟩

theorem ev_univ (O : Window) : univ ∈ Ev O := ⟨[], fun _ h => absurd h List.not_mem_nil, evA_nil.symm⟩

theorem ev_empty (O : Window) : ∅ ∈ Ev O := by
  refine ⟨[(∅, 0)], fun p hp => ?_, ?_⟩
  · rw [List.mem_singleton.1 hp]
    intro x hx; obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 hx; exact absurd hc (Finset.notMem_empty c)
  · ext g; constructor
    · exact fun h => absurd h (notMem_empty g)
    · intro h; exact h _ (List.mem_singleton.2 rfl)

/-- **The events of the restriction to an open set** are generated by countably many. -/
theorem gen_ev {O : Window} (hO : O ≤ hWin) : MeasurableSpace.comap (restrictField O : HField → _) inferInstance = MeasurableSpace.generateFrom (Ev O) := by
  apply le_antisymm
  · have key : ∀ s : Bx, Vw s ≤ O → Measurable[MeasurableSpace.generateFrom (Ev O)] (restrictField (Vw s) : HField → Fld (Vw s)) := fun s hs => by
      intro E hE
      have h1 := gs_gen (Vw s) E hE
      refine MeasurableSpace.generateFrom_induction (C := range (gs (Vw s)))
        (p := fun E _ => MeasurableSet[MeasurableSpace.generateFrom (Ev O)] ((restrictField (Vw s) : HField → Fld (Vw s)) ⁻¹' E)) ?_ ?_ ?_ ?_ E h1
      · rintro _ ⟨k, rfl⟩ -
        refine MeasurableSpace.measurableSet_generateFrom ⟨[(s, k)], fun p hp => by rw [List.mem_singleton.1 hp]; exact hs, ?_⟩
        ext g; simp [evA]
      · exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom (Ev O))
      · intro E _ h2; exact h2.compl
      · intro f _ h2; rw [preimage_iUnion]; exact MeasurableSet.iUnion h2
    refine Measurable.comap_le ?_
    refine (@measurable_distOn_iff _ _ (MeasurableSpace.generateFrom (Ev O)) _).2 fun φ => ?_
    obtain ⟨s, h1, h2⟩ := exists_vw φ.hasCompactSupport.isCompact φ.tsupport_subset
    let χ : Test (Vw s) := ⟨φ, φ.contDiff, φ.hasCompactSupport, h1⟩
    have e : ∀ g : HField, restrictField O g φ = restrictField (Vw s) g χ := fun g => by
      rw [N4_7.restrictField_apply hO, N4_7.restrictField_apply (h2.trans hO)]
      refine congrArg g (DFunLike.ext _ _ fun z => ?_)
      rw [N4_7.asTest_apply hO, N4_7.asTest_apply (h2.trans hO)]; rfl
    simp only [e]
    exact (LQGMetric.measurable_distOn_apply χ).comp (key s h2)
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨l, hl, rfl⟩
    have e : evA l = (restrictField O : HField → _) ⁻¹' {k | ∀ p ∈ l, restrictField (Vw p.1) k ∈ gs (Vw p.1) p.2} := by
      ext g
      refine forall₂_congr fun p hp => ?_
      rw [N36_2Fin.restrict_two (hl p hp) hO]
    rw [e]
    refine ⟨_, ?_, rfl⟩
    have e2 : {k : Fld O | ∀ p ∈ l, restrictField (Vw p.1) k ∈ gs (Vw p.1) p.2} = ⋂ p ∈ {p | p ∈ l}, {k | restrictField (Vw p.1) k ∈ gs (Vw p.1) p.2} := by
      ext k; simp
    rw [e2]
    exact MeasurableSet.biInter (List.finite_toSet l).countable fun p hp => N25_2.measurable_restrictField (hl p hp) (gs_meas _ _)

theorem meas_evA {l : List (Bx × ℕ)} (h : Adm hWin l) : MeasurableSet (evA l) := by
  have h1 := gen_ev (le_refl hWin)
  have h2 : MeasurableSet[MeasurableSpace.generateFrom (Ev hWin)] (evA l) := MeasurableSpace.measurableSet_generateFrom ⟨l, h, rfl⟩
  rw [← h1] at h2
  exact (N25_2.measurable_restrictField (le_refl hWin)).comap_le _ h2

end IGBlueprint.Lib.N49_5Fin
