import IGBlueprint.Lib.N66_1FinKno
import IGBlueprint.Lib.N72_6FinPtA
import IGBlueprint.Lib.N72_8FinText

/-!
# Node 72.6, `LocalStep`: the banks in a window are read from the field in the window

The projected bank is `(Z s).map coneProjection`. `exists_pr`, `exists_inv`: Borel maps from a bank to its projection and back. `code_iff`: the exit code of a
window ends in the window exactly if the projected bank stays there, and then the code is the whole projected bank. `known_banks`: the events "the banks
stay in `O` and are in `B`" are read from the field in `O`, for each `O` which contains the disc off a compact part. The input is the fourth clause of 72.8,
`N72_8Fin.ExitClause p`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N72_6Fin.Lcl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_1Fin (Arm sh sh_closed out_cont out_inj meas_arm arm_inj side_rim rim_closed)
open IGBlueprint.Lib.N72_3Fin (ng ng_ng cone_ng)
open IGBlueprint.Lib.N72_8Fin (exitCode ExitClause)

variable {p : ConeProfile} {Z Z' : Curve}

/-! ### The projection of a bank -/

theorem cone_cont_iff {f : ℝ → Sph} {S : Set ℝ} : ContinuousOn (fun t => coneProjection (f t)) S ↔ ContinuousOn (fun t => coverOut Complex.I (f t)) S := by
  have h1 := ((out_cont I_H).isClosedEmbedding (out_inj I_H)).isInducing.continuousOn_iff (f := fun t => coverDisk Complex.I (f t)) (s := S)
  have h2 := ng.isInducing.continuousOn_iff (f := fun t => coverDisk Complex.I (f t)) (s := S)
  have e : (fun t => coneProjection (f t)) = ng ∘ fun t => coverDisk Complex.I (f t) := funext fun t => cone_ng _
  rw [e]
  exact h2.symm.trans h1

theorem arm_cont (h : Arm Complex.I Z) : ContinuousOn (fun t => coneProjection (Z.run t)) (Icc 0 1) := cone_cont_iff.2 h.cont

theorem arm_on (h : Arm Complex.I Z) : ContinuousOn coneProjection Z.trace := by
  have h1 : IsCompact (Icc (0:ℝ) 1) := isCompact_Icc
  have hq : IsClosedEmbedding ((Icc (0:ℝ) 1).domRestrict Z.run) := by
    refine (continuousOn_iff_continuous_domRestrict.1 (N59_2Fin.continuous_run Z).continuousOn).isClosedEmbedding ?_
    exact fun a b e => Subtype.ext (h.simple a.2 b.2 e)
  have h2 := continuousOn_iff_continuous_domRestrict.1 (arm_cont h)
  rintro _ ⟨t, ht, rfl⟩
  have h3 : Tendsto coneProjection (map ((Icc (0:ℝ) 1).domRestrict Z.run) (𝓝 ⟨t, ht⟩)) (𝓝 (coneProjection (Z.run t))) := h2.tendsto ⟨t, ht⟩
  rw [hq.isEmbedding.map_nhds_eq] at h3
  have e : range ((Icc (0:ℝ) 1).domRestrict Z.run) = Z.trace := by rw [range_domRestrict]; rfl
  rw [e] at h3
  exact h3

/-- A bank is determined by its projection. -/
theorem cone_inj (h : Arm Complex.I Z) (h' : Arm Complex.I Z') (e : Z.map coneProjection = Z'.map coneProjection) : Z = Z' := by
  have hG : Continuous (toOut Complex.I ∘ ng) := (out_cont I_H).comp ng.continuous
  have h1 : ∀ {Y : Curve}, Arm Complex.I Y → (Y.map coneProjection).map (toOut Complex.I ∘ ng) = Y.map (coverOut Complex.I) := fun {Y} hY => by
    rw [N60_4Fin.map_comp (arm_on hY) hG.continuousOn]
    refine congrArg Y.map (funext fun x => ?_)
    show toOut Complex.I (ng (coneProjection x)) = toOut Complex.I (coverDisk Complex.I x)
    rw [cone_ng, ng_ng]
  exact arm_inj I_H h h' (by rw [← h1 h, ← h1 h', e])

theorem meas_cone : Measurable coneProjection :=
  measurable_of_continuousOn_compl_singleton (pt 0) fun x hx => by
    have e : (coneProjection : SphereMap) = ng ∘ coverDisk Complex.I := funext cone_ng
    rw [e]; exact (ng.continuous.continuousAt.comp (N57_2Fin.cov_cont _ hx)).continuousWithinAt

theorem meas_proj : Measurable fun Z : {Z : Curve // Arm Complex.I Z} => Z.1.map coneProjection := by
  have := CurveBorel.sph_secondCountable
  let q : {Z : Curve // Arm Complex.I Z} → C(unitInterval, Sph) := fun Z =>
    ⟨fun t => coneProjection (Z.1.run t), continuousOn_iff_continuous_domRestrict.1 (arm_cont Z.2)⟩
  have h1 : Measurable q := ContinuousMap.measurable_iff_eval.2 fun t => meas_cone.comp ((N1_1.measurable_run t).comp measurable_subtype_coe)
  have h2 : (fun Z : {Z : Curve // Arm Complex.I Z} => Z.1.map coneProjection) = fun Z => Curve.ofRaw (q Z) := by
    funext Z; exact N17_2Chart.ofFun_eq fun t => rfl
  rw [h2]; exact N57_2Fin.meas_ofRaw.comp h1

/-- The projection of a bank, as a Borel map. -/
theorem exists_pr : ∃ q : Curve → Curve, Measurable q ∧ ∀ Z, Arm Complex.I Z → q Z = Z.map coneProjection := by
  obtain ⟨q, hq, he⟩ := (MeasurableEmbedding.subtype_coe (meas_arm I_H)).exists_measurable_extend meas_proj fun _ => ⟨Curve.const pole⟩
  exact ⟨q, hq, fun Z hZ => congrFun he ⟨Z, hZ⟩⟩

/-- The bank from its projection, as a Borel map. -/
theorem exists_inv : ∃ q : Curve → Curve, Measurable q ∧ ∀ Z, Arm Complex.I Z → q (Z.map coneProjection) = Z := by
  have : StandardBorelSpace {Z : Curve // Arm Complex.I Z} := (meas_arm I_H).standardBorel
  have hE := meas_proj.measurableEmbedding fun Z Z' e => Subtype.ext (cone_inj Z.2 Z'.2 e)
  obtain ⟨q, hq, he⟩ := hE.exists_measurable_extend measurable_subtype_coe fun _ => ⟨Curve.const pole⟩
  exact ⟨q, hq, fun Z hZ => congrFun he ⟨Z, hZ⟩⟩

/-- **The banks of a shape are banks of the cover.** -/
theorem arm_of {x : DiskPair} {Y : BankPair} (h : shape p x Y) (s : Side) : Arm Complex.I (Y s) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a1, a2, a3⟩ := h3.1.1.1 s
  refine ⟨a1, a2.trans h2, a3.trans h1.2.1, (out_cont I_H).comp_continuousOn (h3.2.1.comp (N59_2Fin.continuous_run _).continuousOn fun t ht => ?_)⟩
  exact rim_closed Y (side_rim Y s ⟨t, ht, rfl⟩)

theorem ctr_sh {Y : BankPair} (h : ∀ s, Arm Complex.I (Y s)) : ctr Y = sh fun s => (Y s).map coneProjection := by
  ext z
  show pt z ∈ coneProjection '' ((Y .left).trace ∪ (Y .right).trace) ↔ pt z ∈ ((Y .left).map coneProjection).trace ∪ ((Y .right).map coneProjection).trace
  rw [N62_6Fin.trace_map' (arm_on (h .left)), N62_6Fin.trace_map' (arm_on (h .right)), image_union]

theorem cone_ne (x : Sph) : ∃ z : ℂ, pt z = coneProjection x := by
  rw [N72_3Fin.cone_eq]; unfold coverDisk
  split_ifs
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

/-! ### Exit codes -/

/-- **The exit code of a window ends in the window exactly if the curve stays there**, and then it is the curve. -/
theorem code_iff (c : Curve) (U : Window) : ((c.through (onSphere U)ᶜ).finish ∈ onSphere U ↔ c.trace ⊆ onSphere U) ∧
    (c.trace ⊆ onSphere U → c.through (onSphere U)ᶜ = c) := by
  have hcl : IsClosed (onSphere U)ᶜ := (N37_3.isOpen_onSphere U).isClosed_compl
  have hfin : (c.through (onSphere U)ᶜ).finish = c.run (c.firstTime (onSphere U)ᶜ) := N60_4Fin.part_finish c 0 _
  have hft := N4_1.firstTime_mem c (onSphere U)ᶜ
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    by_contra hn
    rw [hfin] at h
    exact N64_4Fin.firstTime_run hcl ht hn h
  · rw [hfin]; exact h ⟨_, hft, rfl⟩
  · have h1 : c.firstTime (onSphere U)ᶜ = 1 := by
      refine le_antisymm hft.2 (le_csInf ⟨1, Or.inl rfl⟩ ?_)
      rintro r (rfl | ⟨hr, h4⟩)
      · exact le_rfl
      · exact absurd (h ⟨r, hr, rfl⟩) h4
    show c.part 0 _ = c
    rw [h1, N60_4Fin.part_all]

/-- What two curves leave open in a window. -/
def offW (U : Window) (c : Side → Curve) : Window := ⟨points U \ sh c, U.isOpen.sdiff (sh_closed c)⟩

theorem meas_offW (U : Window) : Measurable (offW U) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨V, hV, rfl⟩
  by_cases h : V ⊆ points U
  · have hO : IsOpen (pt '' V) := OnePoint.isOpenMap_coe _ hV
    have e : offW U ⁻¹' {W : Window | (V \ points W).Nonempty} =
        ((fun c : Side → Curve => c .left) ⁻¹' {c | Disjoint c.trace (pt '' V)} ∩ (fun c : Side → Curve => c .right) ⁻¹' {c | Disjoint c.trace (pt '' V)})ᶜ := by
      ext c
      show (V \ (points U \ sh c)).Nonempty ↔ ¬ (Disjoint (c .left).trace _ ∧ Disjoint (c .right).trace _)
      constructor
      · rintro ⟨z, hz, h1⟩ ⟨h2, h3⟩
        have h4 : z ∈ sh c := by by_contra h5; exact h1 ⟨h hz, h5⟩
        rcases h4 with h5 | h5
        · exact disjoint_left.1 h2 h5 ⟨z, hz, rfl⟩
        · exact disjoint_left.1 h3 h5 ⟨z, hz, rfl⟩
      · intro h1
        rw [not_and_or, not_disjoint_iff, not_disjoint_iff] at h1
        rcases h1 with ⟨_, h2, z, hz, rfl⟩ | ⟨_, h2, z, hz, rfl⟩
        · exact ⟨z, hz, fun h3 => h3.2 (Or.inl h2)⟩
        · exact ⟨z, hz, fun h3 => h3.2 (Or.inr h2)⟩
    rw [e]
    have h1 : ∀ s : Side, Measurable fun c : Side → Curve => c s := fun s => measurable_pi_apply s
    exact ((h1 .left (N51_1Fin.meas_avoid hO)).inter (h1 .right (N51_1Fin.meas_avoid hO))).compl
  · obtain ⟨z, hz, h1⟩ := not_subset.1 h
    have e : offW U ⁻¹' {W : Window | (V \ points W).Nonempty} = univ := eq_univ_of_forall fun c => ⟨z, hz, fun h2 => h1 h2.1⟩
    rw [e]; exact MeasurableSet.univ

/-! ### The banks in a window -/

/-- The signed field in a window is the field there with a fixed summand. -/
theorem signed_res {O : Window} (hO : O ≤ dWin) (x : DiskPair) :
    restrictField O (p.signed x) = restrictField O x.2 + restrictField O (p.signed (x.1, 0)) := by
  have e : p.signed x = x.2 + p.signed (x.1, 0) := by
    show x.2 + _ = x.2 + (0 + _); rw [zero_add]
  rw [e, N4_1.restrictField_add hO]

/-- **The banks in a window are read from the field in the window**, by the fourth clause of 72.8. No condition on `p`. -/
theorem known_banks (hE : ExitClause p) (hZ : ∀ᵐ x ∂markedLaw p, ∀ s, Arm Complex.I (banks p x s)) {Q : Set ℂ} (hQ : IsCompact Q) (hQD : Q ⊆ points dWin) {O : Window}
    (hO : O ≤ dWin) (hs : points dWin \ Q ⊆ points O) {B : Set BankPair} (hB : MeasurableSet B) :
    Known (markedLaw p) (observed fun x : DiskPair => restrictField O x.2) {x | D ∩ ctr (banks p x) ⊆ points O ∧ banks p x ∈ B} := by
  let U : Window := ⟨points O ∪ Qᶜ, O.isOpen.union hQ.isClosed.isOpen_compl⟩
  have hU : points U = points O ∪ Qᶜ := rfl
  have hwin : U ⊓ dWin = O := by
    apply TopologicalSpace.Opens.ext
    show points U ∩ points dWin = points O
    ext z; constructor
    · rintro ⟨h1 | h1, h2⟩
      exacts [h1, hs ⟨h2, h1⟩]
    · exact fun h1 => ⟨Or.inl h1, hO h1⟩
  have h1 : ∀ s, ∃ f : Fld O → Curve, Measurable f ∧ ∀ᵐ x ∂markedLaw p, f (restrictField O x.2) = exitCode p U s x := fun s => by
    obtain ⟨-, f, hf, h2⟩ := hE U s
    revert f
    rw [hwin]
    intro f hf h2
    refine ⟨fun k => f (k + restrictField O (p.signed (default, 0))), hf.comp (N25_2.measurable_add_fld _), h2.mono fun x hx => ?_⟩
    refine Eq.trans ?_ hx
    show f (restrictField O x.2 + _) = f (restrictField O (p.signed x))
    rw [signed_res hO x]; rfl
  choose f hf h2 using h1
  obtain ⟨q, hqm, hq'⟩ := exists_inv
  let E : Set (Fld O) := {k | (∀ s, (f s k).run 1 ∈ onSphere U) ∧ (fun s => q (f s k)) ∈ B}
  have hE : MeasurableSet E := by
    have e1 : MeasurableSet {k : Fld O | ∀ s, (f s k).run 1 ∈ onSphere U} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun s => ((N1_1.measurable_run 1).comp (hf s)) (N37_3.isOpen_onSphere U).measurableSet
    have e2 : Measurable fun (k : Fld O) (s : Side) => q (f s k) := Measurable.of_eval fun s => hqm.comp (hf s)
    exact e1.inter (e2 hB)
  refine ⟨_, ⟨E, hE, rfl⟩, ?_⟩
  filter_upwards [hZ, ae_all_iff.2 h2] with x g2 g3
  have e : ∀ s, f s (restrictField O x.2) = ((banks p x s).map coneProjection).through (onSphere U)ᶜ := g3
  have h3 : D ∩ ctr (banks p x) ⊆ points O ↔ ∀ s, ((banks p x s).map coneProjection).trace ⊆ onSphere U := by
    constructor
    · intro h s y hy
      rw [N62_6Fin.trace_map' (arm_on (g2 s))] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      obtain ⟨z, hz⟩ := cone_ne v
      refine ⟨z, ?_, hz⟩
      by_cases hzQ : z ∈ Q
      swap
      · exact Or.inr hzQ
      exact Or.inl (h ⟨pts_disc ▸ hQD hzQ, by show pt z ∈ coneProjection '' (banks p x).rim; rw [hz]; exact ⟨v, side_rim _ s hv, rfl⟩⟩)
    · rintro h z ⟨hz, hzc⟩
      rw [ctr_sh g2] at hzc
      have key : ∀ s, pt z ∈ ((banks p x s).map coneProjection).trace → z ∈ points O := fun s h5 => by
        obtain ⟨y, hy, ey⟩ := h s h5
        rw [OnePoint.coe_injective ey, hU] at hy
        exact hy.elim id fun h4 => hs ⟨by rw [pts_disc]; exact hz, h4⟩
      exact hzc.elim (key .left) (key .right)
  have h4 : (∀ s, ((banks p x s).map coneProjection).trace ⊆ onSphere U) → (fun s => q (f s (restrictField O x.2))) = banks p x := fun h => by
    funext s
    rw [e s, (code_iff _ U).2 (h s), hq' _ (g2 s)]
  show (_ ∧ _) ↔ (∀ s, (f s (restrictField O x.2)).finish ∈ onSphere U) ∧ _ ∈ B
  rw [h3]
  have h5 : (∀ s, (f s (restrictField O x.2)).finish ∈ onSphere U) ↔ ∀ s, ((banks p x s).map coneProjection).trace ⊆ onSphere U :=
    forall_congr' fun s => by rw [e s]; exact (code_iff _ U).1
  rw [h5]
  exact and_congr_right fun h => by rw [h4 h]

end IGBlueprint.Lib.N72_6Fin.Lcl
