import IGBlueprint.Lib.N15_1Range
import InteractingSLE.Spec.Wire.T14Asm7
import InteractingSLE.Spec.Wire.T14Asm4
import InteractingSLE.Spec.Supplement.PocketMirrorAssembly

/-!
# Node 15.1 (C): common contacts in the same order, and no common arc

* `contactOrder_closed`, `noContinuum_closed`: Leo's `GW4BarrierSelf.WalkContactOrderRegStatement`
  (Theorem GW4's proof, p. 637: common contacts are ordered the same way on the two walks) and
  `WalkCont.WalkNoCommonContinuumRegStatement` (the walks share no nondegenerate connected set), with
  the proofs of `Wire.gw3WalkInputs_of_sb4Reg` fed by the proved Theorems 1.2-1.3 of `Wire.T14Asm7`.
* `firstTime_run`, `chord_precedes_pt`, `chord_precedes_pole`, `chord_not_precedes_pole`: the first
  visit times of the chord of a proper curve are an increasing function of the curve's parameter.
* `chord_same`, `chord_noArc`: the clauses `same` and `noArc` of `FrontierCore` for the chords of two
  proper curves, from the contact order and the absence of a common continuum.
* `walks_same`: in the setting of `FrontierCase K`, almost surely the curves of `walks_in_path` can be
  chosen with `same` and `noArc`.
* `walks_pocket`: almost surely the walks have Leo's pocket shape (`GW4Reg.WalkPocketShape`: every
  between-component is a two-arc pocket between two contacts, its exit is the boundary value at `0` of
  its component charts, distinct pockets have disjoint parameter intervals) and every between-component
  has an oriented uniformizer. Leo's closed `PocketMirror.pocketShapeDetStatement`, with its side
  inputs from the frozen `boundaryWalks_frontiers` (`walks_in_range`) instead of SB's frontier input.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

universe u

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

section Closed

open InteractingSLE InteractingSLE.Theorem14 InteractingSLE.Wire

/-- **The contact order of the two walks**, closed: Leo's wiring of
`LateReg.walkContactOrderRegStatement_of_inputs_lateReg` with the proved Theorems 1.2-1.3. -/
theorem contactOrder_closed : GW4BarrierSelf.WalkContactOrderRegStatement.{u} := by
  have h12 : Exist.Theorem12Statement.{u} := InteractingSLE.Wire.T14Asm7.h12
  have h13 : Exist.Theorem13Statement.{u} := InteractingSLE.Wire.T14Asm7.h13
  have h12₀ : Exist.Theorem12Statement.{0} := InteractingSLE.Wire.T14Asm7.h12₀
  have h13₀ : Exist.Theorem13Statement.{0} := InteractingSLE.Wire.T14Asm7.h13₀
  have hBR4a := BR4aIn.br4aStatement_of_thm12_thm13 h12 h13 h12₀ h13₀
  have hD := Supp8.GB6LMean.gb6HullDetStatement_of_thm12_thm13 h12 h13
  have h12p := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12 h13
  have h12p₀ := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12₀ h13₀
  have hBW1 := BW1LMean.bw1Statement_of_thm12_thm13 h12p h12 h13 h13₀
    (Restart.canonicalDriverCodeStatement_of_param h12p₀ h13₀)
  have hA := GW2aStep.gw2aContainmentRegStatement_of_bw1 hD h12 h13 h12₀ h13₀ hBW1
    (GW2aForce.flowFixedTimeInteriorStatement_of_thm13 h13)
    (GW2aConn.gw2aConnectorForcingStatement_of_theorem13 h13 h13₀) hBR4a
  have hGB6 := gb6RestartStatement_of_hullDet_now h12₀ h13₀ hD
  have hClock := GW1Laws.walkLaunchClockStatement_of_paths hGB6 h12p h13 h13₀
    (BW1Det.terminalPathStatement_of_bw1_graph hBW1 h12p h13 h13₀)
    (GW1Det.retargetPathStatement hBR4a h12p h13 h13₀)
  exact LateReg.walkContactOrderRegStatement_of_inputs_lateReg hGB6 h13 h13₀ hClock hA

/-- **The walks share no nondegenerate connected set**, closed: the derivation of
`Wire.gw3WalkInputs_of_sb4Reg` (which uses no SB input for this part) with the proved Theorems 1.2-1.3. -/
theorem noContinuum_closed : WalkCont.WalkNoCommonContinuumRegStatement.{u} := by
  have h12 : Exist.Theorem12Statement.{u} := InteractingSLE.Wire.T14Asm7.h12
  have h13 : Exist.Theorem13Statement.{u} := InteractingSLE.Wire.T14Asm7.h13
  have h12₀ : Exist.Theorem12Statement.{0} := InteractingSLE.Wire.T14Asm7.h12₀
  have h13₀ : Exist.Theorem13Statement.{0} := InteractingSLE.Wire.T14Asm7.h13₀
  have hArc := WalkIntRunChron.walkPairArcDataStatement h13 h13₀
  have hBR4a := BR4aIn.br4aStatement_of_thm12_thm13 h12 h13 h12₀ h13₀
  have hD := Supp8.GB6LMean.gb6HullDetStatement_of_thm12_thm13 h12 h13
  have h12p := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12 h13
  have h12p₀ := Exist.Param12.theorem12ParamStatement_of_thm12_thm13 h12₀ h13₀
  have hBW1 := BW1LMean.bw1Statement_of_thm12_thm13 h12p h12 h13 h13₀
    (Restart.canonicalDriverCodeStatement_of_param h12p₀ h13₀)
  have hGB6 := gb6RestartStatement_of_hullDet_now h12₀ h13₀ hD
  have hClock := GW1Laws.walkLaunchClockStatement_of_paths hGB6 h12p h13 h13₀
    (BW1Det.terminalPathStatement_of_bw1_graph hBW1 h12p h13 h13₀)
    (GW1Det.retargetPathStatement hBR4a h12p h13 h13₀)
  obtain ⟨hGR, hGL⟩ := GW1WalkExit.paramEveryRegStatements_of_walkClock hGB6 h13 h13₀ hClock
  have hPR := GW1X.rightWalkProperRegStatement_of_gw1ParamR51
    (GW1X.gw1ParamR51Statement_of_everyReg hGR)
  have hPL := WalkProper.leftWalkProperRegStatement_of_everyReg hGL
  have hCO := contactOrder_closed.{u}
  have hSimple := GW1Z.gw1PieceSimpleStatement_of_walkClock hGB6 h13 h13₀ hClock
  have hPG := WalkWords.walkPairGeomStatement_of_arcData hCO hPR hPL hSimple hArc
  obtain ⟨hAR, hBRc, hAL, hBLc⟩ := WalkMarkSeed.prefixInputs_of_thm12_thm13 h12 h13
  have hpair := WalkBdry.walkPiecePairRegStatement_of_side h12p h13 hPR hPL
    (WalkSide.walkPrefixSideStatement_of_prefix h12p h13
      (θ := -(Real.pi / 2)) ⟨le_rfl, by linarith only [Real.pi_pos]⟩ hAR hBRc)
    (WalkSide.walkPrefixSideStatement_of_prefix h12p h13
      (θ := Real.pi / 2) ⟨by linarith only [Real.pi_pos], le_rfl⟩ hAL hBLc) hPG
  have hS := GW1X.walkConnectorSideRegStatement_of_theorem13 h13₀
  have hNP := WalkPiece.walkPieceContinuumRegStatement_of_pair hPR hPL hpair
  exact WalkCont.walkNoCommonContinuumRegStatement_of_pieces hPR hS hNP

end Closed

/-! ### First visit times of a chord -/

/-- On a simple curve the first visit time of a point of the trace is its unique time. -/
theorem firstTime_run {c : Curve} (hc : c.Simple) {u : ℝ} (hu : u ∈ unitInterval) :
    c.firstTime {c.run u} = u := by
  unfold Curve.firstTime
  have hs : {t ∈ unitInterval | c.run t ∈ ({c.run u} : Set Sph)} = {u} := by
    ext t
    simp only [mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨ht, he⟩; exact hc ht hu he
    · rintro rfl; exact ⟨hu, rfl⟩
  rw [hs, csInf_pair]
  exact inf_eq_right.2 hu.2

/-- The compactified time of a parameter. -/
def tauI (t : ℝ≥0) : unitInterval :=
  ⟨t / (1 + t), div_nonneg t.2 (by positivity),
    (div_le_one (by positivity)).2 (by linarith [t.2])⟩

theorem tau_lt_one (t : ℝ≥0) : (tauI t : ℝ) < 1 :=
  (div_lt_one (by positivity)).2 (by linarith)

theorem tau_strictMono : StrictMono tauI := by
  intro a b hab
  have hab' : (a : ℝ) < b := hab
  show (a : ℝ) / (1 + a) < b / (1 + b)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

variable {γ : ℝ≥0 → ℂ} (hγ : InteractingSLE.Supp9B.IsProperCurve γ)

theorem chordRaw_tau (t : ℝ≥0) : chordRaw hγ (tauI t) = pt (γ t) := by
  have h1 : 0 < 1 + (t : ℝ) := by linarith [t.2]
  have hr : (tauI t : ℝ) / (1 - tauI t) = t := by
    show (t : ℝ) / (1 + t) / (1 - t / (1 + t)) = t
    field_simp; ring
  show chordF γ (tauI t) = pt (γ t)
  simp only [chordF, tau_lt_one, ite_true, hr, Real.toNNReal_coe]

theorem chordRaw_one : chordRaw hγ 1 = pole := by
  show chordF γ 1 = pole
  simp [chordF]

theorem chordRaw_inj : Function.Injective (chordRaw hγ) := by
  intro u v he
  have he' : chordF γ u = chordF γ v := he
  apply Subtype.ext
  unfold chordF at he'
  split_ifs at he' with hu hv hv
  · have h1 := hγ.2.1 (OnePoint.coe_injective he')
    have hu0 : 0 ≤ (u : ℝ) / (1 - u) := div_nonneg u.2.1 (by linarith)
    have hv0 : 0 ≤ (v : ℝ) / (1 - v) := div_nonneg v.2.1 (by linarith)
    have h2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h1
    simp only [Real.coe_toNNReal _ hu0, Real.coe_toNNReal _ hv0] at h2
    exact ratio_inj hu hv h2
  · exact absurd he' (OnePoint.coe_ne_infty _)
  · exact absurd he'.symm (OnePoint.coe_ne_infty _)
  · have h1 : (u : ℝ) = 1 := le_antisymm u.2.2 (not_lt.1 hu)
    have h2 : (v : ℝ) = 1 := le_antisymm v.2.2 (not_lt.1 hv)
    rw [h1, h2]

theorem phi_strictMono : StrictMono (N4_3Rep.Phi (chordRaw hγ)) :=
  (N4_3Rep.Phi_mono (p := chordRaw hγ)).strictMono_of_injective (N4_5B.Phi_inj (chordRaw_inj hγ))

theorem phi_one : N4_3Rep.Phi (chordRaw hγ) 1 = 1 :=
  N4_3Rep.Phi_one (p := chordRaw hγ) (N4_5B.clock_pos (chordRaw_inj hγ))

theorem chord_run_phi (t : unitInterval) :
    (chordOf hγ).run (N4_3Rep.Phi (chordRaw hγ) t) = chordRaw hγ t :=
  N4_5B.run_Phi (chordRaw_inj hγ) t

theorem chord_ft_pt (t : ℝ≥0) :
    (chordOf hγ).firstTime {pt (γ t)} = N4_3Rep.Phi (chordRaw hγ) (tauI t) := by
  rw [← chordRaw_tau hγ t, ← chord_run_phi hγ]
  exact firstTime_run (chordOf_simple hγ) (N4_3Rep.Phi (chordRaw hγ) (tauI t)).2

theorem chord_ft_pole : (chordOf hγ).firstTime {pole} = 1 := by
  have h := firstTime_run (chordOf_simple hγ) (N4_3Rep.Phi (chordRaw hγ) 1).2
  rwa [chord_run_phi, chordRaw_one, phi_one] at h

theorem pt_mem_chord (t : ℝ≥0) : pt (γ t) ∈ (chordOf hγ).trace :=
  ⟨_, (N4_3Rep.Phi (chordRaw hγ) (tauI t)).2, (chord_run_phi hγ _).trans (chordRaw_tau hγ t)⟩

theorem pole_mem_chord : pole ∈ (chordOf hγ).trace :=
  ⟨_, (N4_3Rep.Phi (chordRaw hγ) 1).2, (chord_run_phi hγ _).trans (chordRaw_one hγ)⟩

theorem chord_cases {x : Sph} (hx : x ∈ (chordOf hγ).trace) : x = pole ∨ ∃ t, x = pt (γ t) := by
  rw [chordOf_trace] at hx
  obtain ⟨u, rfl⟩ := hx
  show chordF γ u = pole ∨ ∃ t, chordF γ u = pt (γ t)
  unfold chordF
  split_ifs
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem chord_precedes_pt (s t : ℝ≥0) :
    (chordOf hγ).precedes (pt (γ s)) (pt (γ t)) ↔ s ≤ t := by
  unfold Curve.precedes
  rw [chord_ft_pt, chord_ft_pt, Subtype.coe_le_coe, (phi_strictMono hγ).le_iff_le,
    tau_strictMono.le_iff_le]
  exact ⟨fun h => h.2.2, fun h => ⟨pt_mem_chord hγ s, pt_mem_chord hγ t, h⟩⟩

theorem chord_precedes_pole {x : Sph} (hx : x ∈ (chordOf hγ).trace) :
    (chordOf hγ).precedes x pole := by
  refine ⟨hx, pole_mem_chord hγ, ?_⟩
  rw [chord_ft_pole]
  rcases chord_cases hγ hx with rfl | ⟨t, rfl⟩
  · rw [chord_ft_pole]
  · rw [chord_ft_pt]; exact (N4_3Rep.Phi (chordRaw hγ) (tauI t)).2.2

theorem chord_not_precedes_pole (t : ℝ≥0) : ¬ (chordOf hγ).precedes pole (pt (γ t)) := by
  rintro ⟨-, -, h⟩
  rw [chord_ft_pole, chord_ft_pt] at h
  have h1 : N4_3Rep.Phi (chordRaw hγ) (tauI t) < N4_3Rep.Phi (chordRaw hγ) 1 :=
    phi_strictMono hγ (show (tauI t : ℝ) < 1 from tau_lt_one t)
  rw [phi_one] at h1
  exact absurd h (not_le.2 h1)

/-! ### `same` and `noArc` for two chords -/

theorem chord_same {γL γR : ℝ≥0 → ℂ} (hL : InteractingSLE.Supp9B.IsProperCurve γL)
    (hR : InteractingSLE.Supp9B.IsProperCurve γR)
    (hco : ∀ s s' t t' : ℝ≥0, γR s = γL t → γR s' = γL t' → (s < s' ↔ t < t')) :
    ∀ x ∈ (chordOf hL).trace ∩ (chordOf hR).trace, ∀ y ∈ (chordOf hL).trace ∩ (chordOf hR).trace,
      (chordOf hL).precedes x y ↔ (chordOf hR).precedes x y := by
  have hne : ∀ z : ℂ, pt z ≠ pole := fun z => OnePoint.coe_ne_infty z
  intro x ⟨hxL, hxR⟩ y ⟨hyL, hyR⟩
  rcases chord_cases hL hyL with rfl | ⟨t', rfl⟩
  · exact iff_of_true (chord_precedes_pole hL hxL) (chord_precedes_pole hR hxR)
  obtain ⟨s', hs'⟩ : ∃ s', pt (γL t') = pt (γR s') := by
    rcases chord_cases hR hyR with h | h
    · exact absurd h (hne _)
    · exact h
  rcases chord_cases hL hxL with rfl | ⟨t, rfl⟩
  · exact iff_of_false (chord_not_precedes_pole hL t')
      (by rw [hs']; exact chord_not_precedes_pole hR s')
  obtain ⟨s, hs⟩ : ∃ s, pt (γL t) = pt (γR s) := by
    rcases chord_cases hR hxR with h | h
    · exact absurd h (hne _)
    · exact h
  rw [chord_precedes_pt, hs, hs', chord_precedes_pt]
  have e : γR s = γL t := (OnePoint.coe_injective hs).symm
  have e' : γR s' = γL t' := (OnePoint.coe_injective hs').symm
  rw [← not_lt, ← not_lt, hco s' s t' t e' e]

theorem chord_noArc {γL γR : ℝ≥0 → ℂ} (hL : InteractingSLE.Supp9B.IsProperCurve γL)
    (hR : InteractingSLE.Supp9B.IsProperCurve γR)
    (hnc : ∀ S ⊆ range γR ∩ range γL, IsPreconnected S → S.Subsingleton) :
    ∀ d : Curve, d.Simple → ¬ d.trace ⊆ (chordOf hL).trace ∩ (chordOf hR).trace := by
  intro d hd hsub
  obtain ⟨a, b, ha, hab, hb, hpole⟩ : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ∀ t ∈ Icc a b, d.run t ≠ pole := by
    by_cases h : ∃ t ∈ Icc (0 : ℝ) (1 / 2), d.run t = pole
    · obtain ⟨t0, ht0, he⟩ := h
      refine ⟨3 / 4, 1, by norm_num, by norm_num, le_rfl, fun t ht he' => ?_⟩
      have : t = t0 := hd ⟨by linarith [ht.1], ht.2⟩ ⟨ht0.1, by linarith [ht0.2]⟩ (he'.trans he.symm)
      linarith [ht.1, ht0.2]
    · push_neg at h
      exact ⟨0, 1 / 2, le_rfl, by norm_num, by norm_num, h⟩
  have hI : Icc a b ⊆ unitInterval := fun t ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  set A := d.run '' Icc a b with hAdef
  set S : Set ℂ := pt ⁻¹' A with hSdef
  have hAS : pt '' S = A := by
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hpole t ht)
    exact ⟨z, hz⟩
  have hind : Topology.IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
  have hpc : IsPreconnected S := by
    rw [← hind.isPreconnected_image, hAS]
    exact isPreconnected_Icc.image _ (N17_2Window.continuous_run d).continuousOn
  have hS : S ⊆ range γR ∩ range γL := by
    intro z hz
    have hz' : pt z ∈ (chordOf hL).trace ∩ (chordOf hR).trace := hsub (image_mono hI hz)
    refine ⟨?_, ?_⟩
    · rw [← chordOf_finiteTrace hR]; exact hz'.2
    · rw [← chordOf_finiteTrace hL]; exact hz'.1
  obtain ⟨za, hza⟩ := OnePoint.ne_infty_iff_exists.1 (hpole a ⟨le_rfl, hab.le⟩)
  obtain ⟨zb, hzb⟩ := OnePoint.ne_infty_iff_exists.1 (hpole b ⟨hab.le, le_rfl⟩)
  have hma : za ∈ S := show pt za ∈ A from ⟨a, ⟨le_rfl, hab.le⟩, hza.symm⟩
  have hmb : zb ∈ S := show pt zb ∈ A from ⟨b, ⟨hab.le, le_rfl⟩, hzb.symm⟩
  have he : d.run a = d.run b := by
    rw [← hza, ← hzb, hnc S hS hpc hma hmb]
  exact hab.ne (hd (hI ⟨le_rfl, hab.le⟩) (hI ⟨hab.le, le_rfl⟩) he)

/-! ### The walks -/

/-- **The walks as chords, with common contacts in the same order and no common arc**, in the
setting of `FrontierCase K`: the curves of `walks_in_path` with the clauses `same` and `noArc` of
`FrontierCore`. -/
theorem walks_same {K : ℝ} (hK : 4 < K) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Steps) (h : Ω → HField)
    (X : Ω → Stage) (E : History Ω) (hb : b.valid)
    (hgff : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hcf : InteractingSLE.IsCenteredCounterflowDriver (dual K) P h
      (fun t ω => (X ω).W t) (fun ω => (X ω).life))
    (hlife : ∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ (X ω).generated)
    (hE : IGHistories (dual K) b P h E) :
    ∀ᵐ ω ∂P, ∃ L R : Curve,
      L.finiteTrace = boundaryWalkSet (dual K) b E .left ω ∧
      R.finiteTrace = boundaryWalkSet (dual K) b E .right ω ∧
      L.Simple ∧ R.Simple ∧ halfChord L ∧ halfChord R ∧
      ((X ω).path.map exchange).finiteTrace =
        InteractingSLE.counterflowCompletedRange (fun t => (X ω).W t) ∧
      L.finiteTrace ⊆ ((X ω).path.map exchange).finiteTrace ∧
      R.finiteTrace ⊆ ((X ω).path.map exchange).finiteTrace ∧
      (∀ x ∈ L.trace ∩ R.trace, ∀ y ∈ L.trace ∩ R.trace, L.precedes x y ↔ R.precedes x y) ∧
      (∀ d : Curve, d.Simple → ¬ d.trace ⊆ L.trace ∩ R.trace) := by
  have hζ : ∀ᵐ ω ∂P, (X ω).life = ⊤ := by filter_upwards [hlife] with ω h using h.1
  have hcf' := hcf
  obtain ⟨_, _, _, _, _, hfl⟩ := hcf'
  filter_upwards [InteractingSLE.AuditFix.frontierBridge_holds (dual K) (dual_pos hK)
      (dual_lt_four hK) b.value b.changes hb P h hgff _ _ hcf hζ E
      (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    contactOrder_closed.{0} (dual K) (dual_pos hK) (dual_lt_four hK) b.value b.changes hb P h hgff _ _
      hcf hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    noContinuum_closed.{0} (dual K) (dual_pos hK) (dual_lt_four hK) b.value b.changes hb P h hgff _ _
      hcf hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    walks_in_range hK P b h X E hb hgff hcf hlife hE, hlife,
    InteractingSLE.Theorem14.SB.Lv.ae_continuousOn_of_isFlowLineDriver hfl]
    with ω hω hco hnc hin hl hW
  obtain ⟨⟨⟨γR, hR1, hR2, hR3, hR4, hR0, hRr⟩, ⟨γL, hL1, hL2, hL3, hL4, hL0, hLr⟩⟩, -⟩ := hω
  have hγR : InteractingSLE.Supp9B.IsProperCurve γR := ⟨hR1, hR2, hR3, hR4⟩
  have hγL : InteractingSLE.Supp9B.IsProperCurve γL := ⟨hL1, hL2, hL3, hL4⟩
  have hfR : InteractingSLE.Theorem14.GB11.IsCompleteSimpleFlow γR :=
    ⟨hR1, hR2, hR0, fun t => hR3 t, hR4⟩
  have hfL : InteractingSLE.Theorem14.GB11.IsCompleteSimpleFlow γL :=
    ⟨hL1, hL2, hL0, fun t => hL3 t, hL4⟩
  have hWc : Continuous fun t => (X ω).W t := by
    have := hW.1
    rw [hl.1] at this
    simp only [ENNReal.coe_lt_top, setOf_true] at this
    exact continuousOn_univ.1 this
  have hc := finiteTrace_counterflow hl.2 hl.1 hWc hW.2
  have eL : (chordOf hγL).finiteTrace = boundaryWalkSet (dual K) b E .left ω := by
    rw [chordOf_finiteTrace, walk_left, hLr]
  have eR : (chordOf hγR).finiteTrace = boundaryWalkSet (dual K) b E .right ω := by
    rw [chordOf_finiteTrace, walk_right, hRr]
  refine ⟨chordOf hγL, chordOf hγR, eL, eR, chordOf_simple hγL, chordOf_simple hγR,
    chordOf_halfChord hγL hL0, chordOf_halfChord hγR hR0, hc, ?_, ?_,
    chord_same hγL hγR (hco γR γL hRr hLr hfR hfL), chord_noArc hγL hγR ?_⟩
  · rw [eL, hc]; exact hin.2.1
  · rw [eR, hc]; exact hin.1.1
  · rw [hRr, hLr]; exact hnc

/-- **The pocket shape of the walks**, almost surely, in the setting of `FrontierCase K`. -/
theorem walks_pocket {K : ℝ} (hK : 4 < K) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (b : Steps) (h : Ω → HField)
    (X : Ω → Stage) (E : History Ω) (hb : b.valid)
    (hgff : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hcf : InteractingSLE.IsCenteredCounterflowDriver (dual K) P h
      (fun t ω => (X ω).W t) (fun ω => (X ω).life))
    (hlife : ∀ᵐ ω ∂P, (X ω).life = ⊤ ∧ (X ω).generated)
    (hE : IGHistories (dual K) b P h E) :
    ∀ᵐ ω ∂P, ∃ γR γL : ℝ≥0 → ℂ, InteractingSLE.Supp9B.IsProperCurve γR ∧
      InteractingSLE.Supp9B.IsProperCurve γL ∧ γR 0 = 0 ∧ γL 0 = 0 ∧
      range γR = boundaryWalkSet (dual K) b E .right ω ∧
      range γL = boundaryWalkSet (dual K) b E .left ω ∧
      InteractingSLE.Theorem14.GW4Reg.WalkPocketShape γR γL ∧
      ∀ C ∈ InteractingSLE.betweenComponents (range γR) (range γL),
        InteractingSLE.Theorem14.GW3.HasOrientedUniformizer (range γR) (range γL) C := by
  have hζ : ∀ᵐ ω ∂P, (X ω).life = ⊤ := by filter_upwards [hlife] with ω h using h.1
  have h12 : InteractingSLE.Exist.Theorem12Statement.{0} := InteractingSLE.Wire.T14Asm7.h12
  have h13 : InteractingSLE.Exist.Theorem13Statement.{0} := InteractingSLE.Wire.T14Asm7.h13
  have hPP := InteractingSLE.Wire.walkProperRegStatements_of_thm12_thm13 h12 h13 h12 h13
  have hNR := InteractingSLE.Theorem14.WalkPiece.rightWalkNegRealRegStatement_of_theorem13 hPP.1 h13
  filter_upwards [InteractingSLE.AuditFix.frontierBridge_holds (dual K) (dual_pos hK)
      (dual_lt_four hK) b.value b.changes hb P h hgff _ _ hcf hζ E
      (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    contactOrder_closed.{0} (dual K) (dual_pos hK) (dual_lt_four hK) b.value b.changes hb P h hgff _ _
      hcf hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    noContinuum_closed.{0} (dual K) (dual_pos hK) (dual_lt_four hK) b.value b.changes hb P h hgff _ _
      hcf hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    hNR (dual K) (dual_pos hK) (dual_lt_four hK) b.value b.changes hb P h hgff _ _
      hcf hζ E (fun s hs => (hE s hs).1) (fun s hs => (hE s hs).2),
    walks_in_range hK P b h X E hb hgff hcf hlife hE]
    with ω hω hco hnc hneg hin
  obtain ⟨⟨⟨γR, hR1, hR2, hR3, hR4, hR0, hRr⟩, ⟨γL, hL1, hL2, hL3, hL4, hL0, hLr⟩⟩, -⟩ := hω
  have hγR : InteractingSLE.Supp9B.IsProperCurve γR := ⟨hR1, hR2, hR3, hR4⟩
  have hγL : InteractingSLE.Supp9B.IsProperCurve γL := ⟨hL1, hL2, hL3, hL4⟩
  have hfR : InteractingSLE.Theorem14.GB11.IsCompleteSimpleFlow γR :=
    ⟨hR1, hR2, hR0, fun t => hR3 t, hR4⟩
  have hfL : InteractingSLE.Theorem14.GB11.IsCompleteSimpleFlow γL :=
    ⟨hL1, hL2, hL0, fun t => hL3 t, hL4⟩
  have eR : boundaryWalkSet (dual K) b E .right ω = range γR := (walk_right _ _ _ _).trans hRr.symm
  have eL : boundaryWalkSet (dual K) b E .left ω = range γL := (walk_left _ _ _ _).trans hLr.symm
  obtain ⟨⟨hRK, hRside⟩, ⟨hLK, hLside⟩⟩ := hin
  rw [eR] at hRK hRside
  rw [eL] at hLK hLside
  have hnoSeg : ∀ a b : ℝ≥0, a < b → ¬ γR '' Icc a b ⊆ range γL := by
    intro a b' hab hsub
    have hS : γR '' Icc a b' ⊆ range γR ∩ range γL := fun z hz =>
      ⟨image_subset_range _ _ hz, hsub hz⟩
    rw [hRr, hLr] at hS
    have hsing := hnc _ hS (isPreconnected_Icc.image _ hR1.continuousOn)
    exact hab.ne (hR2 (hsing ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩ ⟨b', ⟨hab.le, le_rfl⟩, rfl⟩))
  have hdL : Disjoint (range γL) (InteractingSLE.rightSideOf (range γR)) := by
    rw [Set.disjoint_left]
    intro z hzL hzR
    exact (Set.eq_empty_iff_forall_notMem.1 hRside) z ⟨hLK hzL, hzR⟩
  have hdR : Disjoint (range γR) (InteractingSLE.leftSideOf (range γL)) := by
    rw [Set.disjoint_left]
    intro z hzR hzL
    exact (Set.eq_empty_iff_forall_notMem.1 hLside) z ⟨hRK hzR, hzL⟩
  have hneg' : ∀ x : ℝ, x < 0 → (x : ℂ) ∈ range γR → (x : ℂ) ∈ range γL :=
    InteractingSLE.Theorem14.GW3SidedProof.neg_real_mem_of_frontier hγR
      (InteractingSLE.Theorem14.GW3SidedProof.isClosed_range_of_isProperCurve hγL hL0) hRK hLside
      (by rw [hRr]; exact hneg)
  have hU : ∀ C ∈ InteractingSLE.betweenComponents (range γR) (range γL),
      InteractingSLE.Theorem14.GW3.HasOrientedUniformizer (range γR) (range γL) C := fun C hC =>
    InteractingSLE.Theorem14.GW3SidedProof.hasOrientedUniformizer_of_touching hγR hR0 hγL hL0 hdR hneg' hC
  exact ⟨γR, γL, hγR, hγL, hR0, hL0, eR.symm, eL.symm,
    InteractingSLE.Theorem14.PocketMirror.pocketShapeDetStatement γR γL hfR hfL
      (hco γR γL hRr hLr hfR hfL) hnoSeg hdL hdR (fun C hC => Or.inr (hU C hC)), hU⟩

end IGBlueprint.Lib.N15_1
