import IGBlueprint.Lib.N47_2FinLawSit
import IGBlueprint.Lib.N47_2FinLawKer
import IGBlueprint.Lib.N47_2FinLawMak
import IGBlueprint.Lib.N47_2FinLawUnq
import IGBlueprint.Lib.N19_1CorKer

/-!
# Node 47.2, step `LawStep`: the cells given the histories of the walks

`ae_cel`: each component between the walks is a cell with its component charts. `knl_good`: **given the histories of the walks the cells are
good** (Theorem 1.4 of the first paper, with the normalized charts).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint IGBlueprint.Lib
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin (tipPlan tipSteps)
open InteractingSLE.Theorem14.WalkBdry (ordOf IsNormChart)
open InteractingSLE.Theorem14.WalkMean (walkRuns)
open InteractingSLE (betweenComponents IsComponentChart)

variable {K : ℝ} {b : Steps} {X : HField → Stage} {E : InteractingSLE.ExplSpec → ℕ → HField → (ℝ≥0 → ℝ) × ℝ≥0∞}

theorem rgt_eq (ω : HField) : rgt (dual K) b.value b.changes E ω = ph (dual K) b.value b.changes E true ω :=
  (InteractingSLE.Theorem14.WalkMean.physSet_eq_physOf _ _ _ _ _).symm

theorem lft_eq (ω : HField) : lft (dual K) b.value b.changes E ω = ph (dual K) b.value b.changes E false ω :=
  (InteractingSLE.Theorem14.WalkMean.physSet_eq_physOf _ _ _ _ _).symm

/-- **Each component between the walks is a cell.** -/
theorem ae_cel (hK : 4 < K) (hb : b.valid) [IsProbabilityMeasure b.law]
    (S : Setting (dual K) b.value b.changes b.law (fun ω => ω) (fun t ω => (X ω).W t) (fun ω => (X ω).life) E)
    (hP : ∀ᵐ ω ∂b.law, Pth K b X E ω) :
    ∀ᵐ ω ∂b.law, ∀ V ∈ betweenComponents (wks K b ω).2.finiteTrace (wks K b ω).1.finiteTrace, ∀ ch,
      IsComponentChart (wks K b ω).2.finiteTrace (wks K b ω).1.finiteTrace V ch → ∃ C, Cel (wks K b ω).1 (wks K b ω).2 V ch C := by
  filter_upwards [hP, N15_1.ae_context b.law b (fun ω => ω) X E hK hb S.gff S.flow (hP.mono fun _ h => ⟨h.nice.2.1, h.nice.1⟩)
    fun s hs => ⟨S.hist s hs, S.reg s hs⟩] with ω h ⟨⟨γR, γL, heR, heL, hfR, hfL⟩, hf⟩ V hV ch hch
  have hfront := h.tri.order
  have hLe : (wks K b ω).1.finiteTrace = boundaryWalkSet (dual K) b E .left ω := h.lft.trans (N15_1.walk_left _ _ _ _).symm
  have hRe : (wks K b ω).2.finiteTrace = boundaryWalkSet (dual K) b E .right ω := h.rgt.trans (N15_1.walk_right _ _ _ _).symm
  obtain ⟨-, -, -, -, hB, hshape, -⟩ := hf γR γL heR heL hfR hfL
  have hpR := N15_1.properCurve_of_flow hfR
  have hpL := N15_1.properCurve_of_flow hfL
  have hR0 : γR 0 = 0 := hfR.2.2.1
  have hL0 : γL 0 = 0 := hfL.2.2.1
  have hLc : (wks K b ω).1 = N15_1.chordOf hpL := N17_1Fin.chord_ext hfront.1 (N15_1.chordOf_simple hpL) hfront.2.2.1
    (N15_1.chordOf_halfChord hpL hL0) (by rw [N15_1.chordOf_finiteTrace, heL, hLe])
  have hRc : (wks K b ω).2 = N15_1.chordOf hpR := N17_1Fin.chord_ext hfront.2.1 (N15_1.chordOf_simple hpR) hfront.2.2.2.1
    (N15_1.chordOf_halfChord hpR hR0) (by rw [N15_1.chordOf_finiteTrace, heR, hRe])
  have eR : range γR = (wks K b ω).2.finiteTrace := heR.trans hRe.symm
  have eL : range γL = (wks K b ω).1.finiteTrace := heL.trans hLe.symm
  have hV' : V ∈ betweenComponents (range γR) (range γL) := by rw [eR, eL]; exact hV
  obtain ⟨s, t, u, v, hs⟩ := hshape.1 V hV'
  have hgap := (N15_1.chord_gap_of hpL hpR hL0 hR0 hB.2.2.1 hV' hs).1
  rw [← hLc, ← hRc] at hgap
  refine ⟨N15_1.chamberOf γR V s u, hV, hgap, rfl, hch, ?_⟩
  obtain ⟨p₀, hp₀, -, -⟩ := hch.2.2.2.2.1 0
  rw [Complex.ofReal_zero] at hp₀
  refine ⟨p₀, hp₀, ?_⟩
  show pt p₀ = pt (γR s)
  rw [hshape.2.1 V hV' s t u v hs ch (by rw [eR, eL]; exact hch) p₀ hp₀]

/-- The data of the first paper in the chart of a cell. -/
theorem Dat.of (hK : 0 < K) {L R : Curve} {sp : SphereMap} {g : ℂ → ℂ} (hG : Geom L R sp g) {ch : InteractingSLE.Chart} (hg : ∀ z ∈ H, g z = ch.2.1 z) {OL OR : Set ℂ}
    {bC : ℝ → ℝ} {jC : Finset ℝ} (h1 : InteractingSLE.IsPiecewiseConstantBoundaryData bC jC)
    (h2 : InteractingSLE.IsComponentBoundaryData (dual K) b.value OR OL ch.2.1 bC jC) : Dat K b OL OR g ⟨bC, jC⟩ := by
  refine ⟨h1, fun s x hx hn => ?_⟩
  have ht : Tendsto ch.2.1 (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 (g x)) := by
    refine ((hG.gcont (x : ℂ) (real_cl x)).mono_left (nhdsWithin_mono _ subset_closure)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using hg z hz
  obtain ⟨h3, h4⟩ := h2 x hn (g x) ht
  have hx' : 0 < s.sign * x := hx
  cases s
  · have h5 : x < 0 := by
      have : 0 < (-1 : ℝ) * x := hx'
      linarith
    have h6 := h4 h5
    rw [N17_1Fin.lam_shift hK] at h6
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show bC x = -(-1) * lam K
      rw [h6, ite_eq_left (show g x ∈ OL from h)]; simp
    · exact h6.trans (ite_eq_right (show g x ∉ OL from h))
  · have h5 : 0 < x := by
      have : 0 < (1 : ℝ) * x := hx'
      linarith
    have h6 := h3 h5
    rw [N17_1Fin.lam_shift hK] at h6
    refine ⟨fun h => ?_, fun h => ?_⟩
    · show bC x = -1 * lam K
      rw [h6, ite_eq_left (show g x ∈ OR from h)]; simp
    · exact h6.trans (ite_eq_right (show g x ∉ OR from h))

/-- **The cells are good given the histories of the walks.** -/
theorem knl_good (hK : 4 < K) (p : Word × ℝ) (ha : (tipB K p).permits (dual K) tipPlan) [IsProbabilityMeasure (tipB K p).law]
    (S : Setting (dual K) (tipB K p).value (tipB K p).changes (tipB K p).law (fun ω => ω) (fun t ω => (X ω).W t) (fun ω => (X ω).life) E)
    (hP : ∀ᵐ ω ∂(tipB K p).law, Pth K (tipB K p) X E ω)
    (hlaw : HasLawOn (tipB K p).law (fun ω => (X ω).path) (chordal K ((tipB K p).innerWord K))) :
    ∀ᵐ ω₀ ∂(tipB K p).law, GoodAt K p (wks K (tipB K p) ω₀).1 (wks K (tipB K p) ω₀).2
      (knl (dual K) (tipB K p).value (tipB K p).changes (tipB K p).law E ω₀) := by
  have hK0 : 0 < K := by linarith
  have hb : (tipB K p).valid := N47_2Fin.tipSteps_valid _ _
  filter_upwards [hP, ae_cel hK hb S hP, ae_site hK hb ha S hP hlaw, pin_all S, pinned S,
    CondKernelAe.ae_ae_condExpKernel (m := InteractingSLE.Theorem14.WalkLaw.jointPast (dual K) (tipB K p).value (tipB K p).changes E) hP]
    with ω₀ h0 hcel ⟨A, hS⟩ hpin ⟨T, hC, WC, ζC, hdata, hind⟩ hPν
  set L := (wks K (tipB K p) ω₀).1 with hL
  set R := (wks K (tipB K p) ω₀).2 with hR
  set ν := knl (dual K) (tipB K p).value (tipB K p).changes (tipB K p).law E ω₀ with hν
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hf : frontierOrder L R ((X ω₀).path.map exchange) := hS.front
  rw [rgt_eq, lft_eq, ← h0.lft, ← h0.rgt] at hdata hind
  have hX : ∀ᵐ ω ∂ν, IGBlueprint.Lib.N16_1Fin.Nice (X ω) ∧ (∀ t : ℝ≥0, 0 < t → (X ω).η t ≠ 0) ∧ out K p ω = (X ω).path.map exchange :=
    hPν.mono fun ω h => ⟨h.nice, h.away, by unfold out; rw [h.path]⟩
  -- one component
  have hone : ∀ V ∈ betweenComponents R.finiteTrace L.finiteTrace, ∃ C, Cel L R V (T V).1 C := fun V hV => by
    refine hcel V hV _ ?_
    have h1 := (hdata V hV).1.1
    rw [show InteractingSLE.Theorem14.WalkMean.physOf (InteractingSLE.boundaryWalkSpec (tipB K p).value (tipB K p).changes (-(Real.pi / 2)) true)
        (walkRuns (dual K) (tipB K p).value (tipB K p).changes E ω₀).1 = R.finiteTrace from (rgt_eq ω₀).trans h0.rgt.symm,
      show InteractingSLE.Theorem14.WalkMean.physOf (InteractingSLE.boundaryWalkSpec (tipB K p).value (tipB K p).changes (Real.pi / 2) false)
        (walkRuns (dual K) (tipB K p).value (tipB K p).changes E ω₀).2 = L.finiteTrace from (lft_eq ω₀).trans h0.lft.symm] at h1
    exact h1
  have hdat : ∀ V ∈ betweenComponents R.finiteTrace L.finiteTrace, ∀ sp g, Geom L R sp g → (∀ z ∈ H, g z = (T V).1.2.1 z) →
      ∃ T', Follows L R g (fun z => -(T V).1.2.2 ((T V).1.2.1 z)) T' := fun V hV sp g hG hg => by
    obtain ⟨C, hCl⟩ := hone V hV
    exact hpin L R _ hf h0.lft h0.rgt V _ C hCl _ (hdata V hV).1 sp g hG hg
  -- the law in one component
  have hlawc : ∀ V ∈ betweenComponents R.finiteTrace L.finiteTrace, ∀ n, planeList n ∈ V → ∀ c, Rel K p L R n c →
      c.f '' H = V ∧ HasLawOn ν (c.act K) (c.v.field K) ∧ (∀ᵐ ω ∂ν, Drn K p c ω) ∧
        ∃ Ψ : HField → HField, Measurable Ψ ∧ ∀ ω, c.act K ω = Ψ (hC V ω) := fun V hV n hn c hc => by
    obtain ⟨C, hCl⟩ := hone V hV
    obtain ⟨sp, g, hG, hg, g0, g1⟩ := hCl.geom hf
    obtain ⟨T', hT'⟩ := hdat V hV sp g hG hg
    obtain ⟨hU, k0, k1, β, hβ, hgc, hac⟩ := hc.same hf hCl hn hG hg hT'
    obtain ⟨-, htr, ⟨bC, jC, hbC, hbd, hgf⟩, hW, ht⟩ := hdata V hV
    have hD : Dat K (tipB K p) _ _ g ⟨bC, jC⟩ := Dat.of hK0 hG hg hbC hbd
    have hfill := hS.fill hK hG hD
    refine ⟨hU, cell_law (X := X) (bC := ⟨bC, jC⟩) hK hf hc hCl hβ hU k0 k1 (fun z hz => (hg z hz).symm.trans (hgc z (subset_closure hz))) hac hbC hfill.1
      (fun x hx hn hn' => hS.outer_same hG hD hβ hgc hc.wrd hx hn hn') htr hgf hW (ht.mono fun ω h => h.2) hX⟩
  refine ⟨fun hI n ⟨V, hV, hn⟩ => ?_, fun n ⟨V, hV, hn⟩ c hc => ?_, fun s hs c hc => ?_⟩
  · obtain ⟨C, hCl⟩ := hone V hV
    obtain ⟨sp, g, hG, hg, g0, g1⟩ := hCl.geom hf
    obtain ⟨T', hT'⟩ := hdat V hV sp g hG hg
    obtain ⟨-, htr, ⟨bC, jC, hbC, hbd, hgf⟩, hW, ht⟩ := hdata V hV
    have hD : Dat K (tipB K p) _ _ g ⟨bC, jC⟩ := Dat.of hK0 hG hg hbC hbd
    obtain ⟨v, v1, v2, -, v4⟩ := hS.exists_word hK hG hD
    have himg : g '' H = V := by
      refine Subset.antisymm ?_ fun z hz => ⟨(T V).1.1 z, hCl.cht.2.1 hz, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        rw [hg z hz]; exact hCl.cht.2.2.1 hz
      · rw [hg _ (hCl.cht.2.1 hz)]; exact hCl.cht.2.2.2.1.1 hz
    have hac : ContinuousOn (fun z => -(T V).1.2.2 ((T V).1.2.1 z)) H :=
      (hCl.cht.2.2.2.2.2.1.comp hCl.conf.1.continuousOn hCl.cht.2.2.1).neg
    obtain ⟨i, hi, c, h1, -, h3, -⟩ := exists_code hf hG hT' hac hI (by rw [himg]; exact hn) v1 v2 v4
    obtain ⟨z, hz, e⟩ : planeList n ∈ g '' H := by rw [himg]; exact hn
    exact ⟨i, hi, c, h1, z, hz, (h3 z (subset_closure hz)).trans e⟩
  · obtain ⟨-, h1, h2, -⟩ := hlawc V hV n hn c hc
    exact ⟨h1, h2⟩
  · choose V hV hn using hs
    choose hU h1 h2 Ψ hΨ hΨe using fun n (hn' : n ∈ s) => hlawc (V n hn') (hV n hn') n (hn n hn') (c n) (hc n hn')
    have hinj : Function.Injective fun n : s => (⟨V n n.2, hV n n.2⟩ : betweenComponents R.finiteTrace L.finiteTrace) := by
      have key : ∀ n (hn' : n ∈ s) m (hm' : m ∈ s), n < m → V n hn' ≠ V m hm' := fun n hn' m hm' hnm e => by
        have h3 : planeList n ∈ (c m).f '' H := by rw [hU m hm', ← e]; exact hn n hn'
        obtain ⟨z, hz, e2⟩ := h3
        exact (hc m hm').first n hnm z hz e2
      intro n m e
      have e' : V n n.2 = V m m.2 := congrArg Subtype.val e
      rcases lt_trichotomy n.1 m.1 with h3 | h3 | h3
      · exact absurd e' (key _ _ _ _ h3)
      · exact Subtype.ext h3
      · exact absurd e'.symm (key _ _ _ _ h3)
    refine ((hind.precomp hinj).comp (fun n x => Ψ n.1 n.2 x.1) fun n => (hΨ n.1 n.2).comp measurable_fst).congr fun n => ?_
    exact Eventually.of_forall fun ω => (hΨe n.1 n.2 ω).symm

end IGBlueprint.Lib.N47_2FinLaw
