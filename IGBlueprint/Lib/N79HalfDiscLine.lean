import IGBlueprint.Lib.N14_1InitialCoupling
import IGBlueprint.Lib.N14_1Pair
import IGBlueprint.Lib.N5_2FinD
import IGBlueprint.Lib.N5_2CenterField
import IGBlueprint.Lib.N5_2MappedNest
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N6_3Nest
import IGBlueprint.Lib.ExtWangWuLevelFollow
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N4_1ReferenceDilation
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N7_1Flow
import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N25_2GffLaw
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N6_3FinNull

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

/-!
The boundary line stopped on leaving a half disc is a function of the field in that half disc.
From node 4.1 on nests of half discs centred off the starting point, and a limit in the radius.
-/

namespace IGBlueprint.Lib.HalfDiscLine

open IGBlueprint IGBlueprint.Lib

local notation "I" => unitInterval

/-! ### Half disc caps with a real centre `a`, `|a| < r` -/

def disc (a r : ℝ) : Set ℂ := QuantumZipper.H ∩ Metric.ball (a : ℂ) r

theorem isOpen_disc (a r : ℝ) : IsOpen (disc a r) := QuantumZipper.isOpen_H.inter Metric.isOpen_ball

def cap (a r : ℝ) : Cap :=
  ⟨a - r, a + r, (N6_3Nest.arc r).map (translate (a : ℂ)), win (disc a r)⟩

theorem points_cap (a r : ℝ) : points (cap a r).inside = disc a r := (isOpen_disc a r).interior_eq

theorem translate_pt (a z : ℂ) : translate a (pt z) = pt (z + a) := rfl

theorem translate_injective (a : ℂ) : Function.Injective (translate a) := by
  intro p q h
  have h' := congrArg (translate (-a)) h
  have e : ∀ x : Sph, translate (-a) (translate a x) = x := by
    intro x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
        change pt (z + a + -a) = pt z
        rw [add_neg_cancel_right]
  rwa [e, e] at h'

theorem image_disc (a r : ℝ) : (fun z : ℂ => z + (a : ℂ)) '' halfDisk r = disc a r := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, ?_⟩
    · change 0 < (z + (a : ℂ)).im
      simpa [halfDisk, QuantumZipper.H, IGBlueprint.H] using hz.1
    · have h := hz.2
      rw [Metric.mem_ball, dist_zero_right] at h
      rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
  · intro hw
    refine ⟨w - a, ⟨?_, ?_⟩, sub_add_cancel _ _⟩
    · have h : 0 < w.im := hw.1
      change 0 < (w - (a : ℂ)).im
      simpa using h
    · have h := hw.2
      rw [Metric.mem_ball, dist_eq_norm] at h
      rwa [Metric.mem_ball, dist_zero_right]

theorem onSphere_cap (a r : ℝ) :
    onSphere (cap a r).inside = translate (a : ℂ) '' onSphere (N6_3Nest.semiCap r).inside := by
  show pt '' points (cap a r).inside = translate (a : ℂ) '' onSphere (hCap r)
  rw [points_cap, N6_3Nest.onSphere_hCap, ← image_disc, image_image, image_image]
  rfl

theorem trace_cap (a r : ℝ) :
    (cap a r).edge.trace = translate (a : ℂ) '' (N6_3Nest.semiCap r).edge.trace :=
  N30_2Trace.trace_map _ (N30_2Trace.continuous_translate _)

theorem cap_valid {a r : ℝ} (ha : |a| < r) : (cap a r).valid := by
  have hr : 0 < r := (abs_nonneg a).trans_lt ha
  have hC := N6_3Nest.semiCap_valid hr
  have hT := N30_2Trace.continuous_translate (a : ℂ)
  have hTi := translate_injective (a : ℂ)
  have ha1 := (abs_lt.1 ha).1
  have ha2 := (abs_lt.1 ha).2
  obtain ⟨hs, h0, h1⟩ := ExtWangWuLevel.map_simple (N6_3Nest.arc_simple hr) hT hTi
  have hstart : (cap a r).edge.start = realPt (a - r) := by
    refine h0.trans ?_
    rw [show (N6_3Nest.arc r).run 0 = realPt (-r) from N6_3Nest.arc_start r]
    change pt (((-r : ℝ) : ℂ) + a) = pt ((a - r : ℝ) : ℂ)
    congr 1
    push_cast
    ring
  have hfin : (cap a r).edge.finish = realPt (a + r) := by
    refine h1.trans ?_
    rw [show (N6_3Nest.arc r).run 1 = realPt r from N6_3Nest.arc_finish r]
    change pt ((r : ℂ) + a) = pt ((a + r : ℝ) : ℂ)
    congr 1
    push_cast
    ring
  have he : (cap a r).edge = Curve.ofFun (pt ∘ fun s => N6_3Nest.arcF r s + a) := by
    change (N6_3Nest.arc r).map (translate (a : ℂ)) = _
    unfold N6_3Nest.arc
    rw [N5_2.map_ofFun (F := pt ∘ N6_3Nest.arcF r)
      (OnePoint.continuous_coe.comp (N6_3Nest.continuous_arcF r)).continuousOn hT]
    rfl
  have hopen : (cap a r).edge.openTrace ⊆ half := by
    rintro _ ⟨s, hsI, rfl⟩
    have hs' : s ∈ I := ⟨hsI.1.le, hsI.2.le⟩
    have htr : (cap a r).edge.run s ∈ translate (a : ℂ) '' (N6_3Nest.arc r).trace := by
      rw [← N30_2Trace.trace_map _ hT]
      exact ⟨s, hs', rfl⟩
    obtain ⟨y, hy, hye⟩ := htr
    obtain ⟨u, hu, rfl⟩ := N6_3Nest.mem_arc_trace hy
    have him : 0 ≤ (N6_3Nest.arcF r u).im := N6_3Nest.arcF_im_nonneg hr.le hu
    rcases lt_or_eq_of_le him with hpos | h00
    · refine ⟨N6_3Nest.arcF r u + a, ?_, hye⟩
      change 0 < (N6_3Nest.arcF r u + (a : ℂ)).im
      simpa using hpos
    · exfalso
      have hn := N6_3Nest.norm_arcF hr.le u
      have hre : (N6_3Nest.arcF r u).re = r ∨ (N6_3Nest.arcF r u).re = -r := by
        have : |(N6_3Nest.arcF r u).re| = r := by
          rw [Complex.abs_re_eq_norm.2 h00.symm, hn]
        rcases abs_cases (N6_3Nest.arcF r u).re with h | h
        · exact Or.inl (by linarith [h.1])
        · exact Or.inr (by linarith [h.1])
      have hz : ∀ x : ℝ, (N6_3Nest.arcF r u).re = x → pt (N6_3Nest.arcF r u + a) = realPt (x + a) := by
        intro x hx
        show pt _ = pt _
        congr 1
        refine Complex.ext ?_ ?_
        · simp [hx]
        · simp [← h00]
      have hrun : (cap a r).edge.run s = pt (N6_3Nest.arcF r u + a) := hye.symm
      have hinj : InjOn (cap a r).edge.run I := hs
      rcases hre with hx | hx
      · have h2 : (cap a r).edge.run s = (cap a r).edge.run 1 := by
          rw [hrun, hz r hx, show (cap a r).edge.run 1 = realPt (a + r) from hfin, add_comm r a]
        exact hsI.2.ne (hinj hs' ⟨zero_le_one, le_rfl⟩ h2)
      · have h2 : (cap a r).edge.run s = (cap a r).edge.run 0 := by
          rw [hrun, hz (-r) hx, show (cap a r).edge.run 0 = realPt (a - r) from hstart, neg_add_eq_sub]
        exact hsI.1.ne' (hinj hs' ⟨le_rfl, zero_le_one⟩ h2)
  have hderiv : ∀ t ∈ I, derivWithin (fun s => N6_3Nest.arcF r s + (a : ℂ)) I t =
      N6_3Nest.arcF r t * (-(π : ℂ) * Complex.I) := by
    intro t ht
    rw [derivWithin_add_const]
    exact N6_3Nest.derivWithin_arcF r ht
  have hpsc : PieceSmoothCrosscut (cap a r).edge := by
    refine ⟨⟨hs, hopen, ?_, ?_⟩, fun s => N6_3Nest.arcF r s + a,
      ((N6_3Nest.continuous_arcF r).add continuous_const).continuousOn,
      fun x hx y hy h => N6_3Nest.injOn_arcF hr hx hy (add_right_cancel h), he,
      ⟨1, fun i => (i : ℝ), Nat.strictMono_cast, Nat.cast_zero, Nat.cast_one,
        fun _ _ => ((N6_3Nest.contDiff_arcF r).add contDiff_const).contDiffOn⟩, ?_, ?_⟩
    · rw [hstart]; exact N17_2Far.pt_real_mem _
    · rw [hfin]; exact N17_2Far.pt_real_mem _
    · rw [hderiv 0 ⟨le_rfl, zero_le_one⟩, N6_3Nest.arcF_zero]
      simp [hr.ne', Real.pi_ne_zero]
    · rw [hderiv 1 ⟨zero_le_one, le_rfl⟩, N6_3Nest.arcF_one]
      simp [hr.ne', Real.pi_ne_zero]
  refine N5_2.mapped_cap_valid hC (F := translate (a : ℂ)) hT.continuousOn hTi.injOn ?_ ?_
    (onSphere_cap a r) (trace_cap a r) ?_ (by change a - r < 0; linarith)
    (by change 0 < a + r; linarith) hpsc hstart hfin
  · rintro ⟨x, hx, h⟩
    have : x = pole := hTi (h.trans rfl)
    exact hC.2.2.2.2.2.2.2 (this ▸ hx)
  · rintro _ ⟨z, hz, rfl⟩
    rw [points_cap] at hz
    exact ⟨z, hz.1, rfl⟩
  · show realPt '' Icc (a - r) (a + r) = translate (a : ℂ) '' (realPt '' Icc (-r) r)
    have e : ∀ x : ℝ, translate (a : ℂ) (realPt x) = realPt (x + a) := fun x => by
      show pt ((x : ℂ) + a) = pt ((x + a : ℝ) : ℂ)
      rw [Complex.ofReal_add]
    rw [image_image]
    simp only [e]
    rw [show (fun x => realPt (x + a)) = realPt ∘ fun x => x + a from rfl, image_comp,
      image_add_const_Icc, neg_add_eq_sub, add_comm r a]

theorem cap_within {a r₁ r₂ : ℝ} (h₁ : |a| < r₁) (h : r₁ < r₂) : (cap a r₁).within (cap a r₂) := by
  have hr : 0 < r₁ := (abs_nonneg a).trans_lt h₁
  refine N5_2.mapped_cap_within (N6_3Nest.semiCap_valid (hr.trans h))
    (N6_3Nest.semiCap_within hr h) (F := translate (a : ℂ))
    (N30_2Trace.continuous_translate _).continuousOn (translate_injective _).injOn
    (onSphere_cap a r₁) (onSphere_cap a r₂) (trace_cap a r₂) ?_ ?_
  · show a - r₂ < a - r₁
    linarith
  · show a + r₁ < a + r₂
    linarith

/-! ### One radius -/

/-- Node 4.1 with identity launches: the line stopped on the inner arc is read in the middle cap. -/
theorem read_word {N : Nest} (hN : N.valid) {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ready) :
    ∃ G : Fld N.middle.inside → Curve, Measurable G ∧
      ∀ᵐ H ∂w.field k, G (restrictField N.middle.inside H) = (graphPath k w H).through N.inner.edge.trace ∧
        (graphPath k w H).start = pt 0 ∧ (graphPath k w H).trace ⊆ closure half := by
  obtain ⟨_, G, hG, hA, -⟩ := (n4_1 k hk).1 N _ _ hN
    (N37_3.idLaunch_valid hN hw) (N37_3.idLaunch_valid hN hw) (N37_3.idLaunch_matches N k w)
  refine ⟨G, hG, ?_⟩
  have hpath := N14_1.pathOf_graphPath hk hw.1 (N14_1.hasLawOn_id (w.field k))
  have hreg : ∀ᵐ z ∂paired k w, z.1.start = pt 0 ∧ z.1.trace ⊆ closure half := by
    refine ae_of_ae_map (μ := paired k w) measurable_fst.aemeasurable
      (p := fun c : Curve => c.start = pt 0 ∧ c.trace ⊆ closure half) ?_
    rw [N15_6.paired_fst hk hw.1]
    have hstart := N4_3Start.ae_start hk hw.1 (PathMeasurable.aemeasurable_path hk hw.1)
    simpa only [realPt, Complex.ofReal_zero] using hstart.and (N3_2.ae_trace hk hw.1)
  have hFG := (N15_6.fieldGraph_graphPath hk hw.1).2
  have h' : ∀ᵐ z ∂paired k w, G (restrictField N.middle.inside z.2) =
      (graphPath k w z.2).through N.inner.edge.trace ∧
      (graphPath k w z.2).start = pt 0 ∧ (graphPath k w z.2).trace ⊆ closure half := by
    filter_upwards [hA.1, hreg, hFG] with z hz hreg' hg
    rw [N37_3.localField_id hN k w z.2, N37_3.segment_id hN w hreg'.1 hreg'.2] at hz
    rw [hg]
    exact ⟨hz, hreg'⟩
  rw [← hpath.2] at h'
  exact ae_of_ae_map hpath.1 h'

/-! ### Facts on the half-plane field -/

theorem locInt_mean {b : Steps} (hb : b.valid) : LocallyIntegrableOn b.mean (points hWin) :=
  ContinuousOn.locallyIntegrableOn
    (fun z hz => ((N25_6Fin.mean_spec hb).1 z hz).1.continuousAt.continuousWithinAt)
    QuantumZipper.isOpen_H.measurableSet

theorem prob_steps {b : Steps} (hb : b.valid) : IsProbabilityMeasure b.law :=
  N25_2.isProbabilityMeasure_gffLaw N37_3.hWin_adm (locInt_mean hb)

theorem gff_steps {b : Steps} (hb : b.valid) : InteractingSLE.IsGFFWithBoundaryData b.law id b.value b.changes := by
  refine ⟨measurable_id, fun u₀ hu₀ => ?_⟩
  have he : EqOn u₀ b.mean QuantumZipper.H :=
    InteractingSLE.Impl.eqOn_of_isBoundedHarmonicExtension b.changes.finite_toSet
      (N25_6Fin.mean_spec hb) hu₀
  have h := (N25_2.gff_gffLaw N37_3.hWin_adm (locInt_mean hb)).2.2
  have e : (fun φ (f : HField) => f φ - ∫ z, u₀ z * φ z) = fun φ (f : HField) => f φ - ∫ z, b.mean z * φ z := by
    funext φ f
    rw [N7_1F.integral_congr_H he φ]
  show LQGMetric.IsZBGFFProcess _ (fun φ (f : HField) => f φ - ∫ z, u₀ z * φ z) b.law
  rw [e]
  exact h

theorem tendsto_part (c : Curve) {t : ℕ → ℝ} {T : ℝ} (h : Tendsto t atTop (𝓝 T)) :
    Tendsto (fun n => c.part 0 (t n)) atTop (𝓝 (c.part 0 T)) := by
  simp only [CurveMeas.part_eq_partOf]
  have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  exact ((CurveBorel.continuous_ofRaw.comp CurveMeas.continuous_partOf).tendsto (c.rep, 0, T)).comp
    (tendsto_const_nhds.prodMk_nhds (h0.prodMk_nhds h))

/-! ### The stop in the limit of the radius -/

/-- Open half disc about `-c`, relative to the closed half plane. -/
def openCap (c r : ℝ) : Set Sph := pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < r}

/-- Its circular arc. -/
def rim (c r : ℝ) : Set Sph := pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ = r}

theorem tendsto_through {η : Curve} {x c ε : ℝ} (hstart : η.start = pt (x : ℂ))
    (htr : η.trace ⊆ closure half) {ρ : ℕ → ℝ} (hx : ∀ n, |x + c| < ρ n) (hρ : ∀ n, ρ n < ε)
    (hlim : Tendsto ρ atTop (𝓝 ε)) :
    Tendsto (fun n => η.through (rim c (ρ n))) atTop (𝓝 (η.through (openCap c ε)ᶜ)) := by
  set T := η.firstTime (openCap c ε)ᶜ with hT
  set t := fun n => η.firstTime (rim c (ρ n)) with ht
  have hbdd : ∀ A : Set Sph, BddBelow (insert (1 : ℝ) {s ∈ I | η.run s ∈ A}) := fun A =>
    ⟨0, by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]⟩
  have hrun : ContinuousOn η.run I := N1_2.continuousOn_run η
  have hhalf : ∀ s ∈ I, η.run s ≠ pole → 0 ≤ (value (η.run s)).im := by
    intro s hs hp
    have hm : η.run s ∈ closure half := htr ⟨s, hs, rfl⟩
    have hcl : closure half ⊆ pt '' {z : ℂ | 0 ≤ z.im} ∪ {pole} := by
      refine closure_minimal ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact Or.inl ⟨z, le_of_lt (show 0 < z.im from hz), rfl⟩
      · have : pt '' {z : ℂ | 0 ≤ z.im} ∪ {pole} = (pt '' {z : ℂ | z.im < 0})ᶜ := by
          ext y
          induction y using OnePoint.rec with
          | infty =>
              refine iff_of_true (Or.inr rfl) ?_
              rintro ⟨z, -, h⟩
              exact OnePoint.coe_ne_infty z h
          | coe z =>
              constructor
              · rintro (⟨w, hw, h⟩ | h)
                · rintro ⟨v, hv, h'⟩
                  have e : v = w := OnePoint.coe_injective (h'.trans h.symm)
                  exact absurd (e ▸ hv : w.im < 0) (not_lt.2 hw)
                · exact absurd h (OnePoint.coe_ne_infty z)
              · intro h
                exact Or.inl ⟨z, (show 0 ≤ z.im from not_lt.1 fun hz => h ⟨z, hz, rfl⟩), rfl⟩
        rw [this]
        exact (OnePoint.isOpenEmbedding_coe.isOpenMap _
          (isOpen_lt Complex.continuous_im continuous_const)).isClosed_compl
    rcases hcl hm with ⟨z, hz, h⟩ | h
    · rw [← h]; exact hz
    · exact absurd h hp
  have hcircle : ∀ r, |x + c| < r → r < ε → ∀ s ∈ I, η.run s ∉ openCap c ε →
      ∃ s' ∈ I, s' ≤ s ∧ η.run s' ∈ rim c r := by
    intro r hr hrε s hs hout
    by_contra hcon
    push Not at hcon
    set U := pt '' Metric.ball (-(c : ℂ)) r
    set V := (pt '' Metric.closedBall (-(c : ℂ)) r)ᶜ
    have hU : IsOpen U := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
    have hV : IsOpen V :=
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
    have hUV : Disjoint U V := by
      refine disjoint_left.2 fun y hy hv => hv ?_
      exact image_mono Metric.ball_subset_closedBall hy
    have hsub : Icc (0 : ℝ) s ⊆ I := Icc_subset_Icc le_rfl hs.2
    have hconn : IsPreconnected (η.run '' Icc 0 s) := isPreconnected_Icc.image _ (hrun.mono hsub)
    have hcover : η.run '' Icc 0 s ⊆ U ∪ V := by
      rintro _ ⟨u, hu, rfl⟩
      by_cases hp : η.run u = pole
      · refine Or.inr ?_
        rw [hp]
        rintro ⟨z, -, h⟩
        exact OnePoint.coe_ne_infty z h
      have hpt : pt (value (η.run u)) = η.run u := N17_2Chart.pt_value hp
      rcases lt_trichotomy (‖value (η.run u) + c‖) r with h | h | h
      · exact Or.inl ⟨_, by rwa [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add], hpt⟩
      · exact absurd ⟨value (η.run u), ⟨hhalf u (hsub hu) hp, h⟩, hpt⟩ (hcon u (hsub hu) hu.2)
      · refine Or.inr ?_
        rintro ⟨z, hz, hze⟩
        have e : z = value (η.run u) := OnePoint.coe_injective (hze.trans hpt.symm)
        rw [e, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add] at hz
        exact absurd h (not_lt.2 hz)
    have h0 : η.run 0 ∈ U := by
      refine ⟨x, ?_, hstart.symm⟩
      rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real]
      exact hr
    have hall := hconn.subset_left_of_subset_union hU hV hUV hcover
      ⟨η.run 0, ⟨0, ⟨le_rfl, hs.1⟩, rfl⟩, h0⟩
    obtain ⟨z, hz, he⟩ := hall ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩
    have hp : η.run s ≠ pole := by
      rw [← he]; exact OnePoint.coe_ne_infty z
    have hz' : value (η.run s) = z := by rw [← he]; rfl
    refine hout ⟨z, ⟨hz' ▸ hhalf s hs hp, ?_⟩, he⟩
    rw [Metric.mem_ball, dist_eq_norm, sub_neg_eq_add] at hz
    exact hz.trans hrε
  have hle : ∀ n, t n ≤ T := by
    intro n
    refine le_csInf (insert_nonempty _ _) ?_
    rintro s (rfl | ⟨hs, hout⟩)
    · exact csInf_le (hbdd _) (mem_insert _ _)
    obtain ⟨s', hs', hle', hm⟩ := hcircle (ρ n) (hx n) (hρ n) s hs hout
    exact (csInf_le (hbdd _) (mem_insert_of_mem _ ⟨hs', hm⟩)).trans hle'
  have hT1 : T ≤ 1 := csInf_le (hbdd _) (mem_insert _ _)
  have hge : ∀ T' < T, ∀ᶠ n in atTop, T' ≤ t n := by
    intro T' hT'
    rcases lt_or_ge T' 0 with hneg | h0
    · refine Eventually.of_forall fun n => hneg.le.trans (le_csInf (insert_nonempty _ _) ?_)
      rintro s (rfl | ⟨hs, -⟩)
      exacts [zero_le_one, hs.1]
    have hsub : Icc (0 : ℝ) T' ⊆ I := Icc_subset_Icc le_rfl (hT'.le.trans hT1)
    have hin : ∀ s ∈ Icc (0 : ℝ) T', η.run s ∈ openCap c ε := by
      intro s hs
      by_contra h
      exact absurd (csInf_le (hbdd _) (mem_insert_of_mem _ ⟨hsub hs, h⟩)) (not_le.2 (hs.2.trans_lt hT'))
    have hval : ∀ s ∈ Icc (0 : ℝ) T', η.run s ≠ pole ∧ ‖value (η.run s) + c‖ < ε := by
      intro s hs
      obtain ⟨z, hz, he⟩ := hin s hs
      have hz' : value (η.run s) = z := by rw [← he]; rfl
      exact ⟨he ▸ OnePoint.coe_ne_infty z, hz' ▸ hz.2⟩
    have hcont : ContinuousOn (fun s => ‖value (η.run s) + c‖) (Icc 0 T') := by
      intro s hs
      have h1 : ContinuousWithinAt (fun u => value (η.run u)) (Icc 0 T') s :=
        (N4_5.continuousAt_value (hval s hs).1).comp_continuousWithinAt
          ((hrun s (hsub hs)).mono hsub)
      exact (h1.add continuousWithinAt_const).norm
    obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h0) hcont
    filter_upwards [hlim.eventually (lt_mem_nhds (hval m hm).2)] with n hn
    refine le_csInf (insert_nonempty _ _) ?_
    rintro s (rfl | ⟨hs, z, hz, he⟩)
    · exact hT'.le.trans hT1
    by_contra hlt
    have hs' : s ∈ Icc (0 : ℝ) T' := ⟨hs.1, (not_le.1 hlt).le⟩
    have hz' : value (η.run s) = z := by rw [← he]; rfl
    have h1 : ‖value (η.run s) + c‖ ≤ ‖value (η.run m) + c‖ := hmax hs'
    rw [hz', hz.2] at h1
    exact absurd hn (not_lt.2 h1)
  have htend : Tendsto t atTop (𝓝 T) := by
    refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => Eventually.of_forall fun n => (hle n).trans_lt hy⟩
    obtain ⟨T', h1, h2⟩ := exists_between hy
    filter_upwards [hge T' h2] with n hn
    exact h1.trans_le hn
  exact tendsto_part η htend

/-! ### The lemma -/

theorem exists_stopped_line_reader {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    (x θ c ε : ℝ) (hready : (b.word k x θ).ready) (hx : |x + c| < ε) :
    ∃ F : Fld (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε}) → Curve, Measurable F ∧
      ∀ᵐ h ∂b.law, F (restrictField (win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε}) h) =
        (b.line k x θ h).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ := by
  set D : Window := win {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} with hD
  set w := b.word k x θ with hw
  have hDo : IsOpen {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.add continuous_const)) continuous_const)
  have hDp : points D = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} := hDo.interior_eq
  have hDH : D ≤ hWin := fun z hz => by
    have h : z ∈ points D := hz
    rw [hDp] at h
    exact h.1
  -- the translated field and its law
  have hprob := prob_steps hb
  obtain ⟨η, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := x) (θ := θ) (gff_steps hb)
  obtain ⟨h', hT, -, hP⟩ := N5_2Fin.flow_path hk.1 hF
    (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have hh' : ∀ g, h' g = pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) g := fun g =>
    N5_2.translate_eq_pullAdd (hT g)
  have hlaw : HasLawOn b.law h' (w.field k) := by
    refine ⟨(measurable_snd.aemeasurable.comp_aemeasurable hP.1), ?_⟩
    rw [← N37_3.paired_snd hk.1 (show w.ordered from hready.1), ← hP.2,
      AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP.1]
    rfl
  -- the radii
  set a : ℝ := -c - x with ha
  set δ := ε - |a| with hδ
  have haε : |a| < ε := by
    rw [ha, show -c - x = -(x + c) by ring, abs_neg]
    exact hx
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set ρ : ℕ → ℝ := fun n => ε - 3 * δ / (4 * (n + 1)) with hρ
  set ρ₂ : ℕ → ℝ := fun n => ε - δ / (2 * (n + 1)) with hρ₂
  set ρ₃ : ℕ → ℝ := fun n => ε - δ / (4 * (n + 1)) with hρ₃
  have hn1 : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have h12 : ∀ n, ρ n < ρ₂ n := fun n => by
    have h : δ / (2 * (n + 1)) < 3 * δ / (4 * (n + 1)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hδ0 (hn1 n)]
    simp only [hρ, hρ₂]; linarith
  have h23 : ∀ n, ρ₂ n < ρ₃ n := fun n => by
    have h : δ / (4 * (n + 1)) < δ / (2 * (n + 1)) :=
      div_lt_div_of_pos_left hδ0 (by positivity) (by linarith [hn1 n])
    simp only [hρ₂, hρ₃]; linarith
  have h1a : ∀ n, |a| < ρ n := fun n => by
    have h : 3 * δ / (4 * (n + 1)) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    simp only [hρ]
    linarith [hδ]
  have h2ε : ∀ n, ρ₂ n < ε := fun n => by
    have : 0 < δ / (2 * (n + 1)) := by positivity
    simp only [hρ₂]; linarith
  have h1ε : ∀ n, ρ n < ε := fun n => (h12 n).trans (h2ε n)
  have hlim : Tendsto ρ atTop (𝓝 ε) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 * δ / 4)
    rw [mul_zero] at h
    have h' := h.const_sub ε
    rw [sub_zero] at h'
    refine h'.congr fun n => ?_
    simp only [hρ]
    field_simp
  -- one reader for each radius
  have key : ∀ n, ∃ F : Fld D → Curve, Measurable F ∧
      ∀ᵐ g ∂b.law, F (restrictField D g) = (b.line k x θ g).through (rim c (ρ n)) ∧
        (b.line k x θ g).start = pt (x : ℂ) ∧ (b.line k x θ g).trace ⊆ closure half := by
    intro n
    let N : Nest := ⟨cap a (ρ n), cap a (ρ₂ n), cap a (ρ₃ n)⟩
    have hN : N.valid :=
      ⟨cap_valid (h1a n), cap_valid ((h1a n).trans (h12 n)),
        cap_valid (((h1a n).trans (h12 n)).trans (h23 n)), cap_within (h1a n) (h12 n),
        cap_within ((h1a n).trans (h12 n)) (h23 n)⟩
    obtain ⟨G, hG, hae⟩ := read_word hN hk.1 hready
    let V := N.middle.inside
    have hVp : points V = disc a (ρ₂ n) := points_cap _ _
    have hVH : V ≤ hWin := fun z hz => by
      have h : z ∈ points V := hz
      rw [hVp] at h
      exact h.1
    set f : ℂ → ℂ := fun z => z + (x : ℂ) with hf
    have hfd : ∀ z, ‖deriv f z‖ ^ 2 = 1 := fun z => by
      rw [hf, deriv_add_const, deriv_id'', norm_one, one_pow]
    have hfdiff : Differentiable ℂ f := differentiable_id.add_const _
    have hfinj : Function.Injective f := add_left_injective _
    have hmD : MapsTo f (points V) (points D) := by
      intro z hz
      rw [hVp] at hz
      rw [hDp]
      refine ⟨?_, ?_⟩
      · have h : 0 < z.im := hz.1
        simpa [hf] using h
      · have h := hz.2
        rw [Metric.mem_ball, dist_eq_norm] at h
        have e : f z + (c : ℂ) = z - (a : ℂ) := by
          rw [hf, ha]; push_cast; ring
        rw [e]
        exact h.trans (h2ε n)
    have hmH : MapsTo f (points hWin) (points hWin) := by
      intro z hz
      have h : 0 < z.im := hz
      show 0 < (f z).im
      simpa [hf] using h
    set g0 : ℂ → ℝ := fun _ => θ * chi k with hg0
    obtain ⟨P, hPs, hPv, -, hPf⟩ := N4_6FieldCompose.pullAdd_rule (U := D) (V := V) (f := f)
      (b := g0) hfdiff.differentiableOn hfinj.injOn hmD continuousOn_const
    obtain ⟨Q, hQs, hQv, -, hQf⟩ := N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) (f := f)
      (b := g0) hfdiff.differentiableOn hfinj.injOn hmH continuousOn_const
    have hcomm : ∀ g : HField, pullAdd V f g0 (restrictField D g) = restrictField V (h' g) := by
      intro g
      refine DFunLike.ext _ _ fun φ => ?_
      have hφ : ∀ z, asTest hWin φ z = φ z := N4_7.asTest_apply hVH φ
      have hφ0 : ∀ z, z ∉ points V → φ z = 0 := fun z hz =>
        image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
      have hPval : ∀ y, P φ y = φ (y - x) := by
        intro y
        by_cases hy : y - x ∈ points V
        · have h := hPf φ _ hy
          rw [hfd, mul_one] at h
          simpa [hf] using h
        · rw [hφ0 _ hy]
          refine image_eq_zero_of_notMem_tsupport fun h => ?_
          obtain ⟨z, hz, rfl⟩ := hPs φ h
          exact hy (by simpa [hf] using hz)
      have hQval : ∀ y, Q (asTest hWin φ) y = φ (y - x) := by
        intro y
        by_cases hy : y - x ∈ points hWin
        · have h := hQf (asTest hWin φ) _ hy
          rw [hfd, mul_one, hφ] at h
          simpa [hf] using h
        · rw [hφ0 _ fun h => hy (hVH h)]
          refine image_eq_zero_of_notMem_tsupport fun h => ?_
          obtain ⟨z, hz, rfl⟩ := hQs _ h
          exact hy (by simpa [hf] using hz)
      have hPQ : asTest hWin (P φ) = Q (asTest hWin φ) := by
        refine DFunLike.ext _ _ fun y => ?_
        rw [N4_7.asTest_apply hDH, hPval, hQval]
      rw [hPv, N4_7.restrictField_apply hDH, N4_7.restrictField_apply hVH, hh', hQv, hPQ]
      simp only [hφ]
    have hpm : Measurable (pullAdd V f g0 : Fld D → Fld V) := by
      refine N2_3R.measurable_fld_iff.2 fun φ => ?_
      simp only [hPv]
      exact (N25_2.measurable_eval (P φ)).add_const _
    refine ⟨fun kD => (G (pullAdd V f g0 kD)).map (translate x),
      (N17_2Chart.continuous_mapCurve (N30_2Trace.continuous_translate _)).measurable.comp
        (hG.comp hpm), ?_⟩
    rw [← hlaw.2] at hae
    filter_upwards [ae_of_ae_map hlaw.1 hae] with g hg
    obtain ⟨hg1, hg2, hg3⟩ := hg
    have hline : b.line k x θ g = (graphPath k w (h' g)).map (translate x) := by
      rw [hh']
      rfl
    have hT' := N30_2Trace.continuous_translate (x : ℂ)
    have hTi := translate_injective (x : ℂ)
    have hcl : IsClosed (N.inner.edge.trace) := by
      change IsClosed ((N6_3Nest.arc (ρ n)).map (translate (a : ℂ))).trace
      rw [N30_2Trace.trace_map _ (N30_2Trace.continuous_translate _), N6_3Nest.arc_trace]
      exact ((isCompact_range (map_continuous _)).image
        (N30_2Trace.continuous_translate _)).isClosed
    have hrim : translate x '' N.inner.edge.trace = rim c (ρ n) := by
      have hρ0 : 0 ≤ ρ n := (abs_nonneg a).trans (h1a n).le
      have e : ∀ z : ℂ, z + (a : ℂ) + x + c = z := fun z => by
        rw [ha]; push_cast; ring
      change translate x '' (cap a (ρ n)).edge.trace = _
      rw [trace_cap]
      ext y
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        obtain ⟨s, hs, rfl⟩ := N6_3Nest.mem_arc_trace hu
        refine ⟨N6_3Nest.arcF (ρ n) s + a + x, ⟨?_, ?_⟩, rfl⟩
        · simpa using N6_3Nest.arcF_im_nonneg hρ0 hs
        · rw [e, N6_3Nest.norm_arcF hρ0]
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        refine ⟨pt (z + c + a), ⟨pt (z + c), N6_3Nest.pt_mem_arc_trace hz2 (by simpa using hz1), rfl⟩, ?_⟩
        show pt (z + c + a + x) = pt z
        congr 1
        rw [ha]; push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hcomm, hg1, hline, ← hrim]
      exact (N4_1.through_map_injective hT' hTi hcl _).symm
    · rw [hline]
      refine (N6_3Fin.map_start_of hT' _).trans ?_
      rw [hg2]
      exact congrArg pt (zero_add _)
    · rw [hline, N30_2Trace.trace_map _ hT']
      refine (image_mono hg3).trans ((image_closure_subset_closure_image hT').trans
        (closure_mono ?_))
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨z + x, ?_, rfl⟩
      have h : 0 < z.im := hz
      show 0 < (z + (x : ℂ)).im
      simpa using h
  choose F hFm hFae using key
  refine ⟨fun kD => limUnder atTop fun n => F n kD,
    (StronglyMeasurable.limUnder fun n => (hFm n).stronglyMeasurable).measurable, ?_⟩
  filter_upwards [ae_all_iff.2 hFae] with g hg
  refine Tendsto.limUnder_eq ?_
  have h := tendsto_through (η := b.line k x θ g) (hg 0).2.1 (hg 0).2.2
    (fun n => by
      have h := h1a n
      rwa [ha, show -c - x = -(x + c) by ring, abs_neg] at h) h1ε hlim
  exact h.congr fun n => (hg n).1.symm

end IGBlueprint.Lib.HalfDiscLine
