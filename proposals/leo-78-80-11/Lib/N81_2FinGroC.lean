import IGBlueprint.Lib.N81_2FinGroA
import IGBlueprint.Lib.GaTransport79

/-!
# Node 81.2, `GrowthAlong`: the lift of driver and force

`sameLift_of`, `forceUnique`, `driverTurn`.

Taken over from `81.2/GrowthAlong.lean` of the other group (lines 1150 to 1909), text and names unchanged; what the library has already is left out.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.QMeas
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
attribute [-instance] curveTopology
attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric

/-! ## The lift of driver and force -/

/-- PIECE (x2, proved: `grown_cut_stubMark`). The grown cut has a stub mark. -/
def GrownMark : Prop := ∀ (I J : AnnularCut) (A : DirectedPair) (s : ℝ), I.marked → I.stubMark → I.separated →
  I.ordered A → pole ∉ A.1.trace → I.growthCut A.1 s J → J.stubMark

/-- PIECE (x2, proved: `cut_lift`). One turn of the ring is one turn of the disk lift. -/
def LiftTurn : Prop := ∀ I : AnnularCut, I.marked → ∀ w ∈ I.openStrip,
  I.diskLift (w + fullTurn*Complex.I) = I.diskLift w + fullTurn*Complex.I

/-- PIECE. The tip determines the driver up to whole turns. -/
def DriverTurn : Prop := ∀ J J' : AnnularCut, J.marked → J'.marked → J'.outer = J.outer → J'.stub = J.stub →
  J'.time = J.time → J'.modulus = J.modulus → ∃ k : ℤ, J'.driver = J.driver + k*fullTurn

/-- PIECE. With the stub mark the force is determined by the stub and the driver. -/
def ForceUnique : Prop := ∀ J J' : AnnularCut, J.marked → J'.marked → J.stubMark → J'.stubMark →
  J'.outer = J.outer → J'.stub = J.stub → J'.time = J.time → J'.modulus = J.modulus → J'.driver = J.driver →
    J'.force = J.force

/-- PIECE. Both drivers read the same value of the disk lift, the one that comes from the receivers along the line. -/
def TipLimit : Prop :=
  ∀ x x' : OuterTrial, x.success → x'.success → stubGeometry x.full.1 → Lib.N15_3R.NoReturn x.full.1 → pole ∉ x.crossing.1.trace →
    pole ∉ x'.crossing.1.trace → x.observation = x'.observation → x.full = x'.full →
    ∀ (s : ℝ) (J J' : AnnularCut), x.data.growthCut x.crossing.1 s J → x'.data.growthCut x'.crossing.1 s J' →
      J.stub = J'.stub → J.modulus = J'.modulus →
        ∃ L : ℂ, Tendsto J.diskLift (𝓝[J.openStrip] (J.driver*Complex.I)) (𝓝 L) ∧
          Tendsto J.diskLift (𝓝[J.openStrip] (J'.driver*Complex.I)) (𝓝 L)

theorem lift_turns (hLT : LiftTurn) {I : AnnularCut} (hI : I.marked) (k : ℤ) :
    ∀ w ∈ I.openStrip, I.diskLift (w + k*(fullTurn*Complex.I)) = I.diskLift w + k*(fullTurn*Complex.I) := by
  have hmem : ∀ (w : ℂ) (j : ℤ), w ∈ I.openStrip → w + j*(fullTurn*Complex.I) ∈ I.openStrip := by
    intro w j hw
    show (w + j*(fullTurn*Complex.I)).re ∈ Ioo 0 I.modulus
    rw [Complex.add_re, show ((j : ℂ)*((fullTurn : ℂ)*Complex.I)).re = 0 by simp, add_zero]
    exact hw
  induction k using Int.induction_on with
  | zero => intro w _; simp
  | succ n ih =>
      intro w hw
      have h1 := hLT I hI _ (hmem w n hw)
      rw [show w + ((n : ℤ)+1 : ℤ)*(fullTurn*Complex.I) = w + (n : ℤ)*(fullTurn*Complex.I) + fullTurn*Complex.I by
        push_cast; ring, h1, ih w hw]
      push_cast; ring
  | pred n ih =>
      intro w hw
      have hw' := hmem w (-(n : ℤ)-1) hw
      have h1 := hLT I hI _ hw'
      rw [show w + ((-(n : ℤ)-1 : ℤ) : ℂ)*(fullTurn*Complex.I) + fullTurn*Complex.I
          = w + ((-(n : ℤ) : ℤ) : ℂ)*(fullTurn*Complex.I) by push_cast; ring, ih w hw] at h1
      apply add_right_cancel (b := (fullTurn : ℂ)*Complex.I)
      rw [← h1]
      push_cast; ring

theorem sameLift_of (hGM : GrownMark) (hLT : LiftTurn) (hDT : DriverTurn) (hFU : ForceUnique) (hTL : TipLimit) :
    SameLift := by
  intro x x' hx hx' hsg hnr hp hp' ho hf s J J' hg hg' hstub hmod
  obtain ⟨L, hL, hL'⟩ := hTL x x' hx hx' hsg hnr hp hp' ho hf s J J' hg hg' hstub hmod
  have hm : J.marked := hg.2.1
  have hm' : J'.marked := hg'.2.1
  have hout : J'.outer = J.outer := by rw [hg'.1, hg.1, ← hx'.1, ← hx.1, ho]
  have htime : J'.time = J.time := by
    obtain ⟨e, hge, hse, -⟩ := hm.2.2.2.2.2.2.2.1
    obtain ⟨e', hge', hse', -⟩ := hm'.2.2.2.2.2.2.2.1
    exact Lib.N79_1StubPrefix.time_of_trace hge' hge (congrArg Curve.trace (by rw [← hse', ← hse, hstub]))
  obtain ⟨k, hk⟩ := hDT J J' hm hm' hout hstub.symm htime hmod.symm
  have hmpos : 0 < J.modulus := hm.2.2.2.1
  have hne : (𝓝[J.openStrip] (J'.driver*Complex.I)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    have : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
    rw [this, Complex.closure_preimage_re, closure_Ioo hmpos.ne]
    show ((J'.driver : ℂ)*Complex.I).re ∈ Icc 0 J.modulus
    simp [hmpos.le]
  have hshift : Tendsto (fun w : ℂ => w - k*(fullTurn*Complex.I)) (𝓝[J.openStrip] (J'.driver*Complex.I))
      (𝓝[J.openStrip] (J.driver*Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have he : (J'.driver : ℂ)*Complex.I - k*(fullTurn*Complex.I) = J.driver*Complex.I := by
        rw [hk]; push_cast; ring
      rw [← he]
      exact ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      show (w - k*(fullTurn*Complex.I)).re ∈ Ioo 0 J.modulus
      rw [Complex.sub_re, show ((k : ℂ)*((fullTurn : ℂ)*Complex.I)).re = 0 by simp, sub_zero]
      exact hw
  have h2 : Tendsto J.diskLift (𝓝[J.openStrip] (J'.driver*Complex.I)) (𝓝 (L + k*(fullTurn*Complex.I))) := by
    refine ((hL.comp hshift).add_const (k*(fullTurn*Complex.I))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w - k*(fullTurn*Complex.I) ∈ J.openStrip := by
      show (w - k*(fullTurn*Complex.I)).re ∈ Ioo 0 J.modulus
      rw [Complex.sub_re, show ((k : ℂ)*((fullTurn : ℂ)*Complex.I)).re = 0 by simp, sub_zero]
      exact hw
    have := lift_turns hLT hm k _ hw'
    rw [sub_add_cancel] at this
    exact this.symm
  have huniq := tendsto_nhds_unique hL' h2
  have hk0 : k = 0 := by
    have h3 : (k : ℂ)*((fullTurn : ℂ)*Complex.I) = 0 := left_eq_add.1 huniq
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact_mod_cast h4
    · exact absurd h4 (mul_ne_zero (by
        have : (0 : ℝ) < fullTurn := Real.two_pi_pos
        exact_mod_cast this.ne') Complex.I_ne_zero)
  have hdr : J'.driver = J.driver := by rw [hk, hk0]; simp
  have hmk : J.stubMark := by
    obtain ⟨-, hmI, hsep, hmark, -, -, hcr, -⟩ := hx
    exact hGM _ _ _ _ hmI hmark hsep hcr.1 hp hg
  have hmk' : J'.stubMark := by
    obtain ⟨-, hmI, hsep, hmark, -, -, hcr, -⟩ := hx'
    exact hGM _ _ _ _ hmI hmark hsep hcr.1 hp' hg'
  exact ⟨hdr.symm, (hFU J J' hm hm' hmk hmk' hout hstub.symm htime hmod.symm hdr).symm⟩


/-! ## The strip of a marked cut (`stub_facts` to `strip_facts` of s2's `tasks/79.1/GrowthEdgeRoot.lean`) -/

section Strip

open Metric Complex IGBlueprint.Lib.N79_1RingEdge
open IGBlueprint.QGrow (stub_facts pole_notin_outer chart_facts hole_facts fill_closure strip_facts)

theorem logPoint_eq {J J' : AnnularCut} (ho : J'.outer = J.outer) (hs : J'.stub = J.stub) (hm : J'.modulus = J.modulus) :
    J'.logPoint = J.logPoint := by
  funext z
  unfold AnnularCut.logPoint AnnularCut.map AnnularCut.region AnnularCut.fill AnnularCut.openStrip
  rw [ho, hs, hm]

/-- The point of the strip coordinate is continuous up to the inner edge. -/
theorem contQ (I : AnnularCut) (hI : I.marked) :
    ContinuousOn (fun w => value (I.logPoint w)) {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
  have sI := strip_facts I hI
  intro w hw
  have h2 : ContinuousAt value (I.logPoint w) := by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
    rw [← hz]
    exact OnePoint.continuousAt_coe.2 (by exact continuousAt_id)
  exact h2.comp_continuousWithinAt ((sI.cont.mono fun a ha => Ico_subset_Icc_self ha) w hw)

/-- The inner edge is not read as one point along an interval. -/
theorem inner_not_const (I : AnnularCut) (hI : I.marked) {c d : ℝ} (hcd : c < d)
    (h : ∀ y ∈ Icc c d, I.logPoint (y*Complex.I) = I.logPoint (c*Complex.I)) : False := by
  have sI := strip_facts I hI
  have hm : 0 < I.modulus := hI.2.2.2.1
  set Q : ℂ → ℂ := fun w => value (I.logPoint w) with hQ
  set y0 : ℝ := (c+d)/2 with hy0
  set δ : ℝ := min ((d-c)/2) (I.modulus/2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδd : δ ≤ (d-c)/2 := min_le_left _ _
  have hδm : δ < I.modulus := (min_le_right _ _).trans_lt (by linarith)
  set U : Set ℂ := Ioo 0 δ ×ℂ Ioo (y0-δ) (y0+δ) with hU
  have hUS : U ⊆ {w : ℂ | w.re ∈ Ioo 0 I.modulus} := fun w hw => ⟨hw.1.1, hw.1.2.trans hδm⟩
  set K : Set ℂ := Icc 0 δ ×ℂ Icc (y0-δ) (y0+δ) with hK
  have hKS : K ⊆ {w : ℂ | w.re ∈ Ico 0 I.modulus} := fun w hw => ⟨hw.1.1, hw.1.2.trans_lt hδm⟩
  have hUK : U ⊆ K := fun w hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
  obtain ⟨M, hM⟩ := (show IsCompact K from isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    ((contQ I hI).mono hKS)
  have hedge : ∀ y ∈ Ioo (y0-δ) (y0+δ), Tendsto Q (𝓝[U] (y*Complex.I)) (𝓝 (Q (c*Complex.I))) := by
    intro y hy
    have hyI : y ∈ Icc c d := ⟨by have := hy.1; rw [hy0] at this; linarith,
      by have := hy.2; rw [hy0] at this; linarith⟩
    have hmem : (y : ℂ)*Complex.I ∈ {w : ℂ | w.re ∈ Ico 0 I.modulus} := ⟨by simp, by simpa using hm⟩
    have h1 := ((contQ I hI) _ hmem).mono_left (nhdsWithin_mono _ (hUK.trans hKS))
    have e : Q (y*Complex.I) = Q (c*Complex.I) := by
      show value _ = value _
      rw [h y hyI]
    exact e ▸ h1
  obtain ⟨p, hp, hev⟩ := IGBlueprint.Lib.N79_1RingEdge.const_of_edge (Φ := Q) (a := Q (c*Complex.I))
    (y0 := y0) (δ0 := δ) (M := M) hδ0 (sI.diff.mono hUS) (fun w hw => hM w (hUK hw)) hedge
  have hUo : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 (hev.and (hUo.mem_nhds hp))
  set s : ℝ := ρ/2 with hs
  have hs0 : 0 < s := by positivity
  have h1 := hb (y := p) (by simpa using hρ)
  have h2 := hb (y := p + (s : ℂ)) (by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hs0.le, hs]
    linarith)
  obtain ⟨n, hn⟩ := (sI.inj p (hUS h1.2) _ (hUS h2.2)).1 (h1.1.trans h2.1.symm)
  have h3 := congrArg Complex.re hn
  have h4 : ((n : ℂ)*IGBlueprint.Lib.N79_1RingEdge.τ).re = 0 := by
    simp [IGBlueprint.Lib.N79_1RingEdge.τ]
  rw [Complex.add_re, Complex.add_re, h4, Complex.ofReal_re] at h3
  linarith

/-- Two force marks would make the two banks read one interval of the inner edge forwards and backwards. -/
theorem no_two_marks (J : AnnularCut) (hJ : J.marked) {F F' : ℝ} (hF : F < F') {m n : ℝ → ℝ}
    (mc : ContinuousOn m (Icc F F')) (mm : MonotoneOn m (Icc F F'))
    (nc : ContinuousOn n (Icc F F')) (na : AntitoneOn n (Icc F F'))
    (hm : ∀ y ∈ Icc F F', m y ∈ Icc (0 : ℝ) 1 ∧ J.logPoint (y*Complex.I) = J.stub.run (m y))
    (hn : ∀ y ∈ Icc F F', n y ∈ Icc (0 : ℝ) 1 ∧ J.logPoint (y*Complex.I) = J.stub.run (n y)) : False := by
  obtain ⟨e, hg, hse, -⟩ := hJ.2.2.2.2.2.2.2.1
  set r := J.stub.rep with hr
  have hofr : Curve.ofRaw r = e.prefixTo J.time := by
    rw [← hse]
    exact (Classical.epsilon_spec (IGBlueprint.Lib.N4_3Rep.hasRep J.stub)).1
  have hrun : ∀ u : ℝ, ∀ hu : u ∈ Icc (0 : ℝ) 1, J.stub.run u = r ⟨u, hu⟩ := by
    intro u hu
    unfold Curve.run
    rw [dif_pos (show u ∈ unitInterval from hu)]
  -- a part of the later range that the other bank reads earlier does not move
  have back : ∀ a b : unitInterval, a ≤ b → (∀ u : unitInterval, a ≤ u → u ≤ b → ∃ v ≤ a, r u = r v) →
      r a = r b := by
    intro a b hab h
    refine IGBlueprint.Lib.N79_1RingEdge.no_retrace hg hofr (s1 := a) (s2 := b) ?_
    refine Subset.antisymm ?_ (image_mono (Iic_subset_Iic.2 hab))
    rintro _ ⟨u, hu, rfl⟩
    by_cases hua : u ≤ a
    · exact ⟨u, hua, rfl⟩
    · obtain ⟨v, hv, he⟩ := h u (le_of_lt (not_le.1 hua)) hu
      exact ⟨v, hv, he.symm⟩
  have flat : ∀ q : ℝ → ℝ, (∀ y ∈ Icc F F', q y ∈ Icc (0 : ℝ) 1 ∧ J.logPoint (y*Complex.I) = J.stub.run (q y)) →
      ∀ c d : ℝ, c < d → Icc c d ⊆ Icc F F' → (∀ y ∈ Icc c d, q y = q c) → False := by
    intro q hq c d hcd hsub h
    refine inner_not_const J hJ hcd fun y hy => ?_
    rw [(hq y (hsub hy)).2, (hq c (hsub (left_mem_Icc.2 hcd.le))).2, h y hy]
  obtain ⟨y0, hy0, hne⟩ : ∃ y0 ∈ Icc F F', m y0 ≠ n y0 := by
    by_contra h
    push Not at h
    refine flat m hm F F' hF Subset.rfl fun y hy => ?_
    have hl : F ∈ Icc F F' := left_mem_Icc.2 hF.le
    refine le_antisymm ?_ (mm hl hy hy.1)
    rw [h y hy, h F hl]
    exact na hl hy hy.1
  -- an interval around `y0` on which the two readings stay apart
  have sep : ∀ q q' : ℝ → ℝ, ContinuousOn q (Icc F F') → ContinuousOn q' (Icc F F') → q' y0 < q y0 →
      ∃ c d mid : ℝ, c < d ∧ Icc c d ⊆ Icc F F' ∧ ∀ y ∈ Icc c d, q' y < mid ∧ mid < q y := by
    intro q q' hq hq' hlt
    set mid := (q y0 + q' y0)/2 with hmid
    have h1 : ∀ᶠ y in 𝓝[Icc F F'] y0, q' y < mid ∧ mid < q y :=
      ((hq' y0 hy0).eventually (eventually_lt_nhds (by rw [hmid]; linarith))).and
        ((hq y0 hy0).eventually (eventually_gt_nhds (by rw [hmid]; linarith)))
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
    have hsub : Icc (max F (y0-δ/2)) (min F' (y0+δ/2)) ⊆ Icc F F' :=
      Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    refine ⟨max F (y0-δ/2), min F' (y0+δ/2), mid, ?_, hsub, fun y hy => hb ⟨?_, hsub hy⟩⟩
    · refine max_lt (lt_min hF (by linarith [hy0.1])) (lt_min (by linarith [hy0.2]) (by linarith))
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h2 := (le_max_right F (y0-δ/2)).trans hy.1
      have h3 := hy.2.trans (min_le_right F' (y0+δ/2))
      exact ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨c, d, mid, hcd, hsub, hs⟩ := sep n m nc mc hlt
    have hd : d ∈ Icc c d := right_mem_Icc.2 hcd.le
    have hconst : ∀ y ∈ Icc c d, J.logPoint (y*Complex.I) = J.logPoint (d*Complex.I) := by
      intro y hy
      have hnd := hn d (hsub hd)
      have hny := hn y (hsub hy)
      have hle : n d ≤ n y := na (hsub hy) (hsub hd) hy.2
      have h := back ⟨n d, hnd.1⟩ ⟨n y, hny.1⟩ hle (fun u hu1 hu2 => by
        have hyd : Icc y d ⊆ Icc F F' := (Icc_subset_Icc hy.1 le_rfl).trans hsub
        obtain ⟨y', hy', he⟩ := intermediate_value_Icc' hy.2 (nc.mono hyd)
          (show (u : ℝ) ∈ Icc (n d) (n y) from ⟨hu1, hu2⟩)
        have hy'c : y' ∈ Icc c d := ⟨hy.1.trans hy'.1, hy'.2⟩
        have hm' := hm y' (hsub hy'c)
        refine ⟨⟨m y', hm'.1⟩, show m y' ≤ n d from ((hs y' hy'c).1.trans (hs d hd).2).le, ?_⟩
        have e1 : J.stub.run (n y') = J.stub.run (m y') := ((hn y' (hsub hy'c)).2.symm).trans hm'.2
        have e2 : (⟨n y', (hn y' (hsub hy'c)).1⟩ : unitInterval) = u := Subtype.ext he
        rw [hrun _ (hn y' (hsub hy'c)).1, hrun _ hm'.1, e2] at e1
        exact e1)
      rw [hny.2, hnd.2, hrun _ hny.1, hrun _ hnd.1]
      exact h.symm
    refine inner_not_const J hJ hcd fun y hy => ?_
    rw [hconst y hy, hconst c (left_mem_Icc.2 hcd.le)]
  · obtain ⟨c, d, mid, hcd, hsub, hs⟩ := sep m n mc nc hlt
    have hc : c ∈ Icc c d := left_mem_Icc.2 hcd.le
    refine inner_not_const J hJ hcd fun y hy => ?_
    have hmc := hm c (hsub hc)
    have hmy := hm y (hsub hy)
    have hle : m c ≤ m y := mm (hsub hc) (hsub hy) hy.1
    have h := back ⟨m c, hmc.1⟩ ⟨m y, hmy.1⟩ hle (fun u hu1 hu2 => by
      have hcy : Icc c y ⊆ Icc F F' := (Icc_subset_Icc le_rfl hy.2).trans hsub
      obtain ⟨y', hy', he⟩ := intermediate_value_Icc hy.1 (mc.mono hcy)
        (show (u : ℝ) ∈ Icc (m c) (m y) from ⟨hu1, hu2⟩)
      have hy'c : y' ∈ Icc c d := ⟨hy'.1, hy'.2.trans hy.2⟩
      have hn' := hn y' (hsub hy'c)
      refine ⟨⟨n y', hn'.1⟩, show n y' ≤ m c from ((hs y' hy'c).1.trans (hs c hc).2).le, ?_⟩
      have e1 : J.stub.run (m y') = J.stub.run (n y') := ((hm y' (hsub hy'c)).2.symm).trans hn'.2
      have e2 : (⟨m y', (hm y' (hsub hy'c)).1⟩ : unitInterval) = u := Subtype.ext he
      rw [hrun _ (hm y' (hsub hy'c)).1, hrun _ hn'.1, e2] at e1
      exact e1)
    rw [hmy.2, hmc.2, hrun _ hmy.1, hrun _ hmc.1]
    exact h.symm

theorem forceUnique : ForceUnique := by
  intro J J' hJ hJ' hk hk' ho hs ht hm hd
  have hlp : J'.logPoint = J.logPoint := logPoint_eq ho hs hm
  obtain ⟨m1, m2, ⟨m1c, m1a, -, h1⟩, ⟨m2c, m2m, -, h2⟩, -⟩ := hk
  obtain ⟨n1, n2, ⟨n1c, n1a, -, g1⟩, ⟨n2c, n2m, -, g2⟩, -⟩ := hk'
  rw [hd] at n1c n1a g1 n2c n2m g2
  simp only [hlp, hs] at g1 g2
  have hF := hJ.2.2.2.2.2.2.1
  have hF' := hJ'.2.2.2.2.2.2.1
  rw [hd] at hF'
  have a1 : J.driver ≤ J.force := by have := hF.1; linarith
  have a2 : J.force ≤ J.driver + fullTurn := by have := hF.2; linarith
  have b1 : J.driver ≤ J'.force := by have := hF'.1; linarith
  have b2 : J'.force ≤ J.driver + fullTurn := by have := hF'.2; linarith
  rcases lt_trichotomy J.force J'.force with h | h | h
  · have s2 : Icc J.force J'.force ⊆ Icc J.force (J.driver+fullTurn) := Icc_subset_Icc le_rfl b2
    have s1 : Icc J.force J'.force ⊆ Icc J.driver J'.force := Icc_subset_Icc a1 le_rfl
    exact (no_two_marks J hJ h (m2c.mono s2) (m2m.mono s2) (n1c.mono s1) (n1a.mono s1)
      (fun y hy => h2 y (s2 hy)) (fun y hy => g1 y (s1 hy))).elim
  · exact h.symm
  · have s2 : Icc J'.force J.force ⊆ Icc J'.force (J.driver+fullTurn) := Icc_subset_Icc le_rfl a2
    have s1 : Icc J'.force J.force ⊆ Icc J.driver J.force := Icc_subset_Icc b1 le_rfl
    exact (no_two_marks J hJ h (n2c.mono s2) (n2m.mono s2) (m1c.mono s1) (m1a.mono s1)
      (fun y hy => g2 y (s2 hy)) (fun y hy => h1 y (s1 hy))).elim

theorem driverTurn : DriverTurn := by
  intro J J' hJ hJ' ho hs ht hm
  have hlp : J'.logPoint = J.logPoint := logPoint_eq ho hs hm
  have sJ := strip_facts J hJ
  have hm0 : 0 < J.modulus := hJ.2.2.2.1
  have hext : Extended J.map (pt '' AnnularCut.ring J.modulus) J.region := hJ.2.2.2.2.1
  obtain ⟨e, hg, hse, hr⟩ := hJ.2.2.2.2.2.2.2.1
  obtain ⟨e', hg', hse', hr'⟩ := hJ'.2.2.2.2.2.2.2.1
  set t := J.time with htdef
  have hpre : e.prefixTo t = e'.prefixTo t := by rw [← hse, ← hs, hse', ht]
  have hη : EqOn e.η e'.η (Iic t) := fun u hu =>
    (IGBlueprint.Lib.N26_1Fin.match_time (hg t) (hg' t) hpre hu).2
  have hj : e'.j t = e.j t := by
    unfold PlaneRay.j
    rw [IGBlueprint.Lib.N26_1Fin.inv_congr' hη le_rfl]
  have hU : ∀ a : PlaneRay, a.generated → Continuous a.U := fun a ha =>
    continuous_iff_continuousAt.2 fun u => (ha (u+1)).2.1.continuousAt (Iic_mem_nhds (lt_add_one u))
  have hw : e'.w t = e.w t := by
    unfold PlaneRay.w fracTurn
    rw [IGBlueprint.Lib.N26_1Fin.cis_U_le (hg t) (hg' t) hη (hU e hg) (hU e' hg') le_rfl]
  have hrec : reciprocalDisk (e.trace t) t (e.inv t) := ((hg t).2.2.2 t le_rfl).2.1.1
  have hinvE : Extended (e.inv t) disc (unboundedComp (e.trace t)) := hrec.1
  have h0p : e.inv t (pt 0) = pole := hrec.2.1
  have htrace : J.stub.trace = pt '' e.trace t := by
    rw [hse, IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo (hg t), IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw,
      IGBlueprint.Lib.N30_1PrefixParts.range_prefixRaw]
    rfl
  have hdom : ∀ p ∈ J.region, p ∈ unboundedComp (e.trace t) := by
    intro p hp
    have h : p ∉ J.fill := hp.2
    unfold AnnularCut.fill at h
    rw [htrace] at h
    exact not_not.1 h
  set W : Set ℂ := Metric.ball (0 : ℂ) 1 \ {0} with hWdef
  have hWo : IsOpen W := Metric.isOpen_ball.sdiff isClosed_singleton
  set g : ℂ → ℂ := localCoord (e.inv t) with hgdef
  have hmemD : ∀ a ∈ Metric.ball (0 : ℂ) 1, (pt a : Sph) ∈ disc := fun a ha => ⟨a, ha, rfl⟩
  have hfin : ∀ a ∈ W, e.inv t (pt a) ≠ pole := by
    intro a ha h
    have := hinvE.1.2.2.1.injOn (hmemD a ha.1) (hmemD 0 (Metric.mem_ball_self one_pos)) (h.trans h0p.symm)
    exact ha.2 (OnePoint.coe_injective this)
  have hval : ∀ p q : Sph, p ≠ pole → q ≠ pole → value p = value q → p = q := by
    intro p q hp hq h
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.1 hp
    obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 hq
    rw [← ha, ← hb] at h ⊢
    exact congrArg _ h
  have hgd : DifferentiableOn ℂ g W := fun a ha =>
    (hinvE.1.2.2.2.2 a (hmemD a ha.1) (hfin a ha)).differentiableWithinAt
  have hgi : InjOn g W := by
    intro a ha b hb hab
    have h1 := hval _ _ (hfin a ha) (hfin b hb) hab
    exact OnePoint.coe_injective (hinvE.1.2.2.1.injOn (hmemD a ha.1) (hmemD b hb.1) h1)
  have hinvd : DifferentiableOn ℂ (Function.invFunOn g W) (g '' W) :=
    IGBlueprint.Lib.N79_1Ring.differentiableOn_invFunOn hWo hgd hgi
  set H : ℂ → ℂ := fun z => Function.invFunOn g W (value (J.map (pt z))) with hH
  set R : Set ℂ := {z : ℂ | Real.exp (-J.modulus) < ‖z‖ ∧ ‖z‖ < 1} with hR
  have hRo : IsOpen R := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hreg : ∀ z ∈ R, J.map (pt z) ∈ J.region := fun z hz => hext.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  have hnp : ∀ z ∈ R, J.map (pt z) ≠ pole := fun z hz h =>
    pole_notin_outer J hJ (h ▸ (hreg z hz).1)
  have key : ∀ z ∈ R, value (J.map (pt z)) ∈ g '' W ∧ H z ∈ W ∧ e.inv t (pt (H z)) = J.map (pt z) := by
    intro z hz
    obtain ⟨q, ⟨a, ha, rfl⟩, hq⟩ := hinvE.1.2.2.1.surjOn (hdom _ (hreg z hz))
    have haW : a ∈ W := by
      refine ⟨ha, fun h0 => hnp z hz ?_⟩
      rw [← hq, show a = 0 from h0]
      exact h0p
    have hga : g a = value (J.map (pt z)) := congrArg value hq
    have hHa : H z = a := by
      show Function.invFunOn g W (value (J.map (pt z))) = a
      rw [← hga]
      exact hgi.leftInvOn_invFunOn haW
    exact ⟨⟨a, haW, hga⟩, hHa ▸ haW, hHa ▸ hq⟩
  have hjH : ∀ z ∈ R, value (e.j t (J.map (pt z))) = H z := by
    intro z hz
    obtain ⟨-, hW, he⟩ := key z hz
    have hex : ∃ x, x ∈ disc ∧ e.inv t x = J.map (pt z) := ⟨_, hmemD _ hW.1, he⟩
    have h := Classical.epsilon_spec hex
    have : e.j t (J.map (pt z)) = pt (H z) :=
      hinvE.1.2.2.1.injOn h.1 (hmemD _ hW.1) (h.2.trans he.symm)
    rw [this]
    rfl
  have hHd : DifferentiableOn ℂ H R := by
    have hmd : DifferentiableOn ℂ (fun z => value (J.map (pt z))) R := fun z hz =>
      (hext.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hnp z hz)).differentiableWithinAt
    exact hinvd.comp hmd fun z hz => (key z hz).1
  have hHi : InjOn H R := by
    intro a ha b hb hab
    have h1 : J.map (pt a) = J.map (pt b) := by
      rw [← (key a ha).2.2, ← (key b hb).2.2, hab]
    exact OnePoint.coe_injective (hext.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h1)
  have hlim : ∀ ε > 0, ∃ δ > 0, ∀ z : ℂ, Real.exp (-J.modulus) < ‖z‖ → ‖z‖ < 1 →
      ‖z‖ < Real.exp (-J.modulus) + δ → 1 - ε < ‖H z‖ := by
    intro ε hε
    by_contra hcon
    push Not at hcon
    choose z hz1 hz2 hz3 hz4 using fun n : ℕ => hcon (1/((n : ℝ)+1)) (by positivity)
    have hzR : ∀ n, z n ∈ R := fun n => ⟨hz1 n, hz2 n⟩
    have hcp : IsCompact (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) (1-ε)) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨⟨zs, a⟩, hmem, φ, hφ, hlimit⟩ := hcp.tendsto_subseq (x := fun n => (z n, H (z n))) (fun n =>
      ⟨by rw [mem_closedBall_zero_iff]; exact (hz2 n).le, by rw [mem_closedBall_zero_iff]; exact hz4 n⟩)
    have hzs : Tendsto (fun n => z (φ n)) atTop (𝓝 zs) := (continuous_fst.tendsto _).comp hlimit
    have has : Tendsto (fun n => H (z (φ n))) atTop (𝓝 a) := (continuous_snd.tendsto _).comp hlimit
    have ha1 : ‖a‖ ≤ 1-ε := mem_closedBall_zero_iff.1 hmem.2
    have haD : a ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; linarith
    have hnorm : ‖zs‖ = Real.exp (-J.modulus) := by
      refine tendsto_nhds_unique hzs.norm ?_
      have h1 : Tendsto (fun n : ℕ => Real.exp (-J.modulus) + 1/((φ n : ℝ)+1)) atTop
          (𝓝 (Real.exp (-J.modulus))) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
        simpa using this.const_add (Real.exp (-J.modulus))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => (hz1 _).le)
        (fun n => (hz3 _).le)
    have hptR : ∀ n, (pt (z (φ n)) : Sph) ∈ closure (pt '' AnnularCut.ring J.modulus) := fun n =>
      subset_closure ⟨_, hzR _, rfl⟩
    have hpt : Tendsto (fun n => (pt (z (φ n)) : Sph)) atTop (𝓝 (pt zs)) :=
      (OnePoint.continuous_coe.tendsto _).comp hzs
    have hzsc : (pt zs : Sph) ∈ closure (pt '' AnnularCut.ring J.modulus) :=
      isClosed_closure.mem_of_tendsto hpt (Eventually.of_forall hptR)
    have h1 : Tendsto (fun n => J.map (pt (z (φ n)))) atTop (𝓝 (J.map (pt zs))) :=
      (hext.2 _ hzsc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hpt, Eventually.of_forall hptR⟩)
    have hac : (pt a : Sph) ∈ closure disc := subset_closure (hmemD a haD)
    have h2 : Tendsto (fun n => e.inv t (pt (H (z (φ n))))) atTop (𝓝 (e.inv t (pt a))) :=
      (hinvE.2 _ hac).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp has,
        Eventually.of_forall fun n => subset_closure (hmemD _ (key _ (hzR _)).2.1.1)⟩)
    have heq : J.map (pt zs) = e.inv t (pt a) :=
      tendsto_nhds_unique h1 (h2.congr fun n => (key _ (hzR _)).2.2)
    have hin : J.map (pt zs) ∈ unboundedComp (e.trace t) := heq ▸ hinvE.1.2.2.1.mapsTo (hmemD a haD)
    have hzs0 : zs ≠ 0 := by
      intro h
      rw [h, norm_zero] at hnorm
      exact (Real.exp_pos _).ne hnorm
    have hedge : J.map (pt zs) ∈ J.stub.trace := by
      have h := sJ.edge (Complex.log zs + J.modulus) (by
        rw [Complex.add_re, Complex.log_re, hnorm, Real.log_exp, Complex.ofReal_re]
        ring)
      unfold AnnularCut.logPoint at h
      rwa [add_sub_cancel_right, Complex.exp_log hzs0] at h
    rw [htrace] at hedge
    exact connectedComponentIn_subset _ _ hin hedge
  have hstrip : ∀ w ∈ J.openStrip, Complex.exp (w - (J.modulus : ℂ)) ∈ R := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [Complex.norm_exp, Real.exp_lt_exp, Complex.sub_re, Complex.ofReal_re]
      linarith [hw.1]
    · rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.sub_re, Complex.ofReal_re]
      linarith [hw.2]
  have h1 : Tendsto (fun w : ℂ => H (Complex.exp (w - (J.modulus : ℂ))))
      (𝓝[J.openStrip] (J.driver*Complex.I)) (𝓝 (cis (e.w t))) := by
    refine Tendsto.congr' ?_ hr
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hjH _ (hstrip w hw)
  have h2 : Tendsto (fun w : ℂ => H (Complex.exp (w - (J.modulus : ℂ))))
      (𝓝[J.openStrip] (J'.driver*Complex.I)) (𝓝 (cis (e.w t))) := by
    have h := hr'
    unfold AnnularCut.readsTip at h
    have hos : J'.openStrip = J.openStrip := by unfold AnnularCut.openStrip; rw [hm]
    rw [ht, hos, hj, hw, hlp] at h
    refine Tendsto.congr' ?_ h
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hjH _ (hstrip w hw)
  have hc : cis (e.w t) ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨k, hk⟩ := IGBlueprint.Lib.N79_1TipTurn.same_turn hm0 hHd hHi
    (fun z a b h => (key z ⟨a, b⟩).2.1.2 h)
    (fun z a b => mem_ball_zero_iff.1 (key z ⟨a, b⟩).2.1.1) hlim hc h1 h2
  exact ⟨k, hk⟩

end Strip

end IGBlueprint.QMeas
