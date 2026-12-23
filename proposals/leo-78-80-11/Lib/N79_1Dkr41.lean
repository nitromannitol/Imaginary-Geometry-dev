import IGBlueprint.Lib.N79_1DkrBas
import IGBlueprint.Lib.GaLines79
import IGBlueprint.Lib.GaTransport79
import IGBlueprint.Lib.N79_1DiskMap
import IGBlueprint.Lib.N79_1DkfCrs
import IGBlueprint.Lib.N79_1RingCode
import IGBlueprint.Lib.N80_4MapAnalytic
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N79_1Dkr03
import IGBlueprint.Lib.N79_1Dkr10
import IGBlueprint.Lib.N79_1Dkr31
import IGBlueprint.Lib.N79_1Dkr32
import IGBlueprint.Lib.N79_1Dkr33
import IGBlueprint.Lib.N79_1Dkr34
import IGBlueprint.Lib.N79_1Dkr35
import IGBlueprint.Lib.N79_1Dkr36
import IGBlueprint.Lib.N79_1Dkr37
import IGBlueprint.Lib.N79_1Dkr38
import IGBlueprint.Lib.N79_1Dkr39
import IGBlueprint.Lib.N79_1Dkr40

/-! Taken over from the other group: `roots/79.1/Line1CutRef.lean`, branch `team/x2`, commit d5767ffc, text and names unchanged, from lines 38629 to 39049. What stands in our tree is imported and not repeated; `set_option maxHeartbeats` is left out. -/

/-! ### from CutRefRoot.lean -/
section
set_option autoImplicit false

/-! **CutRef** of node 79.1 from named pieces. The driver of the grown cut, `RefStub` and the line half of
`RefRest` are proved. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.CutRoute IGBlueprint.CutRefDriver
  IGBlueprint.CutRefStub IGBlueprint.RefRoot

namespace IGBlueprint.CutRefRoot

/-- s4 `ref_force_mem` (proved there): the two marks of the reference are ordered -/
def ForceMem (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → IGBlueprint.QLines.TipRead I →
    refForce I - (refRay I).w I.time ∈ Icc (-(2 * π)) 0 ∧
      refForce I - (refRay I).w I.time ∈ Ioo (-(2 * π)) 0

/-- open (x2): the force point of the grown cut is the force point of the radial state, as a point of the circle -/
def ForceAngle (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∀ G : StateRec → AnnularCut, Measurable G →
      (∀ᵐ r ∂radial p.q 0 (refWord p I), CutAt I s r (τ r) (cutOf p I G τ r)) →
      ∀ᵐ r ∂radial p.q 0 (refWord p I), (cutOf p I G τ r).separated →
        cis (refForce (cutOf p I G τ r)) = cis (r.V 0 (τ r)) ∧ r.V 0 (τ r) - r.W (τ r) ∈ Icc (-(2 * π)) 0

/-- open (x2): the field and the line of the rest (`RefRest`), under the hypotheses of `CutRef` -/
def RestPart (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∀ (G : StateRec → AnnularCut) (W : AnnularCut → CircleWord), Measurable G → Measurable W →
      (∀ᵐ r ∂radial p.q 0 (refWord p I), CutAt I s r (τ r) (cutOf p I G τ r) ∧
        ((cutOf p I G τ r).separated →
          ∃ n : ℤ, refWord p (cutOf p I G τ r) = shiftWord n (W (cutOf p I G τ r)))) →
      RefRest p I s G τ

/-- open (x2): the field half of `RefRest`, under the hypotheses of `CutRef` -/
def RestField (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, I.marked → I.separated → ∀ s ∈ Ioo 0 I.modulus, ∀ τ : Radial → ℝ≥0, CutTime p I s τ →
    ∀ (G : StateRec → AnnularCut) (W : AnnularCut → CircleWord), Measurable G → Measurable W →
      (∀ᵐ r ∂radial p.q 0 (refWord p I), CutAt I s r (τ r) (cutOf p I G τ r) ∧
        ((cutOf p I G τ r).separated →
          ∃ n : ℤ, refWord p (cutOf p I G τ r) = shiftWord n (W (cutOf p I G τ r)))) →
      ∀ n : ℕ, 1 / ((n : ℝ) + 1) < s → ∃ M₀ : ℕ, ∀ M ≥ M₀,
        ∀ L : CircleWord → Measure DiskPair, IGBlueprint.Lib.N21_1Parts.DiskKernelsBody p.q 0 (refC p) L →
          ∀ᵐ y ∂L (refWord p I), (cutOf p I G τ y.1).separated → ∀ m : ℤ,
            refWord p (cutOf p I G τ y.1) = shiftWord m (y.1.atCut (refWord p I) (τ y.1)) → ∀ h : Fld I.window,
            OnCollar p I (mid I (xl I.modulus M)) h y.2 →
            OnCut p I (cutOf p I G τ y.1) (mid (cutOf p I G τ y.1) (xl s n)) h
              (shiftPair p m (afterT p I (τ y.1) y.1 y.2)).2

/-- the line half is proved: `RestPart` is the field half -/
theorem restPart_of_field (p : PairParameters) (hp : p.good) (hgl : RefGlue p) (hfm : ForceMem p)
    (hfield : RestField p) : RestPart p := by
  intro I hI hsep s hs τ hτ G W hG hW hJ n hn
  have hρ : -2 < p.ρ := minus_two p hp
  have hTI : IGBlueprint.QLines.TipRead I := hI.2.2.2.2.2.2.2.1
  have hx : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := (hfm I hI hsep hTI).1
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨M₀, hM₀⟩ := hfield I hI hsep s hs τ hτ G W hG hW hJ n hn
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨c, hc, hd⟩ := IGBlueprint.CutRefDepth.depth I hI hn0 hn
  obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt (lt_min hc hI.2.2.2.1)
  refine ⟨max M₀ M₁, fun M hM => ⟨hM₀ M (le_trans (le_max_left _ _) hM), ?_⟩⟩
  have hM' : 1 / ((M : ℝ) + 1) < min c I.modulus :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (le_trans (le_max_right _ _) hM))) hM₁
  have hMpos : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
  have hxl : xl I.modulus M ∈ Ioo 0 I.modulus := by
    unfold xl
    exact ⟨by linarith [hM'.trans_le (min_le_right _ _)], by linarith⟩
  have h0 := IGBlueprint.Lib.N21_2Fin.ae_recip (q := p.q) (μ := 0) hρ hx
  filter_upwards [hJ, hgl I hI hsep, h0] with r hJr hr h0
  intro _ m hword C B hC hB σ hσ hJσ
  obtain ⟨A, hA, hout, hJm, hJs, -, -, hstub, hgrown⟩ := hJr.1
  have hw : (refRay (cutOf p I G τ r)).w (cutOf p I G τ r).time = r.W (τ r) + turn m :=
    congrArg CircleWord.w hword
  refine IGBlueprint.CutRefLine.line_prefix I (cutOf p I G τ r) hI hJm r h0.2.1 h0.2.2.2.2.1 hr.1 hr.2 (τ r) A hA
    hout hstub hgrown m hw s (xl I.modulus M) (xl s n) c (1 / ((n : ℝ) + 1)) hJs hxl ?_ le_rfl hn0 hd ?_
    C B hC hB σ hσ hJσ
  · unfold xl; linarith
  · unfold xl
    linarith [hM'.trans_le (min_le_left _ _)]

theorem cutRef_of_pieces (p : PairParameters) (hp : p.good)
    (hgl : RefGlue p)                                    -- s4 `ref_glue`, proved
    (hfm : ForceMem p)                                   -- s4 `ref_force_mem`, proved
    (hinj : ∀ I : AnnularCut, I.marked → StripInj I)     -- res-w16 `StripChart`, proved
    (hreach : ∀ I : AnnularCut, I.marked → I.separated → CutRefStub.ReachAll I)   -- res-w16
    (hfall : ∀ I : AnnularCut, I.marked → I.separated → GrownFall I)   -- res-w14 `ModulusAlong`
    (hfa : ForceAngle p) (hfield : RestField p) : CutRef p := by
  intro I hI hsep s hs τ hτ G W hG hW hJ
  have hρ : -2 < p.ρ := minus_two p hp
  have hTI : IGBlueprint.QLines.TipRead I := hI.2.2.2.2.2.2.2.1
  have hx : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) := by
    have h := (hfm I hI hsep hTI).1
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hJ' : ∀ᵐ r ∂radial p.q 0 (refWord p I), CutAt I s r (τ r) (cutOf p I G τ r) := hJ.mono fun _ h => h.1
  refine ⟨?_, refStub p hρ hgl I hI hsep hx (hinj I hI) (hreach I hI hsep) (hfall I hI hsep) s hs τ G hJ',
    restPart_of_field p hp hgl hfm hfield I hI hsep s hs τ hτ G W hG hW hJ⟩
  have hd := driver_ae p hρ hgl I hI hsep hx s τ (cutOf p I G τ) hJ'
  filter_upwards [hd, hfa I hI hsep s hs τ hτ G hG hJ', hJ'] with r hdr hf hCut
  intro hJsep
  obtain ⟨-, n, hn⟩ := hdr
  obtain ⟨hcis, hVW⟩ := hf hJsep
  obtain ⟨A, -, -, hJm, -⟩ := hCut
  have hTJ : IGBlueprint.QLines.TipRead (cutOf p I G τ r) := hJm.2.2.2.2.2.2.2.1
  have hv := (hfm _ hJm hJsep hTJ).2
  refine ⟨n, ?_⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hcis
  have hk' : refForce (cutOf p I G τ r) = r.V 0 (τ r) + k * (2 * π) := by
    have h := congrArg Complex.im hk
    simpa using h
  have hw : (refRay (cutOf p I G τ r)).w (cutOf p I G τ r).time = r.W (τ r) + n * (2 * π) := hn
  rw [hw, hk'] at hv
  have hkn : k = n := by
    have hπ := Real.pi_pos
    have h1 : ((k - n : ℤ) : ℝ) < 1 := by
      push_cast
      nlinarith [hv.2, hVW.1]
    have h2 : (-1 : ℝ) < ((k - n : ℤ) : ℝ) := by
      push_cast
      nlinarith [hv.1, hVW.2]
    have h3 : k - n < 1 := by exact_mod_cast h1
    have h4 : -1 < k - n := by exact_mod_cast h2
    omega
  change CircleWord.reciprocal ((refRay (cutOf p I G τ r)).w (cutOf p I G τ r).time)
      (refForce (cutOf p I G τ r)) p.ρ =
    CircleWord.reciprocal (r.W (τ r) + turn n) (r.V 0 (τ r) + turn n) p.ρ
  rw [hw, hk', hkn]
  rfl

end IGBlueprint.CutRefRoot

end

end

/-! ### from CutRefField.lean -/
section
set_option autoImplicit false

/-! **RestField**, the field half of `RestPart` of **CutRef** (node 79.1). The disk pair after the time of the cut,
moved by whole turns, is on the collar of the grown cut the field of the old cut restricted there. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.CutRoute IGBlueprint.CutRefDriver
  IGBlueprint.RefRoot IGBlueprint.Root79Transport IGBlueprint.CutRefRot IGBlueprint.Lib.RadGen
  IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3 IGBlueprint.CutRefTurn IGBlueprint.CutRefRoot IGBlueprint.CutRefStub

namespace IGBlueprint.CutRefField

lemma gamma_eq (p : PairParameters) (hp : p.good) : AnnularCut.γ p = (1 + p.ρ / 2) / Real.sqrt p.q := by
  have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
  unfold AnnularCut.γ fullTurn PairParameters.ρ PairParameters.left PairParameters.right lam
    InteractingSLE.sleLambda
  field_simp
  ring

lemma strength_eq (p : PairParameters) (I : AnnularCut) (hp : p.good) :
    (refWord p I).strength p.q = chi p.q + AnnularCut.γ p := by
  have htot : (refWord p I).total = p.ρ := by
    change ∑ _i : Fin 1, p.ρ = p.ρ
    exact Fin.sum_univ_one _
  have hq : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
  unfold CircleWord.strength AnnularCut.γ fullTurn
  rw [htot]
  congr 1
  unfold PairParameters.ρ PairParameters.left PairParameters.right lam InteractingSLE.sleLambda
  field_simp
  ring

/-- the region of a cut is what the strip reads -/
lemma region_read {K : AnnularCut} (hK : K.marked) (ht : IGBlueprint.QLines.TipRead K) :
    (∀ w ∈ strip K.modulus, K.logPoint w ∈ K.region) ∧
      ∀ z : ℂ, pt z ∈ K.region → ∃ w ∈ strip K.modulus, K.logPoint w = pt z := by
  have he : (refRay K).generated ∧ K.stub = (refRay K).prefixTo K.time ∧ ReadsTip K (refRay K) :=
    Classical.epsilon_spec ht
  obtain ⟨-, hF, -, -, -, -, -, hpole, -, -, -⟩ := IGBlueprint.QLines.cut_data hK he.1 he.2.1
  have hV : pole ∉ K.outer.region ∩ (refRay K).domain K.time := fun h => hpole h.1
  obtain ⟨-, hLpt, hLV, -, hLim⟩ := logMap_props hF hV
  have hreg : K.region = K.outer.region ∩ (refRay K).domain K.time := by
    unfold AnnularCut.region
    rw [IGBlueprint.QLines.cut_fill he.1 he.2.1, diff_compl]
  refine ⟨fun w hw => ?_, fun z hz => ?_⟩
  · rw [hreg]
    show K.map (pt (Complex.exp (w - (K.modulus : ℂ)))) ∈ _
    rw [← hLpt w hw]
    exact hLV w hw
  · rw [hreg] at hz
    obtain ⟨w, hw, e⟩ : z ∈ logMap K.modulus K.map '' strip K.modulus := by
      rw [hLim]; exact hz
    refine ⟨w, hw, ?_⟩
    show K.map (pt (Complex.exp (w - (K.modulus : ℂ)))) = pt z
    rw [← hLpt w hw, e]

lemma stripPoint_spec {K : AnnularCut} (hK : K.marked) (ht : IGBlueprint.QLines.TipRead K) {z : ℂ} (hz : pt z ∈ K.region) :
    stripPoint K z ∈ strip K.modulus ∧ K.logPoint (stripPoint K z) = pt z := by
  obtain ⟨w0, hw0, hw0z⟩ := (region_read hK ht).2 z hz
  set n := ⌊w0.im / (2 * π)⌋ with hn
  set w := w0 - n * (2 * π * Complex.I) with hw
  have hwre : w.re = w0.re := by simp [hw]
  have hwim : w.im = w0.im - n * (2 * π) := by simp [hw]
  have hex : ∃ w : ℂ, w.re ∈ Ioo 0 K.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ K.logPoint w = pt z := by
    refine ⟨w, hwre ▸ hw0, ?_, ?_⟩
    · rw [hwim]
      show _ ∈ Ico 0 (2 * π)
      have h2 := Real.two_pi_pos
      have h3 := Int.floor_le (w0.im / (2 * π))
      have h4 := Int.lt_floor_add_one (w0.im / (2 * π))
      rw [← hn, le_div_iff₀ h2] at h3
      rw [← hn, div_lt_iff₀ h2] at h4
      exact ⟨by linarith, by linarith⟩
    · have hexp : Complex.exp (w - (K.modulus : ℂ)) = Complex.exp (w0 - (K.modulus : ℂ)) := by
        rw [show w - (K.modulus : ℂ) = w0 - (K.modulus : ℂ) - n * (2 * π * Complex.I) by
          rw [hw]; ring, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
      rw [← hw0z]
      show K.map (pt (Complex.exp (w - (K.modulus : ℂ)))) =
        K.map (pt (Complex.exp (w0 - (K.modulus : ℂ))))
      rw [hexp]
  have h : (stripPoint K z).re ∈ Ioo 0 K.modulus ∧ (stripPoint K z).im ∈ Ico 0 fullTurn ∧
      K.logPoint (stripPoint K z) = pt z := Classical.epsilon_spec hex
  exact ⟨h.1, h.2.2⟩

lemma collar_read {K : AnnularCut} {x : ℝ} (hx : x ≤ K.modulus) {z : ℂ} (hz : z ∈ points (collar K x)) :
    ∃ w ∈ strip K.modulus, w.re < x ∧ K.logPoint w = pt z := by
  obtain ⟨w, hw, hwz⟩ : pt z ∈ K.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x} :=
    interior_subset (s := pt ⁻¹' (K.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x})) hz
  exact ⟨w, ⟨hw.1, lt_of_lt_of_le hw.2 hx⟩, hw.2, hwz⟩

lemma win_mono {U V : Set ℂ} (h : U ⊆ V) : win U ≤ win V := by
  change interior U ⊆ interior V
  exact interior_mono h

/-- **The field of the grown cut.** -/
theorem field_rest (p : PairParameters) (hp : p.good) {I J : AnnularCut} {r : Radial} {t : ℝ≥0} {A : Curve}
    {m : ℤ} (G : TurnGrown I J r t A m) (hsep : I.separated) (hJsep : J.separated) {x1 x2 : ℝ}
    (hx1 : x1 ∈ Ioo 0 I.modulus) (hx2 : x2 ∈ Ioo 0 J.modulus)
    (hsub : ∀ w ∈ J.openStrip, ∀ v ∈ I.openStrip, w.re < x2 → I.logPoint v = J.logPoint w → v.re < x1)
    (h : Fld I.window) (φ : DiskField)
    (hOn : restrictField (collar I x1) h = toCollar p I x1 φ) :
    restrictField (collar J x2) (restrictField J.window h) =
      toCollar p J x2 (shift (r.rechart ((refWord p I).strength p.q) (chi p.q) 0 t φ)
        (-(turn m * (1 + p.ρ / 2) / Real.sqrt p.q))) := by
  have hI := G.hI
  have hJ := G.hJ
  have hTI : IGBlueprint.QLines.TipRead I := hI.2.2.2.2.2.2.2.1
  have hTJ : IGBlueprint.QLines.TipRead J := hJ.2.2.2.2.2.2.2.1
  obtain ⟨Φ, hΦ⟩ := angle_data G
  -- the windows
  have hV21 : collar J x2 ≤ collar I x1 := by
    change interior (pt ⁻¹' (J.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x2})) ⊆
      interior (pt ⁻¹' (I.logPoint '' {z : ℂ | z.re ∈ Ioo 0 x1}))
    refine interior_maximal (fun z hz => ?_) isOpen_interior
    obtain ⟨w, hw, hwx, hwz⟩ := collar_read hx2.2.le (z := z) hz
    have hv : Φ w ∈ strip I.modulus := (hΦ w hw).1
    have hL : I.logPoint (Φ w) = J.logPoint w := (hΦ w hw).2.1
    exact ⟨Φ w, ⟨hv.1, hsub w hw (Φ w) hv hwx hL⟩, hL.trans hwz⟩
  have hVJ : collar J x2 ≤ J.window := by
    refine win_mono fun z hz => ?_
    obtain ⟨w, hw, hwz⟩ := hz
    show pt z ∈ J.region
    rw [← hwz]
    exact (region_read hJ hTJ).1 w ⟨hw.1, hw.2.trans hx2.2⟩
  have hJI : J.window ≤ I.window := by
    refine win_mono fun z hz => ?_
    obtain ⟨w, hw, hwz⟩ := (region_read hJ hTJ).2 z hz
    show pt z ∈ I.region
    rw [← hwz, ← (hΦ w hw).2.1]
    exact (region_read hI hTI).1 _ (hΦ w hw).1
  have hV1I : collar I x1 ≤ I.window := by
    refine win_mono fun z hz => ?_
    obtain ⟨w, hw, hwz⟩ := hz
    show pt z ∈ I.region
    rw [← hwz]
    exact (region_read hI hTI).1 w ⟨hw.1, hw.2.trans hx1.2⟩
  -- the charts
  obtain ⟨hd1, hi1, hm1, hb1⟩ := ref_chart p I hp hI hsep hTI x1 hx1
  obtain ⟨hd2, hi2, hm2, hb2⟩ := ref_chart p J hp hJ hJsep hTJ x2 hx2
  have hPD : points dWin = D := by
    show interior D = D
    exact isOpen_ball.interior_eq
  obtain ⟨hgt, -, -⟩ := disk_read G
  set g := radialInv r.W t with hg
  set ℓ := logRatio D g (-(t : ℝ)) with hℓ
  set d := logDeriv D g (-(t : ℝ)) with hd
  have hWc : ContinuousOn (fun x : ℝ => r.W x.toNNReal) (Icc 0 (t : ℝ)) :=
    (G.W.comp continuous_real_toNNReal).continuousOn
  obtain ⟨hℓd, -, -⟩ := logRatio_radialInv hWc
  obtain ⟨hdd, -, -⟩ := IGBlueprint.Lib.N21_1Pair.radialInv_logDeriv_spec hWc
  rw [← hg, ← hℓ] at hℓd
  rw [← hg, ← hd] at hdd
  have hgd : DifferentiableOn ℂ g (points dWin) := hPD ▸ hgt.2.1
  have hginj : InjOn g (points dWin) := hPD ▸ hgt.2.2.1.injOn
  have hgm : MapsTo g (points dWin) (points dWin) := by
    rw [hPD]; exact fun z hz => IGBlueprint.Lib.RadSew.radialInv_mem_D G.W hz
  set b : ℂ → ℝ := fun z => (refWord p I).strength p.q * (ℓ z).im - chi p.q * (d z).im + 0 * (ℓ z).re
    with hb
  have hbc : ContinuousOn b (points dWin) := by
    rw [hPD]
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hℓd.continuousOn)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hdd.continuousOn))).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hℓd.continuousOn))
  have hre : r.rechart ((refWord p I).strength p.q) (chi p.q) 0 t φ = pullAdd dWin g b φ := rfl
  set F : ℂ → ℝ := fun z => b (diskPoint J z) + diskShift p J z with hF
  set c : ℝ := -(turn m * (1 + p.ρ / 2) / Real.sqrt p.q) with hc
  -- the two readings of a point of the collar
  have hpoint : ∀ z ∈ points (collar J x2),
      diskPoint I z = g (diskPoint J z) ∧ diskShift p I z = F z - -c := by
    intro z hz
    obtain ⟨w, hw, -, hwz⟩ := collar_read hx2.2.le hz
    have hzJ : pt z ∈ J.region := hwz ▸ (region_read hJ hTJ).1 w hw
    obtain ⟨hwJ, hLJ⟩ := stripPoint_spec hJ hTJ hzJ
    set wJ := stripPoint J z with hwJdef
    obtain ⟨hv, hLv, -, hstub, hlift, harg, hturn⟩ := hΦ wJ hwJ
    have hzI : pt z ∈ I.region := by
      rw [← hLJ, ← hLv]; exact (region_read hI hTI).1 _ hv
    obtain ⟨hwI, hLI⟩ := stripPoint_spec hI hTI hzI
    obtain ⟨n, hn⟩ := IGBlueprint.CutRefDepth.inj_shift I hI hv hwI (by rw [hLv, hLJ, hLI])
    obtain ⟨-, -, -, hper, -⟩ := IGBlueprint.QLines.ref_strip hI hTI
    have hsP : ∀ k : ℤ, stubMap I (Φ wJ + ((k * (2 * π) : ℝ) : ℂ) * Complex.I) = stubMap I (Φ wJ) := by
      intro k
      have h := IGBlueprint.CutRefEdge.shift_int (m := I.modulus) (f := stubMap I) (c := 0)
        (fun w hw => by rw [add_zero]; exact hper w hw) hv k
      simpa using h
    refine ⟨?_, ?_⟩
    · show stubMap I (stripPoint I z) = g (stubMap J wJ)
      rw [hn, hsP n, hstub]
    · have hf := shift_periodic p I hp hI hTI (Φ wJ) hv n
      simp only at hf
      rw [← hn] at hf
      show (refWord p I).strength p.q * refArg I (stripPoint I z) - chi p.q * refTurn I (stripPoint I z) +
          AnnularCut.γ p * (I.diskLift (stripPoint I z)).im + chi p.q * I.diskTurn (stripPoint I z) =
        ((refWord p I).strength p.q * (ℓ (stubMap J wJ)).im - chi p.q * (d (stubMap J wJ)).im +
            0 * (ℓ (stubMap J wJ)).re +
          ((refWord p J).strength p.q * refArg J wJ - chi p.q * refTurn J wJ +
            AnnularCut.γ p * (J.diskLift wJ).im + chi p.q * J.diskTurn wJ)) - -c
      have hcg : c = -(AnnularCut.γ p * turn m) := by
        rw [hc, gamma_eq p hp]; ring
      rw [hf, harg, hturn, hlift, hcg, strength_eq p I hp, strength_eq p J hp]
      ring
  -- the field
  have hdg : DifferentiableOn ℂ (g ∘ diskPoint J) (points (collar J x2)) := hgd.comp hd2 hm2
  have hig : InjOn (g ∘ diskPoint J) (points (collar J x2)) := hginj.comp hi2 hm2
  have hmg : MapsTo (g ∘ diskPoint J) (points (collar J x2)) (points dWin) := hgm.comp hm2
  have hFc : ContinuousOn F (points (collar J x2)) := (hbc.comp hd2.continuousOn hm2).add hb2
  have e1 : pullAdd (collar J x2) (diskPoint I) (diskShift p I) φ =
      pullAdd (collar J x2) (g ∘ diskPoint J) (diskShift p I) (shift φ 0) := by
    rw [IGBlueprint.Lib.N21_2.shift_zero_window]
    exact IGBlueprint.Lib.N14_1.pullAdd_congrOn (fun z hz => (hpoint z hz).1) (fun _ _ => rfl) φ
  rw [IGBlueprint.Lib.N21_2.restrictField_trans hVJ hJI,
    ← IGBlueprint.Lib.N21_2.restrictField_trans hV21 hV1I h, hOn]
  unfold toCollar
  rw [IGBlueprint.Lib.N21_2.restrictField_pullAdd hV21 hd1 hi1 hm1 hb1 φ, hre,
    IGBlueprint.Lib.N21_2.pullAdd_shift_window hd2 hi2 hm2 hb2,
    IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp hgd hginj hgm hbc hd2 hi2 hm2 hb2 φ, e1,
    IGBlueprint.Lib.N21_2Fin.pullAdd_shift hdg hig hmg (g := F) hFc 0 (-c)
      (g' := diskShift p I) (fun z hz => (hpoint z hz).2) φ, zero_sub, neg_neg]

/-- **RestField.** -/
theorem restField (p : PairParameters) (hp : p.good) (hgl : RefGlue p) (hfm : ForceMem p) : RestField p := by
  intro I hI hsep s hs τ hτ G W hG hW hJ n hn
  have hρ : -2 < p.ρ := minus_two p hp
  have hTI : IGBlueprint.QLines.TipRead I := hI.2.2.2.2.2.2.2.1
  have hmark := (hfm I hI hsep hTI).1
  have hx : refForce I + 2 * π - (refRay I).w I.time ∈ Icc 0 (2 * π) :=
    ⟨by linarith [hmark.1], by linarith [hmark.2]⟩
  have hord : (refWord p I).ordered :=
    IGBlueprint.Lib.N21_2.reciprocal_ordered ⟨by linarith [hmark.2], by linarith [hmark.1]⟩
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨c, hc, hd⟩ := IGBlueprint.CutRefDepth.depth I hI hn0 hn
  obtain ⟨M₁, hM₁⟩ := exists_nat_one_div_lt (lt_min hc hm)
  refine ⟨M₁, fun M hM L hL => ?_⟩
  have hM' : 1 / ((M : ℝ) + 1) < min c I.modulus :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hM)) hM₁
  have hMpos : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
  have hMc := hM'.trans_le (min_le_left _ _)
  have hMm := hM'.trans_le (min_le_right _ _)
  have h0 := IGBlueprint.Lib.N21_2Fin.ae_recip (q := p.q) (μ := 0) hρ hx
  have hr : ∀ᵐ r ∂radial p.q 0 (refWord p I), CutAt I s r (τ r) (cutOf p I G τ r) ∧ Continuous r.W ∧
      r.W 0 = (refRay I).w I.time ∧ (gluedRayJ I r).generated ∧ I.stub = (gluedRayJ I r).prefixTo I.time := by
    filter_upwards [hJ, hgl I hI hsep, h0] with r hJr hr h0
    exact ⟨hJr.1, h0.2.1, h0.2.2.2.2.1, hr.1, hr.2⟩
  have hfst : (L (refWord p I)).map Prod.fst = radial p.q 0 (refWord p I) := by
    have h := (hL.2 (refWord p I) hord).1.1
    simpa using h
  rw [← hfst] at hr
  have hy := ae_of_ae_map measurable_fst.aemeasurable hr
  filter_upwards [hy] with y hy
  intro hJsep m hword h hOn
  obtain ⟨⟨A, hA, hout, hJm, hJs, -, -, hstub, hgrown⟩, hW', hr0, hgen, hst⟩ := hy
  have hw : (refRay (cutOf p I G τ y.1)).w (cutOf p I G τ y.1).time = y.1.W (τ y.1) + turn m :=
    congrArg CircleWord.w hword
  have Gr : TurnGrown I (cutOf p I G τ y.1) y.1 (τ y.1) A m :=
    ⟨hI, hJm, hW', hr0, hgen, hst, hA, hout, hstub, hgrown, hw⟩
  obtain ⟨Ψ, hRe⟩ := (grownAlong_iff I A (cutOf p I G τ y.1)).1 hgrown
  have hfar := hd (cutOf p I G τ y.1) A Ψ hJm hout hJs hRe
  have hsn : 1 / ((n : ℝ) + 1) < (cutOf p I G τ y.1).modulus := by rw [hJs]; exact hn
  have hx1 : mid I (xl I.modulus M) ∈ Ioo 0 I.modulus := by
    unfold mid xl
    exact ⟨by linarith, by linarith⟩
  have hx2 : mid (cutOf p I G τ y.1) (xl s n) ∈ Ioo 0 (cutOf p I G τ y.1).modulus := by
    unfold mid xl
    rw [hJs]
    exact ⟨by linarith [hs.1], by linarith⟩
  refine field_rest p hp Gr hsep hJsep hx1 hx2 (fun w hw v hv hwx hL => ?_) h y.2 hOn
  have h1 : v.re ≤ I.modulus - c := by
    refine hfar v hv fun w' hw' hlt e => ?_
    obtain ⟨k, hk⟩ := IGBlueprint.CutRefDepth.inj_shift (cutOf p I G τ y.1) hJm hw hw' (hL.symm.trans e)
    have hre : w'.re = w.re := by rw [hk]; simp
    unfold mid xl at hwx
    rw [hJs] at hwx
    linarith
  unfold mid xl
  linarith

/-- **CutRef** with the field half proved: `ForceAngle` is the one new open piece of it. -/
theorem cutRef_of_forceAngle (p : PairParameters) (hp : p.good)
    (hgl : RefGlue p)
    (hfm : ForceMem p)
    (hinj : ∀ I : AnnularCut, I.marked → StripInj I)
    (hreach : ∀ I : AnnularCut, I.marked → I.separated → CutRefStub.ReachAll I)
    (hfall : ∀ I : AnnularCut, I.marked → I.separated → GrownFall I)
    (hfa : ForceAngle p) : CutRef p :=
  cutRef_of_pieces p hp hgl hfm hinj hreach hfall hfa (restField p hp hgl hfm)

end IGBlueprint.CutRefField

end

end
