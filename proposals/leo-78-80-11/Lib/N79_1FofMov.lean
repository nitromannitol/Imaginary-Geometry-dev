import IGBlueprint.Lib.N79_1FofRay
import IGBlueprint.Lib.N79_1ForceTip
import IGBlueprint.Lib.N24_2FinRestB
import IGBlueprint.Lib.RepDiskUniq

/-!
# Node 79.1, `fore_followed` from its open parts, in the words of the library

`clauseTo_ae`: the clause off a disc about the mark, for the paths which stay away from it; from a near typical gap by `ForeMoveStep`.
`fore_clause`: the clause for the word of the second line, if its path never visits the mark.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fof

open IGBlueprint IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1FollowedTransfer
open IGBlueprint.Lib.N23_1 (radialCoverTip)

theorem cutRead_meas (T : ℝ≥0) (K : Set ℂ) : Measurable (cutRead T K) := by
  refine Measurable.prodMk (Measurable.of_eval fun r => (RadTransfer.measurable_W _).comp measurable_fst) ?_
  exact (N2_3R.measurable_restrictField (off_le K)).comp measurable_snd

theorem cset_ae {q C : ℝ} (hq : 0 < q) {L : CircleWord → Measure DiskPair} (hL : N21_1Parts.DiskKernelsBody q 0 C L) {a : CircleWord} (ha : a.ordered) :
    ∀ᵐ y ∂L a, y.1 ∈ N21_3.Cset := by
  refine ae_of_ae_map (f := Prod.fst) (p := fun r => r ∈ N21_3.Cset) measurable_fst.aemeasurable ?_
  rw [(hL.2 _ ha).1.1]; exact RepDisk.ae_cont hq ha

/-- An almost sure property of the path holds in the coupling. -/
theorem fst_ae {q C : ℝ} {L : CircleWord → Measure DiskPair} (hL : N21_1Parts.DiskKernelsBody q 0 C L) {a : CircleWord} (ha : a.ordered)
    {P : Radial → Prop} (h : ∀ᵐ r ∂radial q 0 a, P r) : ∀ᵐ y ∂L a, P y.1 := by
  refine ae_of_ae_map (f := Prod.fst) (p := P) measurable_fst.aemeasurable ?_
  rw [(hL.2 _ ha).1.1, zero_div]; exact h

/-- The strength of the word does not see its places. -/
theorem strength_same (q w w' v α β : ℝ) : (forceWord w' v α β).strength q = (forceWord w v α β).strength q := by
  unfold CircleWord.strength; rw [forceWord_total, forceWord_total]

/-- **The clause off a disc about the mark**, for the paths which stay away from the disc. -/
theorem clauseTo_ae (h2 : ForeMoveStep) {q C α β s : ℝ} (hq : flowing q) (hα : -2 < α) (hβ : -2 < β) {L : CircleWord → Measure DiskPair}
    (hL : N21_1Parts.DiskKernelsBody q 0 C L) {w w' v ε : ℝ} (T : ℝ≥0) (hw : w - v ∈ Ioo 0 (2 * π)) (hw' : w' - v ∈ Ioo 0 (2 * π)) (hε : |w' - w| < ε)
    {Ω : Set ℂ} (hΩD : Ω ⊆ D) (hΩK : Disjoint Ω (closedBall (cis w) ε)) {Z : ℕ → ℂ}
    (h : ∀ᵐ y ∂L (forceWord w' v α β), ∀ t : ℝ≥0, 0 < t → radialTip y.1.W t ∈ Ω → Clause q s Ω Z y.1.W y.2 t) :
    ∀ᵐ y ∂L (forceWord w v α β), (∀ t ≤ T, radialTip y.1.W t ∉ closedBall (cis w) ε) → ClauseTo q s Ω Z T y := by
  set K := closedBall (cis w) ε with hKdef
  have ho := forceWord_ordered (α := α) (β := β) ⟨hw.1.le, hw.2.le⟩
  have ho' := forceWord_ordered (α := α) (β := β) ⟨hw'.1.le, hw'.2.le⟩
  have : IsProbabilityMeasure (L (forceWord w' v α β)) := hL.1.2 _ ho'
  have : StandardBorelSpace (Fld (win (D \ K))) := LQGMetric.standardBorelSpace_distOn _
  let Q : (ℚ → ℝ) × Fld (win (D \ K)) → Prop := fun z => ∀ y : DiskPair, y.1 ∈ N21_3.Cset → cutRead T K y = z → ClauseTo q s Ω Z T y
  have h3 : ∀ᵐ y ∂L (forceWord w' v α β), Q (cutRead T K y) := by
    filter_upwards [h, cset_ae hq.1 hL ho'] with y hy hc y' hc' e
    exact clauseTo_congr hΩD hΩK hc.1 hc'.1 e.symm fun t t0 _ ht => hy t t0 ht
  have h4 : ∀ᵐ z ∂(L (forceWord w' v α β)).map (cutRead T K), Q z :=
    N22_1Fin.ae_map_of_ae' (cutRead_meas T K) (N24_2Fin.stdAe_pair (cset_ae hq.1 hL ho')) (N24_2Fin.stdAe_std _) h3
  obtain ⟨S, hS, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 h4)
  have h5 : ∀ᵐ y ∂L (forceWord w' v α β), cutRead T K y ∉ S := by
    have h6 : ∀ᵐ z ∂(L (forceWord w' v α β)).map (cutRead T K), z ∉ S := measure_eq_zero_iff_ae_notMem.1 hS0
    exact ae_of_ae_map (cutRead_meas T K).aemeasurable h6
  filter_upwards [h2 q C α β hq hα hβ L hL w w' v ε T hw hw' hε S hSm h5, cset_ae hq.1 hL ho] with y hy hc hav
  have h7 : Q (cutRead T K y) := by by_contra hn; exact hy hav (hS hn)
  exact h7 y hc rfl

/-- A near typical place of the mark. -/
theorem exists_near {P : ℝ → Prop} (h : ∀ᵐ x ∂volume.restrict (Ioo 0 (2 * π)), P x) {x ε : ℝ} (hx : x ∈ Ioo 0 (2 * π)) (hε : 0 < ε) :
    ∃ x' ∈ Ioo 0 (2 * π), |x' - x| < ε ∧ P x' := by
  by_contra hn
  push Not at hn
  have h1 := (ae_restrict_iff' measurableSet_Ioo).1 h
  have ho : IsOpen (ball x ε ∩ Ioo 0 (2 * π)) := isOpen_ball.inter isOpen_Ioo
  have hne : (ball x ε ∩ Ioo 0 (2 * π)).Nonempty := ⟨x, mem_ball_self hε, hx⟩
  refine (ho.measure_pos volume hne).ne' (measure_mono_null ?_ (ae_iff.1 h1))
  intro y hy h2
  exact hn y hy.2 (by simpa [Real.dist_eq] using hy.1) (h2 hy.2)

/-- The clause off a disc about the mark, from the open parts. -/
theorem fore_off (h1 : ForeGapStep) (h2 : ForeMoveStep) {p : PairParameters} (hp : p.good) (hR : -2 < p.right) (hl : -2 < p.left)
    {L : CircleWord → Measure DiskPair} (hL : N21_1Parts.DiskKernelsBody p.q 0 (π * chi p.q / 2 - p.ρ * lam p.q / 2 + p.d) L)
    {w v ε : ℝ} (hw : w - v ∈ Ioo 0 (2 * π)) (hε : 0 < ε) (m : ℝ≥0)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0}) {Z : ℕ → ℂ} (hZ : Ω ⊆ closure (range Z ∩ Ω)) :
    ∀ᵐ y ∂L (forceWord w v p.right p.left), (∀ t ≤ m, radialTip y.1.W t ∉ closedBall (cis w) ε) →
      ClauseTo p.q ((forceWord w v p.right p.left).strength p.q) (Ω \ closedBall (cis w) ε) Z m y := by
  have ho : IsOpen (Ω \ closedBall (cis w) ε) := hΩ.sdiff isClosed_closedBall
  have hZ' : Ω \ closedBall (cis w) ε ⊆ closure (range Z ∩ (Ω \ closedBall (cis w) ε)) := by
    intro z hz
    have h4 : z ∈ (Ω \ closedBall (cis w) ε) ∩ closure (range Z ∩ Ω) := ⟨hz, hZ hz.1⟩
    have h5 : (Ω \ closedBall (cis w) ε) ∩ (range Z ∩ Ω) ⊆ range Z ∩ (Ω \ closedBall (cis w) ε) := fun x hx => ⟨hx.2.1, hx.1⟩
    exact closure_mono h5 (ho.inter_closure h4)
  obtain ⟨x', hx', hd, hP⟩ := exists_near (h1 p hp L hL v _ ho (sdiff_subset.trans hΩD) Z hZ') hw hε
  rw [strength_same p.q w (v + x') v] at hP
  have e1 : v + x' - v = x' := by ring
  have e2 : v + x' - w = x' - (w - v) := by ring
  have hq : flowing p.q := hp.1
  have a1 : v + x' - v ∈ Ioo 0 (2 * π) := by rw [e1]; exact hx'
  have a2 : |v + x' - w| < ε := by rw [e2]; exact hd
  have a3 : Ω \ closedBall (cis w) ε ⊆ D := fun z hz => (hΩD hz.1).1
  have a4 : Disjoint (Ω \ closedBall (cis w) ε) (closedBall (cis w) ε) := disjoint_sdiff_left
  exact clauseTo_ae (Ω := Ω \ closedBall (cis w) ε) (s := (forceWord w v p.right p.left).strength p.q) (w' := v + x') (Z := Z)
    h2 hq hR hl hL m hw a1 a2 a3 a4 hP

/-- **The clause for the word of the second line**, from the open parts, if its path never visits the mark `w`. -/
theorem fore_clause (h1 : ForeGapStep) (h2 : ForeMoveStep) {p : PairParameters} (hp : p.good) (hR : -2 < p.right) (hl : -2 < p.left)
    {L : CircleWord → Measure DiskPair} (hL : N21_1Parts.DiskKernelsBody p.q 0 (π * chi p.q / 2 - p.ρ * lam p.q / 2 + p.d) L)
    {w v : ℝ} (hw : w - v ∈ Ioo 0 (2 * π)) (hav : ∀ᵐ y ∂L (forceWord w v p.right p.left), ∀ t : ℝ≥0, radialTip y.1.W t ≠ cis w)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D \ {0}) {Z : ℕ → ℂ} (hZ : Ω ⊆ closure (range Z ∩ Ω)) :
    ∀ᵐ y ∂L (forceWord w v p.right p.left), ∀ t : ℝ≥0, 0 < t → radialTip y.1.W t ∈ Ω →
      Clause p.q ((forceWord w v p.right p.left).strength p.q) Ω Z y.1.W y.2 t := by
  have hq : flowing p.q := hp.1
  have ho := forceWord_ordered (α := p.right) (β := p.left) ⟨hw.1.le, hw.2.le⟩
  have key : ∀ n m : ℕ, ∀ᵐ y ∂L (forceWord w v p.right p.left), (∀ t ≤ (m : ℝ≥0), radialTip y.1.W t ∉ closedBall (cis w) (1 / ((n : ℝ) + 1))) →
      ClauseTo p.q ((forceWord w v p.right p.left).strength p.q) (Ω \ closedBall (cis w) (1 / ((n : ℝ) + 1))) Z (m : ℝ≥0) y := by
    intro n m
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact fore_off h1 h2 hp hR hl hL hw hε (m : ℝ≥0) hΩ hΩD hZ
  have hA : ∀ᵐ y ∂L (forceWord w v p.right p.left), Continuous (radialTip y.1.W) := by
    refine fst_ae hL ho (P := fun r => Continuous (radialTip r.W)) ?_
    filter_upwards [ae_forceWord hq hR hl ⟨hw.1.le, hw.2.le⟩] with r hr
    have e : radialTip r.W = fun t => Complex.exp (Complex.I * radialCoverTip r.W t) := funext fun t => (hr.2.2.2.1 t).symm
    rw [e]; exact Complex.continuous_exp.comp (continuous_const.mul hr.2.1)
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (key n), hA, hav] with y hk hc hy t ht0 ht
  obtain ⟨m, hm⟩ := exists_nat_gt t
  -- the path up to `m` has a positive distance from the mark
  have hcomp : IsCompact (radialTip y.1.W '' Icc 0 (m : ℝ≥0)) := isCompact_Icc.image hc
  have hnot : cis w ∉ radialTip y.1.W '' Icc 0 (m : ℝ≥0) := by rintro ⟨u, -, hu⟩; exact hy u hu
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hcomp.isClosed.isOpen_compl _ hnot
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hoff : ∀ u ≤ (m : ℝ≥0), radialTip y.1.W u ∉ closedBall (cis w) (1 / ((n : ℝ) + 1)) := fun u hu hb =>
    hsub (closedBall_subset_ball hn hb) ⟨u, ⟨zero_le, hu⟩, rfl⟩
  exact clause_mono sdiff_subset (hk n m hoff t ht0 hm ⟨ht, hoff t hm.le⟩)

end IGBlueprint.Lib.N79_1Fof
