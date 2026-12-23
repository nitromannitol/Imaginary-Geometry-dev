import IGBlueprint.Lib.N79_1RulWstCur

/-!
# Step 1b of 79.1, `StopRun`: part D, the rule

`ruleStep`: the first visit of `F` is read from the driving function killed there, by the first-hit rule of IG I. It is announced by the first visits of
the closed neighbourhoods `cthickening (δ / (k + 1)) F`, where `δ` is so small that `0` is not in the first of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulWst

open IGBlueprint
open IGBlueprint.Lib.N29_4Fin (Kf cap_cont cap_mono cap_zero)
open IGBlueprint.Lib.N29_8Fin (cap_strict)
open InteractingSLE InteractingSLE.LawUnique InteractingSLE.Restart.StoppedExtendWF InteractingSLE.Restart.FlowStopIdentG

/-- The whole path as a history which is never killed. -/
def rd (x : ℝ≥0 → ℝ) : HistorySpace 0 0 := (⊤, fun p => (x (dyadicTime p), fun _ => 0, fun _ => 0))

theorem measurable_rd : Measurable rd := by
  refine measurable_const.prodMk (measurable_pi_iff.2 fun p => ?_)
  exact (measurable_pi_apply _).prodMk (measurable_const.prodMk measurable_const)

/-- The first visit of `F` by the trace of the path. -/
def fv (F : Set ℂ) (x : ℝ≥0 → ℝ) : ℝ≥0∞ := hitRule (histTrace 0) F (rd x)

theorem measurable_fv (F : Set ℂ) : Measurable (fv F) := (measurable_hitRule (fun _ => measurable_histTrace 0 _) F).comp measurable_rd

/-- First visits are functions of the own past; no continuity is needed. -/
theorem fv_own (F : Set ℂ) {x y : ℝ≥0 → ℝ} {r : ℝ≥0∞} (h : ∀ u : ℝ≥0, (u : ℝ≥0∞) < r → x u = y u) (hle : fv F x ≤ r) : fv F y = fv F x := by
  have hag : AgreeBefore (rd x) (rd y) r := fun p hp => by
    show (x (dyadicTime p), _, _) = (y (dyadicTime p), _, _)
    rw [h _ hp]
  have hψ := isNonAnticipating_histTrace (nL := 0) (nR := 0) 0
  unfold fv at hle ⊢
  by_cases hA : hitStart (histTrace 0) F (rd x) < ⊤ ∧ hitGap (histTrace 0) F (rd x) (hitStart (histTrace 0) F (rd x)) = 0
  · have hR : hitRule (histTrace 0) F (rd x) = hitStart (histTrace 0) F (rd x) := ite_eq_left hA
    rw [hR] at hle ⊢
    have hgap : ∀ t, t ≤ r → hitGap (histTrace 0) F (rd y) t = hitGap (histTrace 0) F (rd x) t := fun t ht =>
      (hitGap_congr le_top le_top fun p hp => hψ.eq_of_agreeBefore hag (lt_of_lt_of_le hp ht)).symm
    have hs : hitStart (histTrace 0) F (rd y) = hitStart (histTrace 0) F (rd x) := by
      refine le_antisymm (hitStart_le le_top (by rw [hgap _ hle]; exact hA.2)) (le_hitStart fun t _ h0 => ?_)
      by_contra hts
      push Not at hts
      exact absurd (hitStart_le le_top (by rw [← hgap t (hts.le.trans hle)]; exact h0)) (not_le.2 hts)
    unfold hitRule
    rw [hs, hgap _ hle, ite_eq_left hA]
  · have hR : hitRule (histTrace 0) F (rd x) = ⊤ := ite_eq_right hA
    rw [hR, top_le_iff] at hle
    subst hle
    have : x = y := funext fun u => h u ENNReal.coe_lt_top
    rw [this]

theorem fv_lt (F : Set ℂ) {x y : ℝ≥0 → ℝ} {r : ℝ≥0∞} (h : ∀ u : ℝ≥0, (u : ℝ≥0∞) < r → x u = y u) (hlt : r < fv F x) : r < fv F y := by
  by_contra h1
  rw [fv_own F (fun u hu => (h u hu).symm) (not_lt.1 h1)] at hlt
  exact h1 hlt

/-- The latest of the first visits of the sets `G k`, `k ≤ n`, cut at `n`. -/
def ann (G : ℕ → Set ℂ) (n : ℕ) (x : ℝ≥0 → ℝ) : ℝ≥0∞ := min ((Finset.range (n + 1)).sup fun k => fv (G k) x) n

theorem measurable_ann (G : ℕ → Set ℂ) (n : ℕ) : Measurable (ann G n) := by
  have : Measurable fun x => (Finset.range (n + 1)).sup fun k => fv (G k) x := by
    simp only [Finset.sup_eq_iSup]
    exact Measurable.iSup fun k => Measurable.iSup fun _ => measurable_fv (G k)
  exact this.min measurable_const

theorem ann_own (G : ℕ → Set ℂ) (n : ℕ) (x y : ℝ≥0 → ℝ) (h : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ ann G n x → x u = y u) : ann G n y = ann G n x := by
  rcases le_or_gt ((Finset.range (n + 1)).sup fun k => fv (G k) x) (n : ℝ≥0∞) with h1 | h1
  · have h2 : ann G n x = (Finset.range (n + 1)).sup fun k => fv (G k) x := min_eq_left h1
    have h3 : ∀ k ∈ Finset.range (n + 1), fv (G k) y = fv (G k) x := fun k hk =>
      fv_own (G k) (r := ann G n x) (fun u hu => h u hu.le) (h2 ▸ Finset.le_sup (f := fun k => fv (G k) x) hk)
    unfold ann
    rw [Finset.sup_congr rfl h3]
  · have h2 : ann G n x = n := min_eq_right h1.le
    rw [h2]
    obtain ⟨k, hk, h3⟩ := Finset.lt_sup_iff.1 h1
    have h4 := fv_lt (G k) (r := (n : ℝ≥0∞)) (fun u hu => h u (by rw [h2]; exact hu.le)) h3
    exact min_eq_right (h4.le.trans (Finset.le_sup (f := fun k => fv (G k) y) hk))

theorem ann_mono (G : ℕ → Set ℂ) (x : ℝ≥0 → ℝ) : Monotone fun n => ann G n x := fun _ _ h =>
  min_le_min (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))) (by exact_mod_cast h)

/-- The driving function killed at `V`. -/
def kl (Q : ℝ≥0 → ℝ) (V : ℝ≥0) : HistorySpace 0 0 :=
  killedHistory (fun u (_ : Unit) => Q u) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ => (V : ℝ≥0∞)) ()

/-- The driving function alone, from a history. -/
def pr {nL nR : ℕ} (γ : HistorySpace nL nR) : HistorySpace 0 0 := (γ.1, fun p => ((γ.2 p).1, fun _ => 0, fun _ => 0))

theorem measurable_pr {nL nR : ℕ} : Measurable (pr (nL := nL) (nR := nR)) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun p => ?_)
  exact (measurable_fst.comp ((measurable_pi_apply p).comp measurable_snd)).prodMk (measurable_const.prodMk measurable_const)

theorem pr_kill {nL nR : ℕ} (Q : ℝ≥0 → ℝ) (V : ℝ≥0) (vL : Fin nL → ℝ≥0 → ℝ) (vR : Fin nR → ℝ≥0 → ℝ) :
    pr (killedHistory (fun u (_ : Unit) => Q u) (fun i u _ => vL i u) (fun j u _ => vR j u) (fun _ => (V : ℝ≥0∞)) ()) = kl Q V := by
  refine Prod.ext rfl (funext fun p => ?_)
  unfold pr kl killedHistory
  simp only []
  split_ifs <;> rfl

theorem galmarino_pr {nL nR : ℕ} (F : Set ℂ) : IsHistGalmarino fun γ : HistorySpace nL nR => hitRule (histTrace 0) F (pr γ) := by
  intro γ γ' ⟨g, h1, h2⟩ ⟨g', h1', h2'⟩ h3 h4 h5
  refine (isStrongGalmarino_hitRule (isNonAnticipating_histTrace 0) F).isHistGalmarino (pr γ) (pr γ')
    ⟨fun t => ((g t).1, fun _ => 0, fun _ => 0), ?_, fun p hp => ?_⟩ ⟨fun t => ((g' t).1, fun _ => 0, fun _ => 0), ?_, fun p hp => ?_⟩ h3 h4 fun p hp => ?_
  · exact (continuous_fst.comp_continuousOn h1).prodMk (continuousOn_const.prodMk continuousOn_const)
  · show ((γ.2 p).1, _, _) = _; rw [h2 p hp]
  · exact (continuous_fst.comp_continuousOn h1').prodMk (continuousOn_const.prodMk continuousOn_const)
  · show ((γ'.2 p).1, _, _) = _; rw [h2' p hp]
  · show ((γ.2 p).1, _, _) = ((γ'.2 p).1, _, _); rw [h5 p hp]

section
variable {Q : ℝ≥0 → ℝ} {V : ℝ≥0} {β : ℝ≥0 → ℂ} (hβ : IsGeneratingTrace Q (V : ℝ≥0∞) β) (hQ0 : Q 0 = 0) (hQ : Continuous Q)
include hβ hQ0 hQ

/-- The trace read from a history killed at `V`. -/
theorem read_kill {t : ℝ≥0} (ht : (t : ℝ≥0∞) < V) : histTrace 0 (kl Q V) t = β t := by
  refine histTrace_killedHistory (y := 0) ?_ hQ0 (by simpa using hβ) ht
  exact (hQ.prodMk (continuous_const.prodMk continuous_const)).continuousOn

/-- The trace read from the whole path, before `V`. -/
theorem read_rd {p : ℕ × ℕ} (hp : (dyadicTime p : ℝ≥0∞) < V) : histTrace 0 (rd Q) (dyadicTime p) = β (dyadicTime p) := by
  rw [← read_kill hβ hQ0 hQ hp]
  refine isNonAnticipating_histTrace 0 _ _ p fun p' hp' => ?_
  unfold rd kl killedHistory
  simp only []
  rw [ite_eq_left (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hp') hp)]

/-- The first visit of a closed set before `V`. -/
theorem fv_val {G : Set ℂ} (hG : IsClosed G) {s : ℝ≥0} (h0 : 0 < s) (hs : s < V) (hoff : ∀ r < s, β r ∉ G) (hin : β s ∈ G) : fv G Q = s := by
  have hsV : (s : ℝ≥0∞) < V := ENNReal.coe_lt_coe.2 hs
  have hc : ContinuousOn β (Iic s) := hβ.2.1.mono fun r hr => (ENNReal.coe_le_coe.2 hr).trans hsV.le
  have hgap : hitGap (histTrace 0) G (rd Q) s = 0 :=
    hitGap_eq_zero h0 le_top ((hc s self_mem_Iic).mono Iio_subset_Iic_self) hin fun p hp => read_rd hβ hQ0 hQ (hp.trans hsV)
  have hpos : ∀ t : ℝ≥0∞, t < s → 0 < hitGap (histTrace 0) G (rd Q) t := fun t ht => by
    lift t to ℝ≥0 using ne_top_of_lt ht
    have ht' : t < s := ENNReal.coe_lt_coe.1 ht
    exact pos_hitGap hG (hc.mono (Iic_subset_Iic.2 ht'.le)) (fun r hr => hoff r (lt_of_le_of_lt hr ht'))
      (fun p hp _ => read_rd hβ hQ0 hQ ((ENNReal.coe_le_coe.2 hp).trans_lt (ht.trans hsV))) le_rfl
  have hst : hitStart (histTrace 0) G (rd Q) = s := by
    refine le_antisymm (hitStart_le le_top hgap) (le_hitStart fun t _ h1 => ?_)
    by_contra h2
    exact (hpos t (not_le.1 h2)).ne' h1
  unfold fv hitRule
  rw [ite_eq_left ⟨by rw [hst]; exact ENNReal.coe_lt_top, by rw [hst]; exact hgap⟩, hst]

/-- The first visit of a closed neighbourhood of a point of the trace. -/
theorem fv_near {G : Set ℂ} (hG : IsClosed G) (hV : 0 < V) (h0 : (0 : ℂ) ∉ G) (h1 : G ∈ 𝓝 (β V)) :
    ∃ s : ℝ≥0, s < V ∧ β s ∈ G ∧ fv G Q = s := by
  have hc : ContinuousOn β (Icc 0 V) := hβ.2.1.mono fun r hr => ENNReal.coe_le_coe.2 hr.2
  obtain ⟨r, hr, h2⟩ : ∃ r < V, β r ∈ G := by
    have h3 : Tendsto β (𝓝[<] V) (𝓝 (β V)) :=
      (hc V ⟨zero_le, le_rfl⟩).mono_left (nhdsWithin_mono V fun r (h : r < V) => ⟨zero_le, h.le⟩)
    have : (𝓝[<] V).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hV⟩
    obtain ⟨r, h4, h5⟩ := ((h3.eventually h1).and self_mem_nhdsWithin).exists
    exact ⟨r, h5, h4⟩
  have hK : IsCompact (Icc 0 V ∩ β ⁻¹' G) := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc hG) inter_subset_left
  obtain ⟨s, ⟨hs, hs1⟩, hs2⟩ := hK.exists_isLeast ⟨r, ⟨zero_le, hr.le⟩, h2⟩
  have hsV : s < V := lt_of_le_of_lt (hs2 ⟨⟨zero_le, hr.le⟩, h2⟩) hr
  refine ⟨s, hsV, hs1, fv_val hβ hQ0 hQ hG (pos_iff_ne_zero.2 fun h => h0 ?_) hsV (fun t ht h3 => ?_) hs1⟩
  · have h4 : β s ∈ G := hs1
    rwa [h, hβ.1] at h4
  · exact absurd (hs2 ⟨⟨zero_le, ht.le.trans hs.2⟩, h3⟩) (not_le.2 ht)

/-- **The announcing**: closed neighbourhoods which shrink to `F`. -/
theorem ann_tend {F : Set ℂ} (hV : 0 < V) (hF : IsClosed F) (hoff : ∀ s < V, β s ∉ F) (hin : β V ∈ F) {δ : ℝ} (hδ : 0 < δ)
    (h0 : (0 : ℂ) ∉ Metric.cthickening δ F) :
    (∀ n, ann (fun k : ℕ => Metric.cthickening (δ / (k + 1)) F) n Q < V) ∧
      Tendsto (fun n => ann (fun k : ℕ => Metric.cthickening (δ / (k + 1)) F) n Q) atTop (𝓝 (V : ℝ≥0∞)) := by
  set G : ℕ → Set ℂ := fun k => Metric.cthickening (δ / (k + 1)) F with hG
  have hr : ∀ k : ℕ, 0 < δ / ((k : ℝ) + 1) := fun k => by positivity
  have hle : ∀ k : ℕ, δ / ((k : ℝ) + 1) ≤ δ := fun k => div_le_self hδ.le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have key : ∀ k, ∃ s : ℝ≥0, s < V ∧ β s ∈ G k ∧ fv (G k) Q = s := fun k =>
    fv_near hβ hQ0 hQ Metric.isClosed_cthickening hV (fun h => h0 (Metric.cthickening_mono (hle k) _ h))
      (mem_of_superset (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening (hr k) _ hin)) (Metric.thickening_subset_cthickening _ _))
  have hlt : ∀ n, ann G n Q < V := fun n => by
    refine lt_of_le_of_lt (min_le_left _ _) ((Finset.sup_lt_iff (ENNReal.coe_pos.2 hV)).2 fun k _ => ?_)
    obtain ⟨s, h1, -, h2⟩ := key k
    rw [h2]; exact ENNReal.coe_lt_coe.2 h1
  refine ⟨hlt, tendsto_order.2 ⟨fun a ha => ?_, fun b hb => .of_forall fun n => (hlt n).trans hb⟩⟩
  lift a to ℝ≥0 using ne_top_of_lt ha
  have ha' : a < V := ENNReal.coe_lt_coe.1 ha
  have hc : ContinuousOn (fun s => Metric.infEDist (β s) F) (Icc 0 a) := Metric.continuous_infEDist.comp_continuousOn
    (hβ.2.1.mono fun r hr => (ENNReal.coe_le_coe.2 hr.2).trans ha.le)
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le (a := a))) hc
  have hpos : 0 < Metric.infEDist (β s₀) F := Metric.infEDist_pos_iff_notMem_closure.2 (by
    rw [hF.closure_eq]; exact hoff _ (lt_of_le_of_lt hs₀.2 ha'))
  have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (δ / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => δ / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
      simpa [mul_one_div, div_eq_mul_inv] using this
    simpa using ENNReal.tendsto_ofReal h1
  have hnat : ∀ᶠ n : ℕ in atTop, (a : ℝ≥0∞) < n := by
    obtain ⟨m, hm⟩ := exists_nat_gt a
    filter_upwards [eventually_ge_atTop m] with n hn
    calc (a : ℝ≥0∞) < ((m : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hm
      _ ≤ n := by rw [ENNReal.coe_natCast]; exact_mod_cast hn
  filter_upwards [hnat, ht.eventually (gt_mem_nhds hpos)] with n h1 h2
  refine lt_min (lt_of_lt_of_le ?_ (Finset.le_sup (f := fun k => fv (G k) Q) (Finset.self_mem_range_succ n))) h1
  obtain ⟨s, -, h3, h4⟩ := key n
  rw [h4]
  refine ENNReal.coe_lt_coe.2 (not_le.1 fun h5 => ?_)
  have h6 : Metric.infEDist (β s) F ≤ ENNReal.ofReal (δ / ((n : ℝ) + 1)) := h3
  exact absurd (h6.trans_lt h2) (not_lt.2 (hmin ⟨zero_le, h5⟩))

end

/-- **Part D.** -/
theorem ruleStep : RuleStep := by
  intro F nL nR hF h0
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, 0 < δ ∧ (0 : ℂ) ∉ Metric.cthickening δ F := by
    have h1 : 0 < Metric.infEDist (0 : ℂ) F := Metric.infEDist_pos_iff_notMem_closure.2 (by rwa [hF.closure_eq])
    obtain ⟨r, h2, h3⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h1
    refine ⟨r, by exact_mod_cast h2, fun h => absurd h3 (not_lt.2 ?_)⟩
    have h4 : Metric.infEDist (0 : ℂ) F ≤ ENNReal.ofReal r := h
    rwa [ENNReal.ofReal_coe_nnreal] at h4
  refine ⟨fun γ => hitRule (histTrace 0) F (pr γ), ann fun k : ℕ => Metric.cthickening (δ / (k + 1)) F,
    (measurable_hitRule (fun _ => measurable_histTrace 0 _) F).comp measurable_pr, galmarino_pr F, measurable_ann _, fun n x y h => ann_own _ n x y h,
    fun x => ann_mono _ x, fun n x => min_le_right _ _, ?_⟩
  intro X c Q ha hi hc hhit hQ0 hQ hK
  have hm := cap_strict ha hi
  obtain ⟨β, hβ, he⟩ := trace_of_hull ha hi hK
  have hV : 0 < X.cap c := by have := hm hc; rwa [cap_zero ha] at this
  have hoff : ∀ s < X.cap c, β s ∉ F := fun s hs => by
    obtain ⟨t, ht, rfl⟩ : s ∈ X.cap '' Icc 0 c := by
      have := intermediate_value_Icc (zero_le (a := c)) (cap_cont ha).continuousOn
      rw [cap_zero ha] at this
      exact this ⟨zero_le, hs.le⟩
    have htc : t < c := hm.lt_iff_lt.1 hs
    rw [he t htc.le]
    exact not_before (hhit ▸ ENNReal.coe_lt_coe.2 htc)
  have hin : β (X.cap c) ∈ F := by rw [he c le_rfl]; exact firstAt_mem ha hF hhit.symm
  obtain ⟨h1, h2⟩ := ann_tend hβ hQ0 hQ hV hF hoff hin hδ hδ0
  refine ⟨h1, h2, fun vL vR => ?_⟩
  show _ = hitRule (histTrace 0) F (pr _)
  rw [pr_kill]
  refine (hitRule_eq_of_hit hF hV rfl (hβ.2.1.mono fun r hr => ENNReal.coe_le_coe.2 hr) hoff hin fun p hp => ?_).symm
  exact read_kill hβ hQ0 hQ hp

end IGBlueprint.Lib.N79_1RulWst
