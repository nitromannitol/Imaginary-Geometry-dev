import IGBlueprint.Lib.N27_5BankRegular
import IGBlueprint.Lib.N27_5RunsHelper
import IGBlueprint.Lib.N23_1Strict
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N29_1Deck
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N27_5PlainLift
import IGBlueprint.Lib.N21_3Adm

/-! 28.2, prescribed: every short injective stretch of a line of one ray
sample contains a fresh time. No record retraces its past (node 23.1), and
a point off the closed past of an injective stretch is fresh. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open LQGMetric

namespace IGBlueprint.Lib.N28_2

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_5

/-- No record adds only points which it has already visited. -/
def NoCross (U : Window) (γ : Ray) : Prop :=
  ∀ n s t, s < t → t ≤ Ray.endTime U γ n →
    ¬ ((γ n).portion s t).finiteTrace ⊆ (γ n).trace s

theorem finiteTrace_portion {e : PlaneRay} {s t : ℝ} (hst : s ≤ t)
    (hη : ContinuousOn e.η (Icc s t)) : (e.portion s t).finiteTrace = e.η '' Icc s t := by
  show pt ⁻¹' (e.portion s t).trace = _
  rw [N27_1.PrefixState.trace_portion hst hη]
  exact OnePoint.coe_injective.preimage_image _

theorem ae_rayNoCross {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background} {p : Seed}
    {z : ℂ} {θ : ℝ} {h : Ω → Fld b.U} {γ : Ω → Ray} (hp : p.good) (hq : p.q < 4)
    (hfits : b.fits p) (hS : RaySample b p P z θ h γ) :
    ∀ᵐ x ∂P, NoCross (around b.U z) (γ x) := by
  by_cases htop : b.U = ⊤
  · have har : around b.U z = ⊤ := by simp [around, htop]
    rw [har]
    simp only [RaySample, htop, ↓reduceIte] at hS
    obtain ⟨_, _, e, heLaw, hseq⟩ := hS
    have hsrc : ∀ᵐ a ∂p.rayLaw, (N29_1.LogProps a ∧ Continuous a.tipLog) ∧
        ∀ T : ℝ, ∀ s t, s < t → t ≤ T → ¬ (a.portion s t).finiteTrace ⊆ a.trace s := by
      refine ((N29_1.ae_logProps hp hq).and (N29_1.ae_continuous_tipLog hp hq)).and ?_
      filter_upwards [(N23_1Strict.n23_1_strict p hp hq).1] with a ha T s t hst htT
      exact ((ha T).1 s t hst htT).1
    have hent : ∀ᵐ y ∂entrance p, (N29_1.LogProps y.1 ∧ Continuous y.1.tipLog) ∧
        ∀ T : ℝ, ∀ s t, s < t → t ≤ T → ¬ (y.1.portion s t).finiteTrace ⊆ y.1.trace s :=
      ae_of_ae_map (p := fun a : PlaneRay => (N29_1.LogProps a ∧ Continuous a.tipLog) ∧
          ∀ T : ℝ, ∀ s t, s < t → t ≤ T → ¬ (a.portion s t).finiteTrace ⊆ a.trace s)
        measurable_fst.aemeasurable (by rw [N24_5.map_fst_entrance hp]; exact hsrc)
    have he : ∀ᵐ x ∂P, (N29_1.LogProps (e x) ∧ Continuous (e x).tipLog) ∧
        ∀ T : ℝ, ∀ s t, s < t → t ≤ T → ¬ ((e x).portion s t).finiteTrace ⊆ (e x).trace s :=
      ae_of_ae_map heLaw.1 (heLaw.2.symm ▸ hent)
    filter_upwards [he, hseq] with x hx hsq
    obtain ⟨i, -, hγx⟩ := hsq
    change γ x = _ at hγx
    intro n s t hst ht
    rw [hγx] at ht ⊢
    have htp := hx.1.1.toTipProps
    rw [N29_1.endTime_sequence htp] at ht
    set f := (((e x).addIndex i).sequence n) with hf
    have hη : ∀ r ≤ (e x).exitTime (exhauster ⊤ n), f.η r = (e x).η r := by
      intro r hr
      have hT : ((e x).addIndex i).exitTime (exhauster ⊤ n) =
          (e x).exitTime (exhauster ⊤ n) := rfl
      show (e x).η (min (((e x).addIndex i).exitTime (exhauster ⊤ n)) r) = _
      rw [hT, min_eq_right hr]
    have hce : Continuous (e x).η := htp.cont
    have hcf : ContinuousOn f.η (Icc s t) :=
      hce.continuousOn.congr fun r hr => hη r (hr.2.trans ht)
    have himg : f.η '' Icc s t = (e x).η '' Icc s t :=
      image_congr fun r hr => hη r (hr.2.trans ht)
    have htr : f.trace s = (e x).trace s := by
      show insert 0 (f.η '' Iic s) = insert 0 ((e x).η '' Iic s)
      rw [image_congr fun r (hr : r ∈ Iic s) => hη r (le_trans hr (hst.le.trans ht))]
    rw [finiteTrace_portion hst.le hcf, himg, htr,
      ← finiteTrace_portion hst.le hce.continuousOn]
    exact hx.2 t s t hst le_rfl
  · set V := around b.U z with hVdef
    have hzU : z ∈ points b.U := hS.1
    have hprop := N25_1.properData_around hfits.1 hfits.2.1 htop hzU (θ * p.σ)
    have h22 : N27_1.H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
    have hex := N27_1.exhausts_exhauster h22 hp hprop
    have hsam := hS.2.2
    simp only [htop, ↓reduceIte] at hsam
    have hlv : ∀ᵐ y ∂maximal p V (fun w => b.m (w + z) + θ * p.σ), ∀ i,
        ∀ s t, s < t → t ≤ (y.1 i).exitTime (exhauster V i) →
          ¬ ((y.1 i).portion s t).finiteTrace ⊆ (y.1 i).trace s := by
      refine ae_all_iff.2 fun i => ?_
      have hl := N27_1.hasLawOn_maximal h22 hp hprop i
      have hO := (N23_1Strict.n23_1_strict p hp hq).2.1 V (exhauster V i) _ hprop (hex.1 i).1
      have h2 : ∀ᵐ y ∂(maximal p V (fun w => b.m (w + z) + θ * p.σ)).map
          (fun x => (x.1 i, x.2)),
          ∀ s t, s < t → t ≤ y.1.exitTime (exhauster V i) →
            ¬ (y.1.portion s t).finiteTrace ⊆ y.1.trace s := by
        rw [hl.2]
        filter_upwards [hO] with y hy s t hst ht
        exact (hy.1 s t hst ht).1
      exact ae_of_ae_map hl.1 h2
    have h3 := ae_of_ae_map hsam.1
      (show ∀ᵐ q ∂P.map (fun x => (γ x, moveField V z (θ * p.σ) (h x))), ∀ i,
        ∀ s t, s < t → t ≤ (q.1 i).exitTime (exhauster V i) →
          ¬ ((q.1 i).portion s t).finiteTrace ⊆ (q.1 i).trace s by
        rw [hsam.2]; exact hlv)
    filter_upwards [h3] with x hx
    exact hx

/-- One line of a regular ray sample: its times are closed to the past, its
position is continuous and is the one of the ray, and it is locally an arc. -/
theorem line_facts {U : Window} {z : ℂ} {γ : Ray} (hE : Exhausts (around U z)
    (exhauster (around U z))) (hR : RayReg (around U z) γ) (p : Seed) (θ : ℝ) (m : ℤ) :
    let a := Passage.fromRay U z γ p θ m
    (∀ t ∈ a.I, Iic t ⊆ a.I) ∧ ContinuousOn a.pos a.I ∧
      ∀ t ∈ a.I, a.localArc t ∧ a.pos t = Ray.atPoint U z γ t := by
  intro a
  have hord := N27_1.StageOrder hE hR.cons hR.cont
  have harc := N27_1.ArcSample (k := p.q) (θ := θ) (N27_1.ClockLog hord hE hR.stage)
  have hpos : a.pos = (Passage.ray U z γ p.q θ).pos := by
    funext t
    show Complex.exp (deck m (Ray.logPath (around U z) γ t)) + z
      = Complex.exp (deck 0 (Ray.logPath (around U z) γ t)) + z
    rw [N29_1.exp_deck, N29_1.exp_deck]
  have hls := harc.1
  refine ⟨hls.2.2.1, hpos ▸ hls.2.2.2.1, fun t ht => ⟨?_, ?_⟩⟩
  · refine (N29_1.localArc_congr (a := a) (a' := Passage.ray U z γ p.q θ) rfl hpos
      (n := m) ?_ t).2 (hls.2.2.2.2.2 t ht).2
    intro s u
    show logSecants _ (deck m ∘ Ray.logPath (around U z) γ) s u +
        expTurn (deck m (Ray.logPath (around U z) γ s)) (deck m (Ray.logPath (around U z) γ u)) =
      logSecants _ (deck 0 ∘ Ray.logPath (around U z) γ) s u +
        expTurn (deck 0 (Ray.logPath (around U z) γ s)) (deck 0 (Ray.logPath (around U z) γ u))
          + m * fullTurn
    rw [N29_1.logSecants_deck, N29_1.logSecants_deck, N29_1.expTurn_deck, N29_1.expTurn_deck]
    push_cast
    ring
  · rw [hpos]
    exact harc.2 t ht

/-- A fresh time inside every injective stretch of a line. -/
theorem fresh_between {U : Window} {z : ℂ} {γ : Ray} (hE : Exhausts (around U z)
    (exhauster (around U z))) (hR : RayReg (around U z) γ) (hN : NoCross (around U z) γ)
    (p : Seed) (θ : ℝ) (m : ℤ) {α β : ℝ} (hαβ : α < β)
    (hβ : β ∈ (Passage.fromRay U z γ p θ m).I)
    (hinj : InjOn (Passage.fromRay U z γ p θ m).pos (Icc α β)) :
    ∃ u ∈ Ioo α β, (Passage.fromRay U z γ p θ m).fresh u := by
  have hf := line_facts hE hR p θ m
  set a := Passage.fromRay U z γ p θ m with ha
  obtain ⟨hdown, hcont, hloc⟩ := hf
  have hIa : a.I = {t | Ray.live (around U z) γ t} := rfl
  set g := (α + β) / 2 with hg
  have hαg : α < g := by rw [hg]; linarith
  have hgβ : g < β := by rw [hg]; linarith
  have hgI : g ∈ a.I := hdown β hβ hgβ.le
  obtain ⟨n, hn⟩ : Ray.live (around U z) γ g := by rw [hIa] at hgI; exact hgI
  have hord := N27_1.StageOrder hE hR.cons hR.cont
  have hpos : ∀ t ≤ Ray.endTime (around U z) γ n, t ∈ a.I ∧ a.pos t = (γ n).η t + z := by
    intro t ht
    have htI : t ∈ a.I := by rw [hIa]; exact ⟨n, ht⟩
    refine ⟨htI, ?_⟩
    rw [(hloc t htI).2]
    show (Ray.atClock (around U z) γ t).η t + z = _
    rw [(N27_1.ReadLogStage (fun k => hord k) (n := n) (t := t) ht).2]
    show (γ n).η (min t t) + z = _
    rw [min_self]
  have hηc : Continuous (γ n).η := (hR.cont n).1.1.2
  have hcross := hN n α g hαg hn
  rw [finiteTrace_portion hαg.le hηc.continuousOn] at hcross
  obtain ⟨w, ⟨u, hu, rfl⟩, hnew⟩ := Set.not_subset.1 hcross
  have hαu : α < u := by
    rcases hu.1.eq_or_lt with h | h
    · exact absurd (Or.inr ⟨α, self_mem_Iic, by rw [h]⟩) hnew
    · exact h
  have huβ : u < β := lt_of_le_of_lt hu.2 hgβ
  have huT : u ≤ Ray.endTime (around U z) γ n := hu.2.trans hn
  have huI := (hpos u huT).1
  refine ⟨u, ⟨hαu, huβ⟩, ?_⟩
  have hclosed : IsClosed ((γ n).trace α) :=
    N21_3.isClosed_trace (γ n) α (hR.cont n).2 hηc.continuousOn
  refine N27_5.fresh_of_closed (s := α) huI hαu (hloc u huI).1
    (hcont.mono fun r hr => hdown u huI hr.2) (fun r hr h => ?_)
    (C := (fun w => w - z) ⁻¹' (γ n).trace α)
    (hclosed.preimage (continuous_id.sub continuous_const)) (fun r hr hrα => ?_) ?_
  · exact hinj ⟨hr.1, hr.2.trans huβ.le⟩ ⟨hαu.le, huβ.le⟩ h
  · have hrT : r ≤ Ray.endTime (around U z) γ n := (hrα.trans hαg.le).trans hn
    show a.pos r - z ∈ (γ n).trace α
    rw [(hpos r hrT).2, add_sub_cancel_right]
    exact Or.inr ⟨r, hrα, rfl⟩
  · show a.pos u - z ∉ (γ n).trace α
    rw [(hpos u huT).2, add_sub_cancel_right]
    exact hnew

end IGBlueprint.Lib.N28_2
