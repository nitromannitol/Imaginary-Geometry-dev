import IGBlueprint.Lib.PrintedP18Follow
import IGBlueprint.Lib.PrintedP18Ray
import IGBlueprint.Lib.N35_3Ends

/-!
# IG IV, Theorem 1.8, last sentence, for lines from inside in every background

`lastSentenceInteriorWhole`: a line from inside is the one flow line of the conditional field from its tip, up
to its first contact, also when other lines are drawn completely and when nothing of the line is drawn.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N30_4Fin

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n}

/-- **Two paths which are the same curves up to the shorter one make their first contact together.** `G` is the
set in which both stay before the contact. -/
theorem curves_to_contact {B C : ℝ → ℂ} {p q : ℝ → Curve} {s τ τ' : ℝ} {w w' : ℂ} {G : Set ℂ}
    (hsτ : s < τ) (hsτ' : s < τ')
    (contB : ∀ u ∈ Ioo s τ, ContinuousOn B (Icc s u)) (contC : ∀ u ∈ Ioo s τ', ContinuousOn C (Icc s u))
    (inB : ∀ v ∈ Ico s τ, B v ∈ G) (inC : ∀ v ∈ Ico s τ', C v ∈ G)
    (limB : Tendsto B (𝓝[<] τ) (𝓝 w)) (limC : Tendsto C (𝓝[<] τ') (𝓝 w'))
    (endB : w ∉ G) (endC : w' ∉ G)
    (ends : ∀ a ∈ Ioo s τ, ∀ b ∈ Ioo s τ', p a = q b → B a = C b)
    (same : ∀ a ∈ Ioo s τ, ∀ b ∈ Ioo s τ', SameUpTo p q s a b) :
    w = w' ∧ SameCurves p q s τ τ' := by
  have compB : ∀ u ∈ Ioo s τ, IsClosed (B '' Icc s u) ∧ B '' Icc s u ⊆ G := fun u hu =>
    ⟨(isCompact_Icc.image_of_continuousOn (contB u hu)).isClosed,
      image_subset_iff.2 fun v hv => inB v ⟨hv.1, hv.2.trans_lt hu.2⟩⟩
  have compC : ∀ u ∈ Ioo s τ', IsClosed (C '' Icc s u) ∧ C '' Icc s u ⊆ G := fun u hu =>
    ⟨(isCompact_Icc.image_of_continuousOn (contC u hu)).isClosed,
      image_subset_iff.2 fun v hv => inC v ⟨hv.1, hv.2.trans_lt hu.2⟩⟩
  have nbrB : ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo s τ := Ioo_mem_nhdsLT hsτ
  have nbrC : ∀ᶠ t in 𝓝[<] τ', t ∈ Ioo s τ' := Ioo_mem_nhdsLT hsτ'
  have left : ∀ u ∈ Ioo s τ, ∃ u' ∈ Ioo s τ', p u = q u' := by
    intro u hu
    by_contra hcon
    have h1 : ∀ᶠ t in 𝓝[<] τ', C t ∈ B '' Icc s u := by
      filter_upwards [nbrC] with t ht
      rcases same u hu t ht with ⟨c, hc, e⟩ | ⟨c, hc, e⟩
      · exact ⟨c, ⟨hc.1.le, hc.2⟩, ends c ⟨hc.1, hc.2.trans_lt hu.2⟩ t ht e⟩
      · exact (hcon ⟨c, ⟨hc.1, hc.2.trans_lt ht.2⟩, e.symm⟩).elim
    exact endC ((compB u hu).2 ((compB u hu).1.mem_of_tendsto limC h1))
  have right : ∀ u' ∈ Ioo s τ', ∃ u ∈ Ioo s τ, p u = q u' := by
    intro u' hu'
    by_contra hcon
    have h1 : ∀ᶠ t in 𝓝[<] τ, B t ∈ C '' Icc s u' := by
      filter_upwards [nbrB] with t ht
      rcases same t ht u' hu' with ⟨c, hc, e⟩ | ⟨c, hc, e⟩
      · exact (hcon ⟨c, ⟨hc.1, hc.2.trans_lt ht.2⟩, e⟩).elim
      · exact ⟨c, ⟨hc.1.le, hc.2⟩, (ends t ht c ⟨hc.1, hc.2.trans_lt hu'.2⟩ e.symm).symm⟩
    exact endB ((compC u' hu').2 ((compC u' hu').1.mem_of_tendsto limB h1))
  refine ⟨?_, left, right⟩
  by_contra hne
  obtain ⟨U, V, hU, hV, hwU, hwV, hUV⟩ := t2_separation hne
  obtain ⟨a₀, ha₀, hsub⟩ :=
    (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hsτ).1 (limB (hU.mem_nhds hwU))
  obtain ⟨a₁, ha₁, ha₁'⟩ := exists_between ha₀.2
  have hK := compB a₁ ⟨ha₀.1.trans_lt ha₁, ha₁'⟩
  have hw'K : w' ∉ B '' Icc s a₁ := fun h => endC (hK.2 h)
  have h1 : ∀ᶠ t in 𝓝[<] τ', False := by
    filter_upwards [nbrC, limC (hV.mem_nhds hwV), limC (hK.1.isOpen_compl.mem_nhds hw'K)] with t ht htV htK
    obtain ⟨c, hc, e⟩ := right t ht
    have ec := ends c hc t ht e
    have htV' : C t ∈ V := htV
    have htK' : C t ∉ B '' Icc s a₁ := htK
    rcases le_or_gt c a₁ with h | h
    · exact htK' (ec ▸ ⟨c, ⟨hc.1.le, h⟩, rfl⟩)
    · have hcU : B c ∈ U := hsub ⟨ha₁.trans h, hc.2⟩
      exact Set.disjoint_left.1 hUV hcU (ec ▸ htV')
  exact h1.exists.choose_spec

/-- The path of a ray, read at a later time, is continuous. -/
theorem clock_continuous {p : Seed} {V : Window} {Y : Ray} (hY : Rg p V Y) (u : ℝ) :
    Continuous (Ray.atClock V Y u).η :=
  (hY.adm (sInf {k | u ≤ Ray.endTime V Y k})).continuous_η.comp (continuous_const.min continuous_id)

/-- The ray is continuous up to a time at which it is alive. -/
theorem atPoint_continuousOn {p : Seed} {U : Window} {z : ℂ} {Y : Ray} (hY : Rg p (around U z) Y) {s u : ℝ}
    (hu : Ray.live (around U z) Y u) : ContinuousOn (Ray.atPoint U z Y) (Icc s u) :=
  ((clock_continuous hY u).add continuous_const).continuousOn.congr fun _ hv =>
    congrArg (· + z) (past_eq hY hv.2 hu).symm

/-- Equal pieces of two rays end at the same point. -/
theorem portion_ends {p : Seed} {U : Window} {z : ℂ} {X Y : Ray} (hX : Rg p (around U z) X)
    (hY : Rg p (around U z) Y) {s a b : ℝ}
    (h : (Ray.atClock (around U z) X a).portion s a = (Ray.atClock (around U z) Y b).portion s b) :
    Ray.atPoint U z X a = Ray.atPoint U z Y b := by
  have key : ∀ {Z : Ray}, Rg p (around U z) Z → ∀ u : ℝ,
      ((Ray.atClock (around U z) Z u).portion s u).finish = pt ((Ray.atClock (around U z) Z u).η u) := by
    intro Z hZ u
    have hg : Continuous fun y : ℝ => pt ((Ray.atClock (around U z) Z u).η (s + (u - s) * y)) :=
      OnePoint.continuous_coe.comp ((clock_continuous hZ u).comp (by fun_prop))
    have h1 := N35_3.finish_ofFun' hg.continuousOn
    unfold PlaneRay.portion
    rw [h1]
    simp
  have h1 := congrArg Curve.finish h
  rw [key hX a, key hY b] at h1
  exact congrArg (· + z) (OnePoint.coe_injective h1)

/-- **The line itself is a flow line from its tip**, complete lines allowed. -/
theorem line_flows_whole (P : Measure Ω) (r : SurveyRun d m Ω) (hl : r.legal P) (ho : d.ordinary) :
    ∀ᵐ x ∂P, (∀ i, Rg d.p (around d.b.U (d.z i)) (r.γ x i)) ∧
      ∀ i s, tipFree r x i s → (r.current x i s ∨ ∃ q : ℚ, s = q) →
      ∀ t, s < t → (∀ v ∈ Icc s t, tipFree r x i v) → FlowFromTip r x i s t (r.γ x i) := by
  filter_upwards [free_tip_whole P r hl ho, ae_rel_of_legal P r hl] with x hx H
  refine ⟨H.rg, fun i s hs hcase t hst hfree => ?_⟩
  have e := withRay_self_at r x i
  obtain ⟨hstart, hgoes⟩ := hx i s hs hcase
  refine
    { lt := hst
      regular := H.rg i
      past := fun v _ => rfl
      domain := complement_self r x i
      field := field_self r x i
      free := fun v hv => (tipFree_self r x i v).symm ▸ hfree v hv
      start := ?_
      goes := ?_ }
  · simp only [outgoingFree, complement_self, field_self, origin_self, tipFree_self, e]
    exact hstart
  · intro v hsv hvt
    have := hgoes v hsv fun w hw => hfree w ⟨hw.1, hw.2.trans hvt.le⟩
    simp only [followsNear, SurveyRun.position, SurveyRun.others, complement_self, field_self, origin_self,
      tipFree_self, e] at this ⊢
    exact this

/-- **The last sentence of Theorem 1.8 for lines from inside**, in the plane and in every proper domain with
harmonic data, other lines stopped or drawn completely. -/
theorem lastSentenceInteriorWhole : LastSentenceInteriorWhole := by
  intro n m Ω _ d P r hl ho
  filter_upwards [line_flows_whole P r hl ho, flows_agree P r hl ho] with x ⟨hrg, h1⟩ h2
  intro i s hs hcase
  dsimp only
  have uniq : ∀ (Y : Ray) (t t₁ : ℝ), FlowFromTip r x i s t Y → s < t₁ →
      (∀ v ∈ Icc s t₁, tipFree r x i v) →
      SameUpTo (fun u => (Ray.atClock (around d.b.U (d.z i)) (r.γ x i) u).portion s u)
        (fun u => (Ray.atClock (around d.b.U (d.z i)) Y u).portion s u) s t₁ t :=
    fun Y t t₁ hY ht₁ hfree => h2 i s t t₁ Y (r.γ x i) hY (h1 i s hs hcase t₁ ht₁ hfree)
  refine ⟨h1 i s hs hcase, uniq, ?_⟩
  rintro Y τ τ' w w' ⟨hsτ, hB, limB, endB⟩ ⟨hsτ', hC, limC, endC⟩ hall
  have hY : Rg d.p (around d.b.U (d.z i)) Y := by
    obtain ⟨t, ht⟩ := exists_between hsτ'
    exact (hall t ht).regular
  have hin : ∀ {Z : Ray}, Rg d.p (around d.b.U (d.z i)) Z → ∀ v, Ray.live (around d.b.U (d.z i)) Z v →
      Ray.atPoint d.b.U (d.z i) Z v ∈ points d.b.U := fun hZ v hv =>
    mem_around.1 ((N28_2Fin.walks_of_rg hZ).inside_at hv le_rfl)
  have hout : ∀ {v : ℂ}, (v ∈ r.others x i ∨ v ∉ points d.b.U) → v ∉ points d.b.U \ r.others x i :=
    fun h h' => h.elim h'.2 fun h => h h'.1
  refine curves_to_contact (B := Ray.atPoint d.b.U (d.z i) (r.γ x i)) (C := Ray.atPoint d.b.U (d.z i) Y)
    (G := points d.b.U \ r.others x i) hsτ hsτ'
    (fun u hu => atPoint_continuousOn (hrg i) (hB u ⟨hu.1.le, hu.2⟩).1)
    (fun u hu => atPoint_continuousOn hY (hC u ⟨hu.1.le, hu.2⟩).1)
    (fun v hv => ⟨hin (hrg i) v (hB v hv).1, (hB v hv).2⟩)
    (fun v hv => ⟨hin hY v (hC v hv).1, (hC v hv).2⟩) limB limC (hout endB) (hout endC)
    (fun a _ b _ h => portion_ends (hrg i) hY h) fun a ha b hb => ?_
  refine uniq Y b a (hall b hb) ha.1 fun v hv => ?_
  have h3 := hB v ⟨hv.1, hv.2.trans_lt ha.2⟩
  exact ⟨h3.1, fun u hu => (hs.2.1 u hu).imp id fun ⟨t', h8, h9⟩ => ⟨t', h8.trans hv.1, h9⟩, h3.2⟩

end IGBlueprint.PrintedIV.P18
