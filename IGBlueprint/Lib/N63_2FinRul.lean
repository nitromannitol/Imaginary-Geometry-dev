import IGBlueprint.Lib.N63_2FinDefs
import IGBlueprint.Lib.N62_8FinPr
import IGBlueprint.Lib.N34_5FinSamWal

/-!
# Node 63.2: the contact rule on the common index

The passages of the host carry the index of the right ray of the host. This turns the secants of both passages by the same number of
turns (`passage_turn`), so signed heights and matched outgoing arms are those of the given rays, for which the contact rule holds almost
surely at every visit without a common incoming arc (`N62_8Fin.pairStepE`). `rayStep`: the rays are regular. `ruleStep`: the rule.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_2Fin
open IGBlueprint
open IGBlueprint.Lib.N28_2Fin (IsPath Twin Fol neg sameIn_iff)

variable {a b : Passage} {k s t M D : ℝ} {e : Side}

/-- The passage with its secant lift moved by a constant. -/
def turn (a : Passage) (M : ℝ) : Passage := ⟨a.I, a.pos, fun s t => a.arg s t + M, a.offset⟩

theorem localArc_turn {j : ℤ} (h : (turn a (j * fullTurn)).localArc s) : a.localArc s := by
  obtain ⟨d, hd, hI, hc, hi, h1, h2⟩ := h
  refine ⟨d, hd, hI, hc, hi, ?_, fun p hp => (N29_1.argOf_add_int_mul j).1 (h2 p hp)⟩
  exact (h1.sub (continuousOn_const (c := (j : ℝ) * fullTurn))).congr fun p _ => (add_sub_cancel_right (a.arg p.1 p.2) _).symm

theorem signed_turn {j : ℤ} (h : (turn a (j * fullTurn)).signed (turn b (j * fullTurn)) k s t e D) : a.signed b k s t e D := by
  obtain ⟨⟨h1, h2, h3⟩, f, h4, h5, m, n, ⟨h6, h7⟩, h8⟩ := h
  refine ⟨⟨localArc_turn h1, localArc_turn h2, h3⟩, f, h4, h5, m - j, n - j, ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [h6] with u hu
    have hu : a.arg s u + j * fullTurn + f.L (a.pos s) (a.pos u) = fullTurn * m := hu
    show a.arg s u + f.L (a.pos s) (a.pos u) = _
    push_cast; linarith
  · filter_upwards [h7] with u hu
    have hu : b.arg u t + j * fullTurn + f.L (b.pos u) (b.pos t) = Flattening.halfArg e (-f.F (b.pos u)) + fullTurn * n := hu
    show b.arg u t + f.L (b.pos u) (b.pos t) = _
    push_cast; linarith
  · rw [sub_sub_sub_cancel_right]; exact h8

theorem matchedOut_turn (h : a.matchedOut b k s t) : (turn a M).matchedOut (turn b M) k s t := by
  obtain ⟨u, hu, v, hv, h1, h2, h3, h4⟩ := h
  refine ⟨u, hu, v, hv, h1, h2, h3, fun x hx y hy hxy => (h4 x hx y hy hxy).mono fun z hz k1 k2 k3 k4 k5 k6 k7 k8 => ?_⟩
  have h5 := hz k1 k2 k3 k4 k5 k6 k7 k8
  show a.offset + chi k * (a.arg z.1.1 z.2.1 + M) = b.offset + chi k * (b.arg z.1.2 z.2.2 + M)
  linear_combination h5

/-- **Another index of a ray turns its secants.** -/
theorem ray_turn {E : PlaneRay} (hE : N28_4Fin.Nice E) (n m : ℤ) (z : ℂ) (θ : ℝ) :
    Passage.ray ⊤ z (E.addIndex (n + m)).sequence k θ = turn (Passage.ray ⊤ z (E.addIndex n).sequence k θ) (m * fullTurn) := by
  have hI : ∀ i : ℤ, (Passage.ray ⊤ z (E.addIndex i).sequence k θ).I = univ := fun i => hE.dom
  have hp : ∀ i : ℤ, (Passage.ray ⊤ z (E.addIndex i).sequence k θ).pos = N28_4Fin.pos E z := fun i => funext hE.pos_eq
  have hl : ∀ i : ℤ, (Passage.logLine (around ⊤ z) (E.addIndex i).sequence (.flow k 0 0) θ 0).pos = deck i ∘ E.tipLog := fun i => by
    rw [N25_1Fin.around_top rfl]
    have := N34_5Fin.sheet_pos hE (.flow k 0 0) θ i 0
    rw [add_zero] at this; exact this
  have hs : ∀ i : ℤ, (Passage.logLine (around ⊤ z) (E.addIndex i).sequence (.flow k 0 0) θ 0).arg = logSecants univ E.tipLog := fun i => by
    show logSecants (Passage.logLine (around ⊤ z) (E.addIndex i).sequence (.flow k 0 0) θ 0).I
      (Passage.logLine (around ⊤ z) (E.addIndex i).sequence (.flow k 0 0) θ 0).pos = _
    rw [hl i, show (Passage.logLine (around ⊤ z) (E.addIndex i).sequence (.flow k 0 0) θ 0).I = univ from hI i, N29_1.logSecants_deck]
  have ha : ∀ (i : ℤ) (s t : ℝ), (Passage.ray ⊤ z (E.addIndex i).sequence k θ).arg s t =
      logSecants univ E.tipLog s t + expTurn (E.tipLog s) (E.tipLog t) + i * fullTurn := fun i s t => by
    show (Passage.logLine (around ⊤ z) (E.addIndex i).sequence (.flow k 0 0) θ 0).arg s t +
      expTurn ((Passage.logLine (around ⊤ z) (E.addIndex i).sequence (.flow k 0 0) θ 0).pos s)
        ((Passage.logLine (around ⊤ z) (E.addIndex i).sequence (.flow k 0 0) θ 0).pos t) = _
    rw [hs, hl]
    simp only [Function.comp_apply]
    rw [N29_1.expTurn_deck, add_assoc]
  have key : ∀ {c d : Passage}, c.I = d.I → c.pos = d.pos → c.arg = d.arg → c.offset = d.offset → c = d := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h1 h2 h3 h4
    cases h1; cases h2; cases h3; cases h4; rfl
  refine key ((hI _).trans (hI _).symm) ((hp _).trans (hp _).symm) (funext fun s => funext fun t => ?_) rfl
  show _ = (Passage.ray ⊤ z (E.addIndex n).sequence k θ).arg s t + m * fullTurn
  rw [ha, ha]; push_cast; ring

/-- The passage of a host is the passage of the given ray, turned by the index of the host. -/
theorem passage_turn {d : Host} (h : Regular d) (l : ℕ) (s : Side) :
    d.passage l s = turn (Passage.ray ⊤ (d.b.label l) (d.b.ray l s) d.k s.opp.θ) ((d.b.ray d.i .right).groundIndex * fullTurn) := by
  obtain ⟨E, n, hE, he⟩ := h l s
  have h1 : (d.b.ray d.i .right).companion (d.b.ray l s) = (E.addIndex (n + (d.b.ray d.i .right).groundIndex)).sequence := by
    show Ray.addIndex _ _ = _
    rw [he, PlaneTurn.sequence_addIndex, PlaneTurn.addIndex_addIndex]
  show Passage.ray ⊤ _ ((d.b.ray d.i .right).companion (d.b.ray l s)) _ _ = _
  rw [h1, he, ray_turn hE]

theorem mem_time (h : a.localArc s) : s ∈ a.I := by
  obtain ⟨d, hd, hI, -⟩ := h
  exact hI ⟨by linarith, by linarith⟩

/-- An arm which arrives from one side has no common incoming arc with the wall. -/
theorem not_sameIn (ha : IsPath a) (hb : IsPath b) (hs : s ∈ a.I) (ht : t ∈ b.I) (h : a.signed b k s t e D) : ¬ a.sameIn b s t := by
  rintro ⟨u, hu, v, hv, h1, h2, h3⟩
  obtain ⟨-, f, ⟨-, -, N, hN, -, h4⟩, ⟨-, h5⟩, -⟩ := h
  obtain ⟨u', hu', σ, h6, h7⟩ := (sameIn_iff hb ha ht hs).1 ⟨v, hv, u, hu, h2, h1, h3.symm⟩
  refine h5 ?_
  have h8 : Tendsto (fun r => -σ (-r)) (𝓝[<] t) (𝓝 s) := by
    have c1 : ContinuousWithinAt σ (Icc (-t) u') (-t) := h7.cont _ ⟨le_rfl, hu'.le⟩
    have c2 : Tendsto (fun r : ℝ => -r) (𝓝[<] t) (𝓝[Icc (-t) u'] (-t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (show -u' < t by linarith)] with r hr
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have c3 := (c1.tendsto.comp c2).neg
    rw [h6, neg_neg] at c3
    exact c3
  filter_upwards [h8.eventually hN, Ioo_mem_nhdsLT (show -u' < t by linarith)] with r hr hr'
  have h9 := h7.pos (-r) ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
  simp only [neg, neg_neg] at h9
  show ¬ 0 < -e.sign * (f.F (b.pos r)).im
  rw [← h9, h4 _ hr, mul_zero]
  exact lt_irrefl 0

/-- **The rays of the list are regular.** -/
theorem rayStep : RayStep := by
  intro Ω _ P K B hK hB
  obtain ⟨hP, z, -, -, hr⟩ := hB
  have hk : flowing (dual K) := N36_2Fin.flw hK.1
  have h1 : ∀ (l : ℕ) (s : Side), ∀ᵐ x ∂P, ∃ (E : PlaneRay) (n : ℤ), N28_4Fin.Nice E ∧ (B x).ray l s = (E.addIndex n).sequence := by
    intro l s
    obtain ⟨-, -, -, -, h2⟩ := hr l s
    obtain ⟨E, ⟨hE, hE'⟩, h3⟩ := (ite_eq_left (show (Background.plane (period (dual K))).U = ⊤ from rfl) ▸ h2 :
      ∃ e : Ω → PlaneRay, _)
    have h4 := N28_4Fin.ae_nice (PlaneTurn.flow_good hk) (show (Seed.flow (dual K) 0 0).q < 4 from hk.2)
    rw [← hE'] at h4
    filter_upwards [h3, MeasureTheory.ae_of_ae_map hE h4] with x ⟨n, _, h5⟩ h6 using ⟨E x, n, h6, h5⟩
  have h2 : ∀ᵐ x ∂P, ∀ l, (∃ (E : PlaneRay) (n : ℤ), N28_4Fin.Nice E ∧ (B x).ray l .left = (E.addIndex n).sequence) ∧
      ∃ (E : PlaneRay) (n : ℤ), N28_4Fin.Nice E ∧ (B x).ray l .right = (E.addIndex n).sequence :=
    ae_all_iff.2 fun l => (h1 l .left).and (h1 l .right)
  filter_upwards [h2] with x hx i j l s
  cases s
  exacts [(hx l).1, (hx l).2]

instance : Countable Side := by
  refine Function.Injective.countable (f := fun s : Side => (decide (s = .left) : Bool)) fun s s' h => ?_
  cases s <;> cases s' <;> simp_all

/-- **The contact rule for the passages of a host.** -/
theorem ruleStep : RuleStep := by
  intro Ω _ P K B hK hB
  have hk : flowing (dual K) := N36_2Fin.flw hK.1
  have hR := rayStep P K B hK hB
  obtain ⟨hP, z, -, hz, hr⟩ := hB
  have hS : SameField (.plane (period (dual K))) (dual K) P (fun i : ℕ × Side => z i.1) (fun i => i.2.opp.θ) (fun x => (B x).h)
      fun x i => (B x).ray i.1 i.2 := ⟨hk, (hr 0 .left).1, hP, (hr 0 .left).2.1, fun i => (hr i.1 i.2).2.2⟩
  have h1 := N62_8Fin.pairStepE hk (.plane (period (dual K))) P _ _ _ _ hS (fun _ => univ) fun _ _ => ae_of_all _ fun _ => mem_univ _
  filter_upwards [hR, h1] with x hx hy i j
  intro d s e l w v hsg
  have hd : Regular d := hx i j
  rw [passage_turn hd, passage_turn hd] at hsg ⊢
  have hsg := signed_turn hsg
  refine matchedOut_turn ?_
  obtain ⟨pa, pb, h2⟩ := hy (i, e) (l, s)
  have hla : ∀ l', d.b.label l' = z l' := fun l' => congrFun (hz x) l'
  rw [hla, hla] at hsg ⊢
  have hw := mem_time hsg.1.1
  have hv := mem_time hsg.1.2.1
  obtain ⟨A, C, s', t', O, -, -, T₀, T₁, -, hrule, -⟩ := h2 w hw v hv hsg.1.2.2 (not_sameIn pa pb hw hv hsg)
  have hr := N28_2Fin.rule_tr T₀.symm T₁.symm hrule
  exact ((hr.2.1 e 0 hsg).2.2.2.1).1 (mul_zero _)

end IGBlueprint.Lib.N63_2Fin
