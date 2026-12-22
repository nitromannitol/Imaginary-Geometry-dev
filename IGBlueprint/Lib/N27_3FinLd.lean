import IGBlueprint.Lib.N27_3FinPlc
import IGBlueprint.Lib.N27_3K4
import IGBlueprint.Lib.N27_3K2Rec
import IGBlueprint.Lib.N27_3K1Own
import IGBlueprint.Lib.N27_3FinBkB
import IGBlueprint.Lib.N27_5FinGateB

/-!
# Node 27.3: from equal codes to a lead

`lead_of_place`: if a line of the gate has, in the chart, the code of the ray after the time `s₀` in the region
of a place, then the ray follows this line through the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_3Fin

open IGBlueprint
open IGBlueprint.Lib.N27_5Fin (Lead GoodLine)
open IGBlueprint.Lib.N28_2Fin (Fine)

/-- An anchored chart has the tip as its value at its root. -/
theorem Anchored.tip {Φ : ℂ → ℂ} {z : ℂ} {r : Rcd} {x : ℝ} (hg : r.2.geometricTo r.1) (hA : Anchored Φ z r x) :
    Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 (tipOf z r)) := by
  obtain ⟨κ, δ, hδ, hf, h0, he⟩ := hA
  have h1 := FlatAt_tendsto_H hf hδ
  rw [h0] at h1
  have h2 := N27_3K2.bank_tendsto (z := z) hg 0
  rw [N27_3K2.bank_tip hg, Complex.ofReal_zero] at h2
  refine (h2.comp h1).congr' ?_
  filter_upwards [inter_mem_nhdsWithin H (isOpen_ball.mem_nhds (mem_ball_self hδ))] with u hu
  exact (he hu).symm

/-- Codes of paths which agree up to a time at which they are off the region. -/
theorem cod_congr {p q : ℝ → ℂ} {τ T : ℝ} {D : Set ℂ} (hτ : τ ≤ T) (h : ∀ u ∈ Icc τ T, p u = q u) (hT : p T ∉ D) :
    cod p τ D = cod q τ D := by
  have key : ∀ p q : ℝ → ℂ, (∀ u ∈ Icc τ T, p u = q u) → p T ∉ D → ∀ c, cod p τ D c → cod q τ D c := by
    rintro p q h hT c ⟨t, ht, h1, h2⟩
    have htT : t < T := by
      by_contra h3; exact hT (h2 T ⟨hτ, not_lt.1 h3⟩)
    exact ⟨t, ht, by rw [← h t ⟨ht, htT.le⟩]; exact h1, fun s hs => by
      rw [← h s ⟨hs.1, hs.2.trans htT.le⟩]; exact h2 s hs⟩
  exact funext fun c => propext ⟨key p q h hT c,
    key q p (fun u hu => (h u hu).symm) (by rw [← h T ⟨hτ, le_rfl⟩]; exact hT) c⟩

/-- **Codes of translated paths.** -/
theorem cod_translate {p q : ℝ → ℂ} {τ τ' : ℝ} {D : Set ℂ} (h : cod p τ D = cod q τ' D) (z : ℂ) :
    cod (fun u => p u + z) τ ((fun w => w + z) '' D) = cod (fun u => q u + z) τ' ((fun w => w + z) '' D) := by
  have hm : ∀ w : ℂ, w + z ∈ (fun w => w + z) '' D ↔ w ∈ D := fun w =>
    ⟨fun ⟨v, hv, he⟩ => by rwa [← add_right_cancel he], fun hw => ⟨w, hw, rfl⟩⟩
  have key : ∀ (p q : ℝ → ℂ) (τ τ' : ℝ), cod p τ D = cod q τ' D → ∀ c, cod (fun u => p u + z) τ
      ((fun w => w + z) '' D) c → cod (fun u => q u + z) τ' ((fun w => w + z) '' D) c := by
    rintro p q τ τ' h c ⟨t, ht, h1, h2⟩
    have hO : IsOpen ((fun w : ℂ => w + z) ⁻¹' rb c) := isOpen_ball.preimage (by fun_prop)
    obtain ⟨c', h3, h4⟩ := exists_rb hO (show p t ∈ _ from h1)
    have h5 : cod p τ D c' := ⟨t, ht, h3, fun s hs => (hm _).1 (h2 s hs)⟩
    rw [h] at h5
    obtain ⟨t', ht', h6, h7⟩ := h5
    exact ⟨t', ht', h4 (subset_closure h6), fun s hs => (hm _).2 (h7 s hs)⟩
  exact funext fun c => propext ⟨key p q τ τ' h c, key q p τ' τ h.symm c⟩

/-- Before the exit the ray is in the window. -/
theorem before_exit {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) {V : Window} (h0 : (0 : ℂ) ∈ points V) {t : ℝ}
    (ht : t < e.exitTime V) : e.η t ∈ points V := by
  by_contra h
  have h1 : ∀ᶠ s in atBot, e.η s ∈ points V := hg.1.eventually (V.isOpen.mem_nhds h0)
  obtain ⟨m, hm⟩ := eventually_atBot.1 h1
  have h2 : BddBelow {s | e.η s ∉ points V} := ⟨m, fun s hs => by
    by_contra h3; exact hs (hm s (not_le.1 h3).le)⟩
  exact (notMem_of_lt_csInf ht h2) h

/-- The exit is off the region of a place. -/
theorem Place.exit {k : ℝ} {U V : Window} {e : PlaneRay} {τ : ℝ} {z : ℂ} {Φ : ℂ → ℂ} {a : ℂ → ℝ} {x θ : ℝ} {m : ℤ}
    {A : Set ℂ} {ε : ℝ} {F₁ F₂ : Rat3} {L : Set ℂ} (S : Place k U V e τ z Φ a x θ m A ε F₁ F₂ L) {T : ℝ}
    (hg : e.geometricTo T) (h0 : (0 : ℂ) ∈ points V) (hV : ∀ u ∈ H, Φ u - z ∈ points V) (hτ : τ < e.exitTime V)
    (hT : e.η (e.exitTime V) ∉ points V) : e.η (e.exitTime V) ∉ points (Bq F₁) := by
  intro h
  have h1 : e.η (e.exitTime V) ∉ e.trace τ := by
    rintro (h1 | ⟨u, hu, h1⟩)
    · exact hT (by rw [h1]; exact h0)
    · exact hT (by rw [← h1]; exact before_exit hg h0 (lt_of_le_of_lt hu hτ))
  obtain ⟨u, hu, h2⟩ := S.cov _ h h1
  have h3 := hV u hu.2
  rw [h2, add_sub_cancel_right] at h3
  exact hT h3

/-- **Equal codes give a lead, in the region of a place.** -/
theorem lead_of_place {k : ℝ} (hk : flowing k) {U : Window} {z : ℂ} {γ : Ray} {θ : ℝ} {n : ℕ} {s₀ s₁ : ℝ}
    (hF : Fine (around U z) γ) (h01 : s₀ < s₁) (hs₁ : s₁ ≤ Ray.endTime (around U z) γ n)
    (hX : (γ n).X s₀ ∈ Ioo 0 (2 * π)) (h0V : (0 : ℂ) ∈ points (exhauster (around U z) n))
    (hT : (γ n).η (Ray.endTime (around U z) γ n) ∉ points (exhauster (around U z) n))
    {C : GateChart} (dC : DifferentiableOn ℂ C.map H) (iC : InjOn C.map H)
    (hoff : MapsTo C.map H (hul z (s₀, (γ n).absolute s₀))ᶜ) {x : ℝ}
    (hA : Anchored C.map z (s₀, (γ n).absolute s₀) x) (hcap : points C.cap ⊆ H)
    (hL : Lift H C.map C.arg) (hP : PairLift H C.map C.turn)
    (hd : ∀ u ∈ H, Tendsto (C.turn u) (𝓝[≠] u) (𝓝 (C.arg u)))
    (hV : ∀ u ∈ H, C.map u - z ∈ points (exhauster (around U z) n)) {m : ℤ}
    (hm : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t - x| < ε → Tendsto (fun u => ownMean k θ z (s₀, (γ n).absolute s₀) (C.map u) -
        chi k * C.arg u - heights k (-θ * chi k + m * period k) x u) (𝓝[H] (t : ℂ)) (𝓝 0))
    {ε : ℝ} {F₁ F₂ : Rat3} {L : Set ℂ}
    (S : Place k U (exhauster (around U z) n) (γ n) s₀ z C.map C.arg x θ m ((γ n).η '' Icc s₀ s₁) ε F₁ F₂ L)
    (hLC : L ∩ H ⊆ points C.cap) (hinj : InjOn (γ n).η (Icc s₀ s₁)) {α : ℝ}
    (hα : -α * chi k = -θ * chi k + m * period k) {c : Curve} (h0 : c.run 0 = pt x)
    (hv : GoodLine (boundaryPassage k α c) x) (hci : InjOn c.run (Ico 0 1))
    (hE : Esc x (fun u => C.map u - z) (points (Bq F₁)) c)
    (hc : kode (fun u => C.map u - z) (points (Bq F₁)) c = cod (γ n).η s₀ (points (Bq F₁))) :
    ∃ τ, Lead k C (Passage.ray U z γ k θ) (boundaryPassage k α c) τ s₀ s₁ m := by
  have hg := hF.walks.geo n
  have hs := h01.trans_le hs₁
  obtain ⟨m', hm', hlead⟩ := N27_3K4.lead_of_code (θ := θ) hk hF hs hX dC iC hoff hA hcap hL hP hd
  have hmm : m' = m := heights_unique hk hm' hm
  subst hmm
  have hQ : ContinuousOn (fun u => C.map u - z) H := dC.continuousOn.sub continuousOn_const
  obtain ⟨S', hS', hup, hout⟩ := hE.exit hQ h0 hci
  have htip : (γ n).η s₀ ∈ points (Bq F₁) := S.arc ⟨s₀, ⟨le_rfl, h01.le⟩, rfl⟩
  have htipOf : tipOf z (s₀, (γ n).absolute s₀) = (γ n).η s₀ + z := by
    show (γ n).η (min s₀ s₀) + z = _
    rw [min_self]
  have hlim : Tendsto (fun u => C.map u - z) (𝓝[H] (x : ℂ)) (𝓝 ((γ n).η s₀)) := by
    have h1 := (hA.tip (N27_3K1.rcd_geo hg hs.le)).sub_const z
    rwa [show tipOf z (s₀, (γ n).absolute s₀) - z = (γ n).η s₀ by rw [htipOf, add_sub_cancel_right]] at h1
  have hpos : ∀ u ≤ Ray.endTime (around U z) γ n, (Passage.ray U z γ k θ).pos u = (γ n).η u + z := fun u hu => by
    rw [show (Passage.ray U z γ k θ).pos u = _ from hF.pos_eq ⟨n, hu⟩, (hF.walks.read hu).2]
  have hexit := S.exit hg h0V hV hs hT
  have hout' : C.map (value (c.run S')) ∉ (fun w => w + z) '' points (Bq F₁) := by
    rintro ⟨w, hw, he⟩
    refine hout (subset_closure ?_)
    beta_reduce at he ⊢
    rw [← he, add_sub_cancel_right]; exact hw
  refine hlead (boundaryPassage k α c) S' ((fun w => w + z) '' points (Bq F₁)) s₁ hv hα
    ⟨hS'.1, hS'.2, hv.inj.mono (fun u hu => ⟨hu.1, hu.2.trans_lt hS'.2⟩ : Icc 0 S' ⊆ Ico 0 1), fun t ht => hup t ht⟩
    ((Homeomorph.addRight z).isOpenMap _ (Bq F₁).isOpen) hout' h01 hs₁ ?_ ?_ ?_ ?_
  · intro u hu v hv' he
    rw [hpos u (hu.2.trans hs₁), hpos v (hv'.2.trans hs₁)] at he
    exact hinj hu hv' (add_right_cancel he)
  · rintro _ ⟨u, hu, rfl⟩
    rw [hpos u (hu.2.trans hs₁)]
    exact ⟨_, S.arc ⟨u, hu, rfl⟩, rfl⟩
  · rintro _ ⟨⟨w, hw, rfl⟩, h1⟩
    obtain ⟨u, hu, h2⟩ := S.cov w hw fun h => h1 ⟨w, by rw [N27_3K4.trace_abs]; exact h, rfl⟩
    exact ⟨u, hLC hu, h2⟩
  · rw [cod_congr (q := fun u => (γ n).η u + z) hs.le (fun u hu => hpos u hu.2)]
    · have h3 := kode_eq hQ hlim (Bq F₁).isOpen htip hS' h0 hup fun h => hout (subset_closure h)
      rw [cod_translate (hc.symm.trans h3) z]
      congr 1
      funext u
      by_cases hu : u ≤ 0
      · rw [ite_eq_left hu, ite_eq_left hu, htipOf]
      · rw [ite_eq_right hu, ite_eq_right hu, sub_add_cancel]; rfl
    · rw [hpos _ le_rfl]
      rintro ⟨w, hw, he⟩
      rw [add_right_cancel he] at hw
      exact hexit hw

end IGBlueprint.Lib.N27_3Fin
