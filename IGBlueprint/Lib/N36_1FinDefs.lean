import IGBlueprint.Lib.Stm36_1
import IGBlueprint.S36IncidentData
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N27_4Fin

/-!
# Node 36.1: the steps, and the frozen statement from them

`SmallCaps`: the caps of 27.4 can be taken arbitrarily small around every contact of two ordered gate lines, off the
receiver up to a fixed time after the contact, and with a reading in any prescribed conull set.
`OrderedGates`: at a one-sided contact without a common piece, the gate pair of 27.5 can be chosen with the root of the
incoming line on the side of the contact, and with the height of the contact.
`CapMove`: a deterministic statement. Small caps at a gate contact give the cap of 36.1 through the gate chart.
`n36_1_from`: the frozen statement from these three. None of 30.4, 30.5, 34.4 is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N36_1Fin

open IGBlueprint IGBlueprint.Lib.N27_5Fin

/-- Caps of every size at the contact `(u, v)` of the gate lines `a`, `b`, with a reading in `S`. -/
def CapAt (k : ℝ) (S : Set (Curve × Fld (hCap 2))) (e : Side) (a b : Passage) (β : ℝ) (h : HField)
    (u v : ℝ) : Prop :=
  ∃ u₁ ∈ Ioo u 1, ∀ ε > 0, ∃ R : RecordCap, R.valid e a b ∧ R.covers a b u v ∧
    R.chart.f '' closure (halfDisk 2) ⊆ ball (a.pos u) ε ∧
    Disjoint (R.chart.f '' halfDisk 2) (a.pos '' Icc 0 u₁) ∧ (R.segment b, R.field k β h) ∈ S

/-- The word of the gate pair on the side `e`. -/
def gateWord (k : ℝ) (e : Side) (d : ℝ) : Word := Word.one e.opp 0 (e.sign * d / lam k - 2)

/-- **Step 1.** -/
def SmallCaps (k : ℝ) : Prop :=
  ∀ (e : Side) (g : GatePair), g.ordered k e → ∀ S : Set (Curve × Fld (hCap 2)),
    (∀ᵐ x ∂localReference k (gateWord k e (g.height k)), x ∈ S) →
    ∀ᵐ h ∂g.steps.law, ∀ p ∈ (g.first k h).gateContacts (g.second k h),
      CapAt k S e (g.first k h) (g.second k h) g.β h p.1 p.2

/-- The contact `(s, t)` of `a`, `b` is a contact of two gate lines ordered on the side `e`. -/
def SideGate (k : ℝ) (T : GatePair → Set HField) {O : Window} (h : Fld O) (a b : Passage) (s t : ℝ)
    (e : Side) : Prop :=
  ∃ (g : GatePair) (H' : HField) (C : GateChart) (u v : ℝ) (n : ℤ), g.ordered k e ∧ H' ∈ T g ∧
    GateFacts k g H' ∧ C.good O ∧ coordField C.cap C.map C.arg (chi k) h = restrictField C.cap H' ∧
    C.carries k a s (g.first k H') u ∧ C.carries k b t (g.second k H') v ∧
    b.offset + n * period k = (g.second k H').offset ∧ a.signed b k s t e (g.height k) ∧
    ∃ N ∈ 𝓝 s, ∃ M ∈ 𝓝 t, ∀ r ∈ N, ∀ q ∈ M, a.pos r = b.pos q → a.signed b k r q e (g.height k)

/-- **Step 2.** -/
def OrderedGates (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (O : Window) (d c : Background) (p q : Seed) (l j : Sheet)
    (θ φ : ℝ) (h : Ω → Fld d.U) (g : Ω → Fld c.U) (γ δ : Ω → Ray), IsProbabilityMeasure P →
    OnSheet P k d p θ h γ O l → OnSheet P k c q φ g δ O j → ∀ T : GatePair → Set HField, Typical k T →
    ∀ᵐ x ∂P, l.field O p (h x) = j.field O q (g x) → ∀ (m n : ℤ) (s t : ℝ),
      let A := Passage.fromRay d.U l.z (γ x) p θ m
      let B := Passage.fromRay c.U j.z (δ x) q φ n
      A.freshAt B s t → A.pos s ∈ points O → l.marked d.U (γ x) s m → j.marked c.U (δ x) t n →
        ¬ A.sameIn B s t → ∀ e, A.onSide B s t e → A.noCommonNear B s t →
          SideGate k T (l.field O p (h x)) A B s t e

/-- **Step 3.** -/
def CapMove (k : ℝ) : Prop :=
  ∀ {O : Window} (h : Fld O) (V : Window) (a b v w : Passage) (s t u₀ v₀ x y β d : ℝ) (e : Side) (C : GateChart)
    (H' : HField) (n : ℤ) (S : Set (Curve × Fld (hCap 2))), V ≤ O → a.fresh s → b.fresh t →
    a.pos s = b.pos t → GoodLine v x → GoodLine w y → C.good O →
    coordField C.cap C.map C.arg (chi k) h = restrictField C.cap H' →
    C.carries k a s v u₀ → C.carries k b t w v₀ → b.offset + n * period k = w.offset → w.offset = -β * chi k →
    (∃ N ∈ 𝓝 s, ∃ M ∈ 𝓝 t, ∀ r ∈ N, ∀ q ∈ M, a.pos r = b.pos q → a.signed b k r q e d) →
    CapAt k S e v w β H' u₀ v₀ → a.clearSide s e V →
    ∃ R : RecordCap, R.incident V a b s t e ∧ (R.segment b, R.incidentField k b (restrictField V h)) ∈ S

/-- The test on a gate pair. -/
def capTest (k : ℝ) (T : GraphTest) (g : GatePair) : Set HField :=
  {h | ∀ e : Side, g.ordered k e → ∀ p ∈ (g.first k h).gateContacts (g.second k h),
    CapAt k (T (gateWord k e (g.height k))) e (g.first k h) (g.second k h) g.β h p.1 p.2}

theorem lam_pos {k : ℝ} (hk : flowing k) : 0 < lam k := by
  unfold lam InteractingSLE.sleLambda
  exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)

theorem gateWord_gt {k : ℝ} (hk : flowing k) {e : Side} {d : ℝ} (hd : 0 < e.sign * d) :
    -2 < e.sign * d / lam k - 2 := by
  have := div_pos hd (lam_pos hk); linarith

theorem gateWord_legal {k : ℝ} (hk : flowing k) {e : Side} {d : ℝ} (hd : 0 < e.sign * d) :
    (gateWord k e d).legal := N23_1.legal_one_of_side (mem_insert _ _) (gateWord_gt hk hd)

theorem typical_cap {k : ℝ} (hk : flowing k) (h1 : SmallCaps k) {T : GraphTest} (ht : usualGraph k T) :
    Typical k (capTest k T) := by
  intro g _
  have h2 : ∀ᵐ h ∂g.steps.law, ∀ e : Side, g.ordered k e →
      ∀ p ∈ (g.first k h).gateContacts (g.second k h),
        CapAt k (T (gateWord k e (g.height k))) e (g.first k h) (g.second k h) g.β h p.1 p.2 := by
    have h3 : ∀ e : Side, ∀ᵐ h ∂g.steps.law, g.ordered k e →
        ∀ p ∈ (g.first k h).gateContacts (g.second k h),
          CapAt k (T (gateWord k e (g.height k))) e (g.first k h) (g.second k h) g.β h p.1 p.2 := fun e => by
      by_cases he : g.ordered k e
      · exact (h1 e g he _ (ht _ (gateWord_legal hk he.2.2))).mono fun h h4 _ => h4
      · exact ae_of_all _ fun h h4 => absurd h4 he
    filter_upwards [h3 .left, h3 .right] with h h4 h5 e
    cases e
    exacts [h4, h5]
  exact h2

/-- **The frozen statement of 36.1 from the steps.** -/
theorem n36_1_from (h1 : ∀ k, flowing k → SmallCaps k) (h2 : ∀ k, flowing k → OrderedGates k)
    (h3 : ∀ k, flowing k → CapMove k) : IGBlueprint.Lib.Stm.n36_1 := by
  intro Ω _ P k O d c p q l j θ φ h g γ δ hk hP ha hb T ht
  have hT := typical_cap hk (h1 k hk) ht
  filter_upwards [N27_5Closed.n27_5 P k O d c p q l j θ φ h g γ δ hk hP ha hb _ hT,
    h2 k hk P O d c p q l j θ φ h g γ δ hP ha hb _ hT] with x x1 x2 hE m n s t e A B hf hsO hm hn hon
  obtain ⟨L1, L2, -, -⟩ := x1 hE m n s t hf hsO hm hn
  refine ⟨fun h4 => (L1 h4).2, fun h4 => ?_⟩
  obtain ⟨-, hr⟩ := L2 h4
  obtain ⟨⟨e', d', hs⟩, hr2, -⟩ := hr
  have hee : e' = e := by
    obtain ⟨-, f, hf', hfs, -⟩ := hs
    exact side_unique hon hf' hfs.2
  subst hee
  refine ⟨⟨d', hs⟩, fun D hD => ?_⟩
  obtain ⟨-, -, c1, c2, c3⟩ := hr2 e' D hD
  refine ⟨?_, c2.1, fun h5 => ?_⟩
  · by_contra! h6
    exact not_cross hon (c1.1 h6)
  obtain ⟨G, H', C, u, v, N, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ :=
    x2 hE m n s t hf hsO hm hn h4 e' hon (c3.1 h5).2
  obtain ⟨-, hDG⟩ := signed_unique hon hD g9
  subst hDG
  refine ⟨gateWord_legal hk h5, N27_4Fin.recovers_reference hk.1 (N4_6.ready_one _ (gateWord_gt hk h5)),
    fun V hV hcl => ?_⟩
  refine h3 k hk _ V A B _ _ s t u v _ _ G.β _ e' C H' N _ hV hf.1 hf.2.1 hf.2.2 g3.line₁ g3.line₂ g4 g5 g6 g7 g8 rfl
    g10 (g2 e' g1 (u, v) ⟨g6.1, g7.1, ?_⟩) hcl
  -- the contact of the gate lines
  obtain ⟨-, I, hI, -, τ, rfl, -, -, -, hp, -⟩ := g6
  obtain ⟨-, J, hJ, -, σ, rfl, -, -, -, hp', -⟩ := g7
  obtain ⟨i1, i2⟩ := hp s (mem_of_mem_nhds hI)
  obtain ⟨i3, i4⟩ := hp' t (mem_of_mem_nhds hJ)
  exact g4.2.2.2.1 i1 i3 (by rw [i2, i4]; exact hf.2.2)

end IGBlueprint.Lib.N36_1Fin
