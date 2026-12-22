import IGBlueprint.Lib.N27_4_NoSubarc
import IGBlueprint.Lib.N27_4_PairTransport
import IGBlueprint.Lib.N27_4_PullSigned
import IGBlueprint.Lib.N27_4_VisiblePiece
import IGBlueprint.Lib.N27_4_VisibleOrder
import IGBlueprint.Lib.N27_4GlobalStraighten

/-!
# Node 27.4: gate order of the visible segments of the reference pair

The chart carries the visible segments of the two reference curves into the full curves. Side, signed
height, absence of a common piece, order and absence of returns at the contacts pass from the full
curves to the visible segments. The absence of returns on the full curves is a premise.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE
open QuantumZipper (Hbar)
open Sec2.Assembly Exist.Param12

/-- The positions of a visible segment are interior, and it has a local arc at every interior time. -/
theorem visible_spec {k θ x : ℝ} {c : Curve} (hs : c.Simple) (h0 : c.start = realPt x)
    (hi : MapsTo c.run (Ioc 0 1) half) :
    (∀ u ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ c).pos u ∈ H) ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, (boundaryPassage k θ c).localArc u := by
  have hH : ∀ u ∈ Ioo (0 : ℝ) 1, c.run u ≠ pole ∧ (boundaryPassage k θ c).pos u ∈ H := fun u hu => by
    obtain ⟨z, hz, hze⟩ := hi ⟨hu.1, hu.2.le⟩
    have h1 : (boundaryPassage k θ c).pos u = z := (congrArg value hze).symm
    exact ⟨by rw [← hze]; exact OnePoint.coe_ne_infty z, by rw [h1]; exact hz⟩
  have hr0 : c.run 0 = pt (x : ℂ) := h0
  have hfin : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hr0]
      exact OnePoint.coe_ne_infty _
    · exact (hH t ⟨h, ht.2⟩).1
  obtain ⟨-, -, h3⟩ := boundaryPassage_spec (k := k) (θ := θ) hfin (hs.mono Ico_subset_Icc_self)
    (by rw [hr0]; exact Complex.ofReal_im x)
    fun t ht => le_of_lt (show 0 < ((boundaryPassage k θ c).pos t).im from (hH t ht).2)
  exact ⟨fun u hu => (hH u hu).2, h3⟩

/-- A return of a visible segment to a set is carried by the clock to a return of the full curve to the
image of the set. -/
theorem returning_image {a A : Passage} {σ : ℝ → ℝ} {f : ℂ → ℂ} {K : Set ℂ} {s : ℝ}
    (hi : InjOn f H) (hc : ContinuousOn σ (Ico 0 1)) (hm : StrictMonoOn σ (Ico 0 1))
    (hs : s ∈ Ioo (0 : ℝ) 1) (hH : ∀ u ∈ Ioo (0 : ℝ) 1, a.pos u ∈ H)
    (hfa : ∀ u ∈ Ioo (0 : ℝ) 1, f (a.pos u) = A.pos (σ u)) (hr : a.returning s K) :
    A.returning (σ s) (f '' (K ∩ H)) := by
  obtain ⟨h1, h2⟩ := hr
  refine ⟨⟨a.pos s, ⟨h1, hH s hs⟩, hfa s hs⟩, ?_⟩
  show ∀ᶠ u in 𝓝[<] (σ s), A.pos u ∉ f '' (K ∩ H)
  rw [← (clock_side hs hc hm).2.1, Filter.eventually_map]
  filter_upwards [h2, nhdsWithin_le_nhds (Ioo_mem_nhds hs.1 hs.2)] with u hu hu01
  rintro ⟨z, ⟨hzK, hzH⟩, hz⟩
  have h3 : z = a.pos u := hi hzH (hH u hu01) (hz.trans (hfa u hu01).symm)
  rw [h3] at hzK
  exact hu hzK

/-- The clauses of the gate order for the visible segments of one pair of curves. -/
theorem visible_contacts
    {k θ_a θ_b x_a x_b a_aff b_aff : ℝ} {e : Side} {B : Set ℂ} {f₀ f_ext : ℂ → ℂ} {a₀_arg : ℂ → ℝ}
    {w_a w_b : Word} {S_a S_b : Stage} {s_a s_b : ℝ≥0} {nx ny : MushroomNestSpec}
    {c_a c_b : Curve}
    (ha_aff : 0 < a_aff)
    (hB_h : InteractingSLE.IsHPHull B)
    (hAaB : InteractingSLE.fillH (S_a.track s_a) ⊆ B)
    (hAbB : InteractingSLE.fillH (S_b.track s_b) ⊆ B)
    (hmo_f₀ : ∀ w ∈ H, ConformalImage.mapOut B (f₀ w) = (a_aff : ℂ) * w + (b_aff : ℂ))
    (hf₀_d : DifferentiableOn ℂ f₀ H) (hf₀_bij : BijOn f₀ H (H \ B))
    (ha₀_l : Lift H f₀ a₀_arg)
    (ha₀_eq : ∀ w ∈ H, a₀_arg w = -(InteractingSLE.Restart.canonDerivLog B (f₀ w)).im)
    (hfext_c : ContinuousOn f_ext Hbar) (hfext_eq : EqOn f_ext f₀ H)
    (hfext_a : f_ext (x_a : ℂ) = S_a.η s_a) (hfext_b : f_ext (x_b : ℂ) = S_b.η s_b)
    (hxab_ne : x_a ≠ x_b → f_ext (x_a : ℂ) ≠ f_ext (x_b : ℂ))
    (hBa_v : (postCutLaunch w_a S_a s_a f₀ f_ext a₀_arg x_a).valid nx.toNest)
    (hBb_v : (postCutLaunch w_b S_b s_b f₀ f_ext a₀_arg x_b).valid ny.toNest)
    (hc_a : c_a = ((postCutLaunch w_a S_a s_a f₀ f_ext a₀_arg x_a).segment nx.toNest (S_a.liftedFuture s_a)).map (translate x_a))
    (hc_b : c_b = ((postCutLaunch w_b S_b s_b f₀ f_ext a₀_arg x_b).segment ny.toNest (S_b.liftedFuture s_b)).map (translate x_b))
    (hSa : S_a.generated ∧ Continuous S_a.W ∧ S_a.W 0 = 0 ∧ S_a.life = ⊤ ∧
      S_a.path.Simple ∧ halfChord S_a.path ∧ MapsTo S_a.path.run (Ioo 0 1) half)
    (hSb : S_b.generated ∧ Continuous S_b.W ∧ S_b.W 0 = 0 ∧ S_b.life = ⊤ ∧
      S_b.path.Simple ∧ halfChord S_b.path ∧ MapsTo S_b.path.run (Ioo 0 1) half)
    (hsa : 0 < s_a) (hsb : 0 < s_b)
    (hpaste : Pasted S_a.path S_b.path e) (ho : ¬ OrderBreak S_a.path S_b.path)
    (hna : ∀ v₁ ∈ Ioo (0 : ℝ) 1, ∀ v₂ ∈ Ioo (0 : ℝ) 1, v₁ < v₂ →
      ∃ v ∈ Ioo v₁ v₂, S_b.path.run v ∉ S_a.path.trace)
    (hgap : ∀ q₁ q₂ : ℚ, 0 < (q₁ : ℝ) → (q₁ : ℝ) < (q₂ : ℝ) → (q₂ : ℝ) < 1 →
      ∃ q : ℚ, (q₁ : ℝ) < (q : ℝ) ∧ (q : ℝ) < (q₂ : ℝ) ∧ c_a.run q ∉ c_b.trace)
    (K : ℕ → Set ℂ)
    (hret : ∀ n, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, S_a.path.run u = S_b.path.run v →
      value (S_a.path.run u) ∉ B →
        ¬ (boundaryPassage k θ_a S_a.path).returning u (f₀ '' (K n ∩ H)) ∧
        ¬ (boundaryPassage k θ_b S_b.path).returning v (f₀ '' (K n ∩ H))) :
    let a := boundaryPassage k θ_a c_a
    let b := boundaryPassage k θ_b c_b
    (∀ q ∈ a.gateContacts b,
      a.onSide b q.1 q.2 e ∧ a.signed b k q.1 q.2 e ((θ_a - θ_b) * chi k) ∧
      a.noCommonNear b q.1 q.2 ∧
      ∀ n, ¬ a.returning q.1 (K n) ∧ ¬ b.returning q.2 (K n)) ∧
    ∀ q ∈ a.gateContacts b, ∀ r ∈ a.gateContacts b, (q.1 ≤ r.1 ↔ q.2 ≤ r.2) := by
  intro a b
  obtain ⟨hca, hca0, hcaH, -⟩ := post_read hSa hsa hAaB hf₀_bij.mapsTo hf₀_bij.injOn hfext_eq hfext_c
    hfext_a nx.toNest_valid hBa_v hc_a
  obtain ⟨hcb, hcb0, hcbH, -⟩ := post_read hSb hsb hAbB hf₀_bij.mapsTo hf₀_bij.injOn hfext_eq hfext_c
    hfext_b ny.toNest_valid hBb_v hc_b
  obtain ⟨haH, hla⟩ := visible_spec (k := k) (θ := θ_a) hca hca0 hcaH
  obtain ⟨hbH, hlb⟩ := visible_spec (k := k) (θ := θ_b) hcb hcb0 hcbH
  obtain ⟨τ_a, τ_b, L, ha1, ha2, ha3, hb1, hb2, hb3, hL, hfa, hfb, hta, htb⟩ :=
    conformal_twoSlit_secant_transport (k := k) (θ_a := θ_a) (θ_b := θ_b) ha_aff hB_h hAaB hAbB hmo_f₀
      hf₀_d hf₀_bij ha₀_l ha₀_eq hfext_c hfext_eq hfext_a hfext_b hxab_ne hBa_v hBb_v hc_a hc_b
      hSa hSb hsa hsb
  obtain ⟨-, -, -, -, hsa1, hsa2, hsa3⟩ := hSa
  obtain ⟨-, -, -, -, hsb1, hsb2, hsb3⟩ := hSb
  refine ⟨fun q hq => ?_, fun q hq r hr =>
    visible_order hsa1 hsb1 ho hsa3 hsb3 ha2 ha3 hb2 hb3 hfa hfb hq hr⟩
  have hq1 : q.1 ∈ Ioo (0 : ℝ) 1 := ⟨hq.1.1, hq.1.2.1⟩
  have hq2 : q.2 ∈ Ioo (0 : ℝ) 1 := ⟨hq.2.1.1, hq.2.1.2.1⟩
  have hqe : a.pos q.1 = b.pos q.2 := hq.2.2
  have hσ : τ_a q.1 ∈ Ioo (0 : ℝ) 1 := ha3 ⟨hq1.1.le, hq1.2⟩
  have hτ : τ_b q.2 ∈ Ioo (0 : ℝ) 1 := hb3 ⟨hq2.1.le, hq2.2⟩
  have hva : f₀ (a.pos q.1) = value (S_a.path.run (τ_a q.1)) := hfa q.1 hq1
  have hvb : f₀ (b.pos q.2) = value (S_b.path.run (τ_b q.2)) := hfb q.2 hq2
  have heq : S_a.path.run (τ_a q.1) = S_b.path.run (τ_b q.2) := by
    have h1 : value (S_a.path.run (τ_a q.1)) = value (S_b.path.run (τ_b q.2)) :=
      hva.symm.trans ((congrArg f₀ hqe).trans hvb)
    obtain ⟨z, -, hz⟩ := hsa3 hσ
    obtain ⟨z', -, hz'⟩ := hsb3 hτ
    rw [← hz, ← hz'] at h1
    have h2 : z = z' := h1
    exact hz.symm.trans ((congrArg pt h2).trans hz')
  have hord : ∀ s₁ t₁ s₂ t₂, s₁ ∈ Ioo (0 : ℝ) 1 → t₁ ∈ Ioo (0 : ℝ) 1 →
      s₂ ∈ Ioo (0 : ℝ) 1 → t₂ ∈ Ioo (0 : ℝ) 1 →
      S_a.path.run s₁ = S_b.path.run t₁ → S_a.path.run s₂ = S_b.path.run t₂ → (s₁ ≤ s₂ ↔ t₁ ≤ t₂) :=
    fun s₁ t₁ s₂ t₂ h1 h2 h3 h4 => order_of_not_orderBreak hsa1 hsb1 ho s₁ h1 s₂ h3 t₁ h2 t₂ h4
  have hnoArc : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → t₂ < 1 →
      ¬ (S_b.path.run '' Icc t₁ t₂ ⊆ S_a.path.trace) := fun t₁ t₂ h1 h2 h3 hsub => by
    obtain ⟨v, hv, hn⟩ := hna t₁ ⟨h1, h2.trans h3⟩ t₂ ⟨h1.trans h2, h3⟩ h2
    exact hn (hsub ⟨v, ⟨hv.1.le, hv.2.le⟩, rfl⟩)
  obtain ⟨hon, hsig⟩ := pasted_onSide_and_signed (k := k) (θ₁ := θ_a) (θ₂ := θ_b) hσ hτ hsa1 hsa2 hsa3
    hsb1 hsb2 hsb3 hpaste heq hord hnoArc
  obtain ⟨h1, h2⟩ := pull_signed (a := a) (b := b) hf₀_d hf₀_bij.injOn hL ha1 ha2 hb1 hb2 hq1 hq2
    ⟨hla q.1 hq1, hlb q.2 hq2, hqe⟩ (haH q.1 hq1) hfa hfb hta htb rfl rfl hon hsig
  refine ⟨h1, h2, visible_gap (fun u hu => hcaH ⟨hu.1, hu.2.le⟩) (fun u hu => hcbH ⟨hu.1, hu.2.le⟩)
    hq1 hq2 hgap, fun n => ?_⟩
  have hB : value (S_a.path.run (τ_a q.1)) ∉ B := by
    rw [← hva]
    exact (hf₀_bij.mapsTo (haH q.1 hq1)).2
  obtain ⟨h3, h4⟩ := hret n _ hσ _ hτ heq hB
  exact ⟨fun h => h3 (returning_image hf₀_bij.injOn ha1 ha2 hq1 haH hfa h),
    fun h => h4 (returning_image hf₀_bij.injOn hb1 hb2 hq2 hbH hfb h)⟩

/-- Almost surely on the corridor event the visible segments of the reference pair have the gate order,
if the full curves have no return at a contact after the cuts. -/
theorem ref_corridor_order_of_noReturn {k δ_col : ℝ} {e : Side} {g : GatePair}
    (hk : flowing k) (hg : g.ordered k e)
    (t_L t_R : ℚ) (htL : 0 < (t_L : ℝ)) (htR : 0 < (t_R : ℝ))
    {E : Set HField} {f₀ : HField → ℂ → ℂ} {a₀ : HField → ℂ → ℝ} {uL_of uR_of : HField → ℝ}
    (p : CorridorNestSpec g δ_col) {Ψ : Fld p.obsWin → Curve × Curve}
    (hgeom : RefGeom k e g t_L t_R E f₀ a₀ uL_of uR_of)
    (hgraph : RefGraph k e g p Ψ t_L t_R E f₀ a₀) (K : ℕ → Set ℂ)
    (hret : ∀ᵐ h ∂refLaw k e g E, ∀ n, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1,
      (refReceiver k e g h).path.run u = (refIncoming k e g h).path.run v →
      value ((refReceiver k e g h).path.run u) ∉ InteractingSLE.fillH (Restart.prefixSet
        (N62_4.uniformStageGraph ((k, refWordL k (e.sign * g.height k)), h)).η (t_L : ℝ).toNNReal
        (N62_4.uniformStageGraph ((k, refWordR k (e.sign * g.height k)),
          shift h (-(e.sign * g.height k)))).η (t_R : ℝ).toNNReal) →
        ¬ (boundaryPassage k g.α (refReceiver k e g h).path).returning u (f₀ h '' (K n ∩ H)) ∧
        ¬ (boundaryPassage k g.β (refIncoming k e g h).path).returning v (f₀ h '' (K n ∩ H))) :
    ∀ᵐ h ∂refLaw k e g E,
      let c := Ψ (refVisible k e g p f₀ a₀ h)
      let a := boundaryPassage k g.α c.1
      let b := boundaryPassage k g.β c.2
      (∀ q ∈ a.gateContacts b, p.captures a b q →
        a.onSide b q.1 q.2 e ∧ a.signed b k q.1 q.2 e (g.height k) ∧
        a.noCommonNear b q.1 q.2 ∧
        (∀ n, ¬ a.returning q.1 (K n) ∧ ¬ b.returning q.2 (K n))) ∧
      (∀ q₁ ∈ a.gateContacts b, ∀ q₂ ∈ a.gateContacts b,
        p.captures a b q₁ → p.captures a b q₂ → (q₁.1 ≤ q₂.1 ↔ q₁.2 ≤ q₂.2)) := by
  have hd : 0 < e.sign * g.height k := hg.2.2
  have hno := ae_noCommonSubarc_refPair hk hd
  have hgap := ae_ref_corridor_noSub hk hg t_L t_R htL htR p hgeom hgraph
  have hord := full_order (g := g) (e := e) hk hd E
  unfold RefGeom at hgeom
  unfold RefGraph at hgraph
  unfold refLaw at hgap hord hret ⊢
  filter_upwards [hgeom, hgraph, hgap, hord, hret, ae_restrict_of_ae hno] with h hp hΨ hgp ho hr hsub
  obtain ⟨hact, hB, hu, hmo, hfd, hfb, hal, hae, hgL, hWL, h0L, hlL, hsL, hhL, hiL,
    hgR, hWR, h0R, hlR, hsR, hhR, hiR, hLR, hRL⟩ := hp
  obtain ⟨F, hFc, hFe, hFx, hFy, hvx, hvy, hΨ1, hΨ2⟩ := hΨ
  have hsL0 : 0 < (t_L : ℝ).toNNReal := Real.toNNReal_pos.2 htL
  have hsR0 : 0 < (t_R : ℝ).toNNReal := Real.toNNReal_pos.2 htR
  have hx : e.select g.y g.x < e.select g.x g.y := by
    have h1 := hg.2.1
    cases e <;> simp [Side.select, Side.sign] at h1 ⊢ <;> linarith
  have haff : 0 < (uR_of h - uL_of h) / (e.select g.x g.y - e.select g.y g.x) :=
    div_pos (sub_pos.2 hu) (sub_pos.2 hx)
  have hne := hact.2.2.2.2.1
  cases e with
  | left =>
    obtain ⟨h1, h2⟩ := visible_contacts (k := k) (θ_a := g.α) (θ_b := g.β) (x_a := g.x) (x_b := g.y)
      haff hB (InteractingSLE.fillH_mono fun _ hz => Or.inr hz)
      (InteractingSLE.fillH_mono fun _ hz => Or.inl hz) hmo hfd hfb hal hae hFc hFe hFx hFy
      (fun _ heq => hne ⟨(t_R : ℝ).toNNReal, ⟨zero_le, le_rfl⟩, hFx.symm.trans (heq.trans hFy)⟩)
      hvx hvy hΨ1 hΨ2 ⟨hgR, hWR, h0R, hlR, hsR, hhR, hiR⟩ ⟨hgL, hWL, h0L, hlL, hsL, hhL, hiL⟩
      hsR0 hsL0 hRL ho hsub.1 hgp K hr
    exact ⟨fun q hq _ => h1 q hq, fun q hq r hr' _ _ => h2 q hq r hr'⟩
  | right =>
    obtain ⟨h1, h2⟩ := visible_contacts (k := k) (θ_a := g.α) (θ_b := g.β) (x_a := g.x) (x_b := g.y)
      haff hB (InteractingSLE.fillH_mono fun _ hz => Or.inl hz)
      (InteractingSLE.fillH_mono fun _ hz => Or.inr hz) hmo hfd hfb hal hae hFc hFe hFx hFy
      (fun _ heq => hne ⟨(t_R : ℝ).toNNReal, ⟨zero_le, le_rfl⟩, (hFx.symm.trans (heq.trans hFy)).symm⟩)
      hvx hvy hΨ1 hΨ2 ⟨hgL, hWL, h0L, hlL, hsL, hhL, hiL⟩ ⟨hgR, hWR, h0R, hlR, hsR, hhR, hiR⟩
      hsL0 hsR0 hLR ho hsub.2 hgp K hr
    exact ⟨fun q hq _ => h1 q hq, fun q hq r hr' _ _ => h2 q hq r hr'⟩

end IGBlueprint.Lib.N27_4
