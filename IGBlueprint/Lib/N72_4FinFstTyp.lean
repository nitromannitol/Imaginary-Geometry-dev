import IGBlueprint.Lib.N72_4FinFstPkt
import IGBlueprint.Lib.N72_4FinVieLat
import IGBlueprint.Lib.N62_6FinLin

/-!
# Node 72.4, part 5: the typical fields, the first contact, the second line in the pocket
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_4Fin.Mg

open IGBlueprint IGBlueprint.Lib InteractingSLE.Supp9B
open IGBlueprint.Lib.N52_1Fin (Ride)
open IGBlueprint.Lib.N62_6Fin (Lin exists_lin)
open IGBlueprint.Lib.N65_1Fin (MarkSet)
open QuantumZipper (Hbar)

variable {k : ℝ} {g : GatePair} {G : HField} {x r : ℝ} {f : Fld (hb x r)} {A : Curve} {t : ℝ} {φ : ℂ → ℂ} {α : ℂ → ℝ} {u v : ℝ} {ρ τ : ℝ → ℝ}
  {Γ Δ : ℝ≥0 → ℂ} {σ₁ σ₂ : ℝ → ℝ≥0} {s₁ t₁ : ℝ}

/-- What the windows say about one field, for one gate pair. -/
def Seen5 (k : ℝ) (U : TestFamily) (g : GatePair) (G : HField) : Prop := ∀ s t, (g.first k G).gateArc s → (g.second k G).gateArc t →
  ∃ (O : Set ℂ) (Γ Δ : ℝ≥0 → ℂ) (τ σ : ℝ → ℝ≥0), IsOpen O ∧ ∃ s₁ > s, ∃ t₁ > t, Ride g.x (g.first k G) Γ τ s₁ ∧ Ride g.y (g.second k G) Δ σ t₁ ∧
    (∀ u ∈ Ioc 0 s, (g.first k G).pos u ∈ O) ∧ (∀ u ∈ Ioc 0 t, (g.second k G).pos u ∈ O) ∧ FstPane k U g.α g.β g.x g.y O G Γ Δ

theorem exists_typ5 (hk : flowing k) {U : TestFamily} (hU : Full k U) : ∃ T' : GatePair → Set HField, Typical k T' ∧
    ∀ g G, g.ordered k .right → g.height k / lam k - 2 < k/2 - 2 → G ∈ T' g → Seen5 k U g G := by
  refine ⟨fun g => {G | g.ordered k .right → g.height k / lam k - 2 < k/2 - 2 → Seen5 k U g G}, fun g _ => ?_, fun g G h1 h2 h3 => h3 h1 h2⟩
  by_cases h1 : g.ordered k .right
  swap
  · exact Eventually.of_forall fun G h => absurd h h1
  by_cases h2 : g.height k / lam k - 2 < k/2 - 2
  swap
  · exact Eventually.of_forall fun G _ h => absurd h h2
  have e : N27_4Fin.gateM g k .right = g.height k / lam k - 2 := by unfold N27_4Fin.gateM; simp [Side.sign]
  obtain ⟨V, Γ, Δ, hV, hae⟩ := exists_fst_looks hk hU h1 (by rw [e]; exact h2)
  filter_upwards [hae] with G hG _ _ s t hs ht
  obtain ⟨j, τ, σ, s₁, h3, t₁, h4, h5, h6, h7, h8, h9⟩ := hG s t hs ht
  exact ⟨V j, Γ j G, Δ j G, τ, σ, hV j, s₁, h3, t₁, h4, h5, h6, h7, h8, h9⟩

/-- **The first contact of the gate arcs is the first contact of the lines.** -/
theorem first_all (R : Ride g.x (g.first k G) Γ σ₁ s₁) (R' : Ride g.y (g.second k G) Δ σ₂ t₁) (hxy : g.x ≠ g.y)
    (hp : (u, v) ∈ (g.first k G).gateContacts (g.second k G)) (hu : u < s₁) (hv : v < t₁)
    (hmin : ∀ q ∈ (g.first k G).gateContacts (g.second k G), v ≤ q.2)
    (hf : (∃ s t, Γ s = Δ t) → ∃ s₀ t₀, Γ s₀ = Δ t₀ ∧ ∀ s t, Γ s = Δ t → s₀ ≤ s ∧ t₀ ≤ t) :
    Γ (σ₁ u) = Δ (σ₂ v) ∧ ∀ s t, Γ s = Δ t → σ₂ v ≤ t := by
  have i1 : u ∈ Icc 0 s₁ := ⟨hp.1.1.le, hu.le⟩
  have i2 : v ∈ Icc 0 t₁ := ⟨hp.2.1.1.le, hv.le⟩
  have h2 : Γ (σ₁ u) = Δ (σ₂ v) := by rw [← R.pos _ i1, ← R'.pos _ i2]; exact hp.2.2
  refine ⟨h2, ?_⟩
  obtain ⟨s₀, t₀, h3, h4⟩ := hf ⟨_, _, h2⟩
  obtain ⟨h5, h6⟩ := h4 _ _ h2
  obtain ⟨-, -, u', -, v', hv', -, e2, h7⟩ := Ride.contact R R' hxy (h5.trans (R.mono.monotoneOn i1 ⟨R.pos₁.le, le_rfl⟩ i1.2))
    (h6.trans (R'.mono.monotoneOn i2 ⟨R'.pos₁.le, le_rfl⟩ i2.2)) h3
  have h8 : σ₂ v ≤ t₀ := by rw [← e2]; exact R'.mono.monotoneOn i2 ⟨hv'.1.le, hv'.2⟩ (hmin _ h7)
  exact fun s t h => h8.trans (h4 s t h).2

/-- **A small half disc at the contact is mapped off the first line.** -/
theorem off_first (M : Match k g G x r f A t φ α u v ρ τ) (R : Ride g.x (g.first k G) Γ σ₁ s₁) (hu : u ∈ Ioo 0 s₁) :
    ∃ δ ∈ Ioc 0 r, (∀ y ∈ Ioo (x-δ) (x+δ), φ y ∈ range Γ) ∧ ∀ z ∈ points (hb x δ), φ z ∉ range Γ := by
  obtain ⟨b1, b2, b3, b4⟩ := M.bank
  have hr := M.pos
  have hx : x ∈ Ioo (x-r) (x+r) := ⟨by linarith, by linarith⟩
  have hcr : ContinuousAt ρ x := b2.continuousAt (Ioo_mem_nhds hx.1 hx.2)
  obtain ⟨δ₂, hδ₂, h5⟩ := Metric.eventually_nhds_iff.1 (hcr.eventually (show Ioo 0 s₁ ∈ 𝓝 (ρ x) by rw [b1]; exact Ioo_mem_nhds hu.1 hu.2))
  set d := min δ₂ r / 2 with hd
  have hd0 : 0 < d := by have := lt_min hδ₂ hr; positivity
  have hd1 : d < δ₂ := by have := min_le_left δ₂ r; have := lt_min hδ₂ hr; linarith
  have hd2 : d < r := by have := min_le_right δ₂ r; have := lt_min hδ₂ hr; linarith
  have hsub : Icc (x-d) (x+d) ⊆ Ioo (x-r) (x+r) := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hl : x-d ∈ Icc (x-d) (x+d) := ⟨le_rfl, by linarith⟩
  have hr' : x+d ∈ Icc (x-d) (x+d) := ⟨by linarith, le_rfl⟩
  have hin : ∀ y ∈ Icc (x-d) (x+d), ρ y ∈ Ioo 0 s₁ := fun y hy => h5 (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have n1 : ρ (x+d) < u := by rw [← b1]; exact b3 hx (hsub hr') (by linarith)
  have n2 : u < ρ (x-d) := by rw [← b1]; exact b3 (hsub hl) hx (by linarith)
  have q1 := Ioo_subset_Icc_self (hin _ hr')
  have q2 := Ioo_subset_Icc_self (hin _ hl)
  have qu := Ioo_subset_Icc_self hu
  obtain ⟨ε, hε, h6⟩ := N52_1Fin.proper_near R.proper (σ₁ u) (Ioo_mem_nhds (R.mono q1 qu n1) (R.mono qu q2 n2))
  have hxb : (x : ℂ) ∈ hbc x r := real_hbc.2 (by rw [sub_self, abs_zero]; exact hr)
  obtain ⟨δ₃, hδ₃, h7⟩ := Metric.continuousWithinAt_iff.1 (M.cont _ hxb) ε hε
  refine ⟨min d δ₃, ⟨lt_min hd0 hδ₃, (min_le_left _ _).trans hd2.le⟩, fun y hy => ?_, fun z hz ⟨s, hs⟩ => ?_⟩
  · have h8 : y ∈ Icc (x-d) (x+d) := ⟨by linarith [hy.1, min_le_left d δ₃], by linarith [hy.2, min_le_left d δ₃]⟩
    rw [(b4 y (hsub h8)).2, R.pos _ (Ioo_subset_Icc_self (hin y h8))]; exact ⟨_, rfl⟩
  · obtain ⟨h8, h9⟩ := mem_hb.1 hz
    have hzc : z ∈ hbc x r := ⟨h8.le, h9.trans_le ((min_le_left _ _).trans hd2.le)⟩
    have h10 := h7 hzc (by rw [dist_eq_norm]; exact h9.trans_le (min_le_right _ _))
    rw [M.at_, R.pos _ qu, ← hs] at h10
    have h11 := h6 s h10
    obtain ⟨u', hu', e⟩ := R.surj (h11.2.le.trans (R.mono.monotoneOn q2 ⟨R.pos₁.le, le_rfl⟩ q2.2))
    rw [← e] at h11
    have l1 := (R.mono.lt_iff_lt q1 hu').1 h11.1
    have l2 := (R.mono.lt_iff_lt hu' q2).1 h11.2
    obtain ⟨y, hy, ey⟩ := intermediate_value_Icc' (show x-d ≤ x+d by linarith) (b2.mono hsub) (show u' ∈ Icc (ρ (x+d)) (ρ (x-d)) from ⟨l1.le, l2.le⟩)
    have h12 : φ y = φ z := by rw [(b4 y (hsub hy)).2, ey, R.pos _ hu', e, hs]
    have h13 := M.inj (real_hbc.2 (abs_Ioo.2 (hsub hy))) hzc h12
    rw [← h13, Complex.ofReal_im] at h8
    exact lt_irrefl _ h8

/-- The time of a point of a line, in its curve. -/
theorem lin_back {C : Curve} {Γ : ℝ≥0 → ℂ} {τ : ℝ → ℝ≥0} (L : Lin C Γ τ) :
    ∃ κ : ℝ≥0 → ℝ, StrictMono κ ∧ Continuous κ ∧ κ 0 = 0 ∧ ∀ s, κ s ∈ Ico (0:ℝ) 1 ∧ τ (κ s) = s := by
  have hm : StrictMono fun u : Ico (0:ℝ) 1 => τ u := fun u w h => L.mono u.2 w.2 h
  have hs : Function.Surjective fun u : Ico (0:ℝ) 1 => τ u := fun s => by
    obtain ⟨u, hu, e⟩ := L.surj s; exact ⟨⟨u, hu⟩, e⟩
  set I := hm.orderIsoOfSurjective _ hs with hI
  have h1 : ∀ s, τ (I.symm s) = s := fun s => I.apply_symm_apply s
  refine ⟨fun s => (I.symm s : ℝ), fun s s' h => I.symm.strictMono h, continuous_subtype_val.comp I.symm.continuous, ?_, fun s => ⟨(I.symm s).2, h1 s⟩⟩
  have h0 : I.symm 0 ≤ ⟨0, le_rfl, one_pos⟩ := by rw [I.symm_apply_le]; exact bot_le
  exact le_antisymm h0 (I.symm 0).2.1

theorem lin_proper {Γ : ℝ≥0 → ℂ} (hΓ : IsProperCurve Γ) (x : ℝ) : IsProperCurve fun t => Γ t - x := by
  refine ⟨hΓ.1.sub continuous_const, fun s t hst => hΓ.2.1 (sub_left_injective hst), fun t => by simpa using hΓ.2.2.1 t, ?_⟩
  refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖(x:ℂ)‖) hΓ.2.2.2)
  simpa [sub_eq_add_neg] using norm_sub_norm_le (Γ t) (x:ℂ)

theorem lin_trace {Γ : ℝ≥0 → ℂ} {C : Curve} {τ : ℝ → ℝ≥0} {x : ℝ} (L : Lin C (fun t => Γ t - x) τ) {w : ℂ} : pt (w - (x:ℂ)) ∈ C.trace ↔ w ∈ range Γ := by
  constructor
  · rintro ⟨s, hs, e⟩
    rcases hs.2.lt_or_eq with h | h
    · rw [L.run s ⟨hs.1, h⟩] at e
      exact ⟨_, sub_left_injective (OnePoint.coe_injective e)⟩
    · rw [h, L.last] at e; exact absurd e.symm (OnePoint.coe_ne_infty _)
  · rintro ⟨s, rfl⟩
    obtain ⟨u, hu, e⟩ := L.surj s
    exact ⟨u, ⟨hu.1, hu.2.le⟩, by rw [L.run u hu, e]⟩

/-- **The second line in the pocket of the first line**, up to the first contact: its time in the chord. -/
theorem exists_strand {U : TestFamily} {O : Set ℂ} (hU : MarkSet k U) (R : Ride g.x (g.first k G) Γ σ₁ s₁) (R' : Ride g.y (g.second k G) Δ σ₂ t₁)
    (hP : FstPane k U g.α g.β g.x g.y O G Γ Δ) {t₀ : ℝ≥0} (h0 : 0 < t₀) (hon : Δ t₀ ∈ range Γ) (hup : ∀ s ∈ Ioc 0 t₀, Δ s ∈ H) (hbef : ∀ s < t₀, Δ s ∉ range Γ) :
    ∃ (T : HField) (W : ℂ → ℂ) (αW : ℂ → ℝ) (e : Curve) (κ : ℝ≥0 → ℝ), Emb W αW ∧ (∀ φ : HTest, tsupport φ ⊆ O → T φ = 0) ∧
      (one1 (g.height k / lam k - 2), e, coordField hWin W αW (chi k) (shift (G + T) (g.β * chi k))) ∈ U ∧
      (∀ M : Set ℂ, IsPreconnected M → M ⊆ H → Disjoint M (range Γ) → (M ∩ W '' H).Nonempty → M ⊆ W '' H) ∧
      (∀ w ∈ H, w ∈ closure (W '' H) → w ∈ range Γ → ∃ ξ : ℝ, ξ < -1 ∧ W ξ = w) ∧
      ContinuousOn κ (Icc 0 t₀) ∧ StrictMonoOn κ (Icc 0 t₀) ∧ κ 0 = 0 ∧ κ t₀ < 1 ∧
      ∀ s ∈ Ioc 0 t₀, ∃ ζ ∈ Hbar, e.run (κ s) = pt ζ ∧ W ζ = Δ s ∧ (s < t₀ → ζ ∈ H) := by
  obtain ⟨T, q, ρ, w, e, hT, hS, hmem, hpole, hd⟩ := hP.look
  obtain ⟨τc, Lc⟩ := exists_lin (lin_proper R.proper g.x) (by simp [R.im0])
  obtain ⟨τd, Ld⟩ := exists_lin (lin_proper R'.proper g.y) (by simp [R'.im0])
  set c := completedTrace (fun t => Γ t - g.x) ⊤ with hc
  set d := completedTrace (fun t => Δ t - g.y) ⊤ with hd'
  have hem := pkt_emb hS Lc.simple Lc.last g.x
  obtain ⟨κ, k1, k2, k3, k4⟩ := lin_back Ld
  have hρ : 0 < ρ := one_pos.trans_le hS.one
  have key : ∀ s, translate ((g.y - g.x : ℝ):ℂ) (d.run (κ s)) = pt (Δ s - (g.x:ℂ)) := fun s => by
    rw [Ld.run _ (k4 s).1, (k4 s).2]
    show pt (Δ s - (g.y:ℂ) + ((g.y - g.x : ℝ):ℂ)) = _
    congr 1; push_cast; ring
  have hh : ∀ s ∈ Ioc 0 t₀, translate ((g.y - g.x : ℝ):ℂ) (d.run (κ s)) ∈ half := fun s hs => by
    rw [key]
    refine ⟨_, ?_, rfl⟩
    have h1 : (0:ℝ) < (Δ s).im := hup s hs
    show (0:ℝ) < (Δ s - (g.x:ℂ)).im
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact h1
  have ht₀ : κ t₀ ∈ Ioo (0:ℝ) 1 := ⟨by rw [← k3]; exact k1 h0, (k4 t₀).1.2⟩
  have hsnf : snf k (g.y - g.x) ((g.α - g.β) * chi k) (N62_6Fin.mvf k g.x g.α (G + T)) = N62_6Fin.mvf k g.y g.β (G + T) := by
    rw [snf_mvf, add_sub_cancel]
  obtain ⟨ω, hω⟩ := exists_rides hU hS hmem (hsnf ▸ hd) hpole ht₀ (by rw [key]; exact (lin_trace Lc).2 hon) (hh t₀ ⟨h0, le_rfl⟩) fun s hs => by
    have h1 : s ∈ Ico (0:ℝ) 1 := ⟨hs.1, hs.2.trans ht₀.2⟩
    have h2 : κ (τd s) = s := Ld.mono.injOn (k4 _).1 h1 (k4 _).2
    rw [← h2, key, lin_trace Lc]
    refine hbef _ ?_
    rw [← h2] at hs
    exact k1.lt_iff_lt.1 hs.2
  have hmaps : MapsTo κ (Icc 0 t₀) (Icc 0 (κ t₀)) := fun s hs => ⟨(k4 s).1.1, k1.monotone hs.2⟩
  have ht0 : κ t₀ ∈ Icc 0 (κ t₀) := ⟨ht₀.1.le, le_rfl⟩
  have hf := frd_fld (k := k) hS g.x g.α g.β (G + T)
  refine ⟨T, pkw q ρ g.x, qar q ρ, e, fun s => ω (κ s), hem, hT, ?_, fun M h1 h2 h3 h4 => ?_, fun w h1 h2 h3 => ?_,
    hω.cont.comp k2.continuousOn hmaps, fun s hs s' hs' h => hω.mono (hmaps hs) (hmaps hs') (k1 h), by show ω (κ 0) = 0; rw [k3, hω.zero], hω.lt, fun s hs => ?_⟩
  · rw [← hf]; exact hmem
  · exact pkt_in hS Lc.simple Lc.last g.x h1 h2 (fun w hw => (lin_trace Lc).not.2 (disjoint_left.1 h3 hw)) h4
  · obtain ⟨ξ, h4, h5⟩ := pkt_rim hS Lc.simple Lc.last g.x h1 h2 ((lin_trace Lc).2 h3)
    exact ⟨ξ, h4.trans_le (by linarith [hS.one]), h5⟩
  · have hsI : s ∈ Icc 0 t₀ := ⟨hs.1.le, hs.2⟩
    have h1 := hω.run _ (hmaps hsI)
    have h2 : ω (κ s) ≤ ω (κ t₀) := hω.mono.monotoneOn (hmaps hsI) ht0 (hmaps hsI).2
    have h3 : 0 ≤ ω (κ s) := by rw [← hω.zero]; exact hω.mono.monotoneOn ⟨le_rfl, ht₀.1.le⟩ (hmaps hsI) (hmaps hsI).1
    have hI : ω (κ s) ∈ unitInterval := ⟨h3, h2.trans hω.lt.le⟩
    have hg := (hU.good _ hmem).1
    rcases N5_2Fin.closure_half_cases (hg.upper ⟨_, hI, rfl⟩) with h4 | ⟨ζ, hζ, h4⟩
    · exact absurd (hg.simple hI ⟨zero_le_one, le_rfl⟩ (h4.trans hpole.symm)) (h2.trans_lt hω.lt).ne
    refine ⟨ζ, hζ, h4, ?_, fun h5 => ?_⟩
    · refine OnePoint.coe_injective ((pkt_val hS Lc.simple Lc.last hζ g.x).trans ?_)
      rw [← h4, ← h1, key]
      show pt (Δ s - (g.x:ℂ) + (g.x:ℂ)) = _
      rw [sub_add_cancel]; rfl
    · obtain ⟨z, hz, h6⟩ := hω.mem _ ⟨(hmaps hsI).1, k1 h5⟩ (hh s hs)
      rw [h4] at h6
      exact OnePoint.coe_injective h6 ▸ hz

end IGBlueprint.Lib.N72_4Fin.Mg
