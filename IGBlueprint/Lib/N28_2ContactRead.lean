import IGBlueprint.Lib.N28_2ContactSplice

/-! Node 28.2, `contact_step`: the helper packets on one full set, the common field of the two
records, and the reading of the helper at the contact. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2
open IGBlueprint.Lib.N34_4
open IGBlueprint.Lib.N27_5 (Lab Draw diskLaw0)

/-- One reader for every side and mass. -/
theorem choose44 {k : ℝ} (hk : flowing k) : ∃ G, Right44 k G := by
  have h : ∀ e : Side, ∀ m : ℝ, ∃ f : Exit44, -2 < m →
      Measurable f ∧ ∀ᵐ p ∂localReference k (Word.one e.opp 0 m), f p.2 = p.1 := by
    intro e m
    by_cases hm : -2 < m
    · obtain ⟨f,hf,he⟩ := (N27_4.recovers_localReference e hk hm).2
      exact ⟨f,fun _ => ⟨hf,he⟩⟩
    · exact ⟨fun _ => Curve.ofFun (fun _ => pole),fun h' => (hm h').elim⟩
  choose G hG using h
  exact ⟨G,hG⟩

/-! ## Step 1: one full set for the helpers -/

theorem chartTypical_inter {k : ℝ} {E E' : GatePair → GateChart → Set HField}
    (h : N27_3.ChartTypical k E) (h' : N27_3.ChartTypical k E') :
    N27_3.ChartTypical k (fun g C => E g C ∩ E' g C) := by
  intro g hg X _ C W h1 h2 h3 h4
  obtain ⟨A, a1, a2, a3⟩ := h g hg C W h1 h2 h3 h4
  obtain ⟨A', b1, b2, b3⟩ := h' g hg C W h1 h2 h3 h4
  refine ⟨A ∩ A', a1.inter b1, fun r => ?_, fun r w hw => ⟨a3 r w hw.1, b3 r w hw.2⟩⟩
  filter_upwards [a2 r, b2 r] with w hw hw'
  exact ⟨hw, hw'⟩

/-- 27.3 for every pair of helpers of the two rows and countably many windows. -/
theorem helper_packets {p : Seed} (hf : flowing p.q) {F : Frame} (hv : F.valid p)
    {W : ℕ → Window} (hW : ∀ n, W n ≤ F.V ∧ IsCompact (closure (points (W n))) ∧
      IsConnected ((points (W n))ᶜ))
    {E : GatePair → GateChart → Set HField} (hE : N27_3.ChartTypical p.q E) :
    ∀ᵐ v ∂F.law, ∀ (j : ℕ) (i₀ i₁ : Lab), i₀.1 = 0 → i₁.1 = 1 → ∀ l r m n T s t,
      N27_3.ClearPair (W j) (F.ray p v.2 i₀) (F.ray p v.2 i₁) l r m n →
      s ∈ Ioo l T → T < r → t ∈ Ioo m n →
      (F.ray p v.2 i₀).firstAt (F.ray p v.2 i₁) T s t →
      N27_3.IndexedPacket p.q E (restrictField (W j) v.1) (F.ray p v.2 i₀) (F.ray p v.2 i₁)
        l r m n T s t := by
  obtain ⟨-, -, -, -, -, -, hens⟩ := hv
  rw [ae_all_iff]; intro j
  rw [ae_all_iff]; intro i₀
  rw [ae_all_iff]; intro i₁
  by_cases hne : i₀ = i₁
  · refine ae_of_all _ fun v h0 h1 => ?_
    rw [hne, h1] at h0
    exact absurd h0 (by decide)
  have hinj : Function.Injective (![i₀, i₁] : Fin 2 → Lab) := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hne
    · exact absurd h.symm hne
    · rfl
  have ho := N27_5.family_select hens.1 (![i₀, i₁] : Fin 2 → Lab) hinj
  filter_upwards [N27_3.indexedJoint hf _ F.law _ _ _ _ ho E hE (W j) (hW j).1 (hW j).2.1
    (hW j).2.2] with v h1 _ _
  exact h1

/-- Restriction before a pullback does nothing. -/
theorem pull_restrict {U V W : Window} {g : ℂ → ℂ} {b : ℂ → ℝ} (hVU : V ≤ U)
    (hg : DifferentiableOn ℂ g (points W)) (hgi : InjOn g (points W))
    (hgm : MapsTo g (points W) (points V)) (hb : ContinuousOn b (points W)) (h : Fld U) :
    pullAdd W g b (restrictField V h) = pullAdd W g b h := by
  rw [← N27_1.Q025.Items.Transfer.pullAdd_restrict hVU h,
    N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _)
    (fun z hz => hVU hz) continuousOn_const hg hgi hgm hb]
  exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => zero_add (b z)) h

/-- A constant added before a pullback. -/
theorem pull_shift {U W : Window} {g : ℂ → ℂ} {b : ℂ → ℝ}
    (hg : DifferentiableOn ℂ g (points W)) (hgi : InjOn g (points W))
    (hgm : MapsTo g (points W) (points U)) (hb : ContinuousOn b (points W)) (c : ℝ) (h : Fld U) :
    pullAdd W g b (shift h c) = pullAdd W g (fun z => c + b z) h := by
  rw [← N27_1.Q025.Items.Transfer.pullAdd_shift h c,
    N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _)
    (fun z hz => hz) continuousOn_const hg hgi hgm hb]
  exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => rfl) h

/-- The two records read the same field. -/
theorem push_field {F : Frame} {p : Seed} (hv : F.valid p)
    {x : PlanePair p} {y : Draw} {t : ℝ} {K : ContactData F p x y t} {f : Fld F.V}
    (hn : F.Near p x f) {P : HelperPacket K f} {u v r r' : ℝ} {R : RecordCap} {M Q : Set ℂ}
    {q : ℂ → ℂ} {R' : RecordCap} {κ : ℝ}
    (hR : capData P.C P.e P.a P.b P.s P.t' u v r' R M Q q) (h : Pushed P u r R M Q q R' κ) :
    pullAdd (hCap 2) R'.chart.f (fun z => -K.B.offset - chi p.q * R'.arg z)
      (F.l.field F.O p x.2.rep) = R.field p.q P.g.β P.H' := by
  obtain ⟨⟨hval, -, -, -⟩, -, hMC, -, -, -, -, hqf, hqc, hqi, hqd, hqm, -⟩ := hR
  obtain ⟨⟨-, -, hQO, -, -, -, hqQ, -⟩, -, -, hf', ha', hoff⟩ := h
  have hO : F.O ≤ F.V := fun z hz => hv.2.1.2 (subset_closure hz)
  have hpts : points (hCap 2) = halfDisk 2 := (N26_2.isOpen_halfDisk 2).interior_eq
  have h24 : halfDisk 2 ⊆ halfDisk 4 := N26_2.halfDisk_mono (by norm_num)
  have hs4 : halfDisk 2 ⊆ closure (halfDisk 4) := h24.trans subset_closure
  have hfq : EqOn R.chart.f q (halfDisk 2) := fun z hz => (hqf (subset_closure hz)).symm
  have hgd : DifferentiableOn ℂ R.chart.f (points (hCap 2)) := by
    rw [hpts]; exact (hqd.mono h24).congr hfq
  have hgi : InjOn R.chart.f (points (hCap 2)) := by
    rw [hpts]; exact (hqi.mono hs4).congr hfq.symm
  have hgm : MapsTo R.chart.f (points (hCap 2)) (points P.C.cap) := by
    rw [hpts]; intro z hz; rw [hfq hz]; exact hMC (interior_subset (hqm (hs4 hz)))
  have hac : ContinuousOn R.arg (points (hCap 2)) := by
    have h1 := hval.2.1.1.1
    rw [hval.1] at h1
    rw [hpts]; exact h1
  obtain ⟨hCH, -, hCd, hCi, hCm, hCl, -⟩ := P.good
  have hb : ContinuousOn (fun z => -P.b.offset - chi p.q * R.arg z) (points (hCap 2)) :=
    continuousOn_const.sub (continuousOn_const.mul hac)
  have hca : ContinuousOn (fun z => -chi p.q * P.C.arg z) (points P.C.cap) :=
    continuousOn_const.mul hCl.1
  -- the composed chart, on both windows of the plane
  have hcd : DifferentiableOn ℂ (P.C.map ∘ R.chart.f) (points (hCap 2)) := hCd.comp hgd hgm
  have hci : InjOn (P.C.map ∘ R.chart.f) (points (hCap 2)) := hCi.comp hgi hgm
  have hcV : MapsTo (P.C.map ∘ R.chart.f) (points (hCap 2)) (points P.V) := hCm.comp hgm
  have hcO : MapsTo (P.C.map ∘ R.chart.f) (points (hCap 2)) (points F.O) := by
    rw [hpts]; intro z hz
    have h1 := hqQ (hs4 hz)
    simp only [Function.comp_apply] at h1 ⊢
    rw [hfq hz]
    exact (hQO (interior_subset h1)).1
  have hcc : ContinuousOn (fun z => -chi p.q * P.C.arg (R.chart.f z) +
      (-P.b.offset - chi p.q * R.arg z)) (points (hCap 2)) :=
    (hca.comp hgd.continuousOn hgm).add hb
  have h1 : pullAdd (hCap 2) R'.chart.f (fun z => -K.B.offset - chi p.q * R'.arg z)
      (F.l.field F.O p x.2.rep) = pullAdd (hCap 2) (P.C.map ∘ R.chart.f)
        (fun z => -chi p.q * P.C.arg (R.chart.f z) + (-P.b.offset - chi p.q * R.arg z))
        (F.l.field F.O p x.2.rep) := by
    refine N14_1.pullAdd_congrOn ?_ ?_ _
    · rw [hpts]; exact fun z hz => hf' (subset_closure hz)
    · rw [hpts]; intro z hz
      have h2 := ha' hz
      simp only at h2 ⊢
      rw [h2, ← hoff]; ring
  have h2 : pullAdd (hCap 2) (P.C.map ∘ R.chart.f)
      (fun z => -chi p.q * P.C.arg (R.chart.f z) + (-P.b.offset - chi p.q * R.arg z))
      (restrictField F.O f) = pullAdd (hCap 2) R.chart.f
        (fun z => -P.b.offset - chi p.q * R.arg z)
        (coordField P.C.cap P.C.map P.C.arg (chi p.q) (restrictField P.V f)) := by
    rw [pull_restrict hO hcd hci hcO hcc, ← pull_restrict P.hV hcd hci hcV hcc]
    exact (N4_6FieldCompose.pullAdd_comp hCd hCi hCm hca hgd hgi hgm hb (restrictField P.V f)).symm
  have h3 : P.C.cap ≤ hWin := hCH
  have hac' : ContinuousOn (fun z => -chi p.q * R.arg z) (points (hCap 2)) :=
    continuousOn_const.mul hac
  have hgH : MapsTo R.chart.f (points (hCap 2)) (points hWin) := fun z hz => h3 (hgm hz)
  rw [h1, ← hn, h2, P.field, pull_restrict h3 hgd hgi hgm hb]
  unfold RecordCap.field coordField
  rw [pull_shift hgd hgi hgH hac']
  refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => ?_) _
  have h4 : P.b.offset = -P.g.β * chi p.q := rfl
  rw [h4]; ring

/-! ## The helper reading at the contact -/

/-- The gate reading first fixes ends and radius, then the atlas covers the contact at every
smaller radius. -/
theorem read_at {F : Frame} {p : Seed} (hp : p.good) (hf : flowing p.q) {x : PlanePair p}
    {y : Draw} {t : ℝ} (hx : PlaneReg p x) {K : ContactData F p x y t} {f : Fld F.V}
    (P : HelperPacket K f) (hh : P.e.sign * P.g.height p.q = p.r) {D : Policy44} {G : Readers44}
    (hG : P.H' ∈ gateRead44 p.q D G P.g P.C) (hD : P.H' ∈ covers44 p.q D P.g P.C) :
    ∃ u > P.s, ∃ v > P.t', ∃ r₀ > 0, P.a.gateArc u ∧ P.b.gateArc v ∧
      ∀ r > 0, r ≤ r₀ → ∃ R, slot44 D P.C P.e P.a P.b P.s P.t' u v r R ∧
        G P.e p.ρ (R.field p.q P.g.β P.H') = R.segment P.b := by
  have hlam : 0 < lam p.q := N14_1.lam_pos' hf.1
  have hr : 0 < p.r := mul_pos (by linarith [hp.2]) hlam
  have hord : P.g.ordered p.q P.e := ⟨P.valid, P.ori.1, by rw [hh]; exact hr⟩
  have hmass : P.e.sign * P.g.height p.q / lam p.q - 2 = p.ρ := by
    rw [hh]
    unfold Seed.r
    rw [mul_div_assoc, div_self hlam.ne']
    ring
  obtain ⟨a1, a2, a3⟩ := carries_pos (P.fol₀.2.2 _ P.mem₀)
  obtain ⟨b1, b2, b3⟩ := carries_pos (P.fol₁.2.2 _ P.mem₁)
  have hAw : K.b₀.pos (K.f₀ K.w) = K.A.pos K.w := (K.ride₀.2.2.2.2.1 _ K.w_mem').2.2
  have hBs : K.b₁.pos (K.f₁ K.s) = K.B.pos K.s := (K.ride₁.2.2.2.2.1 _ K.s_mem').2.2
  have hpos : P.a.pos P.s = P.b.pos P.t' := by
    refine P.good.2.2.2.1 a2 b2 ?_
    rw [a3, b3, hAw, hBs]
    exact K.meet hx
  have hmem : (P.s, P.t') ∈ P.a.gateContacts P.b := ⟨a1, b1, hpos⟩
  have hu : ∃ u > P.s, P.a.gateArc u := by
    obtain ⟨z, hz1, hz2⟩ := exists_between P.mem₀.2
    have hz : z ∈ Ioo P.l P.r := ⟨P.mem₀.1.trans hz1, hz2⟩
    exact ⟨P.φ z, P.fol₀.1 P.mem₀ hz hz1, (carries_pos (P.fol₀.2.2 _ hz)).1⟩
  have hv' : ∃ v > P.t', P.b.gateArc v := by
    obtain ⟨z, hz1, hz2⟩ := exists_between P.mem₁.2
    have hz : z ∈ Ioo P.m P.n := ⟨P.mem₁.1.trans hz1, hz2⟩
    exact ⟨P.ψ z, P.fol₁.1 P.mem₁ hz hz1, (carries_pos (P.fol₁.2.2 _ hz)).1⟩
  obtain ⟨u, hu1, v, hv1, r₀, hr₀, hua, hvb, hread⟩ :=
    hG P.V P.good P.e hord P.s P.t' hmem a2 hu hv'
  refine ⟨u, hu1, v, hv1, r₀, hr₀, hua, hvb, fun r hr1 hr2 => ?_⟩
  obtain ⟨R, hR⟩ := hD P.V P.good P.e hord P.s P.t' hmem a2 u hu1 v hv1 hua hvb r hr1
  refine ⟨R, hR, ?_⟩
  have h1 := hread R (slot44_mono hR hr2)
  rw [hmass] at h1
  exact h1

theorem works_of {F : Frame} {p : Seed} {Ψ : PlanePair p → Prop}
    {Φ : PlanePair p → Fld F.V → Draw → Prop} (h : ∀ᵐ x ∂entrance p, Ψ x)
    (h' : ∀ᵐ f ∂diskLaw0 F.V, ∀ x, Ψ x → F.Near p x f → ∀ᵐ y ∂F.Q f, Φ x f y) : F.Works p Φ :=
  ⟨{x | Ψ x}, h, h'⟩

end IGBlueprint.Lib.N28_2
