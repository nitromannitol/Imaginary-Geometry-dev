import IGBlueprint.Lib.N11_4TfdTst

/-! # Node 11.4, the Borel choice of the third gate (5): `PickStep`

The chart of the flanks comes from `N11_4BorelChart.exists_borel_chart`; it is unique because its three corner values are taken once (`Nrm.once`). The
test of each gate of the family is a Borel condition on the flanks which have a chart (`test_meas`), and the first good gate is picked. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfa IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

local instance : BorelSpace Sph := ⟨rfl⟩
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] IGBlueprint.curveTopology

variable {J : Junction} {N : Set Sph} {Q : Side → Set Sph} {ε : ℝ}

theorem thr_meas {α : Type} [MeasurableSpace α] {c : α → Curve} (hc : Measurable c) {V : Set Sph} (hV : IsClosed V) :
    Measurable fun a => (c a).through V :=
  CurveMeas.measurable_part.comp (hc.prodMk (measurable_const.prodMk ((N6_1C.measurable_firstTime hV).comp hc)))

/-- A function which is measurable on a measurable set extends. -/
theorem ext_meas {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (y : β) {A : Set α} (hA : MeasurableSet A) {f : α → β}
    (h : Measurable fun a : A => f a) : ∃ g, Measurable g ∧ EqOn g f A := by
  classical
  refine ⟨A.piecewise f fun _ => y, measurable_of_restrict_of_restrict_compl hA ?_ ?_, piecewise_eqOn _ _ _⟩
  · convert h using 1
    funext a
    exact piecewise_eq_of_mem _ _ _ a.2
  · have e : Aᶜ.domRestrict (A.piecewise f fun _ => y) = fun _ => y := funext fun a => piecewise_eq_of_notMem _ _ _ a.2
    rw [e]
    exact measurable_const

theorem near_meas (J : Junction) : Measurable fun q : ℝ × Curve => J.nearArc q.1 q.2 :=
  thr_meas ((N12_2Fin.meas_outward J.e).comp (N11_4.measurable_zoomEnd_level J.e)) (N14_1.isClosed_atLevel _)

theorem deep_meas (J : Junction) : Measurable J.deep := measurable_id.add_const _

/-- The near flanks of a record are Borel functions of it. -/
theorem rec_meas (J : Junction) (t : Side) : Measurable fun z : (ℝ × ℝ) × Key => recArcs J z t := by
  have hd : Measurable fun z : (ℝ × ℝ) × Key => J.deep z.1.2 := (deep_meas J).comp (measurable_snd.comp measurable_fst)
  have hc : Measurable fun z : (ℝ × ℝ) × Key => z.2.1 t := (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have h := (near_meas J).comp (hd.prodMk hc)
  exact h

theorem dom_half (g : Side → Curve) : dom J N g ⊆ half := fun p hp => by
  by_contra h
  exact connectedComponentIn_subset _ _ hp (Or.inl (Or.inl h))

theorem nrm_hol {g : Side → Curve} {f : SphereMap}
    (h : N11_4BorelChart.Normal (dom J N g) (corner J .left) (corner J .right) (farPt J) f) : Hol f := hol_of h.1 (dom_half g)

theorem zero_cl : pt 0 ∈ closure half := by
  have := N2_9.realPt_mem_closure_half 0
  rwa [realPt, Complex.ofReal_zero] at this

theorem one_cl : pt 1 ∈ closure half := by
  have := N2_9.realPt_mem_closure_half 1
  rwa [realPt, Complex.ofReal_one] at this

/-- A chart whose corner values are taken once is the only one. -/
theorem nrm_unique {g : Side → Curve} {f f₁ f₂ : SphereMap} (h : Nrm J N g f)
    (h₁ : N11_4BorelChart.Normal (dom J N g) (corner J .left) (corner J .right) (farPt J) f₁)
    (h₂ : N11_4BorelChart.Normal (dom J N g) (corner J .left) (corner J .right) (farPt J) f₂) : EqOn f₁ f₂ (closure half) := by
  obtain ⟨he, e0, e1, e2⟩ := h.normal
  have l0 := localAt_of_unique he zero_cl fun v hv e => h.once _ zero_cl v hv (by rw [e0]; simp) e
  have l1 := localAt_of_unique he one_cl fun v hv e => h.once _ one_cl v hv (by rw [e1]; simp) e
  have l2 := localAt_of_unique he N1_1.pole_mem_closure_half fun v hv e => h.once _ N1_1.pole_mem_closure_half v hv (by rw [e2]; simp) e
  rw [e0] at l0
  rw [e1] at l1
  rw [e2] at l2
  exact N11_4F.normal_unique (dom_half g) h₁ h₂ l0 l1 l2

/-- The test sees the core, the fronts, and the chart on the closed half plane. -/
theorem test_congr {g g' : Side → Curve} {f f' : SphereMap} (hc : core J N g' = core J N g) (hr : ∀ t, front J (g' t) = front J (g t))
    (he : EqOn f' f (closure half)) (hf : Hol f) (hf' : Hol f') {γ : Gate} {a b : ℝ → ℝ} (hA : Arch γ a b) {δ M : ℝ}
    (h : N11_4Tfa.Test J N ε δ M g f γ a b) : N11_4Tfa.Test J N ε δ M g' f' γ a b := by
  have hl : ∀ y : ℝ, f' (realPt y) = f (realPt y) := fun y => he (N2_9.realPt_mem_closure_half y)
  have hz : ∀ z ∈ full, f' (γ z) = f (γ z) := fun z hz => he (arch_cl hA hz)
  have ho : off J N ε g' = off J N ε g := by unfold off; rw [hc]
  have hW : Wc J N ε g' f' = Wc J N ε g f := by
    unfold Wc
    rw [ho]
    congr 1
    ext p
    exact and_congr_right fun hp => by rw [mem_preimage, mem_preimage, he hp]
  have hcen : rCenter ∈ full := rails_full (rect_rails center_rect)
  have hm : MapsTo γ rect half := fun z hz => hA.maps z (rails_full (rect_rails hz)) hz.2
  refine ⟨fun y hy => hl y ▸ h.outer y hy, fun t ht => ?_, fun t ht => ?_, fun y hy => hl y ▸ h.inner y hy, fun z hz => hW ▸ h.clear z hz,
    fun z hz' => hz z hz' ▸ h.near z hz', ?_, hz _ hcen ▸ h.level⟩
  · rw [hl]; exact (hr _).symm ▸ h.railL t ht
  · rw [hl]; exact (hr _).symm ▸ h.railR t ht
  · rcases le_or_gt δ 0 with hδ | hδ
    · exact bound_triv hδ
    · rw [bound_iff hf' hm hδ, rat_congr (he.mono subset_closure) (pt_value (hm center_rect)).2]
      exact (bound_iff hf hm hδ).1 h.bound

/-- **P5, the Borel choice.** -/
theorem pickStep : PickStep := by
  intro J hJ
  refine ⟨rec_meas J, fun N Q ε hF hε δ M γ a b hA => ?_⟩
  obtain ⟨Φ, hΦm, hΦ⟩ := N11_4BorelChart.exists_borel_chart (cut J N) (cut_closed J hF.closed) (fun V hV => cut_meas J N hV) (basePt J)
    (fun _ => corner J .left) (fun _ => corner J .right) (fun _ => farPt J) measurable_const measurable_const measurable_const
  have hΦN : ∀ {g f}, Nrm J N g f → N11_4BorelChart.Normal (dom J N g) (corner J .left) (corner J .right) (farPt J) (Φ g) := fun {g f} h =>
    hΦ g ⟨f, h.normal⟩ fun f₁ f₂ h₁ h₂ => nrm_unique h h₁ h₂
  have hΦe : ∀ {g f}, Nrm J N g f → EqOn (Φ g) f (closure half) := fun h => nrm_unique h (hΦN h) h.normal
  -- the flanks which have a chart
  set G : Set (Side → Curve) := {g | ∃ f, Nrm J N g f} with hG
  have H : Fm J (fun x : G => Φ x) fun x : G => (x : Side → Curve) :=
    { meas := fun p => hΦm.comp (measurable_subtype_coe.prodMk measurable_const)
      cont := fun x => (hΦN x.2.choose_spec).1.2
      hol := fun x => nrm_hol (hΦN x.2.choose_spec)
      far := fun x => (hΦN x.2.choose_spec).2.2.2
      cur := measurable_subtype_coe }
  have hT : ∀ n, ∃ T : Set (Side → Curve), MeasurableSet T ∧ ∀ {g f}, Nrm J N g f → (g ∈ T ↔ N11_4Tfa.Test J N ε δ M g f (γ n) (a n) (b n)) := fun n => by
    obtain ⟨T, hTm, e⟩ := test_meas (ε := ε) hF H (hA n) δ M
    refine ⟨T, hTm, fun {g f} h => ?_⟩
    have h1 : ((⟨g, f, h⟩ : G) ∈ Subtype.val ⁻¹' T) ↔ N11_4Tfa.Test J N ε δ M g (Φ g) (γ n) (a n) (b n) := by rw [e]; rfl
    refine Iff.trans h1 ⟨fun k => ?_, fun k => ?_⟩
    · exact test_congr rfl (fun _ => rfl) (hΦe h).symm (nrm_hol (hΦN h)) (nrm_hol h.normal) (hA n) k
    · exact test_congr rfl (fun _ => rfl) (hΦe h) (nrm_hol h.normal) (nrm_hol (hΦN h)) (hA n) k
  choose T hTm hTe using hT
  -- the first good gate
  classical
  have hp : ∀ g, ∃ n, g ∈ T n ∨ ∀ m, g ∉ T m := fun g => by
    by_cases h : ∃ n, g ∈ T n
    · exact h.imp fun _ => Or.inl
    · exact ⟨0, Or.inr fun m hm => h ⟨m, hm⟩⟩
  have hi : Measurable fun g => Nat.find (hp g) := measurable_find hp fun n => (hTm n).union (by
    have h1 := MeasurableSet.iInter fun m => (hTm m).compl
    have e : {g | ∀ m, g ∉ T m} = ⋂ m, (T m)ᶜ := by ext g; simp
    rwa [← e] at h1)
  have hfull : MeasurableSet full := ((isClosed_le Complex.continuous_re.abs continuous_const).inter
    (isClosed_Icc.preimage Complex.continuous_im)).measurableSet
  have hγ : ∀ n, ∃ k : ℂ → Sph, Measurable k ∧ EqOn k (γ n) full := fun n =>
    ext_meas pole hfull ((hA n).cont.comp_continuous continuous_subtype_val fun z => z.2).measurable
  choose k hkm hke using hγ
  refine ⟨fun g z => Φ g (k (Nat.find (hp g)) z), ?_, fun g f h hg => ⟨?_, fun g' h' => ?_⟩⟩
  · have h1 : Measurable fun q : ℕ × ℂ => k q.1 q.2 := measurable_from_prod_countable_right hkm
    exact hΦm.comp (measurable_fst.prodMk (h1.comp ((hi.comp measurable_fst).prodMk measurable_snd)))
  · obtain ⟨n, hn⟩ := hg
    have h1 : g ∈ T (Nat.find (hp g)) := (Nat.find_spec (hp g)).resolve_right fun h2 => h2 n ((hTe n h).2 hn)
    refine ⟨_, (hTe _ h).1 h1, fun z hz => ?_⟩
    show Φ g (k _ z) = f (γ _ z)
    rw [hke _ hz]
    exact hΦe h (arch_cl (hA _) hz)
  · have hN' : Nrm J N g' f := by
      have e : dom J N g' = dom J N g := by unfold dom; rw [h'.cut]
      exact ⟨e ▸ h.normal, h.once⟩
    have h1 : ∀ m, g' ∈ T m ↔ g ∈ T m := fun m => by
      rw [hTe m hN', hTe m h]
      exact ⟨test_congr h'.core.symm (fun t => (h'.front t).symm) (fun _ _ => rfl) (nrm_hol h.normal) (nrm_hol h.normal) (hA m),
        test_congr h'.core h'.front (fun _ _ => rfl) (nrm_hol h.normal) (nrm_hol h.normal) (hA m)⟩
    have h2 : Nat.find (hp g') = Nat.find (hp g) := Nat.find_congr' fun {m} => by simp only [h1]
    intro z hz
    show Φ g' (k _ z) = Φ g (k _ z)
    rw [h2, hke _ hz, hΦe hN' (arch_cl (hA _) hz), hΦe h (arch_cl (hA _) hz)]

end IGBlueprint.Lib.N11_4Tfd
