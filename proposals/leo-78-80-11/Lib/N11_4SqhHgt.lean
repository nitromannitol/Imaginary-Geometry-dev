import IGBlueprint.Lib.N11_4SqhPts

/-! # Node 11.4, the middle of a walk: the heights at the new boundary points

`mate`: at a point of the old line with a half neighbourhood in `O`, off the rests of the strokes, the change of charts has a limit on the line of the other chord, and back.
`shift`: so an old point can be moved off the marks of all four words. `rimH`: the heights are the same at corresponding points of the new lines. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqh
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Scw

variable {k : ℝ} {g : ℂ → Sph} {far far' : Bool} {U U' : Region} {a b a' b' : ChordData} {T T' : Set Sph} {ψ ψ' : SphereMap} {G M G' M' : ℂ → Sph} {O J : Set Sph}

/-- First clause of `SameRim`. -/
def RimH (k : ℝ) (J : Set Sph) (O : Region) (a a' : ChordData) : Prop := ∀ v v' : ℝ, (𝓝[wn a O] realPt v).NeBot → a.f (realPt v) ∈ J →
  Tendsto (ch a a') (𝓝[wn a O] realPt v) (𝓝 (realPt v')) → v ∉ a.w.marks → v' ∉ a'.w.marks → a.w.heights k v = a'.w.heights k v'

theorem marks_far (w : Word) (x : ℝ) : ∀ᶠ x' in 𝓝 x, x' ≠ x → x' ∉ w.marks := by
  have h : (w.marks \ {x}).Finite := (N4_5J.marks_fin w).sdiff
  filter_upwards [h.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)] with x' h1 h2 h3 using h1 ⟨h3, h2⟩

/-- A point which the rest does not touch has a half neighbourhood in `O`. -/
theorem See.full (S : See J a T O) (hJ : IsOpen J) (ea : Extended a.f half a.region) {x : ℝ} (hn : (𝓝[wn a O] realPt x).NeBot) (hx : a.f (realPt x) ∈ J)
    (ht : realPt x ∉ closure (half ∩ a.f ⁻¹' T)) : wn a O ∈ 𝓝[half] realPt x := by
  have h1 : a.f ⁻¹' J ∈ 𝓝[half] realPt x := ((ea.2 _ (real_cl x)).mono_left (nhdsWithin_mono _ subset_closure)) (hJ.mem_nhds hx)
  have h2 : (closure (half ∩ a.f ⁻¹' T))ᶜ ∈ 𝓝[half] realPt x := nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds ht)
  obtain ⟨N, hN, hNn, hNc, hNh⟩ := half_local (inter_mem h1 h2)
  obtain ⟨w, hw, hw'⟩ := hn.nonempty_of_mem (inter_mem (nhdsWithin_mono _ inter_subset_left hNn) self_mem_nhdsWithin)
  have h3 := S.grow (a.f '' N) (hNc.image _ (ea.2.mono (hNh.trans subset_closure))) (by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨⟨⟨q, hNh hq, rfl⟩, (hN hq).1⟩, fun h => (hN hq).2 (subset_closure ⟨hNh hq, h⟩)⟩) ⟨_, ⟨w, hw, rfl⟩, hw'.2⟩
  exact mem_of_superset hNn fun q hq => ⟨hNh hq, h3 ⟨q, hq, rfl⟩⟩

theorem untouched (S : See J a T O) (ea : Extended a.f half a.region) {x : ℝ} (h : a.f (realPt x) ∉ T) : realPt x ∉ closure (half ∩ a.f ⁻¹' T) := by
  intro hx
  have h1 := (ea.2 _ (real_cl x)).mono (s := half ∩ a.f ⁻¹' T) (inter_subset_left.trans subset_closure)
  have h2 : a.f (realPt x) ∈ closure (a.f '' (half ∩ a.f ⁻¹' T)) := h1.mem_closure_image hx
  exact h (closure_minimal (by rintro _ ⟨q, hq, rfl⟩; exact hq.2) S.clos h2)

/-- The change of charts at a point with a half neighbourhood in `O`. -/
theorem lim_ex (S : See J a T O) (S' : See J a' T' O) (hJ : IsOpen J) (ea : Extended a.f half a.region) (ha : a.region ⊆ half) (ea' : Extended a'.f half a'.region)
    (ha' : a'.region ⊆ half) {x : ℝ} (hx : a.f (realPt x) ∈ J) (hf : wn a O ∈ 𝓝[half] realPt x) :
    ∃ p ∈ closure half, (a.f (realPt x) ∉ T' → p ∉ half) ∧ a'.f p = a.f (realPt x) ∧ Tendsto (ch a a') (𝓝[wn a O] realPt x) (𝓝 p) := by
  have hd : ∀ z, pt z ∈ half ∩ a.f ⁻¹' a'.region → DifferentiableAt ℂ (localCoord a.f) z := fun z hz => by
    have h1 := ea.1.2.2.2
    exact h1.2 z hz.1 fun e => N14_1FinTrcFwd.pole_not (ha (e ▸ ⟨pt z, hz.1, rfl⟩ : pole ∈ a.region))
  obtain ⟨φ, hφ, hφe, hφm, hφS, -⟩ := chart_change ea' ha' ea.2 hd (S := {realPt x}) (by rintro _ rfl; exact real_cl x)
    (by rintro _ rfl; filter_upwards [hf] with z hz using S'.sub hz.2)
  have hs : wn a O ⊆ half ∩ a.f ⁻¹' a'.region := fun q hq => ⟨hq.1, S'.sub hq.2⟩
  have e : EqOn φ (ch a a') (wn a O) := fun q hq => by
    obtain ⟨h1, h2⟩ := ch_spec S'.sub hq
    exact ea'.1.2.2.1.injOn (hφm (hs hq)) h1.1 ((hφe (.inr (hs hq))).trans h2.symm)
  have ht : Tendsto (ch a a') (𝓝[wn a O] realPt x) (𝓝 (φ (realPt x))) := by
    refine ((hφ (realPt x) (.inl rfl)).mono_left (nhdsWithin_mono _ (hs.trans subset_union_right))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using e hq
  have ep : a'.f (φ (realPt x)) = a.f (realPt x) := hφe (.inl rfl)
  refine ⟨φ (realPt x), hφS rfl, fun hT hh => ?_, ep, ht⟩
  -- an inner point would lie in `O`
  have h1 : a.f (realPt x) ∈ (a'.region ∩ J) \ T' := ⟨⟨ep ▸ ⟨_, hh, rfl⟩, hx⟩, hT⟩
  have ho : IsOpen ((a'.region ∩ J) \ T') := by
    have : IsOpen a'.region := by
      have := N11_4Tfr.chart_open ea' ha' Subset.rfl N17_2Far.isOpen_half
      exact this
    exact (this.inter hJ).sdiff S'.clos
  have : LocallyConnectedSpace Sph := inferInstance
  have hc := isPreconnected_connectedComponentIn (F := (a'.region ∩ J) \ T') (x := a.f (realPt x))
  have hn : connectedComponentIn ((a'.region ∩ J) \ T') (a.f (realPt x)) ∈ 𝓝 (a.f (realPt x)) := ho.connectedComponentIn.mem_nhds (mem_connectedComponentIn h1)
  have hb : (𝓝[wn a O] realPt x).NeBot := by
    have h2 : (𝓝[half] realPt x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_cl x)
    exact h2.mono (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hf))
  have h3 : Tendsto a.f (𝓝[wn a O] realPt x) (𝓝 (a.f (realPt x))) := (ea.2 _ (real_cl x)).mono_left (nhdsWithin_mono _ (inter_subset_left.trans subset_closure))
  obtain ⟨q, hq, hq'⟩ := hb.nonempty_of_mem (inter_mem (h3 hn) self_mem_nhdsWithin)
  have h4 := S'.grow _ hc (connectedComponentIn_subset _ _) ⟨_, hq, hq'.2⟩ (mem_connectedComponentIn h1)
  exact N11_4Sqd.bdry_out ea ha (real_cl x) (N7_3Fin.realPt_not_half x) (S.sub h4)

theorem ch_maps (S' : See J a' T' O) {p q : Sph} (h : Tendsto (ch a a') (𝓝[wn a O] p) (𝓝 q)) : Tendsto (ch a a') (𝓝[wn a O] p) (𝓝[wn a' O] q) :=
  tendsto_nhdsWithin_iff.2 ⟨h, by filter_upwards [self_mem_nhdsWithin] with w hw using (ch_spec S'.sub hw).1⟩

/-- There and back. -/
theorem back_eq (S' : See J a' T' O) (ea : Extended a.f half a.region) {p q r : Sph} (hn : (𝓝[wn a O] p).NeBot)
    (h : Tendsto (ch a a') (𝓝[wn a O] p) (𝓝 q)) (h' : Tendsto (ch a' a) (𝓝[wn a' O] q) (𝓝 r)) : r = p := by
  have h1 := h'.comp (ch_maps S' h)
  refine tendsto_nhds_unique (h1.congr' ?_) (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with w hw using ch_back ea S'.sub hw

theorem img_eq (S' : See J a' T' O) (ea : Extended a.f half a.region) (ea' : Extended a'.f half a'.region) {p q : Sph} (hp : p ∈ closure half) (hq : q ∈ closure half)
    (hn : (𝓝[wn a O] p).NeBot) (h : Tendsto (ch a a') (𝓝[wn a O] p) (𝓝 q)) : a'.f q = a.f p := by
  have hs : ∀ c : ChordData, wn c O ⊆ closure half := fun c => inter_subset_left.trans subset_closure
  have h0 : Tendsto a'.f (𝓝[wn a' O] q) (𝓝 (a'.f q)) := (ea'.2 _ hq).mono_left (nhdsWithin_mono _ (hs _))
  have h1 := h0.comp (ch_maps S' h)
  have h2 : Tendsto a.f (𝓝[wn a O] p) (𝓝 (a.f p)) := (ea.2 _ hp).mono_left (nhdsWithin_mono _ (hs _))
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with w hw using (ch_spec S'.sub hw).2

/-- **A free point of the old line** has a mate on the other line, or at its ends. -/
theorem pair (S : See J a T O) (S' : See J a' T' O) (hJ : IsOpen J) (ea : Extended a.f half a.region) (ha : a.region ⊆ half) (ea' : Extended a'.f half a'.region)
    (ha' : a'.region ⊆ half) {x : ℝ} (hx : a.f (realPt x) ∈ J) (hT' : a.f (realPt x) ∉ T') (hf : wn a O ∈ 𝓝[half] realPt x) :
    ∃ p, (p = pole ∨ ∃ x', p = realPt x') ∧ Tendsto (ch a a') (𝓝[wn a O] realPt x) (𝓝 p) ∧ ∀ x', p = realPt x' → a'.f (realPt x') = a.f (realPt x) ∧
      (𝓝[wn a O] realPt x).NeBot ∧ (𝓝[wn a' O] realPt x').NeBot ∧ Tendsto (ch a' a) (𝓝[wn a' O] realPt x') (𝓝 (realPt x)) := by
  obtain ⟨p, hp, hph, e, ht⟩ := lim_ex S S' hJ ea ha ea' ha' hx hf
  have hb : (𝓝[wn a O] realPt x).NeBot := by
    have h2 : (𝓝[half] realPt x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_cl x)
    exact h2.mono (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hf))
  refine ⟨p, (N7_3Fin.closed_cases hp).resolve_left (hph hT'), ht, ?_⟩
  rintro x' rfl
  have hb' : (𝓝[wn a' O] realPt x').NeBot := (ch_maps S' ht).neBot
  have hx' : a'.f (realPt x') ∈ J := e ▸ hx
  have hf' := S'.full hJ ea' hb' hx' (untouched S' ea' (e ▸ hT'))
  obtain ⟨r, -, -, -, hr⟩ := lim_ex S' S hJ ea' ha' ea ha hx' hf'
  have := back_eq S' ea hb ht hr
  exact ⟨e, hb, hb', this ▸ hr⟩

/-- Near a point with a half neighbourhood in `O`: the same holds, and the mates are near its mate. -/
theorem mates (hJ : IsOpen J) (ea : Extended a.f half a.region) {x : ℝ} {q : Sph} (hx : a.f (realPt x) ∈ J) (hf : wn a O ∈ 𝓝[half] realPt x)
    (ht : Tendsto (ch a a') (𝓝[wn a O] realPt x) (𝓝 q)) {V : Set Sph} (hV : V ∈ 𝓝 q) :
    ∀ᶠ x₁ in 𝓝 x, wn a O ∈ 𝓝[half] realPt x₁ ∧ a.f (realPt x₁) ∈ J ∧ ∀ p, Tendsto (ch a a') (𝓝[wn a O] realPt x₁) (𝓝 p) → p ∈ V := by
  obtain ⟨V', ⟨hV', hc⟩, hs⟩ := (closed_nhds_basis q).mem_iff.1 hV
  obtain ⟨N, hN, hxN, hNs⟩ := mem_nhdsWithin.1 hf
  obtain ⟨N', hN', hxN', hNs'⟩ := mem_nhdsWithin.1 (ht hV')
  have h1 : ∀ᶠ x₁ in 𝓝 x, a.f (realPt x₁) ∈ J := by
    have h2 : Continuous fun v : ℝ => a.f (realPt v) := ea.2.comp_continuous rp_emb.continuous real_cl
    exact h2.continuousAt.eventually (hJ.mem_nhds hx)
  filter_upwards [rp_emb.continuous.continuousAt.eventually (hN.mem_nhds hxN), rp_emb.continuous.continuousAt.eventually (hN'.mem_nhds hxN'), h1] with x₁ h2 h3 h4
  have hf₁ : wn a O ∈ 𝓝[half] realPt x₁ := mem_nhdsWithin.2 ⟨N, hN, h2, hNs⟩
  refine ⟨hf₁, h4, fun p hp => hs ?_⟩
  have hb : (𝓝[wn a O] realPt x₁).NeBot := by
    have h2 : (𝓝[half] realPt x₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_cl x₁)
    exact h2.mono (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hf₁))
  refine hc.mem_of_tendsto hp ?_
  exact mem_nhdsWithin.2 ⟨N', hN', h3, hNs'⟩

theorem real_nhds {x : ℝ} {A : Set ℝ} (hA : A ∈ 𝓝 x) : ∃ V ∈ 𝓝 (realPt x), pole ∉ V ∧ ∀ x₁, realPt x₁ ∈ V → x₁ ∈ A := by
  rw [rp_emb.nhds_eq_comap, mem_comap] at hA
  obtain ⟨V, hV, hs⟩ := hA
  exact ⟨V \ {pole}, inter_mem hV (isClosed_singleton.isOpen_compl.mem_nhds fun h => OnePoint.coe_ne_infty _ h), fun h => h.2 rfl, fun x₁ h => hs h.1⟩

/-- **An old point can be moved** to a free old point near it which is no mark. -/
theorem shift (L : Lk k g far U a b T ψ G M) (L' : Lk k g far' U' a' b' T' ψ' G' M') (S : See J a T O) (S' : See J a' T' O) (hJ : IsOpen J)
    (hm : ∀ p ∈ closure O, p ∈ T ↔ p ∈ T') {v v' x x' : ℝ} (h : Old ψ v x) (h' : Old ψ' v' x') (hx : a.f (realPt x) ∈ J) (hf : wn a O ∈ 𝓝[half] realPt x)
    (ht : Tendsto (ch a a') (𝓝[wn a O] realPt x) (𝓝 (realPt x'))) {A A' : Set ℝ} (hA : A ∈ 𝓝 v) (hA' : A' ∈ 𝓝 v') :
    ∃ v₁ ∈ A, ∃ v₁' ∈ A', ∃ x₁ x₁' : ℝ, Old ψ v₁ x₁ ∧ Old ψ' v₁' x₁' ∧ x₁ ∉ a.w.marks ∧ x₁' ∉ a'.w.marks ∧ a.f (realPt x₁) ∈ J ∧ a'.f (realPt x₁') ∈ J ∧
      (𝓝[wn a O] realPt x₁).NeBot ∧ (𝓝[wn a' O] realPt x₁').NeBot ∧ Tendsto (ch a a') (𝓝[wn a O] realPt x₁) (𝓝 (realPt x₁')) ∧
      Tendsto (ch a' a) (𝓝[wn a' O] realPt x₁') (𝓝 (realPt x₁)) := by
  have hb : (𝓝[wn a O] realPt x).NeBot := by
    have h2 : (𝓝[half] realPt x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_cl x)
    exact h2.mono (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hf))
  obtain ⟨V, hV, hVp, hVr⟩ := real_nhds ((L'.near h' hA').and (marks_far a'.w x'))
  have h1 := (L.near h hA).and ((marks_far a.w x).and (mates hJ L.ea hx hf ht hV))
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨x₁, hx₁, hT⟩ := L.thin x (x + ε) (by linarith)
  obtain ⟨⟨v₁, hv₁, o₁⟩, mk, hf₁, hJ₁, hl⟩ := h1 x₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx₁.1, hx₁.2])
  have hb₁ : (𝓝[wn a O] realPt x₁).NeBot := by
    have h2 : (𝓝[half] realPt x₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (real_cl x₁)
    exact h2.mono (le_inf nhdsWithin_le_nhds (le_principal_iff.2 hf₁))
  have hcl : a.f (realPt x₁) ∈ closure O := by
    have h1 := (L.ea.2 _ (real_cl x₁)).mono (s := wn a O) (inter_subset_left.trans subset_closure)
    exact closure_mono (by rintro _ ⟨q, hq, rfl⟩; exact hq.2) (h1.mem_closure_image (mem_closure_iff_nhdsWithin_neBot.2 hb₁))
  have hT' : a.f (realPt x₁) ∉ T' := fun h => hT ((hm _ hcl).2 h)
  obtain ⟨p, hp, ht₁, hp'⟩ := pair S S' hJ L.ea L.ha L'.ea L'.ha hJ₁ hT' hf₁
  have hpV := hl p ht₁
  obtain ⟨x₁', rfl⟩ := hp.resolve_left fun e => hVp (e ▸ hpV)
  obtain ⟨e, -, hb₁', ht₁'⟩ := hp' x₁' rfl
  obtain ⟨⟨v₁', hv₁', o₁'⟩, mk'⟩ := hVr x₁' hpV
  refine ⟨v₁, hv₁, v₁', hv₁', x₁, x₁', o₁, o₁', mk hx₁.1.ne', mk' ?_, hJ₁, e ▸ hJ₁, hb₁, hb₁', ht₁, ht₁'⟩
  rintro rfl
  have := back_eq S' L.ea hb ht ht₁'
  exact hx₁.1.ne' (rp_inj this)

/-- **The heights at corresponding points of the new lines.** -/
theorem rimH (L : Lk k g far U a b T ψ G M) (L' : Lk k g far' U' a' b' T' ψ' G' M') (S : See J a T O) (S' : See J a' T' O) (hJ : IsOpen J)
    (hU : O ∩ U = O ∩ U') (hs : Seen g J O) (hm : ∀ p ∈ closure O, p ∈ T ↔ p ∈ T') (R : RimH k J O a a') : RimH k J (O ∩ U) b b' := by
  intro v v' hn hv ht hvm hvm'
  rcases both L L' S S' hU hs hn ht with ⟨⟨h1, h2⟩, y, hy, e, e'⟩ | ⟨-, x, x', h, h'⟩
  · -- a point of the end
    have W := L.gate (h1.trans S.sub)
    have W' := L'.gate (h1.trans S'.sub)
    have hp : (⟨0, rl y⟩ : ℂ) ∈ long := ⟨by norm_num, by rcases rl_or y with h | h <;> rw [h] <;> norm_num⟩
    obtain ⟨x, -, ex⟩ := W.gr _ hp (rl_or y)
    obtain ⟨x', -, ex'⟩ := W'.gr _ hp (rl_or y)
    obtain ⟨h3, h4⟩ := W.hgt y hy v e hvm x ex
    obtain ⟨h5, h6⟩ := W'.hgt y hy v' e' hvm' x' ex'
    obtain ⟨h7, h8⟩ := rail_go L L' S S' h1 hp (by norm_num)
    rw [ex] at h7 h8; rw [ex'] at h8
    rw [h4, h6]
    refine R x x' h7 ?_ h8 h3 h5
    rw [← ex, show a.f (G ⟨0, rl y⟩) = g ⟨0, rl y⟩ from W.gp hp]
    exact h2 ⟨_, hp, rfl⟩
  · have hb := old_bot L h hn
    have hx : a.f (realPt x) ∈ J := by rw [L.img h]; exact hv
    have hgo := old_go L L' S' hU h h' ht
    have hN := N42_1Fin.heights_near k _ hvm
    have hN' := N42_1Fin.heights_near k _ hvm'
    have mo : ∀ {w : Word} {z : ℝ}, z ∉ w.marks → ∀ᶠ z' in 𝓝 z, z' ∉ w.marks := fun {w z} hz => (N4_5J.marks_fin w).isClosed.isOpen_compl.mem_nhds hz
    by_cases m : x ∈ a.w.marks
    · have hf := S.full hJ L.ea hb hx (L.mrk v x h hvm m)
      obtain ⟨v₁, hv₁, v₁', hv₁', x₁, x₁', o, o', m1, m1', j, -, n, -, t, -⟩ := shift L L' S S' hJ hm h h' hx hf hgo (hN.and (mo hvm)) (hN'.and (mo hvm'))
      rw [← hv₁.1, ← hv₁'.1, L.heq _ _ o hv₁.2 m1, L'.heq _ _ o' hv₁'.2 m1']
      exact R _ _ n j t m1 m1'
    by_cases m' : x' ∈ a'.w.marks
    · have hb' : (𝓝[wn a' O] realPt x').NeBot := (ch_maps S' hgo).neBot
      have hx' : a'.f (realPt x') ∈ J := by rw [img_eq S' L.ea L'.ea (real_cl x) (real_cl x') hb hgo]; exact hx
      have hf' := S'.full hJ L'.ea hb' hx' (L'.mrk v' x' h' hvm' m')
      have hgo' : Tendsto (ch a' a) (𝓝[wn a' O] realPt x') (𝓝 (realPt x)) := by
        obtain ⟨p, -, -, -, hp⟩ := lim_ex S' S hJ L'.ea L'.ha L.ea L.ha hx' hf'
        exact back_eq S' L.ea hb hgo hp ▸ hp
      obtain ⟨v₁', hv₁', v₁, hv₁, x₁', x₁, o', o, m1', m1, -, j, -, n, -, t⟩ :=
        shift L' L S' S hJ (fun p hp => (hm p hp).symm) h' h hx' hf' hgo' (hN'.and (mo hvm')) (hN.and (mo hvm))
      rw [← hv₁.1, ← hv₁'.1, L.heq _ _ o hv₁.2 m1, L'.heq _ _ o' hv₁'.2 m1']
      exact R _ _ n j t m1 m1'
    rw [L.heq _ _ h hvm m, L'.heq _ _ h' hvm' m']
    exact R _ _ hb hx hgo m m'

end IGBlueprint.Lib.N11_4Sqh
