import IGBlueprint.Lib.N7_4FinBF

/-!
# Node 7.4: the state of two lines after one more cut

`At.cut`: when the first line runs further, the state moves on by the chart of the new piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N6_4Fin (Al img)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N7_3Fin (sign_opp sign_ne sign_sq realPt_mem realPt_zero realPt_inj aff_realPt)

variable {k : ℝ} {s : Side} {w : Word} {σ α : Curve} {w' : Word} {e' : ℝ} {f : SphereMap} {C : ℝ}

/-! ### One more cut -/

/-- The chart moves real points by at most `C`. -/
theorem At.near_real (h : At k s w σ α w' e' f C) {u x : ℝ} (hx : f (realPt u) = realPt x) : |x - u| ≤ C := by
  have h1 : Tendsto (fun z : ℂ => ‖localCoord f z - z‖) (𝓝[H] (u : ℂ)) (𝓝 ‖(x : ℂ) - u‖) := by
    have h2 : Tendsto pt (𝓝[H] (u : ℂ)) (𝓝[closure half] (realPt u)) :=
      tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto (u : ℂ)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz => subset_closure ⟨z, hz, rfl⟩⟩
    have h3 := (h.pre.cont _ (realPt_mem u)).tendsto.comp h2
    rw [hx] at h3
    have h4 : Tendsto (localCoord f) (𝓝[H] (u : ℂ)) (𝓝 (x : ℂ)) :=
      (N4_5.continuousAt_value (OnePoint.coe_ne_infty (x : ℂ))).tendsto.comp h3
    exact (h4.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
  have : (𝓝[H] (u : ℂ)).NeBot := N6_6.neBot_real u
  have h5 := le_of_tendsto h1 (eventually_nhdsWithin_of_forall fun z hz => h.near z hz)
  rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h5

theorem neg_side {τ : Side} {x y : ℝ} (hx : 0 < τ.sign * x) (hy : 0 < τ.sign * y) (h : s.sign * y < 0) :
    s.sign * x < 0 := by
  cases τ <;> cases s <;> simp only [Side.sign] at * <;> linarith

/-- Right of the image of `e` the chart shows the ray itself. -/
theorem Slt.off_beyond {a : Stage} {T : ℝ≥0} (ha : Slt s w a T) {e y : ℝ} (he : 0 ≤ s.sign * e)
    (hy : s.sign * mE s e a T < s.sign * y) : a.zipChart T (realPt y) ∉ (a.segment T).trace := by
  obtain ⟨z, -, h1, h2⟩ := ha.drv.surj he hy
  obtain ⟨h3, h4⟩ := ha.hit z h1
  rw [h2] at h3
  rwa [h3]

theorem pre_pre {f g : SphereMap} (hf : N7_3Fin.Pre f) (hg : N7_3Fin.Pre g)
    (hm : MapsTo g (closure half) (closure half)) : N7_3Fin.Pre (f ∘ g) where
  cont := hf.cont.comp hg.cont hm
  inj := hf.inj.comp hg.inj hg.up
  inf := by rw [Function.comp_apply, hg.inf, hf.inf]
  up := hf.up.comp hg.up
  diff := by
    refine (hf.diff.comp hg.diff hg.mapsH).congr fun z hz => ?_
    show value (f (g (pt z))) = value (f (pt (localCoord g z)))
    rw [hg.pt_eq hz]

/-- A curve in the plane is bounded. -/
theorem trace_bdd {c : Curve} (hc : pole ∉ c.trace) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, B < |x| → realPt x ∉ c.trace := by
  have hcob : comap pt (𝓝 pole) = Bornology.cobounded ℂ := by
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]
    exact OnePoint.comap_coe_nhds_infty
  have h1 : ∀ᶠ z in Bornology.cobounded ℂ, pt z ∉ c.trace := by
    rw [← hcob]
    exact preimage_mem_comap ((N9_8.isClosed_trace c).isOpen_compl.mem_nhds hc)
  obtain ⟨B, -, hB⟩ := hasBasis_cobounded_norm.eventually_iff.1 h1
  refine ⟨max B 0, le_max_right _ _, fun x hx => hB ?_⟩
  show B ≤ ‖(x : ℂ)‖
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (le_max_left _ _).trans hx.le

/-- Points beyond the piece are visible, on both sides. -/
theorem Slt.al_beyond {d : Side} {a : Stage} {T : ℝ≥0} (h : Slt d w a T) (τ : Side) {y : ℝ} (hy : 0 < y)
    (h1 : ∀ x : ℝ, y ≤ x → realPt (τ.sign * x) ∉ (a.segment T).trace) :
    Al a.toDrive.realDriver T (τ.sign * y) := by
  obtain ⟨b, hb, hbW, -, -, hbs, -⟩ := h.reg.exists_fine h.pos (le_refl (T : ℝ≥0∞))
  have h2 := N10_7Fin.alive_beyond hb.good (t := T) τ hy (fun u hu x hx e => h1 x hx (by
    rw [← N42_1Fin.segment_stopped, ← hbs]
    exact (N10_7Fin.mem_seg hb.good.1).2 ⟨u, hu, congrArg pt e⟩))
  have h3 : b.toDrive.realDriver = (RootData.stopped a T).toDrive.realDriver := by
    show (fun r : ℝ => b.W r.toNNReal) = fun r : ℝ => (RootData.stopped a T).W r.toNNReal
    rw [hbW]
  rw [h3] at h2
  exact (al_congr (stop_drive a T) _).1 h2

/-- **The first line runs further.** -/
theorem At.cut (hk : 0 < k) (h : At k s w σ α w' e' f C) {a : Stage} {T : ℝ≥0} (ha : Slt s w' a T)
    (htip : (a.segment T).finish ∈ half) {ε : ℝ} (hε : ∀ r ≤ T, |a.W r| ≤ ε) :
    At k s w (σ.join ((a.segment T).map f)) α (mW k w' a T) (mE s e' a T) (f ∘ a.zipChart T)
      (C + (24 * ε + 8 * √T)) := by
  obtain ⟨g1, g2, g3, g4⟩ := N4_6PostPhys.zipChart_geom ha.gst.1 ha.gst.2.1 ha.gst.2.2 ha.pos ha.lt
  have hG := ha.geo
  have hP := ha.chart
  have hsub := hG.sub
  obtain ⟨m1, -, m3⟩ := N7_3Fin.map_facts hsub h.pre.cont
  have hj : σ.finish = ((a.segment T).map f).start := by rw [m1, hG.start]; exact h.tipM.1.symm
  have ht : ∀ {p}, p ∈ (σ.join ((a.segment T).map f)).trace ↔ p ∈ σ.trace ∨ p ∈ f '' (a.segment T).trace :=
    fun {p} => by rw [N7_3Fin.trace_join hj, m3]; exact Iff.rfl
  have hfin : (σ.join ((a.segment T).map f)).finish = f (a.segment T).finish := by
    rw [N42_1Fin.finish_join hj]; exact (N7_3Fin.map_facts hsub h.pre.cont).2.1
  -- a point off the lines comes from outside the new piece
  have hback : ∀ {p}, p ∈ closure half → f p ∉ σ.trace → f p ∉ α.trace → p ∉ (a.segment T).trace →
      f p ∉ (σ.join ((a.segment T).map f)).trace := fun {p} hp h1 h2 h3 h4 => by
    rcases ht.1 h4 with h5 | ⟨c, hc, e⟩
    · exact h1 h5
    · exact h3 (h.seen _ hp _ (hsub hc) e.symm h1 h2 ▸ hc)
  have hnew : ∀ {p}, p ∈ (a.segment T).trace → f p ∈ (σ.join ((a.segment T).map f)).trace := fun hp =>
    ht.2 (Or.inr ⟨_, hp, rfl⟩)
  have hold : ∀ {p}, p ∉ (σ.join ((a.segment T).map f)).trace → p ∉ σ.trace := fun h1 h2 => h1 (ht.2 (Or.inl h2))
  have hinH : ∀ p ∈ half, a.zipChart T p ∈ half ∧ a.zipChart T p ∉ (a.segment T).trace := fun p hp => hG.up hp
  have h0q : pt 0 ∈ (a.segment T).trace := by rw [← hG.start]; exact N7_3Fin.start_mem _
  have hz0 : a.zipChart T (pt 0) ∈ (a.segment T).trace := by rw [hG.tip]; exact N7_3Fin.finish_mem _
  have hreal : ∀ y : ℝ, a.zipChart T (realPt y) ∉ (a.segment T).trace → ∃ (τ : Side) (z : ℝ),
      0 < τ.sign * y ∧ 0 < τ.sign * z ∧ a.zipChart T (realPt y) = realPt z ∧
        Al a.toDrive.realDriver T z ∧ img a.toDrive.realDriver T z = y := fun y hy => by
    have hy0 : y ≠ 0 := fun e => hy (by rw [e, realPt_zero]; exact hz0)
    rcases ray_or_opp hy0 s with h1 | h1
    · rcases ha.cases h1 with h2 | ⟨z, h2, h3, h4, h5, -⟩
      · exact absurd h2 hy
      · exact ⟨s, z, h1, h2, h3, h4, h5⟩
    · rcases ha.cases h1 with h2 | ⟨z, h2, h3, h4, h5, -⟩
      · exact absurd h2 hy
      · exact ⟨s.opp, z, h1, h2, h3, h4, h5⟩
  have hseen : ∀ p ∈ closure half, a.zipChart T p ∉ (a.segment T).trace →
      p ∈ N42_1Fin.Seen (a.zipChart T) (a.segment T) := fun p hp h1 => by
    rcases N7_3Fin.closed_cases hp with h2 | h2 | ⟨y, rfl⟩
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · obtain ⟨τ, z, h2, -⟩ := hreal y h1
      exact Or.inr (Or.inr (Or.inr ⟨τ, y, h2, rfl, h1⟩))
  have hbd : ∀ p ∈ closure half, p ∉ half → a.zipChart T p ∉ (a.segment T).trace → a.zipChart T p ∉ half := by
    intro p hp hn h1 h2
    rcases N7_3Fin.closed_cases hp with h3 | h3 | ⟨y, rfl⟩
    · exact hn h3
    · rw [h3, hG.inf] at h2; exact N42_1Fin.pole_not_half h2
    · obtain ⟨τ, z, -, -, h4, -⟩ := hreal y h1
      rw [h4] at h2
      exact N7_3Fin.realPt_not_half z h2
  have hE := ha.mE_pos h.pos
  have hq := N10_7Fin.zp_stage ha.gst ha.pos ha.lt
  have hord : (a.reword w' T).ordered := by
    obtain ⟨W, -, -, -, -, -, -, h1⟩ := ha.reg.alive ha.pos (le_refl (T : ℝ≥0∞))
    rw [N42_1Fin.reword_stopped] at h1
    exact h1 ha.ord
  refine ⟨pre_pre h.pre hP g2, fun p hp => ?_, fun p hp hn hh => ?_, fun p hp p' hp' e h1 h2 => ?_,
    fun z hz => ?_, ?_, ⟨?_, fun h1 p hp e => ?_⟩, ⟨?_, fun h1 p hp e => ?_⟩, hE.le, fun _ => hE,
    (can_facts hk hord).2.2.2, fun q => ?_, fun y z h1 h2 h3 => ?_, fun y h1 h2 => ?_, fun y h1 h2 => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hinH p hp
    obtain ⟨h3, h4⟩ := h.off _ h1
    exact ⟨hback (subset_closure h1) h3 h4 h2, h4⟩
  · by_cases h1 : a.zipChart T p ∈ (a.segment T).trace
    · exact Or.inl (hnew h1)
    · rcases h.edge _ (g2 hp) (hbd p hp hn h1) hh with h2 | h2
      · exact Or.inl (ht.2 (Or.inl h2))
      · exact Or.inr h2
  · have h3 := h.seen _ (g2 hp) _ (g2 hp') e (hold h1) h2
    have h4 : a.zipChart T p ∉ (a.segment T).trace := fun h5 => h1 (hnew h5)
    exact hG.inj_seen (hseen p hp h4) (hseen p' hp' (h3 ▸ h4)) h3
  · have e1 : localCoord (f ∘ a.zipChart T) z = localCoord f (a.unzip T z) := by
      show value (f (a.zipChart T (pt z))) = _
      rw [g3 z hz]; rfl
    have hz' : a.unzip T z ∈ H := by
      obtain ⟨y, hy, e⟩ := (hinH (pt z) ⟨z, hz, rfl⟩).1
      rw [g3 z hz] at e
      exact OnePoint.coe_injective e ▸ hy
    have e2 : localCoord f (a.unzip T z) - z = (localCoord f (a.unzip T z) - a.unzip T z) + (a.unzip T z - z) := by
      ring
    rw [e1, e2]
    exact (norm_add_le _ _).trans (add_le_add (h.near _ hz')
      (N5_4.norm_unzip_sub_le ha.gst.2.1 ha.gst.2.2 hε hz))
  · obtain ⟨X, hX⟩ := h.far
    obtain ⟨B, hB0, hB⟩ := trace_bdd hG.fin
    refine ⟨max X (B + C), fun τ x hx => ?_⟩
    obtain ⟨u, h1, h2, h3⟩ := hX τ x ((le_max_left _ _).trans_lt hx)
    have h4 := h.near_real h1
    have h5 : B < τ.sign * u := by
      have h6 : τ.sign * x - τ.sign * u ≤ |x - u| := by
        rw [← mul_sub]
        refine (le_abs_self _).trans (le_of_eq ?_)
        rw [abs_mul]; cases τ <;> simp [Side.sign]
      linarith [(le_max_right X (B + C)).trans_lt hx]
    have h7 : ∀ x' : ℝ, τ.sign * u ≤ x' → realPt (τ.sign * x') ∉ (a.segment T).trace := fun x' hx' => by
      refine hB _ ?_
      have : |τ.sign * x'| = |x'| := by rw [abs_mul]; cases τ <;> simp [Side.sign]
      rw [this]
      exact (h5.trans_le hx').trans_le (le_abs_self _)
    have h8 := ha.al_beyond τ (hB0.trans_lt h5) h7
    rw [← mul_assoc, sign_sq, one_mul] at h8
    have h9 := (ha.hit u h8)
    refine ⟨img a.toDrive.realDriver T u, by rw [Function.comp_apply, h9.1, h1], ?_, h3⟩
    rw [← h1]
    exact hback (realPt_mem u) (h1 ▸ h2) (h1 ▸ h3) h9.2
  · rw [hfin, Function.comp_apply, hG.tip]
  · rw [hfin] at e
    obtain ⟨h2, h3⟩ := h.off _ htip
    have h4 := h.seen _ (subset_closure htip) _ (g2 hp) e.symm h2 h3
    have h5 : (a.segment T).finish = pt (a.η T) := by rw [← hG.tip]; exact hq.2.1
    refine hq.2.2.2.2.2 (fun r hr e => hr.ne (ha.pre.inj ((ENNReal.coe_lt_coe.2 hr).trans ha.lt) ha.lt e)) ?_ p hp
      (h4.symm.trans h5)
    rw [h5] at htip
    obtain ⟨y, hy, e⟩ := htip
    exact OnePoint.coe_injective e ▸ hy
  · rw [Function.comp_apply, ha.val h.pos]; exact h.tipY.1
  · have he0 := h.sep (Or.inr h1)
    have h2 := h.tipY.2 h1 _ (g2 hp) e
    have h3 : realPt e' ∉ (a.segment T).trace := fun h4 => disjoint_left.1 ha.off h4 ⟨e', he0, rfl⟩
    rcases N7_3Fin.closed_cases hp with h4 | h4 | ⟨y, rfl⟩
    · have := (hinH p h4).1
      rw [h2] at this; exact absurd this (N7_3Fin.realPt_not_half e')
    · rw [h4, hG.inf] at h2; exact absurd h2.symm (N42_1Fin.realPt_ne_pole e')
    · obtain ⟨τ, z, -, -, h5, -, h6⟩ := hreal y (by rw [h2]; exact h3)
      have h7 : e' = z := realPt_inj (h2.symm.trans h5)
      rw [mE, ha.drv.loc_self he0 (ha.al he0), h7, h6]
  · intro K hK hc
    have h1 : (a.zipChart T '' K).Subsingleton := h.fib q _ (by
      rintro _ ⟨p, hp, rfl⟩; exact ⟨g2 (hK hp).1, (hK hp).2⟩) (hc.image _ (hP.cont.mono fun p hp => (hK hp).1))
    intro p hp p' hp'
    exact hq.1.fib (a.zipChart T p) K (fun x hx => ⟨(hK hx).1, h1 ⟨x, hx, rfl⟩ ⟨p, hp, rfl⟩⟩) hc hp hp'
  · rw [← h1] at h2 h3
    have h4 : a.zipChart T (realPt y) ∉ (a.segment T).trace := fun h5 => h2 (hnew h5)
    obtain ⟨τ, x, h5, h6, h7, -, h8⟩ := hreal y h4
    rw [Function.comp_apply, h7] at h1 h2 h3
    obtain ⟨c1, c2⟩ := h.vis x z h1 (h1 ▸ hold h2) (h1 ▸ h3)
    refine ⟨fun h9 => ?_, fun h9 => ?_⟩
    · have h10 : 0 < s.sign * x := h.pos.trans_lt (c1 h9)
      have h11 := ha.ord_iff h10 (fun e : e' = x => (c1 h9).ne (by rw [e]))
      rw [h8] at h11
      refine lt_of_le_of_ne (h11.2 (c1 h9)) fun e => ?_
      have h12 : mE s e' a T = y := mul_left_cancel₀ (sign_ne s) e
      have h13 : realPt e' = realPt x := (ha.val h.pos).symm.trans (by rw [h12]; exact h7)
      exact (c1 h9).ne (by rw [realPt_inj h13])
    · exact neg_side h5 h6 (c2 h9)
  · by_contra h3
    have h4 := not_le.1 h3
    have h5 : 0 < s.sign * y := hE.trans h4
    rcases ha.cases h5 with h6 | ⟨x, h6, h7, h8, h9, h10⟩
    · exact absurd h6 (ha.off_beyond h.pos h4)
    · rw [Function.comp_apply, h7] at h1 h2
      have h11 : f (realPt x) ∈ σ.trace := by
        by_contra h12
        exact hback (realPt_mem x) h12 h2 h10 h1
      have hne : e' ≠ x := fun e => by
        subst e
        refine h4.ne ?_
        rcases h.pos.lt_or_eq with h12 | h12
        · rw [mE, ha.drv.loc_self h12 h8, h9]
        · rw [← h12] at h6; exact absurd h6 (lt_irrefl _)
      have h12 := (ha.ord_iff h6 hne).1 (by rw [h9]; exact h4.le)
      exact absurd (h.onM x h11 h2) (not_le.2 h12)
  · by_contra h3
    have h4 := not_le.1 h3
    have h5 : 0 < s.opp.sign * y := by rw [sign_opp, neg_mul]; linarith
    rcases ha.cases h5 with h6 | ⟨x, h6, h7, h8, h9, h10⟩
    · exact h2 (hnew h6)
    · rw [Function.comp_apply, h7] at h1 h2
      have h11 := h.onY x h1 (hold h2)
      rw [sign_opp, neg_mul] at h6
      linarith
  · obtain ⟨S, hS, h1⟩ := h.hts
    obtain ⟨S₁, hS₁, h2⟩ := ha.hts k
    refine ⟨S₁ ∪ {0} ∪ {mE s e' a T} ∪ img a.toDrive.realDriver T '' S,
      ((hS₁.union (finite_singleton _)).union (finite_singleton _)).union (hS.image _), fun y hy => ?_⟩
    simp only [mem_union, not_or, mem_singleton_iff] at hy
    obtain ⟨⟨⟨y1, y2⟩, y3⟩, y4⟩ := hy
    rw [mW, (can_facts hk hord).2.2.1]
    have hpair : ∀ τ : Side, τ = s ∨ τ = s.opp := fun τ => by cases τ <;> cases s <;> simp [Side.opp]
    have hτ : ∃ τ : Side, 0 < τ.sign * y := (ray_or_opp y2 s).elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    obtain ⟨τ, hτ⟩ := hτ
    obtain ⟨b1, b2⟩ := h2 y y1 τ hτ
    have hneg : ∀ {x : ℝ}, 0 < s.opp.sign * x → s.sign * x < 0 := fun {x} h => by
      rw [sign_opp] at h; linarith [neg_mul s.sign x]
    rw [Function.comp_apply]
    rcases ha.cases hτ with h3 | ⟨z, h3, h4, h5, h6, h7⟩
    · refine ⟨fun h4 => absurd (hnew h3) h4, fun _ _ => ?_, fun _ h4 => absurd (hnew h3) h4⟩
      rw [b1 h3]
      rcases hpair τ with rfl | rfl
      · rw [ite_eq_right (not_lt.2 hτ.le)]
      · rw [ite_eq_left (hneg hτ), sign_opp, neg_mul]
    · have hzS : z ∉ S := fun h8 => y4 ⟨z, h8, h6⟩
      obtain ⟨c1, c2, c3⟩ := h1 z hzS
      have hs : s.sign * y < 0 ↔ s.sign * z < 0 := by
        rcases hpair τ with rfl | rfl
        · exact ⟨fun h => absurd h (not_lt.2 hτ.le), fun h => absurd h (not_lt.2 h3.le)⟩
        · exact ⟨fun _ => hneg h3, fun _ => hneg hτ⟩
      rw [b2 z h3 h6 h5, h4]
      refine ⟨fun h8 h9 x e => c1 (hold h8) h9 x e, fun h8 h9 => ?_, fun h8 h9 => ?_⟩
      · have h10 : f (realPt z) ∈ σ.trace := by
          by_contra h11
          exact hback (realPt_mem z) h11 h9 h7 h8
        rw [c2 h10 h9]
        by_cases h12 : s.sign * z < 0
        · rw [ite_eq_left h12, ite_eq_left (hs.2 h12)]
        · rw [ite_eq_right h12, ite_eq_right fun h => h12 (hs.1 h)]
      · rw [c3 h8 (hold h9)]
        have h10 : s.sign * z < s.sign * e' ↔ s.sign * y < s.sign * mE s e' a T := by
          rcases hpair τ with rfl | rfl
          · have hne : e' ≠ z := fun e => y3 (by
              rw [mE, ha.drv.loc_self (e ▸ h3) (e ▸ h5), e, h6])
            have h11 := ha.ord_iff h3 hne
            rw [h6] at h11
            constructor
            · intro h12
              by_contra h13
              exact lt_asymm h12 (h11.1 (not_lt.1 h13))
            · intro h12
              by_contra h13
              rcases (not_lt.1 h13).lt_or_eq with h14 | h14
              · exact absurd (h11.2 h14) (not_le.2 h12)
              · exact hne (mul_left_cancel₀ (sign_ne _) h14)
          · exact ⟨fun _ => (hneg hτ).trans hE, fun _ => (hneg h3).trans_le h.pos⟩
        by_cases h12 : s.sign * z < s.sign * e'
        · rw [ite_eq_left h12, ite_eq_left (h10.1 h12)]
        · rw [ite_eq_right h12, ite_eq_right fun h => h12 (h10.2 h)]

end IGBlueprint.Lib.N7_4Fin
