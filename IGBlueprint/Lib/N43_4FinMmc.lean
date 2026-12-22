import IGBlueprint.Lib.N43_4FinMmb

/-!
# Node 43.4: a ray which ends at an accumulating contact of the second arc

`arm_wrong`: after a wrong landing of the positive colour, a ray of either colour which ends at an accumulating contact of the two arcs has
met them. On the fibres of the first ray this is `frame_miss` in the slit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_3Fin
open IGBlueprint.Lib.N43_2Fin (R25.Repaired25_6)
open IGBlueprint.Lib.N43_1Fin (given_all)

local notation "𝕀" => unitInterval

variable {K : ℝ} {w : Word} {z v : ℂ}

theorem first_sub_two {a : ArmInput} (hA : Arc a) (hS : Second a ∅) : a.first.trace ⊆ (two a).trace := by
  have hst : a.first.start ≠ a.first.finish := fun e => absurd (hA.simple ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ e) zero_ne_one
  have hen : (a.slit.tail a).start ≠ (a.slit.tail a).finish := fun e => by
    rw [hS.start, hS.finish, hA.finish] at e
    have e' : (a.x : ℂ) = _ := OnePoint.coe_injective e
    have := hA.pos
    rw [Complex.ofReal_inj.1 e'] at this
    exact lt_asymm this hS.shore
  obtain ⟨p, -, q1, q2, -⟩ := join_second hS.start.symm hst hen hS.simple
  rw [← q2]; exact image_mono (Icc_subset_Icc_right q1.le)

/-- What the frame gives for one field, for the ray from the seed `u` in the slit. -/
structure Frm (k θ : ℝ) (b₀ b : Steps) (l : ArmSlit) (v u : ℂ) (g : HField) : Prop where
  cov : ∀ h : HField, g = coordField hWin (localCoord l.chart) (tau l) (chi k) h → Phys k θ b₀ v h →
    (∀ t ∈ N43_2Fin.Lv k θ b₀ v h, pt (N43_2Fin.Xr k θ b₀ v h t) ∈ l.chart '' half) → ∀ t ∈ N43_2Fin.Lv k θ b₀ v h, ∃ s : ℂ,
      (s = u ∨ ∃ r ∈ N43_2Fin.Lv k θ b u g, s = N43_2Fin.Xr k θ b u g r) ∧ l.chart (pt s) = pt (N43_2Fin.Xr k θ b₀ v h t)
  one : One k θ b u g
  fine : N28_2Fin.Fine (around hWin u) (halfRay k θ b u g)
  pre : ∀ n, (Ray.geometry hWin u (halfRay k θ b u g) n).Prefix (halfPath k θ b u g)
  gen : (boundarySample k pang b g).generated
  miss : ∀ t₀ T : ℝ≥0, 0 < t₀ → t₀ < T → (T : ℝ≥0∞) < (boundarySample k pang b g).life → ∀ c : ℝ,
      (boundarySample k pang b g).η t₀ = c → (∀ r < t₀, ∃ r' ∈ Ioo r t₀, ((boundarySample k pang b g).η r').im = 0) →
      (halfPath k θ b u g).finish = realPt c →
      (pt '' ((boundarySample k pang b g).η '' Icc 0 T) ∩ (halfPath k θ b u g).trace ∩ half).Nonempty

theorem ae_frm (R : R25.Repaired25_6) (hK : 8 ≤ K) (hw : w.twoEnded K) (hv : v ∈ H) (θ : ℝ) {h : HField} {l : ArmSlit}
    (hA : Arc (inp K w z h)) (hl : l.valid (inp K w z h)) (hs : (l.steps (inp K w z h)).valid) (hr : (l.word (inp K w z h)).ready)
    (hnv : pt v ∉ (inp K w z h).first.trace) :
    ∃ u ∈ H, l.chart (pt u) = pt v ∧ ∀ᵐ g ∂(low l (inp K w z h)).law, Frm (dual K) θ (w.unsigned K) (low l (inp K w z h)) l v u g := by
  have hk := dual_flowing hK
  have hlow := low_valid hs
  have hsub : l.chart '' half ⊆ half := by rw [chart_half hl]; exact diff_subset
  obtain ⟨u, hu, huv, d1⟩ := chart_covers (θ := θ) (b₀ := w.unsigned K) (v := v) hk.1 hlow (chart_uni hA hl) hsub (chart_lift hA hl)
    (by rw [chart_half hl]; exact ⟨⟨v, hv, rfl⟩, hnv⟩)
  have ew : (low l (inp K w z h)).word (dual K) 0 pang = l.word (inp K w z h) := low_word hs
  have hrd : ((low l (inp K w z h)).word (dual K) 0 pang).ready := by rw [ew]; exact hr
  have hcr : ∀ s : Side, ∀ x ∈ s.ray, crit (dual K) < ((low l (inp K w z h)).word (dual K) 0 pang).cum s |x| := fun s x _ => by
    rw [ew]; exact slit_crit (a := inp K w z h) hK hw hA hl hs s x
  have d2 := N43_1Fin.ae_sample hk.1 hlow hrd (Q := fun p => p.1.generated) (by
    have h1 := (N40_1Fin.ae_reg hk.1 hrd).mono fun p hp => hp.1.gen
    rw [← N15_6.coupled_fst hk.1.1 hrd.1] at h1
    exact ae_of_ae_map measurable_fst.aemeasurable h1)
  refine ⟨u, hu, huv, ?_⟩
  filter_upwards [d1, d2, ae_one (θ := θ) hk.1 hk.2 hlow hu, N43_2Fin.ae_fine_half (θ := θ) hk.1 hlow hu,
    ae_rep (θ := θ) hk.1 (by linarith [hk.2]) hlow hu, frame_miss R hk.1 hk.2 hlow hrd hcr hu θ] with g g1 g2 g3 g4 g5 g6
  exact ⟨g1, g3, g4, g5.2, g2, g6⟩

/-- **For one field** of a fibre. -/
theorem mtc_of {θ : ℝ} {x : HField} {l : ArmSlit} {b : Steps} {u : ℂ} (hA : Arc (inp K w z x)) (hS : Second (inp K w z x) ∅)
    (e : (inp K w z x).slit = l) (hb : low l (inp K w z x) = b)
    (F : Frm (dual K) θ (w.unsigned K) b l v u (shift (l.actual (inp K w z x)) (-(pang * chi (dual K))))) (hu : u ∈ H)
    (huv : l.chart (pt u) = pt v) (hB : Both K w z v θ x) {E : Finset ℝ} {t : ℝ≥0}
    (hR : Reaches ((inp K w z x).slit.stage (inp K w z x)) ((inp K w z x).slit.M (inp K w z x).slit.other) (inp K w z x).slit.q E t)
    (hne : (halfPath (dual K) θ (w.unsigned K) v x).finish = (inp K w z x).first.finish →
      ¬ Disjoint (inp K w z x).first.openTrace (halfPath (dual K) θ (w.unsigned K) v x).trace) :
    Mtc v (two (inp K w z x)) (halfPath (dual K) θ (w.unsigned K) v x) := by
  intro hAcc
  set R := halfPath (dual K) θ (w.unsigned K) v x with hRdef
  -- a common point in the half-plane is enough
  have fin : ∀ p ∈ half, p ∈ (two (inp K w z x)).trace → p ∈ R.trace → pt v ∈ (two (inp K w z x)).trace ∨
      ¬ Disjoint R.openTrace (two (inp K w z x)).trace := fun p h1 h2 h3 => by
    rcases hB.two.split h3 h1 with rfl | h4
    · exact .inl h2
    · exact .inr fun h5 => Set.disjoint_left.1 h5 h4 h2
  have hsub := first_sub_two hA hS
  by_cases hd : Disjoint (inp K w z x).first.trace (R.trace ∩ half)
  swap
  · obtain ⟨p, h1, h2, h3⟩ := Set.not_disjoint_iff.1 hd
    exact fin p h3 (hsub h1) h2
  have hff : R.finish ≠ (inp K w z x).first.finish := fun e' => by
    obtain ⟨p, ⟨t, ht, e2⟩, h2⟩ := Set.not_disjoint_iff.1 (hne e')
    have h3 : p ∈ half := hA.inside ⟨t, ht, e2⟩
    exact Set.disjoint_left.1 hd ⟨t, ⟨ht.1.le, ht.2.le⟩, e2⟩ ⟨h2, h3⟩
  have hl : l.valid (inp K w z x) := by rw [← e]; exact hS.valid
  have hst : (inp K w z x).slit.stage (inp K w z x) = boundarySample (dual K) pang b (shift (l.actual (inp K w z x)) (-(pang * chi (dual K)))) := by
    rw [stage_eq hS.steps, e, hb]; rfl
  obtain ⟨t₀, T, h1, h2, h3, c, y, h4, h5, h6, h7, h8, h9, h10⟩ := slit_contact hA hS.valid (by rw [hst]; exact F.gen) hS hR hB.two.rep.end_mem hAcc hff
  rw [hst] at h3 h4 h9 h10
  rw [e] at h5 h10
  obtain ⟨w1, w2⟩ := slit_whole hA hl hB.two hB.phys.1 hB.pre hu huv
    (fun hin => F.cov x (field_eq (a := inp K w z x) hA hl) hB.phys hin) F.one F.fine F.pre hd
  have w3 := chart_real_inj hA hl F.one.rep.end_mem h7 h8 h5 (w1.trans h6)
  obtain ⟨_, ⟨⟨_, ⟨s, hs, rfl⟩, rfl⟩, h11⟩, h12⟩ := F.miss t₀ T h1 h2 h3 c h4 h9 w3
  have h13 : l.chart (pt ((boundarySample (dual K) pang b (shift (l.actual (inp K w z x)) (-(pang * chi (dual K))))).η s)) ∈ half := by
    have := mem_image_of_mem l.chart h12
    rw [chart_half hl] at this; exact this.1
  refine fin _ h13 (h10 s hs ?_) (w2 ⟨_, h11, rfl⟩)
  obtain ⟨p, hp, e'⟩ := h12
  rw [← OnePoint.coe_injective e']; exact hp

/-- **On the event of a wrong landing.** -/
theorem wr_mtc (R : R25.Repaired25_6) (hR : RestartStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (hv : v ∈ H) (hne : z ≠ v)
    (c : Side) : ∀ᵐ h ∂wr K w z, Mtc v (two (inp K w z h)) ((inp K w v h).initial c) := by
  have hE := null_wrong hK w hz
  have hprob : IsProbabilityMeasure (w.unsigned K).law := N43_2Fin.isProb_law (dual_flowing hK).1 (steps_valid K w)
  have hfin : IsFiniteMeasure (wr K w z) := by unfold wr; infer_instance
  have hB : ∀ᵐ h ∂wr K w z, Both K w z v c.θ h := ae_restrict_of_ae (ae_both hK hz hv hne c.θ)
  have hre := ae_reach R hR hK hw hz ∅
  have hsec : ∀ᵐ h ∂wr K w z, Second (inp K w z h) ∅ := (ae_restrict_iff'₀ hE).2 (positiveStep R hR K w z ∅ hK hw hz)
  obtain ⟨Q, hQ, hF⟩ := slit_fibres R hR hK hw hz
  refine ae_back hQ ?_ ?_
  · have hm : AEMeasurable (fun h => (two (inp K w z h), (inp K w v h).initial c)) (wr K w z) :=
      (aem_two R hR hK hw hz).prodMk ((aem_initial (w := w) hK hv c).mono_measure Measure.restrict_le_self)
    exact hm.nullMeasurableSet_preimage (measurableSet_mtc v)
  filter_upwards [hF, given_all hQ hB, given_all hQ hre, given_all hQ hsec, given_all hQ (wr_pair R hR hK hw hz hv hne c)]
    with s a1 a2 a3 a4 a5
  obtain ⟨h, l, c1, c2⟩ := a1 _ a2
  obtain ⟨u, hu, huv, d1⟩ := ae_frm R hK hw hv c.θ c2.arc c2.valid c2.steps c2.ready c1.off
  rw [← c2.law.2] at d1
  filter_upwards [ae_of_ae_map c2.law.1 d1, c2.all, a2, a3, a4, a5] with x g x1 x2 ⟨_, t, S, x3⟩ x4 x5
  exact mtc_of (b := low l (inp K w z h)) x1.1 x4 x1.2.2 rfl g hu huv x2 x3 x5

/-! ### The claim for two curves -/

/-- At an accumulating contact which is the end of `R`, not at an end of `T`, the two curves have met. -/
def MeetArm (T R : Curve) : Prop := R.finish ≠ T.finish → R.finish ≠ realPt 0 → R.finish ≠ pole →
  ∀ t ∈ 𝕀, T.run t = R.finish → ¬ Lands T t → (T.trace ∩ R.trace ∩ half).Nonempty

theorem Mtc.meet {T R : Curve} (h : Mtc v T R) (hv : v ∈ H) (hs : R.start = pt v) (hR : R.openTrace ⊆ half) (hT : T.Simple) : MeetArm T R := by
  intro h1 h2 h3 t ht e hL
  have hA : Acc T R := by
    refine ⟨⟨t, ht, e⟩, h1, h2, h3, fun r hr hn => ?_⟩
    rw [N15_1.trace_part _ le_rfl hr.1 hr.2] at hn
    have hrt : (r : ℝ) < t := not_le.1 fun h4 => hn ⟨t, ⟨ht.1, h4⟩, e⟩
    have h5 : ¬ T.run '' Ioo (r : ℝ) t ⊆ half := fun h6 => hL ⟨r, ⟨hr.1, hrt⟩, h6⟩
    obtain ⟨_, ⟨σ, hσ, rfl⟩, h7⟩ := not_subset.1 h5
    obtain ⟨p, p1, p2⟩ := exists_rat_btwn hσ.1
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn hσ.2
    have q3 : (q : ℝ) < 1 := q2.trans_le ht.2
    refine ⟨p, q, ⟨p1, p2.trans q1, q3⟩, ?_, fun h8 => h7 (h8 ⟨σ, ⟨p2.le, q1.le⟩, rfl⟩)⟩
    rw [N15_1.trace_part _ le_rfl (by linarith [hr.1]) q3.le]
    rintro ⟨τ, hτ, e'⟩
    have := hT ⟨hτ.1, hτ.2.trans q3.le⟩ ht (e'.trans e.symm)
    linarith [hτ.2]
  rcases h hA with h4 | h4
  · exact ⟨_, ⟨h4, ⟨0, ⟨le_rfl, zero_le_one⟩, hs⟩⟩, v, hv, rfl⟩
  · obtain ⟨p, ⟨s, hs', rfl⟩, h6⟩ := Set.not_disjoint_iff.1 h4
    exact ⟨_, ⟨h6, ⟨s, ⟨hs'.1.le, hs'.2.le⟩, rfl⟩⟩, hR ⟨s, hs', rfl⟩⟩

/-- The claim in the frame of a word. -/
def MeetT (K : ℝ) (w : Word) (u u' : ℂ) (g : HField) : Prop :=
  Wrong (inp K w u g) → ∀ c : Side, MeetArm (two (inp K w u g)) ((inp K w u' g).initial c)

/-- **After a wrong landing of the positive colour.** -/
theorem ae_meetT (R : R25.Repaired25_6) (hR : RestartStep) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H) (hv : v ∈ H) (hne : z ≠ v) :
    ∀ᵐ h ∂(w.unsigned K).law, MeetT K w z v h := by
  have hk := dual_flowing hK
  have hE := null_wrong hK w hz
  have key : ∀ c : Side, ∀ᵐ h ∂(w.unsigned K).law, Wrong (inp K w z h) → MeetArm (two (inp K w z h)) ((inp K w v h).initial c) := fun c => by
    filter_upwards [(ae_restrict_iff'₀ hE).1 (wr_mtc R hR hK hw hz hv hne c), positiveStep R hR K w z ∅ hK hw hz,
      ae_one (θ := c.θ) hk.1 hk.2 (steps_valid K w) hv] with h h1 h2 h3 hW
    exact (h1 hW).meet hv h3.start h3.inside (h2 hW).simple
  filter_upwards [key .left, key .right] with h h1 h2 hW c
  cases c
  · exact h1 hW
  · exact h2 hW

end IGBlueprint.Lib.N43_4Fin
