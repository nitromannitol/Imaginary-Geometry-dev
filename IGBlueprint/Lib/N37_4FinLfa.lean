import IGBlueprint.Lib.N37_4FinTrs
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst

/-!
# Node 37.4: the last face near the banks

`Lfa U a T₀ s₀ t₀`: after the time `T₀` the ray is simple, and the last contact is `s₀, t₀`. `bdp`: the boundary point of a position.
`Lfa.near`: near a boundary point the chart of a time takes values in the last face.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N29_6Fin
  IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N25_6Fin
open QuantumZipper (H)
open IGBlueprint.Lib.N29_7Fin (Fine Psi Vis Psi_tip Psi_period inv_exp exp_Psi vis_val vis_of_pos inv_tip exp_mem_cl exp_mem_D ext_inv Psi_diff ofReal_clH convex_H tendsto_cexp)

variable {e e' : PlaneRay} {T T' T₀ s₀ t₀ p : ℝ} {Y Y' : ℝ → ℝ} {U : Window} {a : Ray} {z₀ : ℂ}

/-- The chart of the exterior. -/
def epsi (e : PlaneRay) (T : ℝ) (z : ℂ) : ℂ := Complex.exp (Psi e T z)

theorem epsi_ext (hg : e.generated) (s : ℝ) {y : ℂ} (hy : y ∈ H) : epsi e s y ∈ e.exterior s := by
  obtain ⟨w, -, hw⟩ := vis_val hg (vis_of_pos hg s hy)
  show pt (Complex.exp (Psi e s y)) ∈ e.domain s
  rw [exp_Psi hg (vis_of_pos hg s hy) hw, ← hw]
  exact (ext_inv hg s).1.2.2.1.mapsTo (mem_image_of_mem _ (exp_mem_D hy))

theorem epsi_diff (hg : e.generated) (s : ℝ) : DifferentiableOn ℂ (epsi e s) H := (Psi_diff hg s).cexp

theorem H_im : H ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => le_of_lt (show 0 < z.im from hz)

/-- The boundary values of the chart. -/
theorem epsi_lim (hg : e.generated) (T θ : ℝ) {w : ℂ} (hw : e.inv T (cpt θ) = pt w) : Tendsto (epsi e T) (𝓝[H] (θ : ℂ)) (𝓝 w) := by
  have h1 := (N24_5Ray.atTip_of_generated hg T).1.1.2
  have h2 : ContinuousOn (fun q : ℂ => e.inv T (pt q)) (closure D) :=
    h1.comp OnePoint.continuous_coe.continuousOn fun q hq => image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hq)
  have h3 : Tendsto (fun z : ℂ => e.inv T (pt (Complex.exp (Complex.I * z)))) (𝓝[H] (θ : ℂ)) (𝓝 (e.inv T (pt (Complex.exp (Complex.I * θ))))) :=
    (h2 _ (exp_mem_cl (by simp))).tendsto.comp ((tendsto_cexp (y := (θ : ℂ))).mono_left (nhdsWithin_mono _ H_im))
  rw [cexp_cpt, hw] at h3
  refine OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 (h3.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz using inv_exp hg (vis_of_pos hg T hz)

/-- The boundary point of a position. -/
def bdp (U : Window) (a : Ray) (s₀ t₀ p : ℝ) : ℂ :=
  if p = 0 then (if s₀ = 0 then 0 else posAt U a (lt s₀)) else if 0 < p then posAt U a (ck s₀ p) else posAt U a (ck t₀ (-p))

/-- **The last face**: after `T₀` the ray is simple, and the last contact is `s₀, t₀`. -/
structure Lfa (U : Window) (a : Ray) (T₀ s₀ t₀ : ℝ) (z₀ : ℂ) : Prop where
  r : Rays U a
  z : z₀ ∈ Out U a
  s0 : 0 ≤ s₀
  t0 : 0 ≤ t₀
  fresh : ∀ t ∈ Alive U a, T₀ < t → ∀ u < t, posAt U a u ≠ posAt U a t
  lst : ∀ T ∈ Alive U a, T₀ < T → ∀ e, Mate U a T e → Lst e T s₀ t₀

namespace Lfa
variable (F : Lfa U a T₀ s₀ t₀ z₀)
include F

theorem freshE (m : Mate U a T' e) (hT : T₀ < T) (hT' : T ≤ T') : ∀ u < T, e.η u ≠ e.η T := fun u hu h =>
  F.fresh T (N28_2Fin.low_alive m.live hT') hT u hu (by rw [m.eta F.r.fine (hu.le.trans hT'), m.eta F.r.fine hT']; exact h)

theorem lstE (m : Mate U a T e) (m' : Mate U a T' e') (hT : T₀ < T) (hT' : T ≤ T') : Lst e' T s₀ t₀ := by
  have L := F.lst T m.live hT e m
  have h1 : ∀ s ∈ Ioo (0 : ℝ) 1, lt s ≤ T → lineArc e.tipLog s = lineArc e'.tipLog s ∧
      lineArc (deck 1 ∘ e.tipLog) s = lineArc (deck 1 ∘ e'.tipLog) s := fun s hs h => m.arc_eq m' hT' hs.1.le hs.2 h
  refine ⟨L.s0, L.t0, L.st, L.tt, ?_, fun s hs t ht h2 h3 h4 => L.max s hs t ht h2 h3 (by rw [(h1 s hs h2).1, (h1 t ht h3).2]; exact h4)⟩
  have h2 := L.hit
  rcases L.s0.1.eq_or_lt with h0 | h0
  · have h5 := (L.zero_iff m.ln).1 h0.symm
    rw [h5, ← h0]; simp only [lineArc_zero]
  · have h5 : 0 < t₀ := L.t0.1.lt_of_ne fun h => h0.ne' ((L.zero_iff m.ln).2 h.symm)
    rw [← (h1 s₀ ⟨h0, L.s0.2⟩ (L.st h0)).1, ← (h1 t₀ ⟨h5, L.t0.2⟩ (L.tt h5)).2]; exact h2

theorem cht (m : Mate U a T e) (hT : T₀ < T) : ∃ Y, Cht e T s₀ t₀ Y :=
  exists_cht m.ln (F.freshE m hT le_rfl) (F.lst T m.live hT e m)

theorem val (m : Mate U a T e) (C : Cht e T s₀ t₀ Y) (hp : p ∈ pst s₀ t₀ T) : e.inv T (cpt (Y p)) = pt (bdp U a s₀ t₀ p) := by
  unfold bdp
  rcases lt_trichotomy p 0 with h0 | rfl | h0
  · rw [ite_eq_right h0.ne, ite_eq_right h0.not_gt, C.val_lft m.ln ⟨hp.1, h0⟩, m.eta F.r.fine]
    exact ((ck_lt_iff (by linarith)).2 (by linarith [hp.1])).le
  · rw [ite_eq_left rfl]
    split_ifs with h1
    · exact C.f0 h1
    · have h4 := C.k1
      unfold ik at h4; rw [ite_eq_right h1] at h4
      rw [C.val_zero m.ln (F.s0.lt_of_ne (Ne.symm h1)), m.eta F.r.fine (by linarith)]
  · rw [ite_eq_right h0.ne', ite_eq_left h0, C.val_rgt m.ln ⟨h0, hp.2⟩, m.eta F.r.fine]
    exact ((ck_lt_iff h0).2 hp.2).le

theorem lim (m : Mate U a T e) (C : Cht e T s₀ t₀ Y) (hp : p ∈ pst s₀ t₀ T) :
    Tendsto (epsi e T) (𝓝[H] (Y p : ℂ)) (𝓝 (bdp U a s₀ t₀ p)) := epsi_lim m.ln.fine.gen T (Y p) (F.val m C hp)

omit F in
/-- A boundary point is the seed or a point of the ray before the time `T`. -/
theorem bdp_cases (m : Mate U a T e) (C : Cht e T s₀ t₀ Y) (hp : p ∈ pst s₀ t₀ T) :
    (p = 0 ∧ s₀ = 0 ∧ bdp U a s₀ t₀ p = 0) ∨ ∃ u ∈ Alive U a, u < T ∧ bdp U a s₀ t₀ p = posAt U a u := by
  have hA : ∀ {u}, u < T → u ∈ Alive U a := fun h => N28_2Fin.low_alive m.live h.le
  unfold bdp
  rcases lt_trichotomy p 0 with h0 | rfl | h0
  · have h1 := (ck_lt_iff (s := t₀) (show 0 < -p by linarith)).2 (show -p < ik t₀ T by linarith [hp.1])
    rw [ite_eq_right h0.ne, ite_eq_right h0.not_gt]; exact Or.inr ⟨_, hA h1, h1, rfl⟩
  · rw [ite_eq_left rfl]
    split_ifs with h1
    · exact Or.inl ⟨rfl, h1, rfl⟩
    · have h4 := C.k1
      unfold ik at h4; rw [ite_eq_right h1] at h4
      exact Or.inr ⟨_, hA (sub_pos.1 h4), sub_pos.1 h4, rfl⟩
  · have h1 := (ck_lt_iff (s := s₀) h0).2 hp.2
    rw [ite_eq_right h0.ne', ite_eq_left h0]; exact Or.inr ⟨_, hA h1, h1, rfl⟩

theorem bdp_off (m : Mate U a T e) (hT : T₀ < T) (C : Cht e T s₀ t₀ Y) (hp : p ∈ pst s₀ t₀ T) :
    bdp U a s₀ t₀ p ∉ (points U)ᶜ ∪ posAt U a '' {t | t ∈ Alive U a ∧ T ≤ t} := by
  rcases bdp_cases m C hp with ⟨-, -, h⟩ | ⟨u, hu, huT, h⟩
  · rw [h]
    rintro (h1 | ⟨t, ⟨ht, -⟩, h1⟩)
    · exact h1 F.r.zero
    · exact F.r.fine.ne_zero ht h1
  · rw [h]
    rintro (h1 | ⟨t, ⟨ht, htT⟩, h1⟩)
    · exact h1 (F.r.fine.walks.pos_mem hu)
    · exact F.fresh t ht (hT.trans_le htT) u (huT.trans_le htT) h1.symm

/-- The charts of two times near one position. -/
theorem trans (m : Mate U a T e) (m' : Mate U a T' e') (hT : T₀ < T) (hT' : T ≤ T') (C : Cht e T s₀ t₀ Y) (C' : Cht e' T' s₀ t₀ Y')
    (hp : p ∈ pst s₀ t₀ T) (hp0 : p ≠ 0) : Tendsto (tau e' T T') (𝓝[H] (Y' p : ℂ)) (𝓝[H] (Y p : ℂ)) ∧
      ∀ z ∈ H, epsi e T (tau e' T T' z) = epsi e' T' z := by
  have hg' := m'.ln.fine.gen
  have L' := F.lstE m m' hT hT'
  obtain ⟨Y₁, C₁⟩ := exists_cht m'.ln (F.freshE m' hT hT') L'
  have hF : ∀ t ≤ T, e.tipLog t = e'.tipLog t := fun t ht => by rw [← m.pos t ht, m'.pos t (ht.trans hT')]
  have hi : e.inv T = e'.inv T := by
    have h1 : e.trace T = e'.trace T := by
      show insert 0 _ = insert 0 _
      congr 1
      exact image_congr fun t ht => by rw [← m.ln.fine.exp, ← m'.ln.fine.exp, hF t ht]
    show exteriorInverse _ _ = exteriorInverse _ _
    rw [h1]
  have h1 := C₁.step C' m'.ln hT' hp hp0
  rw [C.same C₁ m.ln m'.ln (F.lst T m.live hT e m) hi hF hp hp0] at h1
  obtain ⟨h2, h3⟩ := tau_spec hg' T T'
  refine ⟨?_, fun z hz => ?_⟩
  · rw [← h1]
    exact tendsto_nhdsWithin_iff.2 ⟨((h2 _ (by simp)).tendsto).mono_left (nhdsWithin_mono _ H_im),
      by filter_upwards [self_mem_nhdsWithin] with z hz using h3 hz⟩
  · have hP : Psi e T = Psi e' T := by funext y; unfold Psi; rw [hi]
    unfold epsi; rw [hP]; exact tau_psi hg' hT' hz

omit F in
theorem neBot_real (x : ℝ) : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (ofReal_clH x)

/-- If the chart meets all later exteriors near a boundary point, then it takes values in the last face there. -/
theorem absorb (m : Mate U a T e) (hT : T₀ < T) (C : Cht e T s₀ t₀ Y) (hp : p ∈ pst s₀ t₀ T)
    (hm : ∀ T' ∈ Alive U a, T < T' → ∃ᶠ z in 𝓝[H] (Y p : ℂ), epsi e T z ∈ (Ray.atClock U a T').exterior T') :
    ∀ᶠ z in 𝓝[H] (Y p : ℂ), epsi e T z ∈ Out U a := by
  have hO := (F.r.closed_tail T).isOpen_compl.mem_nhds (F.bdp_off m hT C hp)
  have h1 := (F.lim m C hp).eventually hO
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set B := H ∩ ball (Y p : ℂ) δ with hB
  have hBn : B ∈ 𝓝[H] (Y p : ℂ) := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ))
  have hBO : ∀ z ∈ B, epsi e T z ∈ points U ∧ ∀ t ∈ Alive U a, T ≤ t → epsi e T z ≠ posAt U a t := fun z hz => by
    have h3 : epsi e T z ∈ ((points U)ᶜ ∪ posAt U a '' {t | t ∈ Alive U a ∧ T ≤ t})ᶜ := h2 ⟨hz.2, hz.1⟩
    rw [compl_union, compl_compl] at h3
    exact ⟨h3.1, fun t ht htT h => h3.2 ⟨t, ⟨ht, htT⟩, h.symm⟩⟩
  have hG : IsPreconnected (epsi e T '' B) :=
    (convex_H.inter (convex_ball _ _)).isPreconnected.image _ ((epsi_diff m.ln.fine.gen T).continuousOn.mono inter_subset_left)
  filter_upwards [hBn] with z hz
  refine ⟨(hBO z hz).1, fun s hs => ?_⟩
  have hs : s ∈ Alive U a := hs
  rcases le_or_gt s T with hsT | hsT
  · rw [F.r.clock_ext m hsT]
    exact ext_absorb (ext_conn m.ln T) (disjoint_left.2 fun y hy hyt => ext_sub e T hy (trace_mono e hsT hyt))
      ⟨z₀, F.r.out_iff m F.z le_rfl, F.r.out_iff m F.z hsT⟩ (epsi_ext m.ln.fine.gen T hz.1)
  · obtain ⟨e', m'⟩ := F.r.mate s hs
    have h3 : (epsi e T '' B ∩ e'.exterior s).Nonempty := by
      obtain ⟨w, hw1, hw2⟩ := ((hm s hs hsT).and_eventually hBn).exists
      rw [F.r.clock_ext m' le_rfl] at hw1
      exact ⟨_, mem_image_of_mem _ hw2, hw1⟩
    rw [F.r.clock_ext m' le_rfl]
    refine ext_absorb hG (disjoint_left.2 ?_) h3 (mem_image_of_mem _ hz)
    rintro _ ⟨y, hy, rfl⟩ hyt
    have h4 := ext_sub e T (epsi_ext m.ln.fine.gen T hy.1)
    rw [m'.trace F.r.fine] at hyt
    rcases hyt with h5 | ⟨u, hu, h5⟩
    · exact h4 (by rw [h5]; exact Or.inl rfl)
    · rcases le_total u T with h6 | h6
      · exact h4 (by rw [m.trace F.r.fine, ← h5]; exact Or.inr ⟨u, h6, rfl⟩)
      · exact (hBO y hy).2 u (N28_2Fin.low_alive hs hu) h6 h5.symm

/-- **Near a boundary point the chart takes values in the last face.** -/
theorem near (m : Mate U a T e) (hT : T₀ < T) (C : Cht e T s₀ t₀ Y) (hp : p ∈ pst s₀ t₀ T) :
    ∀ᶠ z in 𝓝[H] (Y p : ℂ), epsi e T z ∈ Out U a := by
  have key : ∀ q ∈ pst s₀ t₀ T, q ≠ 0 → ∀ᶠ z in 𝓝[H] (Y q : ℂ), epsi e T z ∈ Out U a := fun q hq hq0 => by
    refine F.absorb m hT C hq fun T' hT' hTT' => ?_
    obtain ⟨e', m'⟩ := F.r.mate T' hT'
    obtain ⟨Y', C'⟩ := F.cht m' (hT.trans hTT')
    obtain ⟨h1, h2⟩ := F.trans m m' hT hTT'.le C C' hq hq0
    have := neBot_real (Y' q)
    refine h1.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [h2 z hz, F.r.clock_ext m' le_rfl]; exact epsi_ext m'.ln.fine.gen T' hz
  rcases eq_or_ne p 0 with rfl | hp0
  · refine F.absorb m hT C hp fun T' hT' hTT' => ?_
    have h1 : ∃ᶠ z in 𝓝[H] (Y 0 : ℂ), epsi e T z ∈ Out U a := by
      refine frequently_iff.2 fun {N} hN => ?_
      obtain ⟨O, hO, hOH⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
      have h2 : ∀ᶠ q in 𝓝[≠] (0 : ℝ), ((Y q : ℝ) : ℂ) ∈ interior O := by
        have h3 : ContinuousAt (fun q => ((Y q : ℝ) : ℂ)) 0 := Complex.continuous_ofReal.continuousAt.comp (C.cont.continuousAt (isOpen_Ioo.mem_nhds hp))
        exact mem_nhdsWithin_of_mem_nhds (h3 (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hO)))
      obtain ⟨q, ⟨hq1, hq2⟩, hq3⟩ := ((h2.and (mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hp))).and self_mem_nhdsWithin).exists
      have := neBot_real (Y q)
      obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := (((key q hq2 hq3).and self_mem_nhdsWithin).and
        (mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hq1))).exists
      exact ⟨z, hOH ⟨interior_subset hz3, hz2⟩, hz1⟩
    exact h1.mono fun z hz => hz.2 T' hT'
  · exact key p hp hp0

end Lfa
end IGBlueprint.Lib.N37_4Fin
