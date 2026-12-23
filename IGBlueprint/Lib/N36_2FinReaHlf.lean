import IGBlueprint.Lib.N36_2FinReaPl
import IGBlueprint.Lib.N36_2FinReaNear
import IGBlueprint.Lib.N43_1FinWin
import IGBlueprint.Lib.N43_1FinCut

/-!
# Node 36.2, step `RealizeStep`: the field of the half-plane

`to_half`: a property of the field on a window which is almost sure for the plane field, and invariant under the period, is almost sure for
the field of the half-plane. `near_half`: the code from a fixed point is represented by the code from a point of a dense list, for both
colors at once. `launch_half`: the code is an initial piece of the curve of a travel disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N32_1Fin (rays)

variable {k : ℝ}

instance side_finite : Finite Side :=
  Finite.of_injective (fun e : Side => (e.select true false : Bool)) fun a b h => by cases a <;> cases b <;> simp_all [Side.select]

/-- The angle of a color. -/
def ang (e : Side) : ℝ := e.select (π/2) (-π/2)

/-- **From the plane to the half-plane.** -/
theorem to_half (hk : flowing k) {m : ℂ → ℝ} (hm : Harmonic (points hWin) m) {V : Window} (hV : insideCompactly V hWin)
    (hne : (points V).Nonempty) {Q : Set (Fld V)} (hQ : MeasurableSet Q)
    (hc : ∀ h h', fieldCongr (sd k).r h h' → (h ∈ Q ↔ h' ∈ Q)) (h : ∀ᵐ g ∂plaw (sd k), restrictField V g ∈ Q) :
    ∀ᵐ g ∂gffLaw hWin m, restrictField V g ∈ Q := by
  have hV' : V ≤ hWin := subset_closure.trans hV.2
  have h1 : ∀ᵐ g ∂plaw (sd k), N29_8Prop.pfp (sd k) V g ∈ Q :=
    h.mono fun g hg => (hc _ _ (N29_8Prop.pfp_rel (good hk) hne g)).1 hg
  have h2 := (ae_map_iff (N29_8Prop.measurable_pfp (good hk) hne le_top).aemeasurable hQ).2 h1
  have h3 := (N29_8Prop.pfp_ac (good hk) half_greenian.1 hm hV hne).ae_le h2
  exact (ae_of_ae_map (N29_8Prop.measurable_pfp (good hk) hne hV').aemeasurable h3).mono fun g hg =>
    (hc _ _ (N29_8Prop.pfp_rel (good hk) hne g)).2 hg

/-- The code depends on the field up to the period only. -/
theorem codeO_congr {z : ℂ} {c : ℝ} {W O : Window} {h h' : Fld O} (H : fieldCongr (sd k).r h h') :
    codeO (sd k) z c W O h = codeO (sd k) z c W O h' := by
  unfold codeO
  rw [N29_12Fin.fc_move (fun v hv => mem_around.1 hv) H]

theorem restrict_two {U V O : Window} (h1 : O ≤ V) (h2 : V ≤ U) (g : Fld U) : restrictField O (restrictField V g) = restrictField O g :=
  N28_2Fin.restrict_restrict h1 h2 g

/-- **In the plane.** -/
theorem near_plane (hk : flowing k) {x : ℂ} {q : ℕ → ℂ} {w₁ w₂ : Window × Window} (p1 : Pair univ w₁) (p2 : Pair univ w₂)
    (hx : x ∈ points w₁.1) (hq : points w₁.1 ⊆ closure (range q)) (hww : w₁.1 ≤ w₂.1) : ∀ᵐ g ∂plaw (sd k),
      ∃ n, q n ∈ points w₁.1 ∧ ∀ e : Side, RepW (pt '' points w₁.1)
        (codeO (sd k) x (ang e * (sd k).σ) w₁.1 w₁.2 (restrictField w₁.2 g))
        (codeO (sd k) (q n) (ang e * (sd k).σ) w₂.1 w₂.2 (restrictField w₂.2 g)) := by
  obtain ⟨F, hF⟩ := exists_version hk
  set S : Set ℂ := insert x (range q) ∪ dyadicSeeds ⊤ with hS
  have hSc : S.Countable := ((countable_range q).insert x).union N31_2Fin.dy_countable
  have hxS : x ∈ S := Or.inl (mem_insert _ _)
  have hqS : ∀ n, q n ∈ S := fun n => Or.inl (mem_insert_of_mem _ (mem_range_self n))
  have cpt : ∀ {w : Window × Window}, Pair univ w → IsCompact (closure (points w.1)) := fun h => h.ins.1
  have hA : ∀ (n : ℕ) (e : Side), ∀ᵐ g ∂plaw (sd k), q n ∈ points w₁.1 →
      codeO (sd k) (q n) (ang e * (sd k).σ) w₂.1 w₂.2 (restrictField w₂.2 g) = stp (ray F (ang e) (q n) g) w₂.1 (q n) := fun n e => by
    by_cases hn : q n ∈ points w₁.1
    · exact (ae_codeO hk hF p2 (hww hn)).mono fun g hg _ => hg
    · exact ae_of_all _ fun g h => absurd h hn
  filter_upwards [N32_2Fin.good_ae N32_2Fin.gapStep N32_2Fin.lineStep N32_2Fin.fillStep N32_2Fin.clockStep N32_2Fin.nullStep
      N32_2Fin.areaStep hk hF (S := S) subset_union_right hSc,
    (ae_ball_iff hSc).2 fun u _ => N31_7Fin.forkStep hk hF (π / 2) u, (ae_ball_iff hSc).2 fun u _ => N31_7Fin.forkStep hk hF (-π / 2) u,
    ae_all_iff.2 fun e => ae_codeO (θ := ang e) hk hF p1 hx, ae_all_iff.2 fun n => ae_all_iff.2 fun e => hA n e]
    with g ⟨W, c, T, Fu⟩ f1 f2 c1 c2
  have hn := near_pair W Fu subset_union_right f1 f2 hxS (w₁.1.isOpen.mem_nhds hx)
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 (hn.and (w₁.1.isOpen.mem_nhds hx))
  obtain ⟨b, hb⟩ : ((O ∩ points w₁.1) \ {x}).Nonempty := by
    have h1 : (𝓝[≠] x).NeBot := inferInstance
    have h2 : (O ∩ points w₁.1) \ {x} ∈ 𝓝[≠] x :=
      inter_mem (mem_nhdsWithin_of_mem_nhds ((hOo.inter w₁.1.isOpen).mem_nhds ⟨hxO, hx⟩)) self_mem_nhdsWithin
    exact h1.nonempty_of_mem h2
  obtain ⟨_, hb', n, rfl⟩ := mem_closure_iff.1 (hq hb.1.2) ((O ∩ points w₁.1) \ {x})
    ((hOo.inter w₁.1.isOpen).sdiff isClosed_singleton) hb
  have hJ := (hO _ hb'.1.1).1 (hqS n) hb'.2
  refine ⟨n, hb'.1.2, fun e => ?_⟩
  rw [c1 e, c2 n e hb'.1.2]
  cases e with
  | left => exact repW_rays (W.nL x hxS) (W.nL _ (hqS n)) hx hb'.1.2 (cpt p1) (cpt p2) hww hJ.1
  | right => exact repW_rays (W.nR x hxS) (W.nR _ (hqS n)) hx hb'.1.2 (cpt p1) (cpt p2) hww hJ.2

theorem inside_sup {O₁ O₂ U : Window} (h1 : insideCompactly O₁ U) (h2 : insideCompactly O₂ U) : insideCompactly (O₁ ⊔ O₂) U := by
  have h : closure (points (O₁ ⊔ O₂)) = closure (points O₁) ∪ closure (points O₂) := closure_union
  exact ⟨h ▸ h1.1.union h2.1, h ▸ union_subset h1.2 h2.2⟩

/-- **The code from `x` is represented by the code from a point of the list**, for both colors. -/
theorem near_half (hk : flowing k) {m : ℂ → ℝ} (hm : Harmonic (points hWin) m) {x : ℂ} {q : ℕ → ℂ} {w₁ w₂ : Window × Window}
    (p1 : Pair (points hWin) w₁) (p2 : Pair (points hWin) w₂) (hx : x ∈ points w₁.1) (hq : points w₁.1 ⊆ closure (range q)) (hww : w₁.1 ≤ w₂.1) :
    ∀ᵐ g ∂gffLaw hWin m, ∃ n, q n ∈ points w₁.1 ∧ ∀ e : Side, RepW (pt '' points w₁.1)
        (codeO (sd k) x (ang e * (sd k).σ) w₁.1 w₁.2 (restrictField w₁.2 g))
        (codeO (sd k) (q n) (ang e * (sd k).σ) w₂.1 w₂.2 (restrictField w₂.2 g)) := by
  have hF := exists_version hk
  have i1 := p1.inside subset_rfl
  have i2 := p2.inside subset_rfl
  have hV := inside_sup i1 i2
  set V := w₁.2 ⊔ w₂.2 with hVd
  have hV' : V ≤ hWin := subset_closure.trans hV.2
  have s1 : w₁.2 ≤ V := le_sup_left
  have s2 : w₂.2 ≤ V := le_sup_right
  let Q : Set (Fld V) := {h | ∃ n, q n ∈ points w₁.1 ∧ ∀ e : Side, RepW (pt '' points w₁.1)
        (codeO (sd k) x (ang e * (sd k).σ) w₁.1 w₁.2 (restrictField w₁.2 h))
        (codeO (sd k) (q n) (ang e * (sd k).σ) w₂.1 w₂.2 (restrictField w₂.2 h))}
  have hOp : IsOpen (pt '' points w₁.1) := OnePoint.isOpenEmbedding_coe.isOpenMap _ w₁.1.isOpen
  have hQ : MeasurableSet Q := by
    have e1 : Q = ⋃ n, {h | q n ∈ points w₁.1 ∧ ∀ e : Side, RepW (pt '' points w₁.1)
        (codeO (sd k) x (ang e * (sd k).σ) w₁.1 w₁.2 (restrictField w₁.2 h))
        (codeO (sd k) (q n) (ang e * (sd k).σ) w₂.1 w₂.2 (restrictField w₂.2 h))} := by ext h; simp only [Q, mem_ofPred_eq, mem_iUnion]
    rw [e1]
    refine MeasurableSet.iUnion fun n => ?_
    by_cases hn : q n ∈ points w₁.1
    · have e2 : {h : Fld V | q n ∈ points w₁.1 ∧ ∀ e : Side, RepW (pt '' points w₁.1)
          (codeO (sd k) x (ang e * (sd k).σ) w₁.1 w₁.2 (restrictField w₁.2 h))
          (codeO (sd k) (q n) (ang e * (sd k).σ) w₂.1 w₂.2 (restrictField w₂.2 h))} =
          ⋂ e : Side, {h | RepW (pt '' points w₁.1)
          (codeO (sd k) x (ang e * (sd k).σ) w₁.1 w₁.2 (restrictField w₁.2 h))
          (codeO (sd k) (q n) (ang e * (sd k).σ) w₂.1 w₂.2 (restrictField w₂.2 h))} := by
        ext h; simp only [hn, true_and, mem_ofPred_eq, mem_iInter]
      rw [e2]
      refine MeasurableSet.iInter fun e => ?_
      exact (((measurable_codeO (good hk) hF hx p1.ins _).comp (N25_2.measurable_restrictField s1)).prodMk
        ((measurable_codeO (good hk) hF (hww hn) p2.ins _).comp (N25_2.measurable_restrictField s2))) (measurableSet_repW hOp)
    · convert MeasurableSet.empty using 1
      ext h; simp [hn]
  have hc : ∀ h h' : Fld V, fieldCongr (sd k).r h h' → (h ∈ Q ↔ h' ∈ Q) := fun h h' H => by
    simp only [Q, mem_ofPred_eq, codeO_congr (N29_12Fin.fc_restrict s1 H), codeO_congr (N29_12Fin.fc_restrict s2 H)]
  have h1 : ∀ᵐ g ∂plaw (sd k), restrictField V g ∈ Q := by
    filter_upwards [near_plane hk (p1.mono (subset_univ _)) (p2.mono (subset_univ _)) hx hq hww] with g hg
    simp only [Q, mem_ofPred_eq, restrict_two s1 le_top, restrict_two s2 le_top]
    exact hg
  filter_upwards [to_half hk hm hV ⟨x, s1 (subset_closure.trans p1.ins.2 hx)⟩ hQ hc h1] with g hg
  simp only [Q, mem_ofPred_eq, restrict_two s1 hV', restrict_two s2 hV'] at hg
  exact hg

/-- **The curve of a travel disk is a code.** -/
theorem launch_code (hk : flowing k) {m : ℂ → ℝ} (hm : Harmonic (points hWin) m) {B : TravelDisk} (hB : B.allowed hWin) {x : ℂ}
    (hx : x ∈ points B.inside) (θ : ℝ) : Pair (points hWin) (B.inside, B.collar) ∧ ∀ᵐ g ∂gffLaw hWin m,
      B.launch k θ x g = codeO (sd k) x (θ * (sd k).σ) B.inside B.collar (restrictField B.collar g) := by
  have hF := exists_version hk
  obtain ⟨F, hF'⟩ := id hF
  obtain ⟨hr, -, -, hO⟩ := hB
  have b1 : ∀ {a b : ℝ}, 0 < a → a < b → insideCompactly (ballWin B.z a) (ballWin B.z b) := fun ha hab =>
    N28_2Fin.inside_disc hab
  have i1 : insideCompactly B.inside B.collar := b1 hr (by linarith)
  have hoh : B.outer ≤ hWin := fun v hv => (hO (subset_closure hv)).1
  have i2 : insideCompactly B.collar hWin := by
    have h := b1 (a := 2 * B.r) (b := 3 * B.r) (by linarith) (by linarith)
    exact ⟨h.1, h.2.trans hoh⟩
  have hch : B.collar ≤ hWin := subset_closure.trans i2.2
  have c1 : ∀ {a : ℝ}, 0 < a → IsConnected (points (ballWin B.z a)) := fun ha => (N28_2Fin.disc_facts ha).2.2
  refine ⟨⟨c1 hr, c1 (by linarith), i1, i2.1, i2.2⟩, ?_⟩
  -- the two functions of the field on the collar
  let G : Fld B.collar → Curve := fun h =>
    (B.graph k x (reduceField (sd k).r (moveField (around B.collar x) x (θ * (sd k).σ) h))).map (translate x)
  have hGm : Measurable G := by
    obtain ⟨hP, hW, hO⟩ := N29_12Fin.travel_windows (d := B) hr hx
    have hG : PlaneGraph (sd k) := (graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk).1
    have hs := (N29_12Fin.spc_graph hk hG B hP hW hO).1
    exact (N61_1.measurable_cmap (N5_2.continuous_translate x)).comp
      (hs.comp ((measurable_reduceField _).comp (N28_2Fin.measurable_moveField N28_2Fin.around_maps)))
  have e1 : ∀ᵐ g ∂gffLaw hWin m, restrictField B.collar g ∈
      {h | codeO (sd k) x (θ * (sd k).σ) B.inside B.collar h = G h} := by
    refine to_half hk hm i2 ⟨x, i1.2 (subset_closure hx)⟩ (measurableSet_eq_fun (measurable_codeO (good hk) hF hx i1 _) hGm)
      (fun h h' H => ?_) ?_
    · simp only [mem_ofPred_eq, codeO_congr H]
      have : G h = G h' := by
        show Curve.map _ _ = Curve.map _ _
        rw [N29_12Fin.fc_move (fun v hv => mem_around.1 hv) H]
      rw [this]
    · filter_upwards [ae_codeO (θ := θ) hk hF' (w := (B.inside, B.collar)) ⟨c1 hr, c1 (by linarith), i1, i2.1, subset_univ _⟩ hx,
        ae_launch (θ := θ) hk hF' B hr hx] with g h1 h2
      exact h1.trans h2.symm
  filter_upwards [e1] with g g1
  rw [show B.launch k θ x g = G (restrictField B.collar g) from ?_]
  · exact g1.symm
  · show Curve.map _ _ = Curve.map _ _
    rw [N29_11Fin.move_restrict (V := around B.collar x) hch le_rfl (fun v hv => hch (mem_around.1 hv)) (fun v hv => mem_around.1 hv)]
    rw [N28_2Fin.restrict_self]
    rfl

/-- **The code is an initial piece of the curve of a travel disk.** -/
theorem launch_half (hk : flowing k) {m : ℂ → ℝ} (hm : Harmonic (points hWin) m) {B : TravelDisk} (hB : B.allowed hWin) {x : ℂ}
    (hx : x ∈ points B.inside) {w : Window × Window} (p1 : Pair (points hWin) w) (hxw : x ∈ points w.1) (hw : w.1 ≤ B.inside) (θ : ℝ) :
    ∀ᵐ g ∂gffLaw hWin m, (codeO (sd k) x (θ * (sd k).σ) w.1 w.2 (restrictField w.2 g)).Prefix (B.launch k θ x g) ∧
      (B.launch k θ x g).trace ⊆ pt '' closure (points B.inside) := by
  have hF := exists_version hk
  obtain ⟨pB, e1⟩ := launch_code hk hm hB hx θ
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have hxX : x ∈ points hWin := pB.sub (subset_closure (pB.ins.2 (subset_closure hx)))
  have e2 : ∀ᵐ g ∂gffLaw hWin m, (codeO (sd k) x (θ * (sd k).σ) w.1 w.2 (restrictField w.2 g)).Prefix
      (codeO (sd k) x (θ * (sd k).σ) B.inside B.collar (restrictField B.collar g)) := by
    obtain ⟨Λ, hO, -⟩ := exists_familyM N22_1Fin.n22_1_of hk hHG hHt hHc (fun _ => x) (fun _ => hxX) θ hm
    have hprob : IsProbabilityMeasure Λ := hO.2.2.1
    rw [← fst_law hHt hO]
    refine N27_3Fin.ae_map_of_ae measurable_fst ?_
    filter_upwards [code_sample (good hk) hF hO.2.1 (hO.2.2.2.2.1 0) hxw p1.c1 p1.c2 p1.ins (p1.inside subset_rfl),
      code_sample (good hk) hF hO.2.1 (hO.2.2.2.2.1 0) (W := B.inside) (O := B.collar) hx pB.c1 pB.c2 pB.ins (pB.inside subset_rfl)]
      with y h1 h2 using h1.prefix h2 hw
  filter_upwards [e1, e2, ae_trace hk hF hHG hHt hHc hm θ pB hx] with g g1 g2 g3
  rw [g1]; exact ⟨g2, g3⟩

end IGBlueprint.Lib.N36_2Fin
